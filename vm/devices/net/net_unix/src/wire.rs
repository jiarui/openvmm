// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! The format of what travels on the socket.
//!
//! A connection starts with one handshake frame. After that come data frames,
//! one packet each. Every frame is:
//!
//! ```text
//! type: u8 | flags: u8 | reserved: u16 | length: u32 | content[length]
//! ```
//!
//! in little-endian. A data frame's content is a virtio-net header followed by
//! an Ethernet frame. The header carries the offload state (partial checksum,
//! segmentation) in the form a virtio-net device uses, so that it passes from
//! the guest to the other end and back unchanged in meaning.
//!
//! The gateway at the other end has its own implementation of this format (the
//! `aether-gateway-sdk` crate of Aether-Sandbox). The two are copies by hand,
//! held together by the byte vectors in `spec`, which the tests of both run.

use std::io;

/// The version of the format this end speaks. The handshake carries it, and
/// a connection is refused whose other end speaks another.
pub const PROTOCOL_VERSION: u8 = 2;
/// `TNU1`: tunnel, at the start of every handshake. The version is what
/// tells the formats apart.
pub const HANDSHAKE_MAGIC: u32 = 0x3155_4E54;
/// Bytes in front of every frame.
pub const HEADER_LEN: usize = 8;
/// Longest frame content: one packet together with its virtio-net header.
pub const MAX_CONTENT: usize = 65536;
/// Bytes in a handshake frame's content.
pub const HELLO_LEN: usize = 24;
/// Bytes in the answer to a handshake.
pub const WELCOME_LEN: usize = 4;

/// A frame that carries one packet.
pub const TYPE_DATA: u8 = 1;
/// The first frame of a connection, with the handshake.
pub const TYPE_HELLO: u8 = 2;
/// The other end's answer to the handshake.
pub const TYPE_WELCOME: u8 = 3;

/// The handshake, sent by this end as the first frame of every connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Hello {
    /// The connection's place among those of the session.
    pub index: u8,
    /// How many connections the session opens in total.
    pub conns: u8,
    /// The guest takes coalesced frames: frames of up to `max_content` bytes
    /// whose checksum is only partial.
    pub gso: bool,
    /// What tells the sessions apart. A new connection is a new session.
    pub session: u32,
    /// Longest data frame content this end accepts.
    pub max_content: u32,
    /// The MAC address of the guest's NIC.
    pub mac: [u8; 6],
}

impl Hello {
    /// The handshake as it goes on the socket.
    pub fn encode(&self) -> [u8; HELLO_LEN] {
        let mut out = [0u8; HELLO_LEN];
        out[0..4].copy_from_slice(&HANDSHAKE_MAGIC.to_le_bytes());
        out[4] = PROTOCOL_VERSION;
        out[5] = self.index;
        out[6] = self.conns;
        out[7] = u8::from(self.gso);
        out[8..12].copy_from_slice(&self.session.to_le_bytes());
        out[12..16].copy_from_slice(&self.max_content.to_le_bytes());
        out[16..22].copy_from_slice(&self.mac);
        out
    }

    /// Whether the other end's answer to the handshake, whose first byte is
    /// the protocol version it speaks, is of this version.
    pub fn welcome_is_current(welcome: &[u8]) -> bool {
        welcome.first() == Some(&PROTOCOL_VERSION)
    }
}

/// The header of a frame of `ty` whose content is `len` bytes long.
pub fn frame_header(ty: u8, len: usize) -> [u8; HEADER_LEN] {
    debug_assert!(len <= MAX_CONTENT);
    let mut header = [0u8; HEADER_LEN];
    header[0] = ty;
    header[4..8].copy_from_slice(&(len as u32).to_le_bytes());
    header
}

/// Reads the frame header at the start of `bytes`, which must hold at least
/// [`HEADER_LEN`] bytes: the frame's type, and how long its content is. A
/// content longer than a frame can carry is an error.
pub fn parse_header(bytes: &[u8]) -> io::Result<(u8, usize)> {
    let len = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]) as usize;
    if len > MAX_CONTENT {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!("frame of {len} bytes is longer than the {MAX_CONTENT} allowed"),
        ));
    }
    Ok((bytes[0], len))
}

/// The frame's checksum is only the pseudo-header sum, left for the other
/// end to complete.
pub const FLAG_NEEDS_CSUM: u8 = 1;
/// The frame's checksums are whole; the other end need not look at them.
pub const FLAG_DATA_VALID: u8 = 2;
/// The frame is one packet.
pub const GSO_NONE: u8 = 0;
/// Several TCP segments in one frame, over IPv4.
pub const GSO_TCPV4: u8 = 1;
/// Several UDP datagrams in one frame, the legacy form.
pub const GSO_UDP: u8 = 3;
/// Several TCP segments in one frame, over IPv6.
pub const GSO_TCPV6: u8 = 4;
/// Several UDP datagrams in one frame, each with its own UDP header.
pub const GSO_UDP_L4: u8 = 5;
/// The top bit of the GSO type: explicit congestion notification.
const GSO_ECN: u8 = 0x80;
/// Where the TCP checksum is, from the start of the TCP header.
pub const CSUM_TCP: u16 = 16;
/// Where the UDP checksum is, from the start of the UDP header.
pub const CSUM_UDP: u16 = 6;

/// The virtio-net header as it travels on the socket: `VIRTIO_NET_HDR` up to,
/// but not including, `num_buffers`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VnetHdr {
    /// [`FLAG_NEEDS_CSUM`] and [`FLAG_DATA_VALID`].
    pub flags: u8,
    /// One of the `GSO_` values.
    pub gso_type: u8,
    /// For a coalesced frame, its headers' length.
    pub hdr_len: u16,
    /// For a coalesced frame, the length of each segment.
    pub gso_size: u16,
    /// For a partial checksum, where the checksummed part begins.
    pub csum_start: u16,
    /// For a partial checksum, where the checksum is, from `csum_start`.
    pub csum_offset: u16,
}

impl VnetHdr {
    /// Bytes in the header.
    pub const LEN: usize = 10;

    /// Reads the header from the first [`VnetHdr::LEN`] bytes of a frame.
    pub fn parse(bytes: &[u8; Self::LEN]) -> Self {
        Self {
            flags: bytes[0],
            gso_type: bytes[1] & !GSO_ECN,
            hdr_len: u16::from_le_bytes([bytes[2], bytes[3]]),
            gso_size: u16::from_le_bytes([bytes[4], bytes[5]]),
            csum_start: u16::from_le_bytes([bytes[6], bytes[7]]),
            csum_offset: u16::from_le_bytes([bytes[8], bytes[9]]),
        }
    }

    /// Writes the header to the first [`VnetHdr::LEN`] bytes of `out`.
    pub fn write(&self, out: &mut [u8]) {
        let out = &mut out[..Self::LEN];
        out[0] = self.flags;
        out[1] = self.gso_type;
        out[2..4].copy_from_slice(&self.hdr_len.to_le_bytes());
        out[4..6].copy_from_slice(&self.gso_size.to_le_bytes());
        out[6..8].copy_from_slice(&self.csum_start.to_le_bytes());
        out[8..10].copy_from_slice(&self.csum_offset.to_le_bytes());
    }
}
