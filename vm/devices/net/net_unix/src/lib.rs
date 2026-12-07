// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! A network endpoint at the other end of a Unix stream socket.
//!
//! The endpoint owns no network stack and no socket but this one. Every frame
//! the guest transmits is written to the socket with a virtio-net header in
//! front of it, and every frame read from the socket, in the same form, is
//! handed to the guest. What becomes of the frames is for the process at the
//! other end to decide, which is the point of the backend: the stack that
//! talks to the rest of the host, and the policy on what may be reached, stay
//! out of the VMM.
//!
//! The format on the socket is in [`wire`]. A connection starts with a
//! handshake that names the guest's MAC address and says what the guest takes.
//! The socket is connected from the queue's own task, on the queue's first
//! poll, and when the connection goes, the frames the guest sends are given
//! back unsent until the frontend asks for the queues again: that is when the
//! socket is connected once more.

#![forbid(unsafe_code)]

/// Resolves the handle of a [`UnixEndpoint`].
pub mod resolver;
pub mod wire;

#[cfg(test)]
mod tests;

use anyhow::Context as _;
use async_trait::async_trait;
use futures::AsyncRead;
use futures::AsyncWrite;
use futures::FutureExt;
use futures::future::BoxFuture;
use futures::task::AtomicWaker;
use inspect::Inspect;
use inspect::InspectMut;
use inspect_counters::Counter;
use net_backend::BackendQueueStats;
use net_backend::BufferAccess;
use net_backend::ETHERNET_HEADER_LEN;
use net_backend::Endpoint;
use net_backend::EndpointAction;
use net_backend::L4Protocol;
use net_backend::Queue;
use net_backend::QueueConfig;
use net_backend::RssConfig;
use net_backend::RxChecksumState;
use net_backend::RxGsoProtocol;
use net_backend::RxId;
use net_backend::RxMetadata;
use net_backend::RxOffload;
use net_backend::RxOffloadSupport;
use net_backend::TxError;
use net_backend::TxId;
use net_backend::TxMetadata;
use net_backend::TxOffloadSupport;
use net_backend::TxSegment;
use net_backend::next_packet;
use pal_async::driver::Driver;
use pal_async::socket::PolledSocket;
use pal_async::socket::ReadHalf;
use pal_async::socket::WriteHalf;
use pal_async::timer::PolledTimer;
use parking_lot::Mutex;
use std::collections::VecDeque;
use std::io;
use std::pin::Pin;
use std::sync::Arc;
use std::sync::atomic::AtomicBool;
use std::sync::atomic::Ordering;
use std::task::Context;
use std::task::Poll;
use std::time::Duration;
use thiserror::Error;
use unix_socket::UnixStream;
use wire::VnetHdr;

/// How long the other end has to answer the handshake.
const HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(5);
/// How long to wait before a connection is tried again: at first, and at
/// most.
const RETRY_FIRST: Duration = Duration::from_millis(100);
const RETRY_MAX: Duration = Duration::from_secs(5);
/// Guest frames held for the socket at once, in bytes. At this much the
/// frontend is left with the rest, which is how a slow other end holds the
/// guest back instead of losing its frames.
const TX_LIMIT: usize = 4 << 20;
/// Buffers kept from frames that were written, to spare an allocation for
/// each of the next.
const TX_SPARE: usize = 64;
/// The most that is read from the socket at a time.
const RX_READ: usize = 256 << 10;
/// Frames handed to the frontend before the queue yields its task, so that
/// one long read does not put off the transmits.
const MAX_RX_PER_POLL: usize = 64;
/// The longest Ethernet frame a guest that takes no coalesced frames is
/// given room for, with its header.
const PLAIN_CONTENT: u32 = VnetHdr::LEN as u32 + 1514;

/// An endpoint whose NIC is a Unix stream socket.
pub struct UnixEndpoint {
    path: String,
    mac: [u8; 6],
    link: Arc<Link>,
}

impl UnixEndpoint {
    /// Creates an endpoint that connects to the socket at `path`. `mac` is
    /// the address the guest's NIC has, which the handshake tells the other
    /// end.
    pub fn new(path: String, mac: [u8; 6]) -> Self {
        Self {
            path,
            mac,
            link: Arc::new(Link {
                up: AtomicBool::new(false),
                gone: AtomicWaker::new(),
                retry: Mutex::new(Duration::ZERO),
            }),
        }
    }
}

impl InspectMut for UnixEndpoint {
    fn inspect_mut(&mut self, req: inspect::Request<'_>) {
        req.respond()
            .field("path", inspect::AsDisplay(&self.path))
            .field("connected", self.link.is_up());
    }
}

/// What the endpoint shares with its queue: whether the queue still has, or
/// is still after, its connection, and how long to wait before the next try.
struct Link {
    up: AtomicBool,
    /// Wakes the endpoint when `up` is cleared.
    gone: AtomicWaker,
    retry: Mutex<Duration>,
}

impl Link {
    fn is_up(&self) -> bool {
        self.up.load(Ordering::Acquire)
    }

    /// Clears `up` and wakes the endpoint, unless it was cleared already.
    /// Returns whether this call is the one that did it.
    fn went_down(&self) -> bool {
        if !self.up.swap(false, Ordering::AcqRel) {
            return false;
        }
        self.gone.wake();
        true
    }
}

#[async_trait]
impl Endpoint for UnixEndpoint {
    fn endpoint_type(&self) -> &'static str {
        "unix"
    }

    async fn get_queues(
        &mut self,
        mut config: Vec<QueueConfig>,
        _rss: Option<&RssConfig<'_>>,
        queues: &mut Vec<Box<dyn Queue>>,
    ) -> anyhow::Result<()> {
        anyhow::ensure!(
            config.len() == 1,
            "the unix backend has one queue pair, not {}",
            config.len()
        );
        let config = config.pop().unwrap();
        let offloads = config.enabled_rx_offloads;
        // A coalesced frame carries a checksum for the guest to complete, and
        // only a guest with segmentation offload has room for a long one.
        let gso = offloads.checksum && (offloads.tcpv4_gso || offloads.tcpv6_gso);
        let mut session = [0u8; 4];
        getrandom::fill(&mut session).context("rng failure")?;
        let hello = wire::Hello {
            index: 0,
            conns: 1,
            gso,
            session: u32::from_le_bytes(session),
            max_content: if gso {
                wire::MAX_CONTENT as u32
            } else {
                PLAIN_CONTENT
            },
            mac: self.mac,
        };
        self.link.up.store(true, Ordering::Release);
        let driver: Arc<dyn Driver> = Arc::from(config.driver);
        let connecting = Some(connect(driver, self.path.clone(), hello, self.link.clone()));
        queues.push(Box::new(UnixQueue {
            path: self.path.clone(),
            link: self.link.clone(),
            enabled_rx_offloads: offloads,
            connecting,
            socket: None,
            rx_free: VecDeque::new(),
            rx_ready: VecDeque::new(),
            rx_buf: RxBuffer::new(),
            tx_pending: VecDeque::new(),
            tx_bytes: 0,
            tx_ready: VecDeque::new(),
            tx_spare: Vec::new(),
            stats: Stats::default(),
        }));
        Ok(())
    }

    async fn stop(&mut self) {}

    fn is_ordered(&self) -> bool {
        // Frames are written in the order the guest sent them and read in the
        // order the other end wrote them; nothing is completed out of turn.
        true
    }

    fn tx_offload_support(&self) -> TxOffloadSupport {
        TxOffloadSupport {
            // The virtio-net header has no way to ask for this one. A guest
            // that sends segmentation offload has set it, and the other end
            // knows to pay the header's checksum no attention.
            ipv4_header: false,
            tcp: true,
            udp: true,
            tso: true,
            uso: true,
        }
    }

    async fn wait_for_endpoint_action(&mut self) -> EndpointAction {
        // The queue clears `up` on its own poll when its connection is gone
        // and when it cannot make one.
        std::future::poll_fn(|cx| {
            // Registered before `up` is looked at, so that going down in
            // between is not missed.
            self.link.gone.register(cx.waker());
            if self.link.is_up() {
                Poll::Pending
            } else {
                Poll::Ready(())
            }
        })
        .await;
        EndpointAction::RestartRequired
    }
}

/// Connects to the other end and makes the handshake, after the wait that
/// followed the last failure.
fn connect(
    driver: Arc<dyn Driver>,
    path: String,
    hello: wire::Hello,
    link: Arc<Link>,
) -> BoxFuture<'static, io::Result<PolledSocket<UnixStream>>> {
    async move {
        let wait = *link.retry.lock();
        if !wait.is_zero() {
            let mut timer = PolledTimer::new(&*driver);
            timer.sleep(wait).await;
        }
        match connect_once(driver.as_ref(), &path, &hello).await {
            Ok(socket) => {
                *link.retry.lock() = Duration::ZERO;
                tracing::info!(path = %path, session = hello.session, "connected to the network's other end");
                Ok(socket)
            }
            Err(err) => {
                *link.retry.lock() = if wait.is_zero() {
                    RETRY_FIRST
                } else {
                    (wait * 2).min(RETRY_MAX)
                };
                Err(err)
            }
        }
    }
    .boxed()
}

async fn connect_once(
    driver: &dyn Driver,
    path: &str,
    hello: &wire::Hello,
) -> io::Result<PolledSocket<UnixStream>> {
    let mut socket = PolledSocket::<UnixStream>::connect_unix(driver, path).await?;
    let mut timer = PolledTimer::new(driver);
    let handshake = async {
        use futures::AsyncReadExt as _;
        use futures::AsyncWriteExt as _;

        let mut frame = Vec::with_capacity(wire::HEADER_LEN + wire::HELLO_LEN);
        frame.extend_from_slice(&wire::frame_header(wire::TYPE_HELLO, wire::HELLO_LEN));
        frame.extend_from_slice(&hello.encode());
        socket.write_all(&frame).await?;
        let mut welcome = [0u8; wire::WELCOME_LEN];
        let mut header = [0u8; wire::HEADER_LEN];
        socket.read_exact(&mut header).await?;
        let (ty, len) = wire::parse_header(&header)?;
        if ty != wire::TYPE_WELCOME || len == 0 || len > welcome.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "the other end's answer to the handshake is no welcome",
            ));
        }
        socket.read_exact(&mut welcome[..len]).await?;
        if !wire::Hello::welcome_is_current(&welcome) {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "the other end speaks tunnel version {}; this end speaks {}",
                    welcome[0],
                    wire::PROTOCOL_VERSION
                ),
            ));
        }
        Ok(socket)
    };
    match futures::future::select(
        Box::pin(handshake),
        Box::pin(timer.sleep(HANDSHAKE_TIMEOUT)),
    )
    .await
    {
        futures::future::Either::Left((result, _)) => result,
        futures::future::Either::Right(_) => Err(io::Error::new(
            io::ErrorKind::TimedOut,
            "no answer to the handshake",
        )),
    }
}

/// The queue of a [`UnixEndpoint`]: one connection to the other end.
pub struct UnixQueue {
    path: String,
    link: Arc<Link>,
    enabled_rx_offloads: RxOffloadSupport,
    /// The connection being made.
    connecting: Option<BoxFuture<'static, io::Result<PolledSocket<UnixStream>>>>,
    /// The connection once made: what is read from it, and what is written.
    socket: Option<(ReadHalf<UnixStream>, WriteHalf<UnixStream>)>,
    /// Guest buffers waiting for a frame, in the order the guest posted them.
    rx_free: VecDeque<RxId>,
    /// Guest buffers that hold a frame, in the order they were filled.
    rx_ready: VecDeque<RxId>,
    rx_buf: RxBuffer,
    /// Frames taken from the guest and not yet written whole, in the order
    /// the guest sent them.
    tx_pending: VecDeque<TxFrame>,
    /// Bytes in `tx_pending`, headers included.
    tx_bytes: usize,
    /// Frames done with, written or given up on, in the order sent.
    tx_ready: VecDeque<TxId>,
    tx_spare: Vec<Vec<u8>>,
    stats: Stats,
}

/// A frame the guest sent, as it goes on the socket, and how much of it is
/// written. One with no bytes was not taken for the socket at all.
struct TxFrame {
    id: TxId,
    bytes: Vec<u8>,
    sent: usize,
}

/// Bytes read from the socket, waiting to be made into frames.
struct RxBuffer {
    bytes: Box<[u8]>,
    /// Where the part not yet made into frames begins, and where what was
    /// read ends.
    start: usize,
    end: usize,
}

impl RxBuffer {
    fn new() -> Self {
        RxBuffer {
            bytes: vec![0u8; wire::HEADER_LEN + wire::MAX_CONTENT + RX_READ].into_boxed_slice(),
            start: 0,
            end: 0,
        }
    }

    fn clear(&mut self) {
        self.start = 0;
        self.end = 0;
    }

    /// Where the next read goes. What is left of an earlier read stays in
    /// front of it: moved to the start of the buffer when room has run out.
    fn spare(&mut self) -> &mut [u8] {
        if self.bytes.len() - self.end < RX_READ {
            self.bytes.copy_within(self.start..self.end, 0);
            self.end -= self.start;
            self.start = 0;
        }
        &mut self.bytes[self.end..]
    }

    /// The next whole frame, if one is here: where its content is in the
    /// buffer, and how long it is. [`RxBuffer::pop`] takes it.
    fn peek(&self) -> io::Result<Option<(usize, usize)>> {
        let data = &self.bytes[self.start..self.end];
        if data.len() < wire::HEADER_LEN {
            return Ok(None);
        }
        let (ty, len) = wire::parse_header(data)?;
        if ty != wire::TYPE_DATA {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("a frame of type {ty} after the handshake"),
            ));
        }
        if len < VnetHdr::LEN + ETHERNET_HEADER_LEN as usize {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                format!("a frame of {len} bytes holds no Ethernet frame"),
            ));
        }
        if data.len() < wire::HEADER_LEN + len {
            return Ok(None);
        }
        Ok(Some((self.start + wire::HEADER_LEN, len)))
    }

    fn pop(&mut self, len: usize) {
        self.start += wire::HEADER_LEN + len;
    }
}

#[derive(Inspect, Default)]
struct Stats {
    rx_packets: Counter,
    tx_packets: Counter,
    /// Frames from the other end that could not be given to the guest.
    rx_dropped: Counter,
    /// Frames from the guest that were not written: the connection was gone,
    /// or there was more of them than a frame on the socket holds.
    tx_dropped: Counter,
}

impl BackendQueueStats for Stats {
    fn rx_errors(&self) -> Counter {
        self.rx_dropped.clone()
    }

    fn tx_errors(&self) -> Counter {
        self.tx_dropped.clone()
    }

    fn rx_packets(&self) -> Counter {
        self.rx_packets.clone()
    }

    fn tx_packets(&self) -> Counter {
        self.tx_packets.clone()
    }
}

impl InspectMut for UnixQueue {
    fn inspect_mut(&mut self, req: inspect::Request<'_>) {
        req.respond()
            .field("connected", self.socket.is_some())
            .field("connecting", self.connecting.is_some())
            .field("rx_free", self.rx_free.len())
            .field("rx_ready", self.rx_ready.len())
            .field("tx_pending", self.tx_pending.len())
            .field("tx_bytes", self.tx_bytes)
            .field("tx_ready", self.tx_ready.len())
            .field("stats", &self.stats);
    }
}

impl UnixQueue {
    /// Polls the connection being made, if there is one.
    fn poll_connect(&mut self, cx: &mut Context<'_>) {
        let Some(connecting) = self.connecting.as_mut() else {
            return;
        };
        match connecting.as_mut().poll(cx) {
            Poll::Ready(Ok(socket)) => {
                self.connecting = None;
                self.socket = Some(socket.split());
            }
            Poll::Ready(Err(err)) => self.lose(err),
            Poll::Pending => {}
        }
    }

    /// The connection is gone, or could not be made. Nothing more is read;
    /// the frames held for the socket are given back as sent, so that the
    /// guest is not left waiting on them; and the endpoint is told.
    fn lose(&mut self, err: io::Error) {
        self.connecting = None;
        self.socket = None;
        self.rx_buf.clear();
        for frame in self.tx_pending.drain(..) {
            self.stats.tx_dropped.increment();
            self.tx_ready.push_back(frame.id);
        }
        self.tx_bytes = 0;
        if self.link.went_down() {
            tracelimit::warn_ratelimited!(
                error = &err as &dyn std::error::Error,
                path = %self.path,
                "the connection to the network's other end is gone; it is connected again when the frontend asks"
            );
        }
    }
}

impl Queue for UnixQueue {
    fn poll_ready(&mut self, cx: &mut Context<'_>, pool: &mut dyn BufferAccess) -> Poll<()> {
        // Let the frontend take what is ready before reading more on top of
        // it.
        if !self.rx_ready.is_empty() || !self.tx_ready.is_empty() {
            return Poll::Ready(());
        }

        if self.socket.is_none() {
            self.poll_connect(cx);
        }
        if let Some((read, write)) = self.socket.as_mut() {
            let failed = match receive(
                &mut self.rx_buf,
                read,
                &mut self.rx_free,
                &mut self.rx_ready,
                pool,
                self.enabled_rx_offloads,
                &mut self.stats,
                cx,
            ) {
                Err(err) => Some(err),
                Ok(()) => transmit(
                    write,
                    &mut self.tx_pending,
                    &mut self.tx_bytes,
                    &mut self.tx_ready,
                    &mut self.tx_spare,
                    &mut self.stats,
                    cx,
                )
                .err(),
            };
            if let Some(err) = failed {
                self.lose(err);
            }
        }

        if !self.rx_ready.is_empty() || !self.tx_ready.is_empty() {
            Poll::Ready(())
        } else {
            Poll::Pending
        }
    }

    fn rx_avail(&mut self, _pool: &mut dyn BufferAccess, done: &[RxId]) {
        self.rx_free.extend(done);
    }

    fn rx_poll(
        &mut self,
        _pool: &mut dyn BufferAccess,
        packets: &mut [RxId],
    ) -> anyhow::Result<usize> {
        let n = packets.len().min(self.rx_ready.len());
        for (packet, id) in packets.iter_mut().zip(self.rx_ready.drain(..n)) {
            *packet = id;
        }
        Ok(n)
    }

    fn tx_avail(
        &mut self,
        pool: &mut dyn BufferAccess,
        mut segments: &[TxSegment],
    ) -> anyhow::Result<(bool, usize)> {
        // With no connection to look for, the frames are given back at once
        // as sent. With one being made they are held for it.
        if !self.link.is_up() {
            self.stats.tx_dropped.increment();
            return Ok((true, segments.len()));
        }
        let mut taken = 0;
        while !segments.is_empty() && self.tx_bytes < TX_LIMIT {
            let (meta, packet, rest) = next_packet(segments);
            segments = rest;
            taken += usize::from(meta.segment_count);
            // One that is not taken goes back in its turn, as sent: it has
            // nothing to write, so it is done when it reaches the socket.
            self.take(pool, meta, packet);
        }
        Ok((false, taken))
    }

    fn tx_poll(
        &mut self,
        _pool: &mut dyn BufferAccess,
        done: &mut [TxId],
    ) -> Result<usize, TxError> {
        let n = done.len().min(self.tx_ready.len());
        for (slot, id) in done.iter_mut().zip(self.tx_ready.drain(..n)) {
            *slot = id;
        }
        Ok(n)
    }

    fn queue_stats(&self) -> Option<&dyn BackendQueueStats> {
        Some(&self.stats)
    }
}

impl UnixQueue {
    /// Takes one packet of the guest's for the socket: its frame, with the
    /// header in front, is queued to be written. Returns whether it was. One
    /// longer than a frame on the socket holds, or that cannot be read from
    /// the guest's memory, is queued with nothing to write instead.
    fn take(
        &mut self,
        pool: &mut dyn BufferAccess,
        meta: &TxMetadata,
        packet: &[TxSegment],
    ) -> bool {
        let mut bytes = self.tx_spare.pop().unwrap_or_default();
        // The frame as it goes on the socket: its header, the virtio-net
        // header, the packet.
        let taken = if let Some(len) = VnetHdr::LEN
            .checked_add(meta.len as usize)
            .filter(|&len| wire::HEADER_LEN + len <= wire::MAX_CONTENT)
        {
            bytes.clear();
            bytes.resize(wire::HEADER_LEN + len, 0);
            let (frame_header, content) = bytes.split_at_mut(wire::HEADER_LEN);
            frame_header.copy_from_slice(&wire::frame_header(wire::TYPE_DATA, len));
            let (header, data) = content.split_at_mut(VnetHdr::LEN);
            build_vnet_hdr(meta).write(header);
            let memory = pool.guest_memory();
            let mut at = 0;
            let mut read = true;
            for segment in packet {
                let Some(dest) = data.get_mut(at..at + segment.len as usize) else {
                    read = false;
                    break;
                };
                if let Err(err) = memory.read_at(segment.gpa, dest) {
                    tracelimit::warn_ratelimited!(
                        error = &err as &dyn std::error::Error,
                        "dropping tx packet: the guest's memory could not be read"
                    );
                    read = false;
                    break;
                }
                at += segment.len as usize;
            }
            read && at == data.len()
        } else {
            tracelimit::warn_ratelimited!(
                len = meta.len,
                "dropping tx packet: longer than a frame on the socket"
            );
            false
        };
        if !taken {
            bytes.clear();
        }
        self.tx_bytes += bytes.len();
        self.tx_pending.push_back(TxFrame {
            id: meta.id,
            bytes,
            sent: 0,
        });
        taken
    }
}

/// Reads frames from the socket into the guest's buffers, for as long as
/// there are buffers and frames. Returns an error when the connection is
/// gone or says something that is not a frame.
fn receive(
    buf: &mut RxBuffer,
    read: &mut ReadHalf<UnixStream>,
    free: &mut VecDeque<RxId>,
    ready: &mut VecDeque<RxId>,
    pool: &mut dyn BufferAccess,
    offloads: RxOffloadSupport,
    stats: &mut Stats,
    cx: &mut Context<'_>,
) -> io::Result<()> {
    let mut frames = 0;
    loop {
        if let Some((at, len)) = buf.peek()? {
            // The guest is behind: nothing more is read until it has room.
            if free.is_empty() {
                return Ok(());
            }
            if deliver(pool, free, ready, &buf.bytes[at..at + len], offloads, stats) {
                buf.pop(len);
                frames += 1;
                if frames == MAX_RX_PER_POLL {
                    cx.waker().wake_by_ref();
                    return Ok(());
                }
                continue;
            }
        }
        match Pin::new(&mut *read).poll_read(cx, buf.spare())? {
            Poll::Ready(0) => {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "closed by the other end",
                ));
            }
            Poll::Ready(n) => buf.end += n,
            Poll::Pending => return Ok(()),
        }
    }
}

/// Hands one frame from the socket to the first of the guest's free buffers.
/// Returns whether the frame is taken: one the guest cannot take is dropped,
/// and its buffer kept for the next.
fn deliver(
    pool: &mut dyn BufferAccess,
    free: &mut VecDeque<RxId>,
    ready: &mut VecDeque<RxId>,
    frame: &[u8],
    offloads: RxOffloadSupport,
    stats: &mut Stats,
) -> bool {
    let Some(&rx) = free.front() else {
        return false;
    };
    let (header, packet) = frame.split_at(VnetHdr::LEN);
    let header = VnetHdr::parse(header.try_into().unwrap());
    let metadata = match rx_metadata(&header, offloads) {
        Ok(metadata) => metadata,
        Err(err) => {
            stats.rx_dropped.increment();
            tracelimit::error_ratelimited!(
                error = &err as &dyn std::error::Error,
                gso_type = header.gso_type,
                flags = header.flags,
                "dropping rx packet: the guest was not told it would take this"
            );
            return true;
        }
    };
    let capacity = pool.capacity(rx);
    if packet.len() > capacity as usize {
        stats.rx_dropped.increment();
        tracelimit::warn_ratelimited!(
            len = packet.len(),
            capacity,
            "dropping rx packet: too large for the guest's buffer"
        );
        return true;
    }
    pool.write_packet(
        rx,
        &RxMetadata {
            offset: 0,
            len: packet.len(),
            ..metadata
        },
        packet,
    );
    free.pop_front();
    ready.push_back(rx);
    stats.rx_packets.increment();
    true
}

/// Writes the frames held for the socket, in order, until the socket takes
/// no more. Each one written whole is the guest's again. Returns an error
/// when the connection is gone.
fn transmit(
    write: &mut WriteHalf<UnixStream>,
    pending: &mut VecDeque<TxFrame>,
    held: &mut usize,
    ready: &mut VecDeque<TxId>,
    spare: &mut Vec<Vec<u8>>,
    stats: &mut Stats,
    cx: &mut Context<'_>,
) -> io::Result<()> {
    while let Some(frame) = pending.front_mut() {
        match Pin::new(&mut *write).poll_write(cx, &frame.bytes[frame.sent..])? {
            Poll::Ready(0) => {
                return Err(io::Error::new(
                    io::ErrorKind::WriteZero,
                    "the other end takes no more",
                ));
            }
            Poll::Ready(n) => {
                frame.sent += n;
                if frame.sent == frame.bytes.len() {
                    let frame = pending.pop_front().unwrap();
                    *held -= frame.bytes.len();
                    ready.push_back(frame.id);
                    // One with nothing to write was not taken for the socket.
                    if frame.bytes.is_empty() {
                        stats.tx_dropped.increment();
                    } else {
                        stats.tx_packets.increment();
                        if spare.len() < TX_SPARE {
                            spare.push(frame.bytes);
                        }
                    }
                }
            }
            Poll::Pending => break,
        }
    }
    Ok(())
}

/// What a frame asked of the guest that the guest does not take.
#[derive(Debug, Error, PartialEq, Eq)]
enum Unsupported {
    #[error("a checksum left for the guest to complete")]
    Checksum,
    #[error("a coalesced {0:?} frame")]
    Gso(RxGsoProtocol),
    #[error("a frame of GSO type {0}")]
    Protocol(u8),
}

/// The guest's description of a frame from the socket, from the header in
/// front of it: what is left for the guest to do, and where.
fn rx_metadata(hdr: &VnetHdr, support: RxOffloadSupport) -> Result<RxMetadata, Unsupported> {
    let needs_csum = hdr.flags & wire::FLAG_NEEDS_CSUM != 0;
    let data_valid = !needs_csum && hdr.flags & wire::FLAG_DATA_VALID != 0;
    let (offload, l4_protocol) = match hdr.gso_type {
        wire::GSO_NONE => (
            if needs_csum {
                if !support.checksum {
                    return Err(Unsupported::Checksum);
                }
                RxOffload::checksum(hdr.csum_start, hdr.csum_offset)
            } else {
                RxOffload::default()
            },
            L4Protocol::Unknown,
        ),
        wire::GSO_TCPV4 | wire::GSO_TCPV6 => {
            let (protocol, supported) = if hdr.gso_type == wire::GSO_TCPV4 {
                (RxGsoProtocol::TcpV4, support.tcpv4_gso)
            } else {
                (RxGsoProtocol::TcpV6, support.tcpv6_gso)
            };
            if !supported {
                return Err(Unsupported::Gso(protocol));
            }
            if needs_csum && !support.checksum {
                return Err(Unsupported::Checksum);
            }
            (
                RxOffload::tcp_gso(
                    protocol,
                    hdr.hdr_len,
                    hdr.gso_size,
                    needs_csum.then_some(hdr.csum_start),
                ),
                L4Protocol::Tcp,
            )
        }
        other => return Err(Unsupported::Protocol(other)),
    };
    let state = if data_valid {
        RxChecksumState::Good
    } else {
        RxChecksumState::Unknown
    };
    Ok(RxMetadata {
        offset: 0,
        len: 0,
        ip_checksum: state,
        l4_checksum: state,
        l4_protocol,
        offload,
        vlan: None,
    })
}

/// The header for a frame the guest sent, from what it left for the other
/// end to do.
fn build_vnet_hdr(meta: &TxMetadata) -> VnetHdr {
    // The start of the transport header, and where its checksum is.
    let start = (u32::from(meta.l2_len) + u32::from(meta.l3_len)) as u16;
    let (tcp, udp) = (wire::CSUM_TCP, wire::CSUM_UDP);
    if meta.flags.offload_tcp_segmentation() {
        VnetHdr {
            flags: wire::FLAG_NEEDS_CSUM,
            gso_type: if meta.flags.is_ipv4() {
                wire::GSO_TCPV4
            } else {
                wire::GSO_TCPV6
            },
            hdr_len: (u32::from(meta.l2_len) + u32::from(meta.l3_len) + u32::from(meta.l4_len))
                as u16,
            gso_size: meta.max_segment_size,
            csum_start: start,
            csum_offset: tcp,
        }
    } else if meta.flags.offload_udp_segmentation() {
        VnetHdr {
            flags: wire::FLAG_NEEDS_CSUM,
            gso_type: wire::GSO_UDP_L4,
            hdr_len: (u32::from(meta.l2_len) + u32::from(meta.l3_len) + 8) as u16,
            gso_size: meta.max_segment_size,
            csum_start: start,
            csum_offset: udp,
        }
    } else if meta.flags.offload_tcp_checksum() {
        VnetHdr {
            flags: wire::FLAG_NEEDS_CSUM,
            csum_start: start,
            csum_offset: tcp,
            ..VnetHdr::default()
        }
    } else if meta.flags.offload_udp_checksum() {
        VnetHdr {
            flags: wire::FLAG_NEEDS_CSUM,
            csum_start: start,
            csum_offset: udp,
            ..VnetHdr::default()
        }
    } else {
        VnetHdr::default()
    }
}
