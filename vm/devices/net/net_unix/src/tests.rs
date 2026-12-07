// Copyright (c) Microsoft Corporation.
// Licensed under the MIT License.

//! The backend against a stand-in for the process at the other end: it
//! answers the handshake, and relays frames to and from the test.

use super::*;
use guestmem::GuestMemory;
use net_backend::RxChecksumOffload;
use net_backend::RxGso;
use net_backend::TxFlags;
use net_backend::TxSegmentType;
use net_backend::tests::Bufs;
use pal_async::DefaultDriver;
use socket2::Socket;
use std::collections::BTreeMap;
use std::io::Read;
use std::io::Write;
use std::path::Path;
use std::path::PathBuf;
use std::sync::atomic::AtomicU32;
use std::sync::mpsc::Receiver;
use std::sync::mpsc::Sender;
use std::sync::mpsc::channel;
use std::thread;
use std::time::Instant;
use test_with_tracing::test;
use unix_socket::UnixListener;
use wire::Hello;

const MAC: [u8; 6] = [0x00, 0x15, 0x5d, 0x12, 0x34, 0x56];
/// Long enough for a connection and a frame, short enough to fail a hung
/// test.
const SOON: Duration = Duration::from_secs(10);
/// Where the guest's outgoing frames are put in the tests' memory, past the
/// receive buffers of `Bufs`.
const TX_AT: u64 = 0x10_0000;

fn all_offloads(gso: bool) -> RxOffloadSupport {
    RxOffloadSupport {
        checksum: true,
        tcpv4_gso: gso,
        tcpv6_gso: gso,
        vlan_strip: false,
    }
}

/// An Ethernet frame of `len` bytes, telling by its bytes which one it is.
fn frame(len: usize) -> Vec<u8> {
    (0..len)
        .map(|i| (i.wrapping_mul(7).wrapping_add(3)) as u8)
        .collect()
}

fn encoded(hdr: &VnetHdr) -> [u8; VnetHdr::LEN] {
    let mut out = [0u8; VnetHdr::LEN];
    hdr.write(&mut out);
    out
}

/// A data frame's content: the header, then the frame.
fn content(hdr: &VnetHdr, frame: &[u8]) -> Vec<u8> {
    let mut out = encoded(hdr).to_vec();
    out.extend_from_slice(frame);
    out
}

/// The stand-in for the process at the other end of the socket.
struct OtherEnd {
    path: PathBuf,
    /// Each connection's handshake, as it came.
    hello: Receiver<Hello>,
    /// Each data frame read, as its content.
    received: Receiver<Vec<u8>>,
    /// Frames to write, as their content.
    send: Sender<Vec<u8>>,
    /// Each message shuts the socket of the newest connection that is open.
    close: Sender<()>,
}

impl Drop for OtherEnd {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

fn read_frame(input: &mut impl Read) -> Option<(u8, Vec<u8>)> {
    let mut header = [0u8; wire::HEADER_LEN];
    match input.read_exact(&mut header) {
        Ok(()) => {}
        Err(e) if e.kind() == io::ErrorKind::UnexpectedEof => return None,
        Err(e) => panic!("the other end could not read: {e}"),
    }
    let (ty, len) = wire::parse_header(&header).unwrap();
    let mut content = vec![0u8; len];
    input.read_exact(&mut content).unwrap();
    Some((ty, content))
}

fn write_frame(out: &mut impl Write, ty: u8, content: &[u8]) {
    out.write_all(&wire::frame_header(ty, content.len()))
        .unwrap();
    out.write_all(content).unwrap();
}

fn parse_hello(bytes: &[u8]) -> Hello {
    assert_eq!(bytes.len(), wire::HELLO_LEN);
    assert_eq!(&bytes[0..4], &wire::HANDSHAKE_MAGIC.to_le_bytes());
    assert_eq!(bytes[4], wire::PROTOCOL_VERSION);
    Hello {
        index: bytes[5],
        conns: bytes[6],
        gso: bytes[7] & 1 != 0,
        session: u32::from_le_bytes(bytes[8..12].try_into().unwrap()),
        max_content: u32::from_le_bytes(bytes[12..16].try_into().unwrap()),
        mac: bytes[16..22].try_into().unwrap(),
    }
}

/// A socket path nobody listens on.
fn unused_path() -> PathBuf {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    std::env::temp_dir().join(format!(
        "net-unix-{}-{}.sock",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ))
}

/// The other end as the gateway is: it answers the handshake with a welcome
/// of this version of the format.
fn other_end() -> OtherEnd {
    other_end_answering(&[wire::PROTOCOL_VERSION, 0, 0, 0])
}

/// Listens where the endpoint is to connect, and serves every connection
/// the way the gateway does: answers the handshake with `welcome`, then
/// relays frames. A newer connection takes over from the one before it.
fn other_end_answering(welcome: &[u8]) -> OtherEnd {
    let welcome = welcome.to_vec();
    let path = unused_path();
    let listener = UnixListener::bind(&path).unwrap();
    let (hello_tx, hello) = channel();
    let (received_tx, received) = channel();
    let (send, to_write) = channel::<Vec<u8>>();
    let (close, closing) = channel::<()>();
    // The newest connection is the last one.
    let sockets = Arc::new(Mutex::new(Vec::<Socket>::new()));
    {
        let sockets = sockets.clone();
        thread::spawn(move || {
            while let Ok((stream, ())) = listener.accept() {
                let stream = Socket::from(stream);
                let mut reader = stream.try_clone().unwrap();
                let (ty, content) = read_frame(&mut reader).expect("a handshake");
                assert_eq!(ty, wire::TYPE_HELLO);
                let mut writer = stream;
                write_frame(&mut writer, wire::TYPE_WELCOME, &welcome);
                hello_tx.send(parse_hello(&content)).unwrap();
                // Only now may frames be written to it: the welcome is out.
                sockets.lock().push(writer);
                let received_tx = received_tx.clone();
                thread::spawn(move || {
                    while let Some((ty, content)) = read_frame(&mut reader) {
                        assert_eq!(ty, wire::TYPE_DATA);
                        if received_tx.send(content).is_err() {
                            break;
                        }
                    }
                });
            }
        });
    }
    {
        let sockets = sockets.clone();
        thread::spawn(move || {
            while let Ok(frame) = to_write.recv() {
                let deadline = Instant::now() + SOON;
                let mut open = sockets.lock();
                while open.is_empty() {
                    assert!(Instant::now() < deadline, "no connection to write to");
                    drop(open);
                    thread::sleep(Duration::from_millis(10));
                    open = sockets.lock();
                }
                write_frame(open.last_mut().unwrap(), wire::TYPE_DATA, &frame);
            }
        });
    }
    {
        let sockets = sockets.clone();
        thread::spawn(move || {
            while closing.recv().is_ok() {
                if let Some(socket) = sockets.lock().pop() {
                    let _ = socket.shutdown(std::net::Shutdown::Both);
                }
            }
        });
    }
    OtherEnd {
        path,
        hello,
        received,
        send,
        close,
    }
}

/// A queue of an endpoint at `path`, with `buffers` posted to it.
async fn connected(
    driver: &DefaultDriver,
    path: &Path,
    offloads: RxOffloadSupport,
    buffers: &[RxId],
) -> (UnixEndpoint, Box<dyn Queue>, Bufs) {
    let mut endpoint = UnixEndpoint::new(path.to_string_lossy().to_string(), MAC);
    let mut queues = Vec::new();
    endpoint
        .get_queues(
            vec![QueueConfig {
                driver: Box::new(driver.clone()),
                enabled_rx_offloads: offloads,
            }],
            None,
            &mut queues,
        )
        .await
        .unwrap();
    let mut queue = queues.pop().unwrap();
    let mut pool = Bufs::new(GuestMemory::allocate(4 << 20));
    queue.rx_avail(&mut pool, buffers);
    (endpoint, queue, pool)
}

/// Gives the queue one frame of the guest's to send, as packet `id`, with
/// the offloads a virtio-net front end would describe. Returns what
/// `tx_avail` said.
fn transmit(
    pool: &mut Bufs,
    queue: &mut dyn Queue,
    id: u32,
    flags: TxFlags,
    l4_len: u8,
    max_segment_size: u16,
    packet: &[u8],
) -> (bool, usize) {
    let at = TX_AT + u64::from(id) * 65536;
    pool.guest_memory().write_at(at, packet).unwrap();
    let segments = [TxSegment {
        ty: TxSegmentType::Head(TxMetadata {
            id: TxId(id),
            segment_count: 1,
            len: packet.len() as u32,
            flags,
            l2_len: 14,
            l3_len: 20,
            l4_len,
            max_segment_size,
            ..Default::default()
        }),
        gpa: at,
        len: packet.len() as u32,
    }];
    queue.tx_avail(pool, &segments).unwrap()
}

/// Polls the queue, taking what it has ready, until `f` returns something.
/// Panics if that is not within `SOON`.
async fn until<T>(
    driver: &DefaultDriver,
    queue: &mut dyn Queue,
    pool: &mut Bufs,
    mut f: impl FnMut(&mut dyn Queue, &mut Bufs) -> Option<T>,
) -> T {
    let poll = std::future::poll_fn(|cx| {
        loop {
            if let Some(found) = f(&mut *queue, pool) {
                return Poll::Ready(found);
            }
            if queue.poll_ready(cx, pool).is_pending() {
                return match f(&mut *queue, pool) {
                    Some(found) => Poll::Ready(found),
                    None => Poll::Pending,
                };
            }
        }
    });
    let poll = std::pin::pin!(poll);
    let mut timer = PolledTimer::new(driver);
    match futures::future::select(poll, timer.sleep(SOON)).await {
        futures::future::Either::Left((found, _)) => found,
        futures::future::Either::Right(_) => panic!("not within {SOON:?}"),
    }
}

/// Waits for `n` frames to have been given to the guest, and returns their
/// buffers, by number, in the order they were filled.
async fn received(
    driver: &DefaultDriver,
    queue: &mut dyn Queue,
    pool: &mut Bufs,
    n: usize,
) -> Vec<u32> {
    let mut ids = Vec::new();
    until(driver, queue, pool, |queue, pool| {
        let mut got = vec![RxId(0); n];
        let k = queue.rx_poll(pool, &mut got).unwrap();
        ids.extend(got[..k].iter().map(|id| id.0));
        (ids.len() >= n).then_some(())
    })
    .await;
    ids
}

/// Waits for `n` of the guest's frames to be done with, and returns them, by
/// number, in the order sent.
async fn done(
    driver: &DefaultDriver,
    queue: &mut dyn Queue,
    pool: &mut Bufs,
    n: usize,
) -> Vec<u32> {
    let mut ids = Vec::new();
    until(driver, queue, pool, |queue, pool| {
        let mut got = vec![TxId(0); n];
        let k = queue.tx_poll(pool, &mut got).unwrap();
        ids.extend(got[..k].iter().map(|id| id.0));
        (ids.len() >= n).then_some(())
    })
    .await;
    ids
}

fn guest_bytes(pool: &Bufs, at: u64, len: usize) -> Vec<u8> {
    let mut out = vec![0u8; len];
    pool.guest_memory().read_at(at, &mut out).unwrap();
    out
}

/// Waits for the endpoint to say what to do, and checks that it is to ask
/// for the queues again.
async fn restarts(driver: &DefaultDriver, endpoint: &mut UnixEndpoint) {
    let mut timer = PolledTimer::new(driver);
    match futures::future::select(endpoint.wait_for_endpoint_action(), timer.sleep(SOON)).await {
        futures::future::Either::Left((EndpointAction::RestartRequired, _)) => {}
        futures::future::Either::Left((action, _)) => panic!("not {action:?}"),
        futures::future::Either::Right(_) => panic!("the endpoint was not told"),
    }
}

/// The byte vectors of the format on the socket, as the gateway's end keeps
/// them: `gateway/sdk/spec/tunnel-wire-v2.vectors` in the Aether-Sandbox
/// repository, here byte for byte. What the file's lines mean is written at
/// its top. The gateway's tests run the same bytes against its
/// implementation of the format, of which this end's (`wire`) is a copy by
/// hand.
const VECTORS: &str = include_str!("../spec/tunnel-wire-v2.vectors");

/// One vector of [`VECTORS`]: its kind and name, what it should decode to,
/// and its bytes.
struct Vector {
    kind: &'static str,
    name: &'static str,
    fields: BTreeMap<&'static str, &'static str>,
    bytes: Vec<u8>,
}

/// Reads every vector in the file, or says which line is wrong.
fn parse(text: &'static str) -> Result<Vec<Vector>, String> {
    let mut vectors = Vec::new();
    for (index, raw) in text.lines().enumerate() {
        let line = index + 1;
        if raw.trim().is_empty() {
            continue;
        }
        if raw.starts_with(char::is_whitespace) {
            // Bytes of the vector above.
            let vector: &mut Vector = vectors
                .last_mut()
                .ok_or_else(|| format!("{line}: bytes before any vector"))?;
            for token in raw.split_whitespace() {
                if token.len() != 2 {
                    return Err(format!("{line}: not one byte in hex: {token}"));
                }
                let byte = u8::from_str_radix(token, 16)
                    .map_err(|_| format!("{line}: not one byte in hex: {token}"))?;
                vector.bytes.push(byte);
            }
            continue;
        }
        if raw.starts_with('#') {
            continue;
        }
        let mut words = raw.split_whitespace();
        let kind = words.next().ok_or_else(|| format!("{line}: no kind"))?;
        let name = words
            .next()
            .ok_or_else(|| format!("{line}: {kind}: no name"))?;
        let mut fields = BTreeMap::new();
        for word in words {
            let (key, value) = word
                .split_once('=')
                .ok_or_else(|| format!("{line}: {kind} {name}: not key=value: {word}"))?;
            fields.insert(key, value);
        }
        vectors.push(Vector {
            kind,
            name,
            fields,
            bytes: Vec::new(),
        });
    }
    Ok(vectors)
}

fn vectors() -> Vec<Vector> {
    parse(VECTORS).expect("the vectors file is read")
}

fn of_kind<'a>(vectors: &'a [Vector], kind: &str) -> impl Iterator<Item = &'a Vector> {
    vectors.iter().filter(move |vector| vector.kind == kind)
}

/// The vector of `name`.
fn named<'a>(vectors: &'a [Vector], name: &str) -> &'a Vector {
    vectors
        .iter()
        .find(|vector| vector.name == name)
        .unwrap_or_else(|| panic!("no vector {name}"))
}

/// A field as a number: `0x` makes it hexadecimal, anything else decimal.
fn number(vector: &Vector, key: &str) -> u64 {
    let value = vector
        .fields
        .get(key)
        .unwrap_or_else(|| panic!("{}: no {key}", vector.name));
    value
        .strip_prefix("0x")
        .map(|hex| u64::from_str_radix(hex, 16))
        .unwrap_or_else(|| value.parse())
        .unwrap_or_else(|e| panic!("{}: {key} is not a number: {e}", vector.name))
}

/// The `mac` field, written as six bytes in hex with colons.
fn mac(vector: &Vector) -> [u8; 6] {
    let value = vector
        .fields
        .get("mac")
        .unwrap_or_else(|| panic!("{}: no mac", vector.name));
    let parts: Vec<&str> = value.split(':').collect();
    assert_eq!(parts.len(), 6, "{}: mac", vector.name);
    let mut out = [0u8; 6];
    for (byte, part) in out.iter_mut().zip(parts) {
        *byte =
            u8::from_str_radix(part, 16).unwrap_or_else(|e| panic!("{}: mac: {e}", vector.name));
    }
    out
}

/// A reader's buffer that holds what has come so far of `bytes`.
fn buffered(bytes: &[u8]) -> RxBuffer {
    let mut buf = RxBuffer::new();
    buf.bytes[..bytes.len()].copy_from_slice(bytes);
    buf.end = bytes.len();
    buf
}

#[pal_async_test::async_test]
async fn the_handshake_names_the_guest_and_what_it_takes(driver: DefaultDriver) {
    let mut sessions = Vec::new();
    for gso in [true, false] {
        let other = other_end();
        let (_, mut queue, mut pool) =
            connected(&driver, &other.path, all_offloads(gso), &[RxId(0)]).await;
        other.send.send(vec![0; VnetHdr::LEN + 60]).unwrap();
        assert_eq!(
            received(&driver, queue.as_mut(), &mut pool, 1).await,
            [0],
            "connected, and the frame came through"
        );
        let hello = other.hello.recv_timeout(SOON).unwrap();
        assert_eq!((hello.index, hello.conns, hello.gso), (0, 1, gso));
        assert_eq!(hello.mac, MAC);
        assert_eq!(
            hello.max_content,
            if gso {
                wire::MAX_CONTENT as u32
            } else {
                PLAIN_CONTENT
            }
        );
        sessions.push(hello.session);
    }
    assert_ne!(
        sessions[0], sessions[1],
        "each connection is its own session"
    );
}

#[pal_async_test::async_test]
async fn the_guest_s_frames_go_on_the_socket_in_order_with_their_header(driver: DefaultDriver) {
    let other = other_end();
    let (_, mut queue, mut pool) = connected(&driver, &other.path, all_offloads(true), &[]).await;

    // A frame with nothing left for anyone to do.
    let plain = frame(60);
    assert_eq!(
        transmit(&mut pool, queue.as_mut(), 7, TxFlags::new(), 0, 0, &plain),
        (false, 1),
        "done with when it is written"
    );
    // A frame the guest sends as one, to be segmented: as virtio-net's
    // front end describes it.
    let long = frame(1400);
    let tso = TxFlags::new()
        .with_offload_tcp_segmentation(true)
        .with_offload_tcp_checksum(true)
        .with_is_ipv4(true);
    transmit(&mut pool, queue.as_mut(), 8, tso, 32, 1460, &long);
    // A frame whose TCP checksum is left to be completed.
    let partial = frame(100);
    let csum = TxFlags::new()
        .with_offload_tcp_checksum(true)
        .with_is_ipv4(true);
    transmit(&mut pool, queue.as_mut(), 9, csum, 0, 0, &partial);

    assert_eq!(done(&driver, queue.as_mut(), &mut pool, 3).await, [7, 8, 9]);
    let a = other.received.recv_timeout(SOON).unwrap();
    assert_eq!(a, content(&VnetHdr::default(), &plain));
    let b = other.received.recv_timeout(SOON).unwrap();
    assert_eq!(
        b[..VnetHdr::LEN],
        encoded(&VnetHdr {
            flags: wire::FLAG_NEEDS_CSUM,
            gso_type: wire::GSO_TCPV4,
            hdr_len: 14 + 20 + 32,
            gso_size: 1460,
            csum_start: 34,
            csum_offset: wire::CSUM_TCP,
        })
    );
    assert_eq!(&b[VnetHdr::LEN..], &long);
    let c = other.received.recv_timeout(SOON).unwrap();
    assert_eq!(
        c[..VnetHdr::LEN],
        encoded(&VnetHdr {
            flags: wire::FLAG_NEEDS_CSUM,
            csum_start: 34,
            csum_offset: wire::CSUM_TCP,
            ..VnetHdr::default()
        })
    );
    assert_eq!(&c[VnetHdr::LEN..], &partial);
    assert!(
        other
            .received
            .recv_timeout(Duration::from_millis(200))
            .is_err(),
        "nothing else"
    );
}

#[pal_async_test::async_test]
async fn frames_from_the_other_end_reach_the_guest_in_order_with_their_header(
    driver: DefaultDriver,
) {
    let other = other_end();
    let (_, mut queue, mut pool) = connected(&driver, &other.path, all_offloads(true), &[]).await;
    pool.set_capacity(RxId(2), 65536);
    queue.rx_avail(&mut pool, &[RxId(0), RxId(1), RxId(2)]);

    let plain = frame(60);
    let full = frame(1514);
    let coalesced = frame(3000);
    let gso = VnetHdr {
        flags: wire::FLAG_NEEDS_CSUM,
        gso_type: wire::GSO_TCPV4,
        hdr_len: 66,
        gso_size: 1448,
        csum_start: 34,
        csum_offset: wire::CSUM_TCP,
    };
    // Sent close together, to be read together and split.
    other
        .send
        .send(content(&VnetHdr::default(), &plain))
        .unwrap();
    other
        .send
        .send(content(&VnetHdr::default(), &full))
        .unwrap();
    other.send.send(content(&gso, &coalesced)).unwrap();

    assert_eq!(
        received(&driver, queue.as_mut(), &mut pool, 3).await,
        [0, 1, 2]
    );
    assert_eq!(guest_bytes(&pool, 0, plain.len()), plain);
    assert_eq!(guest_bytes(&pool, 2048, full.len()), full);
    let metadata = pool.rx_metadata(RxId(0)).unwrap();
    assert_eq!(metadata.len, plain.len());
    assert_eq!(metadata.offload, RxOffload::default());
    assert_eq!(metadata.ip_checksum, RxChecksumState::Unknown);

    assert_eq!(guest_bytes(&pool, 4096, coalesced.len()), coalesced);
    let metadata = pool.rx_metadata(RxId(2)).unwrap();
    assert_eq!(
        metadata.offload.gso(),
        Some(RxGso {
            protocol: RxGsoProtocol::TcpV4,
            header_len: 66,
            max_segment_size: 1448,
        })
    );
    assert_eq!(metadata.l4_protocol, L4Protocol::Tcp);
    assert_eq!(queue.rx_poll(&mut pool, &mut [RxId(0)]).unwrap(), 0);
}

#[pal_async_test::async_test]
async fn the_guest_is_held_back_while_it_has_no_buffer(driver: DefaultDriver) {
    let other = other_end();
    let (_, mut queue, mut pool) = connected(&driver, &other.path, all_offloads(false), &[]).await;
    queue.rx_avail(&mut pool, &[RxId(0), RxId(1)]);
    let frames = [frame(60), frame(61), frame(62)];
    for frame in &frames {
        other
            .send
            .send(content(&VnetHdr::default(), frame))
            .unwrap();
    }

    assert_eq!(
        received(&driver, queue.as_mut(), &mut pool, 2).await,
        [0, 1]
    );
    // The third is not given up while there is nowhere to put it, and goes
    // to the buffer the guest posts next.
    thread::sleep(Duration::from_millis(200));
    queue.rx_avail(&mut pool, &[RxId(5)]);
    assert_eq!(received(&driver, queue.as_mut(), &mut pool, 1).await, [5]);
    assert_eq!(guest_bytes(&pool, 5 * 2048, frames[2].len()), frames[2]);
    let stats = queue.queue_stats().unwrap();
    assert_eq!(stats.rx_packets().get(), 3);
}

#[pal_async_test::async_test]
async fn what_the_guest_does_not_take_is_dropped_and_its_buffer_kept(driver: DefaultDriver) {
    let other = other_end();
    // A guest that completes no checksum for itself and takes no coalesced
    // frames, and a buffer too small for a long frame.
    let (_, mut queue, mut pool) =
        connected(&driver, &other.path, RxOffloadSupport::default(), &[]).await;
    queue.rx_avail(&mut pool, &[RxId(0)]);

    let partial = frame(60);
    let coalesced = frame(3000);
    let good = frame(100);
    other
        .send
        .send(content(
            &VnetHdr {
                flags: wire::FLAG_NEEDS_CSUM,
                csum_start: 34,
                csum_offset: wire::CSUM_TCP,
                ..VnetHdr::default()
            },
            &partial,
        ))
        .unwrap();
    other
        .send
        .send(content(
            &VnetHdr {
                flags: wire::FLAG_DATA_VALID,
                gso_type: wire::GSO_TCPV4,
                hdr_len: 66,
                gso_size: 1448,
                ..VnetHdr::default()
            },
            &coalesced,
        ))
        .unwrap();
    other
        .send
        .send(content(&VnetHdr::default(), &good))
        .unwrap();

    assert_eq!(received(&driver, queue.as_mut(), &mut pool, 1).await, [0]);
    assert_eq!(
        guest_bytes(&pool, 0, good.len()),
        good,
        "the buffer was kept for the frame that fits"
    );
    let stats = queue.queue_stats().unwrap();
    assert_eq!(stats.rx_errors().get(), 2);
    assert_eq!(stats.rx_packets().get(), 1);
}

#[pal_async_test::async_test]
async fn a_connection_that_goes_is_told_to_the_endpoint_and_the_guest_s_frames_come_back(
    driver: DefaultDriver,
) {
    let other = other_end();
    let (mut endpoint, mut queue, mut pool) =
        connected(&driver, &other.path, all_offloads(false), &[]).await;
    let first = frame(60);
    transmit(&mut pool, queue.as_mut(), 7, TxFlags::new(), 0, 0, &first);
    assert_eq!(done(&driver, queue.as_mut(), &mut pool, 1).await, [7]);
    assert_eq!(
        other.received.recv_timeout(SOON).unwrap(),
        content(&VnetHdr::default(), &first)
    );
    let first_hello = other.hello.recv_timeout(SOON).unwrap();

    // The other end closes. The queue sees it on its own poll, as the
    // frontend's worker keeps polling it, and the endpoint is told to ask for
    // the queues again.
    other.close.send(()).unwrap();
    let link = endpoint.link.clone();
    until(&driver, queue.as_mut(), &mut pool, |_, _| {
        (!link.is_up()).then_some(())
    })
    .await;
    restarts(&driver, &mut endpoint).await;

    // A frame the guest sends now comes back at once, as sent.
    let unsent = frame(61);
    assert_eq!(
        transmit(&mut pool, queue.as_mut(), 8, TxFlags::new(), 0, 0, &unsent),
        (true, 1)
    );
    let stats = queue.queue_stats().unwrap();
    assert_eq!(stats.tx_packets().get(), 1, "only the first was written");
    assert_eq!(stats.tx_errors().get(), 1);

    // Asking for the queues again connects again, to a new session.
    let mut queues = Vec::new();
    endpoint
        .get_queues(
            vec![QueueConfig {
                driver: Box::new(driver.clone()),
                enabled_rx_offloads: all_offloads(false),
            }],
            None,
            &mut queues,
        )
        .await
        .unwrap();
    queue = queues.pop().unwrap();
    let second = frame(62);
    transmit(&mut pool, queue.as_mut(), 9, TxFlags::new(), 0, 0, &second);
    assert_eq!(done(&driver, queue.as_mut(), &mut pool, 1).await, [9]);
    assert_eq!(
        other.received.recv_timeout(SOON).unwrap(),
        content(&VnetHdr::default(), &second)
    );
    assert_ne!(
        other.hello.recv_timeout(SOON).unwrap().session,
        first_hello.session
    );
}

#[pal_async_test::async_test]
async fn with_nobody_at_the_other_end_the_frames_are_given_back_and_the_next_try_waits(
    driver: DefaultDriver,
) {
    let path = unused_path();
    let (mut endpoint, mut queue, mut pool) =
        connected(&driver, &path, all_offloads(false), &[]).await;
    let held = frame(60);
    assert_eq!(
        transmit(&mut pool, queue.as_mut(), 7, TxFlags::new(), 0, 0, &held),
        (false, 1),
        "held for the connection being made"
    );
    assert_eq!(
        done(&driver, queue.as_mut(), &mut pool, 1).await,
        [7],
        "given back when the connection fails"
    );
    let stats = queue.queue_stats().unwrap();
    assert_eq!(stats.tx_packets().get(), 0);
    assert_eq!(stats.tx_errors().get(), 1);
    restarts(&driver, &mut endpoint).await;
    assert_eq!(*endpoint.link.retry.lock(), RETRY_FIRST);
}

#[test]
fn a_transmit_s_offloads_become_the_header() {
    let mut meta = TxMetadata {
        l2_len: 14,
        l3_len: 20,
        ..Default::default()
    };
    assert_eq!(build_vnet_hdr(&meta), VnetHdr::default());

    meta.flags = TxFlags::new().with_offload_tcp_checksum(true);
    assert_eq!(
        build_vnet_hdr(&meta),
        VnetHdr {
            flags: wire::FLAG_NEEDS_CSUM,
            csum_start: 34,
            csum_offset: wire::CSUM_TCP,
            ..VnetHdr::default()
        }
    );

    meta.flags = TxFlags::new().with_offload_udp_checksum(true);
    assert_eq!(build_vnet_hdr(&meta).csum_offset, wire::CSUM_UDP);

    meta.flags = TxFlags::new()
        .with_offload_tcp_segmentation(true)
        .with_is_ipv6(true);
    meta.l4_len = 32;
    meta.max_segment_size = 1448;
    assert_eq!(
        build_vnet_hdr(&meta),
        VnetHdr {
            flags: wire::FLAG_NEEDS_CSUM,
            gso_type: wire::GSO_TCPV6,
            hdr_len: 14 + 20 + 32,
            gso_size: 1448,
            csum_start: 34,
            csum_offset: wire::CSUM_TCP,
        }
    );

    meta.flags = TxFlags::new()
        .with_offload_udp_segmentation(true)
        .with_is_ipv4(true);
    assert_eq!(
        build_vnet_hdr(&meta),
        VnetHdr {
            flags: wire::FLAG_NEEDS_CSUM,
            gso_type: wire::GSO_UDP_L4,
            hdr_len: 14 + 20 + 8,
            gso_size: 1448,
            csum_start: 34,
            csum_offset: wire::CSUM_UDP,
        }
    );
}

#[test]
fn a_received_header_becomes_what_is_left_for_the_guest() {
    let all = all_offloads(true);
    let plain = rx_metadata(&VnetHdr::default(), all).unwrap();
    assert_eq!(plain.offload, RxOffload::default());
    assert_eq!(plain.l4_protocol, L4Protocol::Unknown);
    assert_eq!(plain.ip_checksum, RxChecksumState::Unknown);

    let valid = rx_metadata(
        &VnetHdr {
            flags: wire::FLAG_DATA_VALID,
            ..VnetHdr::default()
        },
        RxOffloadSupport::default(),
    )
    .unwrap();
    assert_eq!(
        (valid.ip_checksum, valid.l4_checksum),
        (RxChecksumState::Good, RxChecksumState::Good)
    );

    let partial = VnetHdr {
        flags: wire::FLAG_NEEDS_CSUM,
        csum_start: 34,
        csum_offset: wire::CSUM_TCP,
        ..VnetHdr::default()
    };
    let metadata = rx_metadata(&partial, all).unwrap();
    assert_eq!(
        metadata.offload.checksum_metadata(),
        Some(RxChecksumOffload {
            start: 34,
            offset: 16
        })
    );
    assert!(!metadata.l4_checksum.is_valid());

    let coalesced = VnetHdr {
        gso_type: wire::GSO_TCPV4,
        hdr_len: 66,
        gso_size: 1448,
        ..partial
    };
    let metadata = rx_metadata(&coalesced, all).unwrap();
    assert_eq!(
        metadata.offload.gso(),
        Some(RxGso {
            protocol: RxGsoProtocol::TcpV4,
            header_len: 66,
            max_segment_size: 1448,
        })
    );
    assert_eq!(metadata.l4_protocol, L4Protocol::Tcp);

    // What the guest was not told it would be given.
    assert_eq!(
        rx_metadata(&partial, RxOffloadSupport::default()).unwrap_err(),
        Unsupported::Checksum
    );
    assert_eq!(
        rx_metadata(&coalesced, all_offloads(false)).unwrap_err(),
        Unsupported::Gso(RxGsoProtocol::TcpV4)
    );
    assert_eq!(
        rx_metadata(
            &VnetHdr {
                gso_type: wire::GSO_UDP_L4,
                ..VnetHdr::default()
            },
            all
        )
        .unwrap_err(),
        Unsupported::Protocol(wire::GSO_UDP_L4)
    );
}

#[test]
fn the_handshake_and_frame_headers_round_trip() {
    let hello = Hello {
        index: 0,
        conns: 1,
        gso: true,
        session: 0x1122_3344,
        max_content: wire::MAX_CONTENT as u32,
        mac: MAC,
    };
    assert_eq!(parse_hello(&hello.encode()), hello);

    let header = wire::frame_header(wire::TYPE_DATA, 300);
    assert_eq!(wire::parse_header(&header).unwrap(), (wire::TYPE_DATA, 300));
    let mut too_long = wire::frame_header(wire::TYPE_DATA, 0);
    too_long[4..8].copy_from_slice(&((wire::MAX_CONTENT + 1) as u32).to_le_bytes());
    assert_eq!(
        wire::parse_header(&too_long).unwrap_err().kind(),
        io::ErrorKind::InvalidData
    );

    assert!(Hello::welcome_is_current(&[
        wire::PROTOCOL_VERSION,
        1,
        0,
        0
    ]));
    assert!(!Hello::welcome_is_current(&[1, 0, 0, 0]));
    assert!(!Hello::welcome_is_current(&[]));

    let hdr = VnetHdr {
        flags: 3,
        gso_type: wire::GSO_TCPV6,
        hdr_len: 66,
        gso_size: 1448,
        csum_start: 54,
        csum_offset: 16,
    };
    assert_eq!(VnetHdr::parse(&encoded(&hdr)), hdr);
}

#[test]
fn the_vectors_file_is_well_formed_and_its_names_are_unique() {
    let vectors = vectors();
    for kind in [
        "hello",
        "reject-hello",
        "frame",
        "reject-frame",
        "stream-end",
    ] {
        assert!(
            of_kind(&vectors, kind).next().is_some(),
            "no vector of kind {kind}"
        );
    }
    let mut names: Vec<&str> = vectors.iter().map(|vector| vector.name).collect();
    names.sort_unstable();
    let before = names.len();
    names.dedup();
    assert_eq!(names.len(), before, "a name is used twice");
    for vector in &vectors {
        match vector.kind {
            "hello" => assert_eq!(vector.bytes.len(), wire::HELLO_LEN, "{}", vector.name),
            // A refused handshake may be any length at all: too short, too long, or wrong.
            "reject-hello" => {}
            "frame" => {
                assert!(vector.bytes.len() >= wire::HEADER_LEN, "{}", vector.name);
                number(vector, "type");
                number(vector, "len");
            }
            "reject-frame" => assert!(!vector.bytes.is_empty(), "{}", vector.name),
            "stream-end" => assert!(vector.bytes.is_empty(), "{}", vector.name),
            other => panic!("unknown kind {other}"),
        }
    }
}

/// This end only sends handshakes, so what its copy of the format has to
/// agree on is that the handshake it makes of these fields is the gateway's
/// bytes.
#[test]
fn every_hello_of_the_vectors_encodes_to_its_bytes() {
    let vectors = vectors();
    let hellos: Vec<_> = of_kind(&vectors, "hello").collect();
    assert!(hellos.len() >= 2, "there is hardly anything to check");
    for vector in hellos {
        let hello = Hello {
            index: number(vector, "index") as u8,
            conns: number(vector, "conns") as u8,
            gso: number(vector, "gso") != 0,
            session: number(vector, "session") as u32,
            max_content: number(vector, "max_content") as u32,
            mac: mac(vector),
        };
        assert_eq!(
            hello.encode().as_slice(),
            vector.bytes.as_slice(),
            "{}",
            vector.name
        );
        assert_eq!(parse_hello(&vector.bytes), hello, "{}", vector.name);
    }
}

/// The two handshakes this end makes: one connection, for a guest with and
/// for one without segmentation offload. Both have to be among the vectors,
/// or the gateway is being sent a handshake its tests never saw.
#[test]
fn the_handshakes_this_end_makes_are_among_the_vectors() {
    let vectors = vectors();
    for gso in [false, true] {
        let max_content = if gso {
            wire::MAX_CONTENT as u32
        } else {
            PLAIN_CONTENT
        };
        let vector = of_kind(&vectors, "hello")
            .find(|vector| {
                number(vector, "index") == 0
                    && number(vector, "conns") == 1
                    && (number(vector, "gso") != 0) == gso
                    && number(vector, "max_content") == u64::from(max_content)
            })
            .unwrap_or_else(|| {
                panic!("no hello vector for gso = {gso} and max_content = {max_content}")
            });
        let sent = Hello {
            index: 0,
            conns: 1,
            gso,
            session: number(vector, "session") as u32,
            max_content,
            mac: mac(vector),
        };
        assert_eq!(
            sent.encode().as_slice(),
            vector.bytes.as_slice(),
            "{}",
            vector.name
        );
    }
}

/// After the handshake this end reads the header of every frame that comes
/// and writes the header of every frame the guest sends. Both have to be
/// the gateway's bytes.
#[test]
fn every_frame_of_the_vectors_has_the_header_it_names() {
    for vector in of_kind(&vectors(), "frame") {
        let ty = number(vector, "type") as u8;
        let len = number(vector, "len") as usize;
        let (header, content) = vector.bytes.split_at(wire::HEADER_LEN);
        assert_eq!(
            wire::parse_header(header).unwrap(),
            (ty, len),
            "{}",
            vector.name
        );
        assert_eq!(wire::frame_header(ty, len), header, "{}", vector.name);
        assert_eq!(
            content.len(),
            len,
            "{}: the content is not as long as it says",
            vector.name
        );
    }
}

/// What the reader of frames makes of the streams a reader must refuse. A
/// header that is whole and says what no frame after the handshake may, it
/// refuses; a header that is not whole, it waits for the rest of, and it is
/// the end of the stream, which `receive` makes an error, that refuses that
/// one.
#[test]
fn the_streams_a_reader_must_refuse_are_refused() {
    for vector in of_kind(&vectors(), "reject-frame") {
        let outcome = buffered(&vector.bytes).peek();
        if vector.bytes.len() < wire::HEADER_LEN {
            assert!(
                outcome.is_ok_and(|found| found.is_none()),
                "{}: the reader did not wait for the rest",
                vector.name
            );
        } else {
            assert_eq!(
                outcome.unwrap_err().kind(),
                io::ErrorKind::InvalidData,
                "{}",
                vector.name
            );
        }
    }
}

/// The first frame on the socket, as the vectors have it: for a guest that
/// takes no coalesced frames, the vector's frame but for the session, which
/// is the connection's own.
#[pal_async_test::async_test]
async fn the_handshake_on_the_wire_is_one_of_the_vectors(driver: DefaultDriver) {
    let vectors = vectors();
    let vector = named(&vectors, "hello-on-the-wire");
    let other = other_end();
    let (_, mut queue, mut pool) =
        connected(&driver, &other.path, all_offloads(false), &[RxId(0)]).await;
    other.send.send(vec![0; VnetHdr::LEN + 60]).unwrap();
    assert_eq!(received(&driver, queue.as_mut(), &mut pool, 1).await, [0]);

    let hello = other.hello.recv_timeout(SOON).unwrap();
    let mut on_the_wire = wire::frame_header(wire::TYPE_HELLO, wire::HELLO_LEN).to_vec();
    on_the_wire.extend_from_slice(&hello.encode());
    let mut expected = vector.bytes.clone();
    expected[wire::HEADER_LEN + 8..wire::HEADER_LEN + 12]
        .copy_from_slice(&hello.session.to_le_bytes());
    assert_eq!(on_the_wire, expected);
}

/// The answer to the handshake, as the vectors have it: taken by its version,
/// whatever its second byte says, and refused otherwise.
#[pal_async_test::async_test]
async fn a_welcome_of_the_vectors_is_taken_by_its_version_and_nothing_else(driver: DefaultDriver) {
    let vectors = vectors();
    let welcomes = of_kind(&vectors, "frame")
        .filter(|vector| number(vector, "type") == u64::from(wire::TYPE_WELCOME));
    for vector in welcomes {
        let answer = &vector.bytes[wire::HEADER_LEN..];
        let other = other_end_answering(answer);
        let (mut endpoint, mut queue, mut pool) =
            connected(&driver, &other.path, all_offloads(false), &[RxId(0)]).await;
        if Hello::welcome_is_current(answer) {
            other.send.send(vec![0; VnetHdr::LEN + 60]).unwrap();
            assert_eq!(
                received(&driver, queue.as_mut(), &mut pool, 1).await,
                [0],
                "{}: connected, and the frame came through",
                vector.name
            );
        } else {
            let link = endpoint.link.clone();
            until(&driver, queue.as_mut(), &mut pool, |_, _| {
                (!link.is_up()).then_some(())
            })
            .await;
            restarts(&driver, &mut endpoint).await;
            assert_eq!(
                queue.rx_poll(&mut pool, &mut [RxId(0)]).unwrap(),
                0,
                "{}: nothing came through",
                vector.name
            );
        }
    }
}

/// The data frames of the vectors, both ways: what the guest sends goes on
/// the socket with the vector's header, and what comes from the socket
/// reaches the guest with what that header leaves for it.
#[pal_async_test::async_test]
async fn the_data_frames_of_the_vectors_pass_both_ways_as_they_are(driver: DefaultDriver) {
    let vectors = vectors();
    let data: Vec<&Vector> = of_kind(&vectors, "frame")
        .filter(|vector| number(vector, "type") == u64::from(wire::TYPE_DATA))
        .collect();
    // How each is sent, and what each leaves for the guest, is written below
    // by name.
    assert_eq!(data.len(), 3, "the vectors gained a data frame");
    let other = other_end();
    let (_, mut queue, mut pool) = connected(&driver, &other.path, all_offloads(true), &[]).await;
    let ids: Vec<u32> = (0..data.len() as u32).collect();
    let buffers: Vec<RxId> = ids.iter().map(|&id| RxId(id)).collect();
    queue.rx_avail(&mut pool, &buffers);

    for (id, vector) in data.iter().enumerate() {
        let (_, body) = vector.bytes.split_at(wire::HEADER_LEN);
        // How the guest sends the packet, as virtio-net's front end would
        // describe it: the query and the request with nothing left to do;
        // the coalesced segment as one, over IPv4, to be segmented, with 32
        // bytes of TCP header.
        let (flags, l4_len, max_segment_size) = match vector.name {
            "data-tcp-gso" => (
                TxFlags::new()
                    .with_offload_tcp_segmentation(true)
                    .with_offload_tcp_checksum(true)
                    .with_is_ipv4(true),
                32,
                1460,
            ),
            _ => (TxFlags::new(), 0, 0),
        };
        transmit(
            &mut pool,
            queue.as_mut(),
            id as u32,
            flags,
            l4_len,
            max_segment_size,
            &body[VnetHdr::LEN..],
        );
        other.send.send(body.to_vec()).unwrap();
    }

    assert_eq!(
        done(&driver, queue.as_mut(), &mut pool, data.len()).await,
        ids
    );
    for vector in &data {
        assert_eq!(
            other.received.recv_timeout(SOON).unwrap(),
            &vector.bytes[wire::HEADER_LEN..],
            "{}: on the socket",
            vector.name
        );
    }
    assert_eq!(
        received(&driver, queue.as_mut(), &mut pool, data.len()).await,
        ids
    );
    for (id, vector) in data.iter().enumerate() {
        let (_, body) = vector.bytes.split_at(wire::HEADER_LEN);
        assert_eq!(
            guest_bytes(&pool, id as u64 * 2048, body.len() - VnetHdr::LEN),
            &body[VnetHdr::LEN..],
            "{}: in the guest",
            vector.name
        );
        // What the header leaves for the guest: the segment's checksum to
        // complete, and the frame to segment; nothing for the others.
        let (offload, l4_protocol) = match vector.name {
            "data-tcp-gso" => (
                RxOffload::tcp_gso(RxGsoProtocol::TcpV4, 14 + 20 + 32, 1460, Some(14 + 20)),
                L4Protocol::Tcp,
            ),
            _ => (RxOffload::default(), L4Protocol::Unknown),
        };
        let metadata = pool.rx_metadata(RxId(id as u32)).unwrap();
        assert_eq!(metadata.len, body.len() - VnetHdr::LEN, "{}", vector.name);
        assert_eq!(metadata.offload, offload, "{}", vector.name);
        assert_eq!(metadata.l4_protocol, l4_protocol, "{}", vector.name);
    }
}
