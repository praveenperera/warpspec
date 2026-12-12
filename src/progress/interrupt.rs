//! A preformatted line for SIGTERM during an interpreter search. The handler may
//! interrupt the writer itself, so it cannot wait for a lock or for an update to finish

use std::sync::atomic::{AtomicI32, AtomicU8, AtomicUsize, Ordering};

use super::Output;

// below POSIX PIPE_BUF even with four 20-digit numbers and TLC framing
const CAPACITY: usize = 320;
struct Line {
    fd: AtomicI32,
    bytes: [AtomicU8; CAPACITY],
}

static LINES: [Line; 2] = [const {
    Line {
        fd: AtomicI32::new(-1),
        bytes: [const { AtomicU8::new(0) }; CAPACITY],
    }
}; 2];
static CURRENT: AtomicUsize = AtomicUsize::new(0);

/// The coordinator is the only writer. Publish the inactive copy once complete
pub(super) fn publish(output: Output, depth: u64, generated: u64, distinct: u64, queue: u64) {
    let text = format!(
        "Interpreter interrupted (partial counts at depth {depth}): {generated} states generated, {distinct} distinct states found, {queue} states left on queue."
    );
    let (fd, text) = match output {
        Output::Check => (libc::STDERR_FILENO, format!("\n{text}\n")),
        Output::Tlc | Output::Tool => (
            libc::STDOUT_FILENO,
            crate::tlc::interrupted(text, matches!(output, Output::Tool)),
        ),
    };
    assert!(text.len() < CAPACITY);
    let next = CURRENT.load(Ordering::Relaxed).wrapping_add(1);
    let line = &LINES[next % 2];
    for (byte, value) in line.bytes.iter().zip(text.bytes().chain([0])) {
        byte.store(value, Ordering::Release);
    }
    line.fd.store(fd, Ordering::Release);
    CURRENT.store(next, Ordering::Release);
}

pub(super) fn clear() {
    LINES[CURRENT.load(Ordering::Relaxed) % 2]
        .fd
        .store(-1, Ordering::Release);
}

/// Called after child cleanup and before re-raising SIGTERM. Skip a full pipe
/// or a copy overtaken by another publication
pub(crate) fn write() {
    let version = CURRENT.load(Ordering::Acquire);
    let line = &LINES[version % 2];
    let fd = line.fd.load(Ordering::Acquire);
    if fd < 0 {
        return;
    }
    let mut bytes = [0u8; CAPACITY];
    let mut len = 0;
    for (dst, src) in bytes.iter_mut().zip(&line.bytes) {
        *dst = src.load(Ordering::Acquire);
        if *dst == 0 {
            break;
        }
        len += 1;
    }
    if CURRENT.load(Ordering::Acquire) != version {
        return;
    }
    // a progress writer can fill a pipe even after a successful readiness check.
    // the status flags belong to the open file description shared with the caller
    // SAFETY: fcntl and write are async-signal-safe. The stack buffer holds len bytes
    unsafe {
        let flags = libc::fcntl(fd, libc::F_GETFL);
        if flags < 0 {
            return;
        }
        let blocking = flags & libc::O_NONBLOCK == 0;
        if blocking && libc::fcntl(fd, libc::F_SETFL, flags | libc::O_NONBLOCK) < 0 {
            return;
        }
        libc::write(fd, bytes.as_ptr().cast(), len);
        if blocking {
            libc::fcntl(fd, libc::F_SETFL, flags);
        }
    }
}
