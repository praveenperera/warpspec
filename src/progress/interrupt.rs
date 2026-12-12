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
const EMPTY: usize = 2;
const INTERRUPTED: usize = 3;
static CURRENT: AtomicUsize = AtomicUsize::new(EMPTY);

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
    let current = CURRENT.load(Ordering::Relaxed);
    if current == INTERRUPTED {
        return;
    }
    let next = usize::from(current == 0);
    let line = &LINES[next];
    for (byte, value) in line.bytes.iter().zip(text.bytes().chain([0])) {
        byte.store(value, Ordering::Release);
    }
    line.fd.store(fd, Ordering::Release);
    select(current, next);
}

pub(super) fn clear() {
    select(CURRENT.load(Ordering::Relaxed), EMPTY);
}

// the only competing transition is SIGTERM taking the current line until process exit
fn select(current: usize, next: usize) {
    if current != INTERRUPTED {
        let _ = CURRENT.compare_exchange(current, next, Ordering::Release, Ordering::Relaxed);
    }
}

/// Called after child cleanup and before re-raising SIGTERM. Skip a full pipe
pub(crate) fn write() {
    // freeze the active copy even if the coordinator is publishing on another thread
    let Some(line) = LINES.get(CURRENT.swap(INTERRUPTED, Ordering::Acquire)) else {
        return;
    };
    let fd = line.fd.load(Ordering::Acquire);
    let mut bytes = [0u8; CAPACITY];
    let mut len = 0;
    for (dst, src) in bytes.iter_mut().zip(&line.bytes) {
        *dst = src.load(Ordering::Acquire);
        if *dst == 0 {
            break;
        }
        len += 1;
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
