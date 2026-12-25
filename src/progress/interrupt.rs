//! The partial counts a SIGTERM leaves during an interpreter search
//!
//! The handler may interrupt the writer itself, so it cannot wait for a lock or for an update
//! to finish: the coordinator publishes a preformatted line, and the handler writes the last
//! complete one, then lets the signal end the process as it would have

use std::sync::atomic::{AtomicI32, AtomicU8, AtomicUsize, Ordering};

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

/// Reports the counts published through it when a SIGTERM ends the process, until it drops
pub(super) struct Guard {
    /// `warpspec tlc`'s message form, framed under `-tool`
    tlc: Option<bool>,
    saved: libc::sigaction,
}

impl Guard {
    pub(super) fn new(tlc: Option<bool>) -> Self {
        // SAFETY: sigaction reads and installs an async-signal-safe handler. A zeroed
        // sigaction is a valid value to fill
        let saved = unsafe {
            let mut old: libc::sigaction = std::mem::zeroed();
            libc::sigaction(libc::SIGTERM, std::ptr::null(), &mut old);
            // a process started to ignore the signal still does
            if old.sa_sigaction != libc::SIG_IGN {
                let mut act: libc::sigaction = std::mem::zeroed();
                act.sa_sigaction = stopped as *const () as libc::sighandler_t;
                // the default disposition is back once the handler runs
                act.sa_flags = libc::SA_RESTART | libc::SA_RESETHAND;
                libc::sigemptyset(&mut act.sa_mask);
                libc::sigaction(libc::SIGTERM, &act, std::ptr::null_mut());
            }
            old
        };
        Self { tlc, saved }
    }

    /// Replaces the counts a SIGTERM would report
    pub(super) fn publish(&self, depth: u64, generated: u64, distinct: u64, queue: u64) {
        let text = format!(
            "Interpreter interrupted (partial counts at depth {depth}): {generated} states generated, {distinct} distinct states found, {queue} states left on queue."
        );
        let (fd, text) = match self.tlc {
            None => (libc::STDERR_FILENO, format!("\n{text}\n")),
            Some(false) => (libc::STDOUT_FILENO, format!("{text}\n")),
            Some(true) => (
                libc::STDOUT_FILENO,
                format!("@!@!@STARTMSG 1000:0 @!@!@\n{text}\n@!@!@ENDMSG 1000 @!@!@\n"),
            ),
        };
        assert!(text.len() < CAPACITY);
        // the coordinator is the only writer. Publish the inactive copy once complete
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
}

impl Drop for Guard {
    fn drop(&mut self) {
        clear();
        // SAFETY: `saved` is a disposition sigaction gave back
        unsafe { libc::sigaction(libc::SIGTERM, &self.saved, std::ptr::null_mut()) };
    }
}

/// Reports nothing more: the search's counts are no longer partial
pub(super) fn clear() {
    select(CURRENT.load(Ordering::Relaxed), EMPTY);
}

// the only competing transition is SIGTERM taking the current line until process exit
fn select(current: usize, next: usize) {
    if current != INTERRUPTED {
        let _ = CURRENT.compare_exchange(current, next, Ordering::Release, Ordering::Relaxed);
    }
}

extern "C" fn stopped(signal: libc::c_int) {
    crate::proc::kill_running_groups();
    write();
    // SAFETY: raise is async-signal-safe. SA_RESETHAND restored the default disposition, and
    // the signal it raises is delivered once this handler returns
    unsafe { libc::raise(signal) };
}

/// Writes the current line, skipping a full pipe
fn write() {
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
    // a progress writer can fill a pipe even after a successful readiness check. The status
    // flags belong to the open file description shared with the caller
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
