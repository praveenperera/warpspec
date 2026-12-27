//! The spill directories this process made, in a list a signal handler can walk: no lock, no
//! allocation, and no entry is ever freed
//!
//! A directory is listed before it exists, so one on disk is always in the list. Once
//! [`close`] is called the process is ending, and a thread about to make another directory
//! stops there instead

use std::ffi::{CStr, CString};
use std::path::Path;
use std::sync::atomic::{AtomicBool, AtomicPtr, Ordering};

/// A listed directory. One its owner removed stays listed: its name is never used again, so
/// removing it a second time finds nothing
pub struct LiveDir {
    path: CString,
    /// Whether the attempt to make the directory is over, however it ended
    settled: AtomicBool,
    next: *const LiveDir,
}

impl LiveDir {
    /// The directory's path, for `rmdir`
    pub fn path(&self) -> &CStr {
        &self.path
    }

    /// Whether the directory is no longer being made
    pub fn settled(&self) -> bool {
        self.settled.load(Ordering::SeqCst)
    }
}

/// The newest entry, which links to the ones before it
static HEAD: AtomicPtr<LiveDir> = AtomicPtr::new(std::ptr::null_mut());
/// Whether the process is ending and may make no more directories
static CLOSED: AtomicBool = AtomicBool::new(false);

/// Lists `dir`, then makes it
pub(super) fn create(dir: &Path) -> std::io::Result<()> {
    let entry = push(CString::new(dir.as_os_str().as_encoded_bytes())?);
    // the entry is pushed before this reads the flag, and `close` sets the flag before it reads
    // the list, so either this thread sees the flag or the handler sees the entry
    if CLOSED.load(Ordering::SeqCst) {
        entry.settled.store(true, Ordering::SeqCst);
        loop {
            std::thread::park();
        }
    }
    let made = std::fs::create_dir(dir);
    entry.settled.store(true, Ordering::SeqCst);
    made
}

/// Adds an entry for `path`, leaked so that a handler may hold it at any time
fn push(path: CString) -> &'static LiveDir {
    let entry = Box::into_raw(Box::new(LiveDir { path, settled: AtomicBool::new(false), next: std::ptr::null() }));
    let mut head = HEAD.load(Ordering::SeqCst);
    loop {
        // SAFETY: the entry came from `Box::into_raw` and no other thread can reach it until
        // the exchange below succeeds
        unsafe { (*entry).next = head };
        match HEAD.compare_exchange(head, entry, Ordering::SeqCst, Ordering::SeqCst) {
            // SAFETY: the entry is never freed and only its atomic field changes from here on
            Ok(_) => return unsafe { &*entry },
            Err(now) => head = now,
        }
    }
}

/// Stops any more directories from being made and gives the ones listed so far, newest first.
/// Async-signal-safe, as is reading what it gives. Only for a process about to end: a thread
/// that then asks for a spill directory never returns
pub fn close() -> impl Iterator<Item = &'static LiveDir> {
    CLOSED.store(true, Ordering::SeqCst);
    listed()
}

fn listed() -> impl Iterator<Item = &'static LiveDir> {
    // SAFETY: every pointer in the list is null or a leaked entry
    let entry = |p: *const LiveDir| unsafe { p.as_ref() };
    std::iter::successors(entry(HEAD.load(Ordering::SeqCst)), move |e| entry(e.next))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_directory_is_listed_whether_or_not_it_could_be_made() {
        let root = std::env::temp_dir().join(format!("warpspec-live-dirs-{}", std::process::id()));
        std::fs::create_dir(&root).unwrap();
        let (made, missing) = (root.join("made"), root.join("absent/child"));
        create(&made).unwrap();
        assert_eq!(create(&missing).unwrap_err().kind(), std::io::ErrorKind::NotFound);
        assert!(made.is_dir());
        // other tests of this process list directories of their own
        let ours: Vec<_> = listed()
            .filter(|e| e.path().to_bytes().starts_with(root.as_os_str().as_encoded_bytes()))
            .map(|e| (e.path().to_str().unwrap(), e.settled()))
            .collect();
        assert_eq!(ours, [(missing.to_str().unwrap(), true), (made.to_str().unwrap(), true)]);
        std::fs::remove_dir_all(&root).unwrap();
    }
}
