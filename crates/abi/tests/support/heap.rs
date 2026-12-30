//! A counting allocator that measures what one thread's work holds at its highest point
#![allow(unsafe_code)]

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

struct Counting;

#[global_allocator]
static HEAP: Counting = Counting;

thread_local! {
    static LIVE: Cell<isize> = const { Cell::new(0) };
    static PEAK: Cell<isize> = const { Cell::new(0) };
}

fn grow(bytes: isize) {
    let live = LIVE.get() + bytes;
    LIVE.set(live);
    PEAK.set(PEAK.get().max(live));
}

// SAFETY: every call goes to the system allocator unchanged. The counters are plain cells with
// no destructor, so counting never allocates
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        // SAFETY: the caller's contract is the system allocator's
        let block = unsafe { System.alloc(layout) };
        if !block.is_null() {
            grow(layout.size() as isize);
        }
        block
    }

    unsafe fn dealloc(&self, block: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract is the system allocator's
        unsafe { System.dealloc(block, layout) };
        grow(-(layout.size() as isize));
    }

    unsafe fn realloc(&self, block: *mut u8, layout: Layout, size: usize) -> *mut u8 {
        // SAFETY: the caller's contract is the system allocator's
        let moved = unsafe { System.realloc(block, layout, size) };
        if !moved.is_null() {
            // the old and new blocks can both be live while the contents move
            grow(size as isize);
            grow(-(layout.size() as isize));
        }
        moved
    }
}

/// The result of `work`, with the most bytes this thread held during it beyond what it held
/// before
pub fn peak<T>(work: impl FnOnce() -> T) -> (T, usize) {
    let before = LIVE.get();
    PEAK.set(before);
    let done = work();
    (done, usize::try_from(PEAK.get() - before).expect("a peak"))
}
