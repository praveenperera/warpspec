//! When TLC's state queue writes a page of states to disk (`DiskStateQueue`)
//!
//! Writing a state lists every lazy set and builds every function it holds, and a state read
//! back holds the listed set and the built function, which can answer where the lazy one raises
//! an error. TLC writes a page only once it is full and another state comes.

/// The states a page holds (`DiskStateQueue.BufSize`)
pub const PAGE_STATES: u64 = 8192;

/// Whether TLC can have written a page once `queued` states have been queued. Until then every
/// state it expands is the one it queued
pub const fn page_can_have_filled(queued: u64) -> bool {
    queued > PAGE_STATES
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_full_page_is_written_when_another_state_comes() {
        assert!(!page_can_have_filled(0));
        assert!(!page_can_have_filled(8192));
        assert!(page_can_have_filled(8193));
    }
}
