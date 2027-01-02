//! One check of every item of a long list, on several threads

use std::num::NonZero;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;

/// How many tests libtest runs at once
fn workers() -> usize {
    let set = std::env::var("RUST_TEST_THREADS");
    let set = set.ok().and_then(|n| n.parse::<NonZero<usize>>().ok());
    set.or_else(|| thread::available_parallelism().ok())
        .map_or(1, NonZero::get)
}

/// What `check` gives for each of `items`, in their order, or the message it panicked with, so
/// that one item never hides the others
pub fn each<T: Sync, R: Send>(
    items: &[T],
    check: impl Fn(&T) -> R + Sync,
) -> Vec<Result<R, String>> {
    let next = AtomicUsize::new(0);
    let work = || {
        let mut found = Vec::new();
        loop {
            let at = next.fetch_add(1, Ordering::Relaxed);
            let Some(item) = items.get(at) else {
                return found;
            };
            let result = catch_unwind(AssertUnwindSafe(|| check(item))).map_err(|panic| {
                let text = panic.downcast_ref::<String>().map(String::as_str);
                text.or_else(|| panic.downcast_ref::<&str>().copied())
                    .unwrap_or("panicked")
                    .to_owned()
            });
            found.push((at, result));
        }
    };
    let mut found: Vec<_> = thread::scope(|scope| {
        let threads: Vec<_> = (0..workers().min(items.len()))
            .map(|_| scope.spawn(work))
            .collect();
        let join = |thread: thread::ScopedJoinHandle<'_, _>| thread.join().expect("a worker");
        threads.into_iter().flat_map(join).collect()
    });
    found.sort_unstable_by_key(|(at, _)| *at);
    found.into_iter().map(|(_, result)| result).collect()
}
