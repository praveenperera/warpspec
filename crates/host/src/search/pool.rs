//! The workers of one search, started once
//!
//! A level can be a handful of states, so starting threads for each batch of work costs more
//! than the work. The pool's threads live as long as the search: each waits a moment for the
//! next batch and then sleeps until the coordinator wakes it.
//!
//! On a busy machine a thread may get no processor for longer than a whole batch takes, so
//! nobody waits for one that has not begun. The coordinator works too, and once it finds
//! nothing left to take it shuts the batch to latecomers and waits only for those inside

use std::any::Any;
use std::cell::{Cell, UnsafeCell};
use warpspec_abi::wire::claim::Dispatch;
use std::num::NonZeroUsize;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::thread::{Scope, ScopedJoinHandle, Thread};

/// Turns a waiting thread spins before it sleeps, some tens of microseconds: about what the
/// coordinator does between two pieces of work
const SPINS: u32 = 1 << 12;

/// A worker's place in the pool, the caller being worker 0
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct WorkerId(usize);

impl WorkerId {
    /// The thread that hands out the work
    pub(crate) const CALLER: Self = Self(0);

    /// Its place among the workers
    pub(crate) fn index(self) -> usize {
        self.0
    }

    /// The worker's own slot of `slots`, which holds one for each worker
    pub(crate) fn own<T>(self, slots: &[Mutex<T>]) -> MutexGuard<'_, T> {
        slots[self.0].lock().unwrap_or_else(PoisonError::into_inner)
    }
}

type Job = dyn Fn(WorkerId) + Sync;

/// A sleeping thread that another one wakes
struct Sleeper {
    asleep: AtomicBool,
    thread: Thread,
}

impl Sleeper {
    fn wake(&self) {
        // pairs with the store in `wait`: either this sees the thread asleep or the thread
        // sees what was published before this call
        if self.asleep.load(Ordering::SeqCst) {
            self.thread.unpark();
        }
    }

    /// Waits on this sleeper's own thread until `ready`
    fn wait(&self, ready: impl Fn() -> bool) {
        for _ in 0..SPINS {
            if ready() {
                return;
            }
            std::hint::spin_loop();
        }
        self.asleep.store(true, Ordering::SeqCst);
        while !ready() {
            std::thread::park();
        }
        self.asleep.store(false, Ordering::SeqCst);
    }
}

/// The batch now open, as one word: its number, the workers that may enter it, 0 once it is
/// shut, and how many are inside
#[derive(Clone, Copy, PartialEq, Eq)]
struct Gate(u64);

impl Gate {
    const INSIDE: u64 = (1 << 16) - 1;
    const ALLOWED: u64 = Self::INSIDE << 16;

    fn open(self, allowed: usize) -> Self {
        Self(u64::from(self.batch().wrapping_add(1)) << 32 | (allowed as u64) << 16)
    }

    fn batch(self) -> u32 {
        (self.0 >> 32) as u32
    }

    fn admits(self, id: WorkerId) -> bool {
        (id.0 as u64) < (self.0 & Self::ALLOWED) >> 16
    }

    fn inside(self) -> u64 {
        self.0 & Self::INSIDE
    }
}

/// Workers a pool holds at most, as many as a gate counts
const MOST: usize = Gate::INSIDE as usize;

/// The gate on its own pair of cache lines, as every waiting thread reads it
#[repr(align(128))]
struct Apart<T>(T);

struct Shared {
    gate: Apart<AtomicU64>,
    ending: AtomicBool,
    /// The current batch, written only while the gate is shut with nobody inside
    job: UnsafeCell<Option<*const Job>>,
    panic: Mutex<Option<Box<dyn Any + Send>>>,
    caller: Sleeper,
}

impl Shared {
    fn gate(&self) -> Gate {
        Gate(self.gate.0.load(Ordering::SeqCst))
    }

    /// Enters the open batch, unless it shut meanwhile
    fn enter(&self, seen: Gate) -> bool {
        self.gate.0.compare_exchange(seen.0, seen.0 + 1, Ordering::SeqCst, Ordering::SeqCst).is_ok()
    }

    fn leave(&self) {
        let left = Gate(self.gate.0.fetch_sub(1, Ordering::SeqCst) - 1);
        if left.inside() == 0 && left.0 & Gate::ALLOWED == 0 {
            self.caller.wake();
        }
    }
}

// SAFETY: `job` is the only field that is not Sync. The coordinator writes it only while the
// gate is shut with nobody inside, so no worker reads it, and publishes it by opening the gate,
// which a worker enters before it reads it. What it points at is Sync
unsafe impl Sync for Shared {}
// SAFETY: as for Sync: the pointer is only followed between those two points
unsafe impl Send for Shared {}

/// Workers that live for one search; the caller is worker 0. Additional worker threads are
/// spawned lazily on the first batch that requests more than one worker, so serial runs avoid
/// thread stack and allocator arena overhead
pub(crate) struct Pool<'s, 'e> {
    scope: &'s Scope<'s, 'e>,
    max_workers: usize,
    shared: Arc<Shared>,
    threads: Vec<(ScopedJoinHandle<'s, ()>, Arc<Sleeper>)>,
    /// Set once a thread spawn fails so later batches stop retrying
    capped: bool,
    pub(super) dispatch: Dispatch,
}

impl<'s, 'e> Pool<'s, 'e> {
    /// Creates a pool scoped to `scope` that may spawn up to `workers - 1` helper threads on
    /// demand: the answer of a search does not depend on how many threads it starts
    pub(crate) fn start(scope: &'s Scope<'s, 'e>, workers: NonZeroUsize) -> Self {
        let caller = Sleeper { asleep: AtomicBool::new(false), thread: std::thread::current() };
        let shared = Arc::new(Shared {
            gate: Apart(AtomicU64::new(0)),
            ending: AtomicBool::new(false),
            job: UnsafeCell::new(None),
            panic: Mutex::new(None),
            caller,
        });
        Self { scope, max_workers: workers.get().min(MOST), shared, threads: Vec::new(), capped: false, dispatch: Dispatch::Serial }
    }

    /// Ensures at least `want` helper threads are running, bounded by `max_workers - 1`
    fn ensure_threads(&mut self, want: usize) {
        let want = want.min(self.max_workers.saturating_sub(1));
        if self.capped || self.threads.len() >= want {
            return;
        }
        self.threads.reserve(want - self.threads.len());
        let initial_done = self.shared.gate().batch();
        for id in (self.threads.len() + 1)..=want {
            let shared = Arc::clone(&self.shared);
            let (tell, told) = std::sync::mpsc::sync_channel::<Arc<Sleeper>>(1);
            let started = std::thread::Builder::new()
                .name(format!("search-{id}"))
                .spawn_scoped(self.scope, move || {
                    if let Ok(own) = told.recv() {
                        work(&shared, &own, WorkerId(id), initial_done);
                    }
                });
            let Ok(handle) = started else {
                self.capped = true;
                break;
            };
            let own = Arc::new(Sleeper { asleep: AtomicBool::new(false), thread: handle.thread().clone() });
            // the thread is at its `recv`, and takes nothing else
            let _ = tell.send(Arc::clone(&own));
            self.threads.push((handle, own));
        }
    }

    /// Threads the pool has started so far
    #[cfg(test)]
    pub(crate) fn started(&self) -> usize {
        self.threads.len()
    }

    /// Workers available to run a piece of work, the caller included
    pub(crate) fn workers(&self) -> NonZeroUsize {
        if self.capped {
            NonZeroUsize::MIN.saturating_add(self.threads.len())
        } else {
            NonZeroUsize::new(self.max_workers).unwrap_or(NonZeroUsize::MIN)
        }
    }

    /// Runs `f` on the caller and on up to `most - 1` other workers, those that begin before the
    /// caller is done. So `f` has to take its work in parts until none is left, and may count on
    /// no worker but the caller. Returns once each that began is done, resuming a panic of any
    pub(crate) fn run(&mut self, most: usize, f: &(dyn Fn(WorkerId) + Sync)) {
        let target = most.min(self.max_workers);
        if target <= 1 {
            f(WorkerId::CALLER);
            return;
        }
        self.ensure_threads(target - 1);
        let most = target.min(self.threads.len() + 1);
        if most <= 1 {
            f(WorkerId::CALLER);
            return;
        }
        let shared = &*self.shared;
        // SAFETY: only the lifetime changes. The gate is shut with nobody inside before this
        // returns, by the wait below, which a panic of this thread's own share does not skip
        let job = unsafe { std::mem::transmute::<*const (dyn Fn(WorkerId) + Sync + '_), *const Job>(f) };
        // SAFETY: the last batch ended with the gate shut and nobody inside
        unsafe { *shared.job.get() = Some(job) };
        shared.gate.0.store(shared.gate().open(most).0, Ordering::SeqCst);
        for (_, own) in &self.threads[..most - 1] {
            own.wake();
        }
        let mine = catch_unwind(AssertUnwindSafe(|| f(WorkerId::CALLER)));
        shared.gate.0.fetch_and(!Gate::ALLOWED, Ordering::SeqCst);
        shared.caller.wait(|| shared.gate().inside() == 0);
        let theirs = shared.panic.lock().unwrap_or_else(PoisonError::into_inner).take();
        if let Some(panic) = mine.err().or(theirs) {
            resume_unwind(panic);
        }
    }

    /// A worker counts only after taking a piece. A late wake can miss the whole batch
    pub(super) fn share(&mut self, most: usize, f: &(dyn Fn(WorkerId, &Cell<bool>) + Sync)) {
        let participants = AtomicUsize::new(0);
        self.run(most, &|id| {
            let took = Cell::new(false);
            f(id, &took);
            if took.get() {
                participants.fetch_add(1, Ordering::Relaxed);
            }
        });
        self.dispatch.record(participants.into_inner());
    }

    /// What `f` makes of each of `0..n`, in order, on up to `most` workers
    pub(crate) fn map<T: Send>(&mut self, most: usize, n: usize, f: &(dyn Fn(WorkerId, usize) -> T + Sync)) -> Vec<T> {
        let made: Vec<Mutex<Option<T>>> = (0..n).map(|_| Mutex::new(None)).collect();
        let next = AtomicUsize::new(0);
        self.share(most.min(n), &|id, took| {
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(slot) = made.get(i) else { return };
                took.set(true);
                let value = f(id, i);
                *slot.lock().unwrap_or_else(PoisonError::into_inner) = Some(value);
            }
        });
        let made: Option<Vec<T>> = made.into_iter().map(|slot| slot.into_inner().unwrap_or_else(PoisonError::into_inner)).collect();
        made.expect("checker error: a batch ended with work left")
    }
}

impl Drop for Pool<'_, '_> {
    fn drop(&mut self) {
        self.shared.ending.store(true, Ordering::SeqCst);
        for (_, own) in &self.threads {
            own.wake();
        }
        for (handle, _) in self.threads.drain(..) {
            // a worker catches the panics of its work, so it always ends in order
            let _ = handle.join();
        }
    }
}

fn work(shared: &Shared, own: &Sleeper, id: WorkerId, mut done: u32) {
    loop {
        let open = |gate: Gate| gate.batch() != done && gate.admits(id);
        own.wait(|| open(shared.gate()) || shared.ending.load(Ordering::SeqCst));
        if shared.ending.load(Ordering::SeqCst) {
            return;
        }
        let gate = shared.gate();
        if !open(gate) || !shared.enter(gate) {
            continue;
        }
        done = gate.batch();
        // SAFETY: this thread is inside the gate, which opened after the job was written, and the
        // coordinator neither writes the next one nor drops this one until it left
        if let Some(job) = unsafe { *shared.job.get() }
            && let Err(panic) = catch_unwind(AssertUnwindSafe(|| (unsafe { &*job })(id)))
        {
            shared.panic.lock().unwrap_or_else(PoisonError::into_inner).get_or_insert(panic);
        }
        shared.leave();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn with_pool<T>(workers: usize, f: impl FnOnce(&mut Pool<'_, '_>) -> T) -> T {
        std::thread::scope(|scope| f(&mut Pool::start(scope, workers.try_into().unwrap())))
    }

    #[test]
    fn ordered_claim_schedule() {
        use crate::generated::Fp128;
        use crate::search::claims::{Claim, Pos, SpanClaims};

        with_pool(2, |pool| {
            pool.ensure_threads(1);
            assert_eq!(pool.started(), 1);
            let claims = SpanClaims::new(2, true).unwrap();
            let key = Fp128 { lo: 7, hi: 11 };
            let early = Pos::new(0, 0).unwrap();
            let late = Pos::new(1, 0).unwrap();
            let results = [AtomicU64::new(0), AtomicU64::new(0)];
            let resolve = |slot| claims.winner(slot).map(|pos| results[pos.row() as usize].load(Ordering::Relaxed));
            let premature = AtomicU64::new(u64::MAX);
            let claimed = std::sync::Barrier::new(2);
            let inspected = std::sync::Barrier::new(2);

            // Row one finishes its claim first. Row zero supersedes it but
            // stalls before writing the corresponding packed result.
            pool.run(2, &|id| {
                if id == WorkerId::CALLER {
                    let later = claims.claim(key, late);
                    results[1].store(99, Ordering::Relaxed);
                    claimed.wait();
                    inspected.wait();
                    // Inject resolution before the batch has joined.
                    if let Claim::First(slot) = later {
                        premature.store(resolve(slot).unwrap_or(u64::MAX), Ordering::Relaxed);
                    }
                    inspected.wait();
                    assert!(matches!(later, Claim::First(_)));
                } else {
                    claimed.wait();
                    let earlier = claims.claim(key, early);
                    inspected.wait();
                    inspected.wait();
                    results[0].store(42, Ordering::Relaxed);
                    assert!(matches!(earlier, Claim::First(_)));
                }
            });
            // The pool's completion wait makes both relaxed writes visible.
            let Claim::Seen(slot) = claims.claim(key, late) else { panic!("lost claim") };
            assert_eq!(claims.winner(slot), Some(early));
            assert_eq!(premature.into_inner(), 0);
            assert_eq!(resolve(slot), Some(42));
        });
    }

    #[test]
    fn dispatch_counts_workers_that_take_pieces_of_the_same_batch() {
        with_pool(2, |pool| {
            // a failed spawn must fail the test rather than strand the caller at the barrier
            pool.ensure_threads(1);
            assert_eq!(pool.started(), 1);
            let met = std::sync::Barrier::new(2);
            let workers = pool.map(2, 2, &|id, _| {
                met.wait();
                id
            });
            assert_ne!(workers[0], workers[1]);
            assert_eq!(pool.dispatch.workers_ran(), 2);
            assert_eq!(pool.dispatch.parallel_batches(), 1);
        });
    }

    #[test]
    fn a_batch_is_done_once_and_on_the_threads_the_pool_started() {
        with_pool(4, |pool| {
            // serial batches spawn no helper threads until a parallel batch asks for them
            assert_eq!(pool.started(), 0);
            pool.run(1, &|id| assert_eq!(id, WorkerId::CALLER));
            assert_eq!(pool.started(), 0);
            let threads: Vec<Mutex<Option<std::thread::ThreadId>>> = (0..4).map(|_| Mutex::new(None)).collect();
            for round in 0..500 {
                let (next, done) = (AtomicUsize::new(0), AtomicUsize::new(0));
                pool.run(4, &|id| {
                    let me = std::thread::current().id();
                    assert_eq!(*id.own(&threads).get_or_insert(me), me);
                    while next.fetch_add(1, Ordering::Relaxed) < 100 {
                        done.fetch_add(1, Ordering::Relaxed);
                    }
                });
                assert_eq!(done.load(Ordering::Relaxed), 100);
                if round % 100 == 0 {
                    // long enough for every worker to go to sleep
                    std::thread::sleep(std::time::Duration::from_millis(5));
                }
            }
            assert_eq!(pool.started(), 3);
        });
    }

    /// Runs `f` with each worker of `most` inside at once
    fn together(pool: &mut Pool<'_, '_>, most: usize, f: impl Fn(WorkerId) + Sync) {
        let met = std::sync::Barrier::new(most);
        pool.run(most, &|id| {
            met.wait();
            f(id);
        });
    }

    #[test]
    fn only_the_workers_asked_for_begin() {
        with_pool(4, |pool| {
            for most in [1, 2, 3, 4, 2] {
                let ran = Mutex::new(Vec::new());
                together(pool, most, |id| ran.lock().unwrap().push(id.0));
                let mut ran = ran.into_inner().unwrap();
                ran.sort_unstable();
                assert_eq!(ran, (0..most).collect::<Vec<_>>());
            }
        });
    }

    #[test]
    fn a_panic_on_any_worker_ends_the_scope() {
        for bad in 0..3 {
            let caught = catch_unwind(|| {
                with_pool(3, |pool| together(pool, 3, |id| assert!(id != WorkerId(bad), "worker {bad} fell over")));
            })
            .unwrap_err();
            assert_eq!(caught.downcast_ref::<String>().unwrap(), &format!("worker {bad} fell over"));
        }
    }

    #[test]
    fn a_pool_goes_on_after_a_panic_the_caller_caught() {
        with_pool(3, |pool| {
            let failed = catch_unwind(AssertUnwindSafe(|| together(pool, 3, |_| panic!("once"))));
            assert!(failed.is_err());
            let runs = AtomicUsize::new(0);
            together(pool, 3, |_| {
                runs.fetch_add(1, Ordering::Relaxed);
            });
            assert_eq!(runs.load(Ordering::Relaxed), 3);
        });
    }
}
