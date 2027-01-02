//! The threads of a pool and the one job they share at a time
//!
//! [`Crew`] is the coordinator's side and [`Seat`] a worker's. Between them stands one
//! [`Stage`], which only the methods here move:
//!
//! - `Starting` becomes `Idle` once every worker is [`Seat::ready`]
//! - `Idle` becomes `Working` as the coordinator gives a job ([`Crew::run`])
//! - `Working` becomes `Idle` once every worker is done with that job ([`Turn::done`])
//! - any of them becomes `Ended`, which nothing leaves. The coordinator ends a crew by dropping
//!   it, and a worker that drops its seat before that, by a panic or a failed start, ends it for
//!   all
//!
//! So a wait on either side ends whatever the other does, and the coordinator joins every
//! thread it started

use std::sync::{Arc, Condvar, Mutex, MutexGuard, PoisonError};
use std::thread::JoinHandle;

use crate::error::Fault;

enum Stage<J> {
    /// Workers still setting up
    Starting {
        left: usize,
    },
    Idle,
    /// The crew's `turn`th job, which `left` workers have not left and `took` took part in
    Working {
        job: J,
        left: usize,
        took: usize,
    },
    Ended,
}

struct State<J> {
    stage: Stage<J>,
    /// Jobs given so far, by which a worker tells a new job from the one it did last
    turn: u64,
}

struct Shared<J> {
    state: Mutex<State<J>>,
    /// Wakes the workers
    work: Condvar,
    /// Wakes the coordinator
    settled: Condvar,
}

impl<J> Shared<J> {
    fn state(&self) -> MutexGuard<'_, State<J>> {
        // no update of the state can panic halfway
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn end(&self) {
        self.state().stage = Stage::Ended;
        self.work.notify_all();
        self.settled.notify_all();
    }
}

/// A worker left before the coordinator closed the crew, so the job has no whole result
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Deserted;

impl From<Deserted> for Fault {
    fn from(Deserted: Deserted) -> Self {
        Fault::unsupported("a parallel interpreter worker panicked, which is a bug in it")
    }
}

/// The threads of a pool, each joined when this is dropped. Each worker gets its own clone of
/// a job, which shares what they all work on
pub(super) struct Crew<J> {
    shared: Arc<Shared<J>>,
    threads: Vec<JoinHandle<()>>,
}

impl<J> Crew<J> {
    /// Starts `workers` threads with `spawn` and waits for each to be [`Seat::ready`]. None
    /// where a thread cannot start or a worker leaves before it is ready, with every thread
    /// that did start joined
    pub(super) fn start(
        workers: usize,
        spawn: impl Fn(usize, Seat<J>) -> std::io::Result<JoinHandle<()>>,
    ) -> Option<Self> {
        let stage = match workers {
            0 => Stage::Idle,
            left => Stage::Starting { left },
        };
        let mut crew = Self {
            shared: Arc::new(Shared {
                state: Mutex::new(State { stage, turn: 0 }),
                work: Condvar::new(),
                settled: Condvar::new(),
            }),
            threads: Vec::with_capacity(workers),
        };
        for worker in 0..workers {
            let seat = Seat {
                shared: Arc::clone(&crew.shared),
                turn: 0,
            };
            crew.threads.push(spawn(worker, seat).ok()?);
        }
        crew.is_ready().then_some(crew)
    }

    fn is_ready(&self) -> bool {
        let mut state = self.shared.state();
        loop {
            match state.stage {
                Stage::Starting { .. } => state = self.wait(state),
                Stage::Idle => return true,
                Stage::Ended => return false,
                Stage::Working { .. } => unreachable!("a job follows the start"),
            }
        }
    }

    fn wait<'s>(&self, state: MutexGuard<'s, State<J>>) -> MutexGuard<'s, State<J>> {
        self.shared
            .settled
            .wait(state)
            .unwrap_or_else(PoisonError::into_inner)
    }

    /// Gives `job` to every worker and waits until each is done with it. How many took part
    pub(super) fn run(&self, job: J) -> Result<usize, Deserted> {
        let mut state = self.shared.state();
        match state.stage {
            Stage::Idle => {}
            Stage::Ended => return Err(Deserted),
            Stage::Starting { .. } | Stage::Working { .. } => {
                unreachable!("the coordinator waits for the start and for each job")
            }
        }
        state.turn += 1;
        state.stage = Stage::Working {
            job,
            left: self.threads.len(),
            took: 0,
        };
        self.shared.work.notify_all();
        loop {
            match state.stage {
                Stage::Working { left: 0, took, .. } => {
                    state.stage = Stage::Idle;
                    return Ok(took);
                }
                Stage::Working { .. } => state = self.wait(state),
                Stage::Ended => return Err(Deserted),
                Stage::Starting { .. } | Stage::Idle => {
                    unreachable!("the coordinator alone settles a job")
                }
            }
        }
    }
}

impl<J> Drop for Crew<J> {
    fn drop(&mut self) {
        self.shared.end();
        for thread in self.threads.drain(..) {
            // the job a worker panicked in already ended as deserted
            let _ = thread.join();
        }
    }
}

/// A worker's place in the crew. Dropping it ends the crew for all
pub(super) struct Seat<J> {
    shared: Arc<Shared<J>>,
    /// The last job this worker took
    turn: u64,
}

impl<J: Clone> Seat<J> {
    /// Says this worker can take jobs. One that cannot drops its seat instead
    pub(super) fn ready(&self) {
        let mut state = self.shared.state();
        match &mut state.stage {
            Stage::Starting { left: 1 } => {
                state.stage = Stage::Idle;
                self.shared.settled.notify_one();
            }
            Stage::Starting { left } => *left -= 1,
            Stage::Ended => {}
            Stage::Idle | Stage::Working { .. } => unreachable!("a worker is ready once"),
        }
    }

    /// Waits for the next job, or None once the crew ended
    pub(super) fn next(&mut self) -> Option<Turn<'_, J>> {
        let mut state = self.shared.state();
        loop {
            match &state.stage {
                Stage::Working { job, .. } if state.turn != self.turn => {
                    let job = job.clone();
                    self.turn = state.turn;
                    drop(state);
                    return Some(Turn {
                        shared: &self.shared,
                        job,
                    });
                }
                Stage::Starting { .. } | Stage::Idle | Stage::Working { .. } => {
                    state = self
                        .shared
                        .work
                        .wait(state)
                        .unwrap_or_else(PoisonError::into_inner);
                }
                Stage::Ended => return None,
            }
        }
    }
}

impl<J> Drop for Seat<J> {
    fn drop(&mut self) {
        self.shared.end();
    }
}

/// One worker's part in the current job
#[must_use = "the coordinator waits until every worker is done with its job"]
pub(super) struct Turn<'s, J> {
    shared: &'s Shared<J>,
    job: J,
}

impl<J> Turn<'_, J> {
    pub(super) fn job(&self) -> &J {
        &self.job
    }

    /// Leaves the job for good, `took` when this worker did any of it
    pub(super) fn done(self, took: bool) {
        let Self { shared, job } = self;
        // the coordinator takes the job back once the last worker is done with it
        drop(job);
        let mut state = shared.state();
        match &mut state.stage {
            Stage::Working {
                left,
                took: workers,
                ..
            } => {
                *workers += usize::from(took);
                *left -= 1;
                if *left == 0 {
                    shared.settled.notify_one();
                }
            }
            Stage::Ended => {}
            Stage::Starting { .. } | Stage::Idle => {
                unreachable!("a job lasts until each worker is done with it")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::time::Duration;

    fn crew(
        workers: usize,
        work: impl Fn(usize, Seat<Arc<AtomicUsize>>) + Send + Sync + 'static,
    ) -> Option<Crew<Arc<AtomicUsize>>> {
        let work = Arc::new(work);
        Crew::start(workers, |worker, seat| {
            let work = Arc::clone(&work);
            Ok(std::thread::spawn(move || work(worker, seat)))
        })
    }

    #[test]
    fn each_worker_takes_each_job_once_and_the_coordinator_gets_it_back() {
        let crew = crew(3, |worker, mut seat| {
            seat.ready();
            while let Some(turn) = seat.next() {
                turn.job().fetch_add(1, Ordering::Relaxed);
                turn.done(worker > 0);
            }
        })
        .unwrap();
        for _ in 0..200 {
            let job = Arc::new(AtomicUsize::new(0));
            assert_eq!(crew.run(Arc::clone(&job)), Ok(2));
            assert_eq!(Arc::into_inner(job).unwrap().into_inner(), 3);
        }
    }

    #[test]
    fn a_worker_that_panics_in_a_job_ends_it_and_every_later_one() {
        let crew = crew(3, |worker, mut seat| {
            seat.ready();
            while let Some(turn) = seat.next() {
                assert_ne!(worker, 1, "simulated worker panic");
                turn.done(true);
            }
        })
        .unwrap();
        for _ in 0..2 {
            assert_eq!(crew.run(Arc::new(AtomicUsize::new(0))), Err(Deserted));
        }
        // closing it afterwards still joins the workers that did not panic
        drop(crew);
    }

    #[test]
    fn a_start_one_worker_fails_joins_the_others_first() {
        for panics in [false, true] {
            let left = Arc::new(AtomicUsize::new(0));
            let seen = Arc::clone(&left);
            let started = crew(3, move |worker, mut seat| {
                if worker == 1 {
                    assert!(!panics, "simulated worker init panic");
                    return;
                }
                seat.ready();
                assert!(seat.next().is_none());
                // a crew that returned before joining would miss this
                std::thread::sleep(Duration::from_millis(30));
                seen.fetch_add(1, Ordering::SeqCst);
            });
            assert!(started.is_none(), "panics: {panics}");
            assert_eq!(left.load(Ordering::SeqCst), 2, "panics: {panics}");
        }
    }

    #[test]
    fn a_thread_that_cannot_start_leaves_none_waiting() {
        let started = Crew::<Arc<AtomicUsize>>::start(3, |worker, mut seat| match worker {
            2 => Err(std::io::ErrorKind::OutOfMemory.into()),
            _ => Ok(std::thread::spawn(move || {
                seat.ready();
                assert!(seat.next().is_none());
            })),
        });
        assert!(started.is_none());
    }
}
