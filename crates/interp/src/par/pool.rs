//! The pool of worker threads, the jobs the coordinator gives it and what it starts them from

use std::cell::{Cell, RefCell};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::thread::JoinHandle;
use std::time::Instant;

use super::results::{
    Encoded, InitMember, InvResult, ParentResult, SPARE_BYTES, Spare, Successors,
};
use super::wire::{decode_state, encodable, encode_state};
use super::worker::worker_main;
use crate::action::{FannedState, Window, WindowEnd};
use crate::check::{Checks, Limits, Permutations};
use crate::error::{Fault, R};
use crate::eval::Machine;
use crate::live::{ReadPlan, Recorder};
use crate::load::{FrozenProgram, Program};
use crate::reach::{Reached, roots_reach, searched_exprs};
use crate::snapshot::{FrozenSemanticStore, Holding};
use crate::startup::{ResolvedChecks, TransportRefusal, WorkerPlan};
use crate::value::{Atom, Value};
use warpspec_sema::hir::{ExprKind, IdSpace};

/// Stack size per worker thread (32 MiB; virtual pages cost no RSS until touched).
pub(super) const WORKER_STACK: usize = 32 << 20;

/// What the workers check of each successor
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Judging {
    /// Everything the cfg asks
    All,
    /// Everything but the invariants of a successor the CONSTRAINT keeps, which are checked
    /// once the coordinator knows it is new
    KeptInvariantsLater,
    /// The CONSTRAINTs alone, for a search of the temporal PROPERTIES
    Temporal,
}

impl Judging {
    pub(crate) fn checks(self) -> Checks {
        match self {
            Self::All | Self::KeptInvariantsLater => Checks::All,
            Self::Temporal => Checks::Temporal,
        }
    }
}

/// The states a worker may hand the coordinator, or hold a copy of
#[derive(Clone, Debug)]
pub(crate) enum Carried {
    Any,
    /// Only [`live::settled`] ones, as TLC's liveness step evaluates predicates on each state
    /// between two expansions and a worker's copy would not show what they normalized.
    /// The workers read the atoms of its plan ahead, where one evaluation answers for another
    Settled(Option<Arc<ReadPlan>>),
}

impl Carried {
    pub(super) fn takes<'v>(&self, state: impl IntoIterator<Item = &'v Value>) -> bool {
        match self {
            Self::Any => true,
            Self::Settled(_) => crate::live::settled(state),
        }
    }
}

/// Everything a pool's workers start from besides what startup's evaluation left
pub(crate) struct Handoff {
    /// What startup resolved, which no worker resolves again
    pub(super) plan: WorkerPlan,
    pub(super) carried: Carried,
}

impl Handoff {
    /// What the workers of a search of `checks` take over, whose graph, if it records one, is
    /// `live`, or why they cannot, which leaves the search to one thread
    pub(crate) fn of(
        m: &Machine<'_>,
        checks: &ResolvedChecks<'_>,
        perms: &Permutations,
        live: Option<&Recorder<'_>>,
    ) -> Result<Self, TransportRefusal> {
        let reads = live.and_then(Recorder::reads);
        let plan = WorkerPlan::freeze(m, checks, perms, reads.as_ref().map(|(_, atoms)| *atoms))?;
        let carried = match live {
            Some(_) => Carried::Settled(reads.map(|(plan, _)| Arc::new(plan))),
            None => Carried::Any,
        };
        Ok(Self { plan, carried })
    }
}

pub(super) struct WorkerInit {
    /// The program every worker reads, which none reloads
    pub(super) program: Arc<FrozenProgram>,
    /// What the coordinator's startup left, which each worker starts from: its strings, the
    /// values it kept, its model values and whether IOUtils read its environment, which each
    /// worker then holds through the interned names it starts from rather than reads again
    pub(super) store: FrozenSemanticStore,
    pub(super) handoff: Handoff,
    pub(super) limits: Limits,
    pub(super) deadline: Option<Instant>,
    /// Where each worker reports an effect it refuses: the coordinator's own probe, if any
    pub(super) denials: crate::capability::Denials,
}

pub(super) enum Job {
    Expand(ExpandJob),
    CheckInvs(InvJob),
    Init(InitJob),
}

/// Members of Init's first choice ([`crate::action::Fork`]), each walked by one worker
pub(super) struct InitJob {
    /// The members the coordinator listed, so no worker evaluates the choice's set
    pub(super) members: Encoded,
    /// Whether a worker evaluates the invariants on each state it finds, which it may only
    /// where they read no `TLCGet("level")`, no VIEW is fingerprinted and no SYMMETRY applies
    pub(super) check_invs: bool,
    pub(super) cursor: AtomicUsize,
    /// The last member worth walking: the first a worker gave up on, as the coordinator walks
    /// it and every later one itself, which includes one with a state an invariant may fail
    /// on, as the worker stops at that state; or the first a worker deferred. Workers claim members in order and stop past it, so the
    /// members the coordinator takes are always the window's first ones
    pub(super) last: AtomicUsize,
    /// The bytes of encoded states the workers hold, charged as each state is encoded, so
    /// the window holds at most [`INIT_WINDOW_BYTES`] past its first member
    pub(super) bytes: AtomicUsize,
    pub(super) results: Vec<Mutex<Option<InitMember>>>,
}

/// The most bytes of encoded states a window's members after its first hold before the
/// workers defer the rest, so a window holds little more than the coordinator takes from it
pub(super) const INIT_WINDOW_BYTES: usize = 64 << 20;

/// A parent of an [`ExpandJob`]
pub(super) enum Parent {
    /// No worker expanded it, and the one that does writes here
    Waiting(Successors),
    Expanded(ParentResult),
}

pub(super) struct ExpandJob {
    pub(super) parents: Encoded,
    pub(super) depth: u64,
    pub(super) judging: Judging,
    pub(super) cursor: AtomicUsize,
    pub(super) earliest_stop: AtomicUsize,
    pub(super) results: Vec<Mutex<Parent>>,
}

impl ExpandJob {
    /// The room the last window left for the successors of parent `idx`
    pub(super) fn take_room(&self, idx: usize) -> Successors {
        match &mut *self.results[idx].lock().expect("result slot") {
            Parent::Waiting(out) => std::mem::take(out),
            Parent::Expanded(_) => unreachable!("one worker expands a parent"),
        }
    }

    pub(super) fn finish(&self, idx: usize, result: ParentResult) {
        *self.results[idx].lock().expect("result slot") = Parent::Expanded(result);
    }

    /// Records a result no worker looks past
    pub(super) fn stop_at(&self, idx: usize, result: ParentResult) {
        self.earliest_stop.fetch_min(idx, Ordering::Relaxed);
        self.finish(idx, result);
    }
}

pub(super) struct InvJob {
    pub(super) states: Encoded,
    pub(super) depth: u64,
    pub(super) cursor: AtomicUsize,
    pub(super) earliest_fail: AtomicUsize,
    pub(super) results: Vec<Mutex<Option<InvResult>>>,
}

impl InvJob {
    pub(super) fn finish(&self, idx: usize, result: InvResult) {
        *self.results[idx].lock().expect("inv result slot") = Some(result);
    }

    /// Records a result no worker looks past
    pub(super) fn fail_at(&self, idx: usize, result: InvResult) {
        self.earliest_fail.fetch_min(idx, Ordering::Relaxed);
        self.finish(idx, result);
    }
}

pub(super) struct PoolState {
    pub(super) epoch: u64,
    pub(super) shutdown: bool,
    pub(super) worker_panicked: bool,
    pub(super) job: Option<Arc<Job>>,
    pub(super) remaining: usize,
    pub(super) participants: usize,
    pub(super) init_failed: bool,
    pub(super) init_remaining: usize,
}

pub(super) struct Shared {
    pub(super) mu: Mutex<PoolState>,
    pub(super) cv_workers: Condvar,
    pub(super) cv_done: Condvar,
}

/// Ensures any unexpected panic on a worker thread wakes the coordinator cleanly instead of
/// deadlocking on `cv_done`.
pub(super) struct PanicGuard<'a> {
    pub(super) shared: &'a Shared,
    pub(super) armed: bool,
}

impl Drop for PanicGuard<'_> {
    fn drop(&mut self) {
        if self.armed {
            let mut st = self.shared.mu.lock().unwrap_or_else(|e| e.into_inner());
            st.worker_panicked = true;
            st.shutdown = true;
            st.remaining = 0;
            st.init_failed = true;
            st.init_remaining = 0;
            self.shared.cv_workers.notify_all();
            self.shared.cv_done.notify_all();
        }
    }
}

pub(crate) struct ParPool {
    shared: Arc<Shared>,
    handles: Vec<JoinHandle<()>>,
    pub(crate) base_atoms: Vec<Atom>,
    pub(crate) base_ranked: usize,
    spare: RefCell<Spare>,
    dispatch: std::rc::Rc<Cell<warpspec_abi::wire::claim::Dispatch>>,
}

impl ParPool {
    pub(crate) fn new(
        m: &Machine<'_>,
        prog: &Program,
        handoff: Handoff,
        limits: &Limits,
        deadline: Option<Instant>,
    ) -> Option<Self> {
        let workers = (prog.workers as usize).max(1);
        if workers <= 1 || !prog.interner.can_snapshot_order() {
            return None;
        }
        // a run its caller gave up starts no workers; its next limit check stops it
        if limits.cancel.as_ref().is_some_and(crate::Cancel::cancelled) {
            return None;
        }
        // a worker may not read the host, so one would refuse to initialize IOUtils where the
        // coordinator's startup left that to the search
        let environment_loaded = m.io_utils_initialized();
        if !environment_loaded && search_initializes_io_utils(m) {
            return None;
        }
        // values holding a lazy closure live in the coordinator's arena and cannot move to a
        // worker
        let store =
            FrozenSemanticStore::freeze(m, Holding::Reached(&Reached::by_search(m))).ok()?;
        let base_atoms: Vec<Atom> = store
            .names()
            .iter()
            .map(|n| prog.interner.atom(n))
            .collect();
        let base_ranked = base_atoms.len();

        let init = Arc::new(WorkerInit {
            program: Arc::clone(prog.frozen()),
            store,
            handoff,
            limits: limits.clone(),
            deadline,
            denials: m.authority.worker_denials(),
        });
        let shared = Arc::new(Shared {
            mu: Mutex::new(PoolState {
                epoch: 0,
                shutdown: false,
                worker_panicked: false,
                job: None,
                remaining: 0,
                participants: 0,
                init_failed: false,
                init_remaining: workers,
            }),
            cv_workers: Condvar::new(),
            cv_done: Condvar::new(),
        });

        let mut handles = Vec::with_capacity(workers);
        // a worker numbers any node it builds as the search that started it does
        let space = IdSpace::current();
        for w in 0..workers {
            let shared_w = Arc::clone(&shared);
            let init_w = Arc::clone(&init);
            let builder = std::thread::Builder::new()
                .name(format!("warpspec-interp-w{w}"))
                .stack_size(WORKER_STACK);
            match builder.spawn(move || space.enter(|| worker_main(shared_w, init_w))) {
                Ok(h) => handles.push(h),
                Err(_) => {
                    let mut st = shared.mu.lock().expect("pool mutex");
                    st.shutdown = true;
                    st.init_failed = true;
                    shared.cv_workers.notify_all();
                    drop(st);
                    for h in handles {
                        let _ = h.join();
                    }
                    return None;
                }
            }
        }

        let handles = finish_init(&shared, handles)?;

        Some(Self {
            shared,
            handles,
            base_atoms,
            base_ranked,
            spare: RefCell::default(),
            dispatch: m.search.dispatch.clone(),
        })
    }

    fn dispatch(&self, job: Arc<Job>) -> R<()> {
        let mut st = self.shared.mu.lock().expect("pool mutex");
        if st.worker_panicked {
            return Err(Fault::unsupported(
                "a parallel interpreter worker panicked, which is a bug in it",
            ));
        }
        st.job = Some(job);
        st.remaining = self.handles.len();
        st.participants = 0;
        st.epoch += 1;
        self.shared.cv_workers.notify_all();
        while st.remaining > 0 && !st.shutdown {
            st = self.shared.cv_done.wait(st).expect("pool mutex");
        }
        st.job = None;
        self.dispatch.update(|mut tally| {
            tally.record(st.participants);
            tally
        });
        if st.worker_panicked {
            return Err(Fault::unsupported(
                "a parallel interpreter worker panicked, which is a bug in it",
            ));
        }
        Ok(())
    }

    /// Room for a window's states
    pub(crate) fn encoded(&self) -> Encoded {
        std::mem::take(&mut self.spare.borrow_mut().states)
    }

    fn reuse_states(&self, mut states: Encoded) {
        if states.buf.capacity() <= SPARE_BYTES {
            states.buf.clear();
            states.ranges.clear();
            self.spare.borrow_mut().states = states;
        }
    }

    /// Takes back what a worker wrote, now that the search has read it
    pub(crate) fn reuse(&self, mut out: Successors) {
        let mut spare = self.spare.borrow_mut();
        let bytes = spare.bytes + out.capacity();
        if bytes <= SPARE_BYTES {
            out.buf.clear();
            out.entries.clear();
            out.composed.0.clear();
            out.ahead.clear();
            spare.bytes = bytes;
            spare.successors.push(out);
        }
    }

    fn successors(&self) -> Successors {
        let mut spare = self.spare.borrow_mut();
        let out = spare.successors.pop().unwrap_or_default();
        spare.bytes -= out.capacity();
        out
    }

    /// Runs `job` on every worker, which leave it once they finish
    fn finish(&self, job: Job) -> R<Job> {
        let job = Arc::new(job);
        self.dispatch(Arc::clone(&job))?;
        Arc::into_inner(job).ok_or_else(|| Fault::Internal("a worker kept its job".into()))
    }

    pub(crate) fn expand_window(
        &self,
        parents: Encoded,
        depth: u64,
        judging: Judging,
    ) -> R<Vec<Option<ParentResult>>> {
        let waiting = || Mutex::new(Parent::Waiting(self.successors()));
        let results = parents.ranges.iter().map(|_| waiting()).collect();
        let Job::Expand(job) = self.finish(Job::Expand(ExpandJob {
            parents,
            depth,
            judging,
            cursor: AtomicUsize::new(0),
            earliest_stop: AtomicUsize::new(usize::MAX),
            results,
        }))?
        else {
            unreachable!();
        };
        self.reuse_states(job.parents);
        let result = |slot: Mutex<Parent>| match slot.into_inner().expect("result mutex") {
            Parent::Expanded(result) => Some(result),
            Parent::Waiting(out) => {
                self.reuse(out);
                None
            }
        };
        Ok(job.results.into_iter().map(result).collect())
    }

    pub(crate) fn check_invs(&self, states: Encoded, depth: u64) -> R<Vec<Option<InvResult>>> {
        let results = states.ranges.iter().map(|_| Mutex::new(None)).collect();
        let Job::CheckInvs(job) = self.finish(Job::CheckInvs(InvJob {
            states,
            depth,
            cursor: AtomicUsize::new(0),
            earliest_fail: AtomicUsize::new(usize::MAX),
            results,
        }))?
        else {
            unreachable!();
        };
        self.reuse_states(job.states);
        let result = |slot: Mutex<_>| slot.into_inner().expect("result mutex");
        Ok(job.results.into_iter().map(result).collect())
    }
}

impl ParPool {
    /// Walks `members` of Init's first choice on the workers: the states of each member they
    /// finished, from the first, decoded in Init's order, and what follows them
    pub(crate) fn init_window(
        &self,
        m: &Machine<'_>,
        prog: &Program,
        members: &[Value],
        check_invs: bool,
    ) -> R<Window> {
        let mut encoded = self.encoded();
        let mut unshared = false;
        for x in members {
            // a value a worker cannot hold as this thread does leaves its member to this one
            if !encodable(x) {
                unshared = true;
            } else {
                let range = encode_state(
                    &mut encoded.buf,
                    std::slice::from_ref(x),
                    self.base_atoms.len(),
                    &mut unshared,
                );
                encoded.ranges.push(range);
            }
            if unshared {
                self.reuse_states(encoded);
                return Ok(Window {
                    done: Vec::new(),
                    then: WindowEnd::HandBack,
                });
            }
            // the members left out wait for the next window
            if encoded.buf.len() > INIT_WINDOW_BYTES {
                break;
            }
        }
        let results = encoded.ranges.iter().map(|_| Mutex::new(None)).collect();
        let Job::Init(job) = self.finish(Job::Init(InitJob {
            members: encoded,
            check_invs,
            cursor: AtomicUsize::new(0),
            last: AtomicUsize::new(usize::MAX),
            bytes: AtomicUsize::new(0),
            results,
        }))?
        else {
            unreachable!();
        };
        self.reuse_states(job.members);
        let mut done = Vec::new();
        for slot in job.results {
            let (buf, states) = match slot.into_inner().expect("init result slot") {
                Some(InitMember::States { buf, states }) => (buf, states),
                Some(InitMember::GiveUp) => {
                    return Ok(Window {
                        done,
                        then: WindowEnd::HandBack,
                    });
                }
                // deferred or claimed by no worker, so it and every later member wait for the
                // next window
                Some(InitMember::Deferred) | None => break,
            };
            let mut decoded = Vec::with_capacity(states.len());
            for (range, invariants_hold) in states {
                let vars = decode_state(
                    &buf[range],
                    None,
                    prog.hir.vars.len(),
                    &self.base_atoms,
                    &prog.interner,
                    m.budget(),
                )?;
                decoded.push(FannedState {
                    vars: vars.iter().cloned().collect(),
                    invariants_hold,
                });
            }
            done.push(decoded);
        }
        Ok(Window {
            done,
            then: WindowEnd::Continue,
        })
    }
}

impl Drop for ParPool {
    fn drop(&mut self) {
        {
            let mut st = self.shared.mu.lock().unwrap_or_else(|e| e.into_inner());
            st.shutdown = true;
            self.shared.cv_workers.notify_all();
        }
        for h in self.handles.drain(..) {
            let _ = h.join();
        }
    }
}

fn finish_init(shared: &Shared, handles: Vec<JoinHandle<()>>) -> Option<Vec<JoinHandle<()>>> {
    let mut st = shared.mu.lock().expect("pool mutex");
    while st.init_remaining > 0 {
        st = shared.cv_done.wait(st).expect("pool mutex");
    }
    let failed = st.init_failed;
    if failed {
        st.shutdown = true;
        shared.cv_workers.notify_all();
    }
    drop(st);
    if failed {
        for h in handles {
            let _ = h.join();
        }
        return None;
    }
    Some(handles)
}

pub(super) fn mark_init(shared: &Shared, failed: bool) {
    let mut st = shared.mu.lock().expect("pool mutex");
    if failed {
        st.init_failed = true;
    }
    st.init_remaining = st.init_remaining.saturating_sub(1);
    if st.init_remaining == 0 {
        shared.cv_done.notify_one();
    }
}

/// Whether the search reaches an IOUtils operator, whose first call initializes IOUtils
fn search_initializes_io_utils(m: &Machine<'_>) -> bool {
    roots_reach(m.prog.hir.ops.defs(), searched_exprs(m), |e| {
        matches!(&e.kind, ExprKind::Builtin(bi, _)
            if bi.effect_source().is_some_and(|id| id.environment_init().is_some()))
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::check::Breach;
    use crate::value::Cutoff;
    use std::sync::atomic::AtomicBool;
    use std::time::Duration;

    #[test]
    fn workers_keep_the_coordinators_invariant_indices() {
        use crate::load::{LoadMode, Options, load};
        use crate::startup::{Begun, StartupMode, run_startup};

        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join("M.tla");
        let cfg = spec.with_extension("cfg");
        std::fs::write(
            &spec,
            r"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1
Positive == \A n \in 1..5 : n > 0
Bound == x < 2
Ordered == 1 < 2
Zero == x = 0
====",
        )
        .unwrap();
        std::fs::write(
            &cfg,
            "INIT Init NEXT Next INVARIANT Positive Bound Ordered Zero",
        )
        .unwrap();
        let opts = Options {
            workers: 4,
            ..Options::default()
        };
        let prog = load(&spec, &cfg, &opts, LoadMode::Bfs).unwrap();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Cutoff::default(),
            Default::default(),
            crate::eval::stack_for(None),
        );
        let Begun::Searching(started) =
            run_startup(&m, StartupMode::Search, &mut Vec::new()).unwrap()
        else {
            panic!("expected a search");
        };
        assert!(!matches!(
            prog.plan.invariants[0].1.kind,
            warpspec_sema::hir::ExprKind::Call(..)
        ));
        assert_eq!(
            started
                .props
                .invariants
                .iter()
                .map(|inv| inv.name.as_str())
                .collect::<Vec<_>>(),
            ["Bound", "Zero"]
        );
        let pool = ParPool::new(
            &m,
            &prog,
            Handoff::of(&m, &started.props, &started.perms, None).unwrap(),
            &Limits::default(),
            None,
        )
        .unwrap();
        assert_eq!(pool.handles.len(), 4);
        let mut states = pool.encoded();
        for i in [0, 1] {
            states.ranges.push(encode_state(
                &mut states.buf,
                &[Value::Int(i)],
                pool.base_ranked,
                &mut false,
            ));
        }
        let results = pool.check_invs(states, 2).unwrap();
        let [
            Some(InvResult::Ok(None)),
            Some(InvResult::Ok(Some((failed, Breach::False)))),
        ] = results.as_slice()
        else {
            panic!("{results:?}");
        };
        assert_eq!(started.props.invariants[*failed].name, "Zero");
        assert_eq!(failed.number(), 1);
    }

    #[test]
    fn init_workers_keep_the_initial_state_level_for_enabled() {
        use crate::load::{LoadMode, Options, load};
        use crate::startup::{Begun, StartupMode, run_startup};

        let dir = std::env::temp_dir().join(format!("warpspec_init_level_{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let (spec, cfg) = (dir.join("M.tla"), dir.join("M.cfg"));
        std::fs::write(
            &spec,
            r#"---- MODULE M ----
EXTENDS TLC, Integers
VARIABLE x
Init == x \in 0..2 /\ ENABLED (TLCGet("level") = 1 /\ x' = x)
Next == UNCHANGED x
===="#,
        )
        .unwrap();
        std::fs::write(&cfg, "INIT Init NEXT Next").unwrap();
        let opts = Options {
            workers: 4,
            ..Options::default()
        };
        let prog = load(&spec, &cfg, &opts, LoadMode::Bfs).unwrap();
        std::fs::remove_dir_all(dir).unwrap();
        let m = Machine::with_limits(
            &prog,
            crate::capability::grant(crate::capability::Recorded::default()),
            Cutoff::default(),
            Default::default(),
            crate::eval::stack_for(None),
        );
        let Begun::Searching(started) =
            run_startup(&m, StartupMode::Search, &mut Vec::new()).unwrap()
        else {
            panic!("expected a search");
        };
        let pool = ParPool::new(
            &m,
            &prog,
            Handoff::of(&m, &started.props, &started.perms, None).unwrap(),
            &Limits::default(),
            None,
        )
        .unwrap();
        assert_eq!(pool.handles.len(), 4);
        // send the choice directly to Claims::next so the serial prefix cannot finish it
        let members = [0, 1, 2].map(Value::Int);
        let window = pool.init_window(&m, &prog, &members, false).unwrap();
        assert_eq!(window.then, WindowEnd::Continue);
        assert_eq!(window.done.len(), members.len());
        for (states, member) in window.done.iter().zip(members) {
            assert_eq!(states.len(), 1);
            assert!(matches!(states[0].vars.as_slice(), [x] if x.identical(&member)));
        }
    }

    #[test]
    fn the_pool_starts_under_every_symmetry_startup_accepts() {
        use crate::load::{LoadMode, Options, load};
        use crate::startup::{Begun, StartupMode, run_startup};

        let dir =
            std::env::temp_dir().join(format!("warpspec_pool_symmetry_{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a spec directory");
        let (spec, cfg) = (dir.join("M.tla"), dir.join("M.cfg"));
        for (sy, extra, group) in [
            ("Permutations({a})", "", 0),
            (r"{[i \in {a} |-> 1]}", "", 0),
            (r"{f \in Permutations({1}) : FALSE}", "", 0),
            ("Permutations({a, b})", "", 1),
            ("Permutations({a})", "Sy <- Pair", 1),
        ] {
            std::fs::write(
                &spec,
                format!(
                    "---- MODULE M ----\nEXTENDS TLC\nCONSTANTS a, b\nVARIABLE x\n\
                     Pair == Permutations({{a, b}})\nSy == {sy}\nInit == x = a\n\
                     Next == UNCHANGED x\n====\n"
                ),
            )
            .expect("write the spec");
            std::fs::write(
                &cfg,
                format!("INIT Init NEXT Next SYMMETRY Sy CONSTANTS a = a b = b {extra}"),
            )
            .expect("write the cfg");
            let opts = Options {
                workers: 2,
                ..Options::default()
            };
            let prog = load(&spec, &cfg, &opts, LoadMode::Bfs).expect("load the spec");
            let m = Machine::with_limits(
                &prog,
                crate::capability::grant(crate::capability::Recorded::default()),
                Cutoff::default(),
                Default::default(),
                crate::eval::stack_for(None),
            );
            let Begun::Searching(started) =
                run_startup(&m, StartupMode::Search, &mut Vec::new()).expect("startup")
            else {
                panic!("{sy} {extra}: expected a search");
            };
            assert_eq!(started.perms.moves().count(), group, "{sy} {extra}");
            let pool = ParPool::new(
                &m,
                &prog,
                Handoff::of(&m, &started.props, &started.perms, None).unwrap(),
                &Limits::default(),
                None,
            );
            assert_eq!(pool.map(|p| p.handles.len()), Some(2), "{sy} {extra}");
        }
        std::fs::remove_dir_all(&dir).expect("remove the spec directory");
    }

    #[test]
    fn finish_init_joins_peers_when_a_worker_panics() {
        let shared = Arc::new(Shared {
            mu: Mutex::new(PoolState {
                epoch: 0,
                shutdown: false,
                worker_panicked: false,
                job: None,
                remaining: 0,
                participants: 0,
                init_failed: false,
                init_remaining: 2,
            }),
            cv_workers: Condvar::new(),
            cv_done: Condvar::new(),
        });

        let peer_done = Arc::new(AtomicBool::new(false));
        let peer_started = Arc::new(std::sync::Barrier::new(2));

        let shared_panic = Arc::clone(&shared);
        let barrier_panic = Arc::clone(&peer_started);
        let h_panic = std::thread::spawn(move || {
            let _guard = PanicGuard {
                shared: &shared_panic,
                armed: true,
            };
            barrier_panic.wait();
            panic!("simulated worker init panic");
        });

        let shared_peer = Arc::clone(&shared);
        let barrier_peer = Arc::clone(&peer_started);
        let done = Arc::clone(&peer_done);
        let h_peer = std::thread::spawn(move || {
            barrier_peer.wait();
            // Wait until the panicking worker's PanicGuard has woken finish_init.
            {
                let mut st = shared_peer.mu.lock().expect("pool mutex");
                while !st.init_failed {
                    st = shared_peer.cv_workers.wait(st).expect("pool mutex");
                }
            }
            // a pool that returned before joining would miss this
            std::thread::sleep(Duration::from_millis(30));
            done.store(true, Ordering::SeqCst);
            mark_init(&shared_peer, false);
        });

        let out = finish_init(&shared, vec![h_panic, h_peer]);
        assert!(out.is_none(), "init must fail when a worker panics");
        assert!(
            peer_done.load(Ordering::SeqCst),
            "the pool returned before its peer worker finished"
        );
    }
}
