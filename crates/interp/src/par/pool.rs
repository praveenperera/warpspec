//! The pool of worker threads, the jobs the coordinator gives it and what it starts them from

use std::cell::{Cell, RefCell};
use std::sync::Arc;
use std::sync::atomic::AtomicUsize;
use std::time::Instant;

use super::board::Board;
use super::crew::Crew;
use super::results::{
    Encoded, HandBack, InitMember, InvResult, ParentOutcome, ParentResult, SPARE_BYTES, Spare,
    Successors,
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

/// One window's work, which the coordinator takes back once every worker is done with it
#[derive(Clone)]
pub(super) enum Job {
    Expand(Arc<ExpandJob>),
    CheckInvs(Arc<InvJob>),
    Init(Arc<InitJob>),
}

/// Members of Init's first choice ([`crate::action::Fork`]), each walked by one worker. The
/// job ends at the first a worker gave up on, as the coordinator walks it and every later one
/// itself, which includes one with a state an invariant may fail on, as the worker stops at
/// that state; or at the first a worker deferred. So the members the coordinator takes are
/// always the window's first ones
pub(super) struct InitJob {
    /// The members the coordinator listed, so no worker evaluates the choice's set
    pub(super) members: Encoded,
    /// Whether a worker evaluates the invariants on each state it finds, which it may only
    /// where they read no `TLCGet("level")`, no VIEW is fingerprinted and no SYMMETRY applies
    pub(super) check_invs: bool,
    /// The bytes of encoded states the workers hold, charged as each state is encoded, so
    /// the window holds at most [`INIT_WINDOW_BYTES`] past its first member
    pub(super) bytes: AtomicUsize,
    pub(super) board: Board<(), InitMember>,
}

/// The most bytes of encoded states a window's members after its first hold before the
/// workers defer the rest, so a window holds little more than the coordinator takes from it
pub(super) const INIT_WINDOW_BYTES: usize = 64 << 20;

/// Parents to expand, each with the room the last window left for its successors. The job ends
/// at the first parent no search looks past
pub(super) struct ExpandJob {
    pub(super) parents: Encoded,
    pub(super) depth: u64,
    pub(super) judging: Judging,
    pub(super) board: Board<Successors, ParentOutcome>,
}

/// States to check the invariants on. The job ends at the first that does not pass
pub(super) struct InvJob {
    pub(super) states: Encoded,
    pub(super) depth: u64,
    pub(super) board: Board<(), InvResult>,
}

pub(crate) struct ParPool {
    crew: Crew<Job>,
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
        // a worker numbers any node it builds as the search that started it does
        let space = IdSpace::current();
        let crew = Crew::start(workers, |worker, seat| {
            let init = Arc::clone(&init);
            std::thread::Builder::new()
                .name(format!("warpspec-interp-w{worker}"))
                .stack_size(WORKER_STACK)
                .spawn(move || space.enter(|| worker_main(seat, &init)))
        })?;

        Some(Self {
            crew,
            base_atoms,
            base_ranked,
            spare: RefCell::default(),
            dispatch: m.search.dispatch.clone(),
        })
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

    /// Runs `job`, which `on` gives the workers, and takes it back once each is done with it
    fn run<J>(&self, job: J, on: fn(Arc<J>) -> Job) -> R<J> {
        let job = Arc::new(job);
        let took = self.crew.run(on(Arc::clone(&job)))?;
        self.dispatch.update(|mut tally| {
            tally.record(took);
            tally
        });
        Arc::into_inner(job).ok_or_else(|| Fault::Internal("a worker kept its job".into()))
    }

    /// What the workers made of each parent, in order, up to the first the search stops at, or
    /// None where they hand back a parent the search would reach. No result is missing: a
    /// parent before the stop with none is an internal fault
    pub(crate) fn expand_window(
        &self,
        parents: Encoded,
        depth: u64,
        judging: Judging,
    ) -> R<Option<Vec<Option<ParentResult>>>> {
        let board = Board::new(parents.ranges.iter().map(|_| self.successors()));
        let job = ExpandJob {
            parents,
            depth,
            judging,
            board,
        };
        let job = self.run(job, Job::Expand)?;
        self.reuse_states(job.parents);
        let (done, unused) = job.board.into_results().whole()?;
        for out in unused {
            self.reuse(out);
        }
        let expanded: Result<_, HandBack> =
            done.into_iter().map(|parent| parent.map(Some)).collect();
        Ok(expanded.ok())
    }

    /// What the invariants gave on each state, in order, up to the first that does not pass.
    /// None of these is missing, as in [`Self::expand_window`]
    pub(crate) fn check_invs(&self, states: Encoded, depth: u64) -> R<Vec<Option<InvResult>>> {
        let board = Board::new(states.ranges.iter().map(|_| ()));
        let job = InvJob {
            states,
            depth,
            board,
        };
        let job = self.run(job, Job::CheckInvs)?;
        self.reuse_states(job.states);
        let (done, _) = job.board.into_results().whole()?;
        Ok(done.into_iter().map(Some).collect())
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
        let board = Board::new(encoded.ranges.iter().map(|_| ()));
        let job = InitJob {
            members: encoded,
            check_invs,
            bytes: AtomicUsize::new(0),
            board,
        };
        let job = self.run(job, Job::Init)?;
        self.reuse_states(job.members);
        let results = job.board.into_results();
        // no worker's walk of Init reached a member that is missing, so this thread walks it
        let mut then = match results.missing {
            Some(_) => WindowEnd::HandBack,
            None => WindowEnd::Continue,
        };
        let mut done = Vec::new();
        for member in results.done {
            let (buf, states) = match member {
                InitMember::States { buf, states } => (buf, states),
                InitMember::GiveUp => {
                    then = WindowEnd::HandBack;
                    break;
                }
                // it and every later member wait for the next window
                InitMember::Deferred => {
                    then = WindowEnd::Continue;
                    break;
                }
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
        Ok(Window { done, then })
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
            let whole = started.perms.group().whole();
            let members = whole.map(|t| t.members().len());
            assert_eq!(members, Some(group), "{sy} {extra}");
            let pool = ParPool::new(
                &m,
                &prog,
                Handoff::of(&m, &started.props, &started.perms, None).unwrap(),
                &Limits::default(),
                None,
            );
            assert!(pool.is_some(), "{sy} {extra}");
        }
        std::fs::remove_dir_all(&dir).expect("remove the spec directory");
    }
}
