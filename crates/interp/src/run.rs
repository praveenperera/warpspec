//! One check as a typed continuation: [`startup`] runs TLC's startup once and hands the run's
//! own machine on, as a [`ReadyRun`], to a closure on the interpreter's thread. The machine
//! moves through its phases by value, so a phase's operations exist only on the machine in
//! that phase, and every value of the run carries the run's [`RunIdentity`] brand, so nothing
//! of one run reaches another
//!
//! The run's machine is the continuation itself: nothing restarts from a copy. The frozen
//! [`StartupSnapshot`] is a separate, fallible projection for what reads startup on other
//! threads
//!
//! A run's own exit finishes it:
//!
//! ```
//! use warpspec_interp::{FinalReport, RunGrant, SearchedRun, Stop, VerifiedSearchExit};
//!
//! fn finish<'r, C: RunGrant>(
//!     run: SearchedRun<'r, C>,
//!     exit: VerifiedSearchExit<'r>,
//! ) -> Result<FinalReport, Stop> {
//!     run.finish(exit)
//! }
//! ```
//!
//! The exit of another run is rejected at compile time, since the two brands never unify:
//!
//! ```compile_fail
//! use warpspec_interp::{FinalReport, RunGrant, SearchedRun, Stop, VerifiedSearchExit};
//!
//! fn mix<'a, 'b, C: RunGrant>(
//!     run: SearchedRun<'a, C>,
//!     exit: VerifiedSearchExit<'b>,
//! ) -> Result<FinalReport, Stop> {
//!     run.finish(exit)
//! }
//! ```
//!
//! A phase's operation does not exist out of that phase: a searched machine has no second
//! search
//!
//! ```compile_fail
//! use warpspec_interp::{RunGrant, SearchedRun};
//!
//! fn again<'r, C: RunGrant>(run: SearchedRun<'r, C>) {
//!     let _ = run.search();
//! }
//! ```
//!
//! Live authority is lent by a run, never made by a caller:
//!
//! ```compile_fail
//! let _ = warpspec_interp::Live { host: todo!() };
//! ```

use std::cell::Cell;
use std::marker::PhantomData;
use std::path::Path;
use std::sync::Arc;
use std::time::Instant;

use warpspec_sema::hir::{BuiltinId, ExprKind, JavaNative};

use crate::capability::{RunGrant, host_of};
use warpspec_abi::check_order::CheckMode;
use warpspec_abi::finalization::{
    self, CheckEnd, ExactTotals, Lasso, Postconditions as PostconditionsAfter, Totals,
    reporting_diameter,
};

use crate::check::{
    Ending, Finalizing, Found, Limits, Report, Stats, Stop, UnderSymmetry, Verdict, conclude,
    search_started, settle, stop,
};
use crate::eval::{Machine, Stage};
use crate::execution::Counterexample;
use crate::finalize::{Finalized, Finalizers, LassoStates, Postconditions};
use crate::load::{LoadMode, Options, Program, load};
use crate::par::{expr_reaches_pred, ops_reaching_pred};
use crate::snapshot::{CompileDecline, StartupSnapshot};
use crate::startup::{Begun, Started, run_startup};
use crate::value::Cutoff;

/// The brand of one run. It is invariant in `'run`, and each run gets a lifetime of its own,
/// so two runs' brands never unify and nothing branded by one is accepted by another
pub struct RunIdentity<'run> {
    brand: PhantomData<fn(&'run ()) -> &'run ()>,
}

impl RunIdentity<'_> {
    fn new() -> Self {
        RunIdentity { brand: PhantomData }
    }
}

mod sealed {
    pub trait Phase {}
}

/// A phase of a run's machine
pub trait Phase: sealed::Phase {}

/// Startup is done and the search has not begun
pub struct Ready<'run> {
    started: Box<Started<'run>>,
    snapshot: Result<Arc<StartupSnapshot>, CompileDecline>,
}

/// The search is done; only the finalizers remain
pub struct Searched {
    _private: (),
}

impl sealed::Phase for Ready<'_> {}
impl Phase for Ready<'_> {}
impl sealed::Phase for Searched {}
impl Phase for Searched {}

/// The run's one machine in phase `P`, holding the authority its grant `C` gave
pub struct ReferenceMachine<'run, P: Phase, C: RunGrant> {
    identity: RunIdentity<'run>,
    // boxed so a run moves between phases, and through its outcome, as one pointer
    m: Box<Machine<'run>>,
    prog: &'run Program,
    limits: Limits,
    start: Instant,
    notes: Vec<String>,
    phase: P,
    grant: PhantomData<C>,
}

/// A run whose startup is done, ready to search
pub type ReadyRun<'run, C> = ReferenceMachine<'run, Ready<'run>, C>;

/// A run once its search is done
pub type SearchedRun<'run, C> = ReferenceMachine<'run, Searched, C>;

/// How a spec's startup ended
pub enum StartupOutcome<'run, C: RunGrant> {
    /// Ready to search, on the machine that ran startup
    Ready(ReadyRun<'run, C>),
    /// Settled before any state, as TLC settles it: a false ASSUME, a cfg TLC refuses, a
    /// tableau it cannot build
    Settled(StartupReport),
}

/// What a startup that settled the check left
#[derive(Debug)]
pub struct StartupReport {
    pub verdict: Verdict,
    /// What startup printed before it settled, a line of strings for each Print or PrintT
    pub prints: Vec<Vec<String>>,
    /// Why each PROPERTY is checked as it is, as far as startup got
    pub notes: Vec<String>,
    /// The temporal PROPERTIES under a SYMMETRY, where startup listed them
    pub under_symmetry: Option<UnderSymmetry>,
}

/// A lookup the finalizers may make of the finished search
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lookup {
    /// The registers `TLCGet` and `TLCSet` read and write
    Registers,
    /// The states the search has seen, which `TLCExt!PickSuccessor` reads
    SeenStates,
}

/// Proof, for one run, that its finalizers never make a lookup: no ALIAS or POSTCONDITION
/// reaches an operator that makes it
#[derive(Debug)]
pub struct UnusedProof<'run> {
    lookup: Lookup,
    brand: PhantomData<fn(&'run ()) -> &'run ()>,
}

impl UnusedProof<'_> {
    /// The lookup proven unused
    pub fn lookup(&self) -> Lookup {
        self.lookup
    }
}

/// What a search supplies for one lookup: the value, or proof the finalizers never make it.
/// A missing value is never an empty one
#[derive(Debug)]
pub enum LookupRequirement<'run, T> {
    Supplied(T),
    ProvenUnused(UnusedProof<'run>),
}

/// The registers as the run's own machine holds them once its search is done
#[derive(Debug)]
pub struct MachineRegisters {
    _private: (),
}

/// The seen states as the run's own machine holds them once its search is done
#[derive(Debug)]
pub struct MachineSeenStates {
    _private: (),
}

/// A search's end as its admission owner verified it, for this run alone. Only the run's own
/// search makes one
pub struct VerifiedSearchExit<'run> {
    brand: PhantomData<fn(&'run ()) -> &'run ()>,
    found: Found,
    ending: Option<Ending>,
    registers: LookupRequirement<'run, MachineRegisters>,
    seen_states: LookupRequirement<'run, MachineSeenStates>,
}

/// A finished check with what its finalizers did
#[derive(Debug)]
pub struct FinalReport {
    pub report: Report,
    pub finalized: Finalized,
}

/// Loads the spec `spec` under the cfg `cfg`, runs TLC's startup once in a check's order with
/// the effects `grant` allows, and hands the outcome to `run` on the interpreter's thread,
/// whose stack fits recursive definitions. The grant alone decides the run's effects:
/// `opts.effects` is not read
pub fn startup<C, T>(
    spec: &Path,
    cfg: &Path,
    opts: &Options,
    limits: Limits,
    grant: C,
    run: impl for<'run> FnOnce(StartupOutcome<'run, C>) -> Result<T, Stop> + Send,
) -> Result<T, Stop>
where
    C: RunGrant + Send,
    T: Send,
{
    let stack = crate::eval::stack_for(limits.memory.address_space);
    std::thread::scope(|scope| {
        let worker = std::thread::Builder::new()
            .name("warpspec-interp-run".into())
            .stack_size(stack)
            .spawn_scoped(scope, move || {
                let prog = load(spec, cfg, opts, LoadMode::Finalized)?;
                let host = host_of(grant);
                let out = begin(&prog, &host, limits, stack, run);
                prog.interner.check_order().map_err(Stop::Unsupported)?;
                out
            });
        match worker {
            Ok(h) => h.join().unwrap_or_else(|_| {
                Err(Stop::Unsupported(
                    "the interpreter panicked, which is a bug in it".into(),
                ))
            }),
            Err(e) => Err(Stop::Memory(format!(
                "the interpreter's thread did not get its {} MiB stack: {e}",
                stack >> 20
            ))),
        }
    })
}

/// Startup on the run's machine over `prog` and `host`, then `run` on its outcome
fn begin<'run, C: RunGrant, T>(
    prog: &'run Program,
    host: &'run crate::capability::RunHost,
    limits: Limits,
    stack: usize,
    run: impl FnOnce(StartupOutcome<'run, C>) -> Result<T, Stop>,
) -> Result<T, Stop> {
    let start = Instant::now();
    let cutoff = Cutoff {
        deadline: Cell::new(limits.max_elapsed.map(|d| start + d)),
        cancel: limits.cancel.clone(),
    };
    let m = Machine::with_limits(prog, host.authority(), cutoff, limits.memory, stack);
    let mut notes = prog.notes.clone();
    let begun = run_startup(&m, &mut notes).map_err(|e| settle(&m, &limits, e));
    if let Some(why) = m.memory.stopped() {
        return Err(Stop::Memory(why));
    }
    let started = match begun? {
        Begun::Settled {
            verdict,
            under_symmetry,
        } => {
            return run(StartupOutcome::Settled(StartupReport {
                verdict,
                prints: m.prints.take(),
                notes,
                under_symmetry,
            }));
        }
        Begun::Searching(started) => started,
    };
    // what TLC computes once at startup is done; the snapshot is what it left
    m.enter_stage(Stage::Search);
    let snapshot = StartupSnapshot::freeze(&m, notes.clone()).map(Arc::new);
    run(StartupOutcome::Ready(ReferenceMachine {
        identity: RunIdentity::new(),
        m: Box::new(m),
        prog,
        limits,
        start,
        notes,
        phase: Ready { started, snapshot },
        grant: PhantomData,
    }))
}

impl<'run, P: Phase, C: RunGrant> ReferenceMachine<'run, P, C> {
    /// The run's brand
    pub fn identity(&self) -> &RunIdentity<'run> {
        &self.identity
    }
}

/// Whether `requirement` answers `lookup`: supplied, or proven unused for that lookup
fn answers<T>(requirement: &LookupRequirement<'_, T>, lookup: Lookup) -> Result<(), Stop> {
    match requirement {
        LookupRequirement::Supplied(_) => Ok(()),
        LookupRequirement::ProvenUnused(proof) if proof.lookup == lookup => Ok(()),
        LookupRequirement::ProvenUnused(_) => Err(Stop::Unsupported(format!(
            "a search exit whose proof is for another lookup than {lookup:?}"
        ))),
    }
}

impl<'run, C: RunGrant> ReferenceMachine<'run, Ready<'run>, C> {
    /// What startup left, frozen for other threads, or why it cannot leave this machine
    pub fn snapshot(&self) -> Result<&Arc<StartupSnapshot>, &CompileDecline> {
        self.phase.snapshot.as_ref()
    }

    /// Proof that no ALIAS or POSTCONDITION of this run makes `lookup`, where none does
    pub fn prove_unused(&self, lookup: Lookup) -> Option<UnusedProof<'run>> {
        let prog = self.prog;
        let makes = |e: &warpspec_sema::hir::Expr| match lookup {
            Lookup::Registers => {
                matches!(
                    &e.kind,
                    ExprKind::Builtin(BuiltinId::TlcGet | BuiltinId::TlcSet, _)
                )
            }
            Lookup::SeenStates => matches!(
                &e.kind,
                ExprKind::Builtin(BuiltinId::Java(JavaNative::PickSuccessor), _)
            ),
        };
        let hit = ops_reaching_pred(prog.hir.ops.defs(), &makes);
        let roots = prog.plan.alias.iter().chain(&prog.plan.postconditions);
        let mut unused = true;
        for root in roots {
            match root.op {
                Some(op) => {
                    unused &= !hit[op.index()]
                        && !expr_reaches_pred(&prog.hir.ops[op].body, &hit, &makes);
                }
                // a name the cfg gives that defines nothing proves nothing
                None => unused = false,
            }
        }
        unused.then_some(UnusedProof {
            lookup,
            brand: PhantomData,
        })
    }

    /// TLC's search from where startup ended, on the run's own machine
    pub fn search(self) -> Result<(SearchedRun<'run, C>, VerifiedSearchExit<'run>), Stop> {
        let prog = self.prog;
        let finalizes = prog.plan.alias.is_some() || !prog.plan.postconditions.is_empty();
        if prog.continue_search && finalizes {
            return Err(Stop::Unsupported(
                "an ALIAS or POSTCONDITION after a search that continues past its failures".into(),
            ));
        }
        let finalizing = Finalizers::of(&self.m)?.map(Finalizing::new);
        let r = search_started(
            &self.m,
            prog,
            *self.phase.started,
            self.limits.clone(),
            self.start,
            |_, _| |_| {},
            finalizing,
        );
        let (found, ending) = r.map_err(|e| settle(&self.m, &self.limits, e))?;
        let exit = VerifiedSearchExit {
            brand: PhantomData,
            found,
            ending,
            registers: LookupRequirement::Supplied(MachineRegisters { _private: () }),
            seen_states: LookupRequirement::Supplied(MachineSeenStates { _private: () }),
        };
        let searched = ReferenceMachine {
            identity: self.identity,
            m: self.m,
            prog: self.prog,
            limits: self.limits,
            start: self.start,
            notes: self.notes,
            phase: Searched { _private: () },
            grant: PhantomData,
        };
        Ok((searched, exit))
    }
}

impl<'run, C: RunGrant> ReferenceMachine<'run, Searched, C> {
    /// TLC's finalizers once the search ended at `exit`: the ALIAS on the printed trace, the
    /// counterexample a POSTCONDITION reads and the POSTCONDITIONs, then the check's report
    pub fn finish(self, exit: VerifiedSearchExit<'run>) -> Result<FinalReport, Stop> {
        let VerifiedSearchExit {
            brand: _,
            found,
            ending,
            registers,
            seen_states,
        } = exit;
        answers(&registers, Lookup::Registers)?;
        answers(&seen_states, Lookup::SeenStates)?;
        let finalized = finish_search(&self.m, &found.0, &found.1, ending);
        let r = finalized.map(|f| (found, f));
        let (report, finalized) = conclude(&self.m, self.prog, &self.limits, self.notes, r)?;
        Ok(FinalReport { report, finalized })
    }
}

/// TLC's finalizers that follow the search's end: the ALIAS on a temporal property's lasso
/// and the POSTCONDITIONs after it, or after a search that found no failure, reading the
/// search's totals. A failure's finalizers already ran where its trace was printed
fn finish_search(
    m: &Machine<'_>,
    verdict: &Verdict,
    stats: &Stats,
    ending: Option<Ending>,
) -> Result<Finalized, Stop> {
    let Some(ending) = ending else {
        return Ok(Finalized::nothing(Postconditions::None));
    };
    let finalizers = Finalizers::of(m)?.ok_or_else(|| {
        Stop::Unsupported("a search that finalized with no ALIAS or POSTCONDITION".into())
    })?;
    let totals = Totals::Exact(ExactTotals::verified(
        stats.generated,
        stats.distinct,
        stats.queue,
        reporting_diameter(m.diameter.get().unwrap_or(1)),
    ));
    let follow = |end| {
        finalizers.has_postconditions() && finalization::finalizers_follow(CheckMode::Bfs, end)
    };
    match ending {
        Ending::Failure(finalized) => Ok(finalized),
        Ending::Lasso(LassoStates {
            states,
            stem,
            close,
        }) => {
            let lasso = Lasso::new(
                stem,
                states.len(),
                close,
                follow(CheckEnd::LivenessViolated),
            )
            .ok_or_else(|| {
                Stop::Unsupported("a lasso TLC's liveness printer cannot show".into())
            })?;
            finalizers.lasso(m, lasso, &states, totals).map_err(stop)
        }
        Ending::NoTrace => match verdict {
            Verdict::Passed if follow(CheckEnd::Answered) => {
                let post = PostconditionsAfter::after_success(totals);
                let postconditions = finalizers
                    .postconditions(m, post, Counterexample::Empty)
                    .map_err(stop)?;
                Ok(Finalized::nothing(postconditions))
            }
            v if follow(verdict_end(v)) && !matches!(v, Verdict::Passed) => Err(Stop::Unsupported(
                "POSTCONDITIONs after a failure that printed no trace".into(),
            )),
            _ => Ok(Finalized::nothing(finalizers.not_run())),
        },
    }
}

/// How the interpreter's search ended, as TLC's finalizer rule reads it
fn verdict_end(verdict: &Verdict) -> CheckEnd {
    match verdict {
        Verdict::Passed
        | Verdict::Violated { .. }
        | Verdict::Deadlock
        | Verdict::PropertyViolated { .. } => CheckEnd::Answered,
        Verdict::LivenessViolated { .. } => CheckEnd::LivenessViolated,
        Verdict::InitError {
            at: crate::check::InitStep::Incomplete,
            ..
        } => CheckEnd::InitIncomplete,
        Verdict::NextError {
            cause,
            then_deadlocked,
            ..
        } => CheckEnd::Raised {
            before_deadlock: cause.raised_before_deadlock(),
            then_deadlocked: *then_deadlocked,
        },
        Verdict::InvariantError { .. }
        | Verdict::LivenessError { .. }
        | Verdict::InitError { .. }
        | Verdict::Assumption { .. }
        | Verdict::InitPropertyError { .. }
        | Verdict::InitTemporalError { .. }
        | Verdict::ActionPropertyError { .. }
        | Verdict::TemporalError { .. }
        | Verdict::SpecError { .. } => CheckEnd::Raised {
            before_deadlock: false,
            then_deadlocked: false,
        },
        // a continued search is refused before it finalizes
        Verdict::Continued(_) => CheckEnd::Unanswered,
    }
}
