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
//!
//! A proof answers only the lookup it was made for: a proof that the finalizers never read the
//! seen states is no proof about the registers
//!
//! ```compile_fail
//! use warpspec_interp::{Registers, Requirement, SeenStates, UnusedProof};
//!
//! fn mix<'r>(proof: UnusedProof<'r, SeenStates>) -> Requirement<'r, Registers> {
//!     Requirement::Unused(proof)
//! }
//! ```
//!
//! nor one about another run
//!
//! ```compile_fail
//! use warpspec_interp::{Registers, Requirement, UnusedProof};
//!
//! fn cross<'a, 'b>(proof: UnusedProof<'a, Registers>) -> Requirement<'b, Registers> {
//!     Requirement::Unused(proof)
//! }
//! ```
//!
//! and only a run that is ready to search proves anything: a searched run has no
//! `prove_unused`
//!
//! ```compile_fail
//! use warpspec_interp::{Registers, RunGrant, SearchedRun};
//!
//! fn late<'r, C: RunGrant>(run: &SearchedRun<'r, C>) {
//!     let _ = run.prove_unused::<Registers>();
//! }
//! ```

use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::marker::PhantomData;
use std::path::Path;
use std::sync::Arc;
use std::time::Instant;

use warpspec_sema::hir::{Expr, ExprKind};
use warpspec_sema::overrides::{JavaOverride, OverrideEffect};

use crate::capability::{RunGrant, host_of};
use crate::check::{
    Ending, Finalizing, Found, Limits, Report, Stop, UnderSymmetry, Verdict, conclude,
    search_started, settle,
};
use crate::config::{AdmittedStack, RunConfig};
use crate::eval::{Machine, Register, Stage};
use crate::finalize::{Finalized, Finalizers, Postconditions, finish_search};
use crate::load::{LoadMode, Program, load};
use crate::par::{expr_reaches_pred, ops_reaching_pred};
use crate::snapshot::{CompileDecline, StartupSnapshot};
use crate::startup::{Begun, Started, run_startup};
use crate::value::{Cutoff, Value};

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
    use warpspec_sema::overrides::JavaOverride;

    pub trait Phase {}

    pub trait Kind {
        /// Whether the built-in `id` makes this lookup
        fn makes(id: JavaOverride) -> bool;
    }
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

/// A lookup TLC's finalizers may make of the finished search: [`Registers`] or [`SeenStates`]
pub trait LookupKind: sealed::Kind {
    /// What the search hands on for this lookup, where a finalizer may make it
    type Data<'run>;
}

/// The registers `TLCGet` and `TLCSet` read and write, `TLCGetOrDefault` among them
#[derive(Debug)]
pub enum Registers {}

/// The states the search has seen, which `TLCExt!PickSuccessor` reads
#[derive(Debug)]
pub enum SeenStates {}

impl sealed::Kind for Registers {
    fn makes(id: JavaOverride) -> bool {
        id.operator().effect == OverrideEffect::Registers
    }
}

impl sealed::Kind for SeenStates {
    fn makes(id: JavaOverride) -> bool {
        id == JavaOverride::PickSuccessor
    }
}

impl LookupKind for Registers {
    type Data<'run> = RunRegisters<'run>;
}

impl LookupKind for SeenStates {
    type Data<'run> = RunSeenStates<'run>;
}

/// A built-in whose dependencies the call graph cannot follow, which proves nothing unused
fn unknown(id: JavaOverride) -> bool {
    id == JavaOverride::TlcEvalDefinition
}

/// Proof, for one run, that its finalizers never make the lookup `K`: neither the ALIAS, the
/// POSTCONDITIONs nor the trace recovery they follow reaches a built-in that makes it, through
/// any operator, reference or wrapper
#[derive(Debug)]
pub struct UnusedProof<'run, K: LookupKind> {
    brand: PhantomData<fn(&'run ()) -> &'run ()>,
    kind: PhantomData<fn() -> K>,
}

/// What a search hands its finalizers for the lookup `K`: the run's own data, or proof that
/// no finalizer makes it. Nothing stands in for missing data
#[derive(Debug)]
pub enum Requirement<'run, K: LookupKind> {
    Supplied(K::Data<'run>),
    Unused(UnusedProof<'run, K>),
}

/// The registers the run's search left, moved out of its machine until its finalizers run
#[derive(Debug)]
pub struct RunRegisters<'run> {
    brand: PhantomData<fn(&'run ()) -> &'run ()>,
    registers: HashMap<Register, Value>,
}

/// The states the run's search saw, moved out of its machine until its finalizers run
#[derive(Debug)]
pub struct RunSeenStates<'run> {
    brand: PhantomData<fn(&'run ()) -> &'run ()>,
    states: HashSet<Vec<Value>>,
}

impl RunRegisters<'_> {
    /// How many registers the search left set
    pub fn len(&self) -> usize {
        self.registers.len()
    }

    /// Whether the search left no register set
    pub fn is_empty(&self) -> bool {
        self.registers.is_empty()
    }
}

impl RunSeenStates<'_> {
    /// How many states the search saw
    pub fn len(&self) -> usize {
        self.states.len()
    }

    /// Whether the search kept no state
    pub fn is_empty(&self) -> bool {
        self.states.is_empty()
    }
}

/// A search's end as its admission owner verified it, for this run alone. Only the run's own
/// search makes one
pub struct VerifiedSearchExit<'run> {
    brand: PhantomData<fn(&'run ()) -> &'run ()>,
    found: Found,
    ending: Option<Ending>,
    registers: Requirement<'run, Registers>,
    seen_states: Requirement<'run, SeenStates>,
}

impl<'run> VerifiedSearchExit<'run> {
    /// What the search hands the finalizers for the registers
    pub fn registers(&self) -> &Requirement<'run, Registers> {
        &self.registers
    }

    /// What the search hands the finalizers for the seen states
    pub fn seen_states(&self) -> &Requirement<'run, SeenStates> {
        &self.seen_states
    }
}

/// A finished check with what its finalizers did
#[derive(Debug)]
pub struct FinalReport {
    pub report: Report,
    pub finalized: Finalized,
}

/// Loads the spec `spec` under the cfg `cfg`, runs TLC's startup once in a check's order with
/// the effects `config.grant` allows, and hands the outcome to `run` on the interpreter's
/// thread, whose admitted stack fits recursive definitions
pub fn startup<C, T>(
    spec: &Path,
    cfg: &Path,
    config: RunConfig<C>,
    run: impl for<'run> FnOnce(StartupOutcome<'run, C>) -> Result<T, Stop> + Send,
) -> Result<T, Stop>
where
    C: RunGrant + Send,
    T: Send,
{
    let RunConfig {
        grant,
        limits,
        options,
    } = config;
    let stack = AdmittedStack::admit(limits.memory)?;
    stack.run(
        "warpspec-interp-run",
        move |stack| {
            let prog = load(spec, cfg, &options, LoadMode::Finalized)?;
            let host = host_of(grant);
            let out = begin(&prog, &host, limits, stack, run);
            prog.interner.check_order().map_err(Stop::Unsupported)?;
            out
        },
        |stop| stop,
    )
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

impl<'run, C: RunGrant> ReferenceMachine<'run, Ready<'run>, C> {
    /// What startup left, frozen for other threads, or why it cannot leave this machine
    pub fn snapshot(&self) -> Result<&Arc<StartupSnapshot>, &CompileDecline> {
        self.phase.snapshot.as_ref()
    }

    /// Proof that no finalizer of this run makes the lookup `K`, where none does: what the
    /// ALIAS and the POSTCONDITIONs reach, and the Init, Next and constraints the trace
    /// recovery before them evaluates, through every operator, reference and wrapper. A name
    /// the cfg gives that defines nothing, or a built-in the call graph cannot follow, proves
    /// nothing
    pub fn prove_unused<K: LookupKind>(&self) -> Option<UnusedProof<'run, K>> {
        let prog = self.prog;
        let plan = &prog.plan;
        let proof = UnusedProof {
            brand: PhantomData,
            kind: PhantomData,
        };
        if plan.alias.is_none() && plan.postconditions.is_empty() {
            return Some(proof);
        }
        let makes = |e: &Expr| match &e.kind {
            ExprKind::Builtin(b, _) => b
                .effect_source()
                .is_some_and(|id| <K as sealed::Kind>::makes(id) || unknown(id)),
            _ => false,
        };
        let hit = ops_reaching_pred(prog.hir.ops.defs(), &makes);
        let mut roots = Vec::new();
        for root in plan.alias.iter().chain(&plan.postconditions) {
            // a name the cfg gives that defines nothing proves nothing
            roots.push(&prog.hir.ops[root.op?].body);
        }
        roots.extend(plan.init.iter());
        roots.push(&plan.next);
        roots.extend(&plan.constraints);
        roots.extend(&plan.action_constraints);
        roots
            .into_iter()
            .all(|e| !expr_reaches_pred(e, &hit, &makes))
            .then_some(proof)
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
        let unused_registers = self.prove_unused::<Registers>();
        let unused_seen = self.prove_unused::<SeenStates>();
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
        let registers = match unused_registers {
            Some(proof) => Requirement::Unused(proof),
            None => Requirement::Supplied(RunRegisters {
                brand: PhantomData,
                registers: self.m.regs.take(),
            }),
        };
        // the seen states are the search's largest table: a run whose finalizers never read
        // them drops them here
        let seen = self.m.seen_states.take();
        let seen_states = match unused_seen {
            Some(proof) => Requirement::Unused(proof),
            None => Requirement::Supplied(RunSeenStates {
                brand: PhantomData,
                states: seen,
            }),
        };
        let exit = VerifiedSearchExit {
            brand: PhantomData,
            found,
            ending,
            registers,
            seen_states,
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
        // what the search handed on goes back to the machine the finalizers run on
        if let Requirement::Supplied(r) = registers {
            *self.m.regs.borrow_mut() = r.registers;
        }
        if let Requirement::Supplied(seen) = seen_states {
            *self.m.seen_states.borrow_mut() = seen.states;
        }
        let finalized = match ending {
            Some(ending) => finish_search(&self.m, &found.0, &found.1, ending),
            None => Ok(Finalized::nothing(Postconditions::None)),
        };
        let r = finalized.map(|f| (found, f));
        let (report, finalized) = conclude(&self.m, self.prog, &self.limits, self.notes, r)?;
        Ok(FinalReport { report, finalized })
    }
}
