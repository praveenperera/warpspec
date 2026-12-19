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
//! A projection bound to one run cannot be read with another run's identity:
//!
//! ```compile_fail
//! use warpspec_interp::{BoundInput, RunIdentity};
//! fn mix<'a, 'b>(bound: BoundInput<'a, '_>, other: &RunIdentity<'b>) {
//!     let _ = bound.input(other);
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

use warpspec_abi::finalization::LassoClose;
use warpspec_sema::hir::{Expr, ExprKind};
use warpspec_sema::overrides::{JavaOverride, OverrideEffect};
use warpspec_value::canon::CanonValue;

use crate::capability::{RunGrant, host_of};
use crate::check::{
    Ending, Finalizing, Found, Lasso, Limits, PropertyKind, Report, Stats, Stop, TraceRequest,
    UnderSymmetry, Verdict, after_startup, conclude, search_started, settle, stop,
};
use crate::config::{AdmittedStack, RunConfig};
use crate::eval::{Machine, Register, Stage};
use crate::finalize::{Finalized, Finalizers, LassoStates, Postconditions, finish_search};
use crate::list::List;
use crate::load::{LoadMode, Program, load};
use crate::par::{expr_reaches_pred, ops_reaching_pred};
use crate::snapshot::{
    CompileDecline, CompilerInput, StartupOutput, StartupRegister, StartupSnapshot,
};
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

/// A compiler projection checked against the ready machine's own startup
pub struct BoundInput<'run, 's> {
    brand: PhantomData<RunIdentity<'run>>,
    input: &'s CompilerInput<'s>,
}

impl<'run, 's> BoundInput<'run, 's> {
    /// Read the projection with the identity of the run it was bound to
    pub fn input(&self, _: &RunIdentity<'run>) -> &'s CompilerInput<'s> {
        self.input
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
    output: Arc<StartupOutput>,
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

/// Which safety violation a compiled search reported
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompiledSafetyKind {
    Invariant { name: String },
    Deadlock,
    Property { kind: PropertyKind, name: String },
}

/// Which runtime error a compiled search stopped on, for replay on the reference machine
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CompiledReplayKind {
    InitError,
    InvariantError { name: String },
    NextError,
    PropertyError { name: String },
    LivenessError,
}

enum FailureClaim {
    Safety(CompiledSafetyKind),
    Runtime(CompiledReplayKind),
}

impl FailureClaim {
    fn matches(&self, verdict: &Verdict) -> bool {
        use CompiledReplayKind as Runtime;
        use CompiledSafetyKind as Safety;
        match self {
            Self::Safety(Safety::Invariant { name }) => {
                matches!(verdict,Verdict::Violated{invariant} if name==invariant)
            }
            Self::Safety(Safety::Deadlock) => matches!(verdict, Verdict::Deadlock),
            Self::Safety(Safety::Property { kind, name }) => {
                matches!(verdict,Verdict::PropertyViolated{kind:k,property} if k==kind && name==property)
            }
            Self::Runtime(Runtime::InvariantError { name }) => {
                matches!(verdict,Verdict::InvariantError{invariant,..} if name==invariant)
            }
            Self::Runtime(Runtime::InitError) => matches!(verdict, Verdict::InitError { .. }),
            Self::Runtime(Runtime::NextError) => matches!(verdict, Verdict::NextError { .. }),
            Self::Runtime(Runtime::PropertyError { name }) => {
                matches!(verdict,Verdict::ActionPropertyError{property,..}|Verdict::InitPropertyError{atom:property,..} if property==name)
            }
            Self::Runtime(Runtime::LivenessError) => {
                matches!(verdict, Verdict::LivenessError { .. })
            }
        }
    }
}
/// The search outcome a compiled backend hands to [`ReadyRun::accept_compiled_exit`]
#[derive(Clone, Debug)]
pub enum CompiledOutcome {
    /// Every reachable state held
    Passed,
    /// A safety violation reached along `path` (decoded canonical states from an initial state)
    SafetyViolation {
        kind: CompiledSafetyKind,
        path: Vec<Vec<CanonValue>>,
    },
    /// A temporal property violation whose lasso runs through `states`, cycling from `stem`
    LivenessViolation {
        property: String,
        states: Vec<Vec<CanonValue>>,
        stem: usize,
        close: LassoClose,
        lasso: Lasso,
    },
    /// A runtime error raised along `path`, to be replayed by the reference machine
    RuntimeReplay {
        kind: CompiledReplayKind,
        path: Vec<Vec<CanonValue>>,
    },
}

/// Registers a compiled search hands to the finalizer: canonical values or proof unused
#[derive(Debug)]
pub enum CompiledRegisters<'run> {
    Supplied(Vec<(StartupRegister, CanonValue)>),
    Unused(UnusedProof<'run, Registers>),
}

/// Seen states a compiled search hands to the finalizer: canonical states or proof unused
#[derive(Debug)]
pub enum CompiledSeenStates<'run> {
    /// The interpreter reconstructs the visited set while replaying a failure
    Replay,
    Supplied(Vec<Vec<CanonValue>>),
    Unused(UnusedProof<'run, SeenStates>),
}

/// Where a compiled search took its counts, which it states where it counts them, as
/// [`warpspec_abi::finalization::StopCounts`] does: only counts taken at TLC's own stop point are TLC's
/// totals, which the finalizers read through `TLCGet`
#[derive(Clone, Debug)]
pub enum CompiledCounts {
    /// Counted state by state up to the point TLC stops, as TLC counts them
    AtStop(Stats),
    /// Counted at the start of the level the search stopped in, as a level-synchronous (GPU)
    /// search counts: a diagnostic, never TLC's totals
    LevelStart(Stats),
    /// Not counted as TLC counts
    NotCounted,
}

/// A compiled backend's finished search, branded to one run for admission into
/// [`ReadyRun::accept_compiled_exit`] and finalization via [`SearchedRun::finish`]
pub struct CompiledSearchExit<'run> {
    /// The search's counts and where it took them
    pub counts: CompiledCounts,
    /// Reporting diameter if the search recorded one
    pub diameter: Option<u64>,
    pub outcome: CompiledOutcome,
    /// Prints emitted during the compiled search, in TLC order
    pub search_prints: Vec<Vec<String>>,
    pub registers: CompiledRegisters<'run>,
    pub seen_states: CompiledSeenStates<'run>,
    pub under_symmetry: Option<UnderSymmetry>,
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
    let output = Arc::new(StartupOutput {
        prints: m.prints.borrow().clone(),
        notes,
    });
    let snapshot = StartupSnapshot::freeze(&m, &started, Arc::clone(&output)).map(Arc::new);
    run(StartupOutcome::Ready(ReferenceMachine {
        identity: RunIdentity::new(),
        m: Box::new(m),
        prog,
        limits,
        start,
        output,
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
    /// The prints and notes made before search, even when freezing startup failed
    pub fn startup_output(&self) -> &StartupOutput {
        &self.output
    }

    /// Lines printed on this machine before search, even when a snapshot cannot be exported
    pub fn startup_prints(&self) -> Vec<Vec<String>> {
        self.startup_output().prints.clone()
    }

    /// Bind a detached projection only if this machine ran its startup
    pub fn bind_input<'s>(&self, input: &'s CompilerInput<'s>) -> Option<BoundInput<'run, 's>> {
        input
            .belongs_to(self.startup_output())
            .then_some(BoundInput {
                brand: PhantomData,
                input,
            })
    }

    /// What startup left, frozen for other threads, or why it cannot leave this machine
    pub fn snapshot(&self) -> Result<&Arc<StartupSnapshot>, &CompileDecline> {
        self.phase.snapshot.as_ref()
    }

    /// Proof that no finalizer of this run makes the lookup `K`, where none does: what the
    /// ALIAS, the `_POSSIBLE` checks and the POSTCONDITIONs reach, and what the trace recovery
    /// before them evaluates ([`warpspec_sema::plan::CheckPlan::recovery_reads`]), through every operator,
    /// reference and wrapper. A name the cfg gives that defines nothing, or a built-in the
    /// call graph cannot follow, proves nothing
    pub fn prove_unused<K: LookupKind>(&self) -> Option<UnusedProof<'run, K>> {
        let prog = self.prog;
        let plan = &prog.plan;
        let proof = UnusedProof {
            brand: PhantomData,
            kind: PhantomData,
        };
        if !prog.finalizes {
            return Some(proof);
        }
        let makes = |e: &Expr| match &e.kind {
            ExprKind::Builtin(b, _) => b
                .effect_source()
                .is_some_and(|id| <K as sealed::Kind>::makes(id) || unknown(id)),
            _ => false,
        };
        let hit = ops_reaching_pred(prog.hir.ops.defs(), &makes);
        let mut roots = Finalizers::resolved_roots(prog)?;
        roots.extend(
            prog.possible_checks
                .iter()
                .map(|p| &prog.hir.ops[p.check].body),
        );
        roots.extend(plan.recovery_reads());
        roots
            .into_iter()
            .all(|e| !expr_reaches_pred(e, &hit, &makes))
            .then_some(proof)
    }

    /// TLC's search from where startup ended, on the run's own machine
    pub fn search(self) -> Result<(SearchedRun<'run, C>, VerifiedSearchExit<'run>), Stop> {
        self.search_path(None)
    }

    fn search_path(
        self,
        expected_path: Option<Vec<Vec<Value>>>,
    ) -> Result<(SearchedRun<'run, C>, VerifiedSearchExit<'run>), Stop> {
        let prog = self.prog;
        let unused_registers = self.prove_unused::<Registers>();
        let unused_seen = self.prove_unused::<SeenStates>();
        let finalizing = Finalizers::of(prog).map(Finalizing::new);
        let r = search_started(
            &self.m,
            prog,
            *self.phase.started,
            self.limits.clone(),
            self.start,
            |_, _| |_| {},
            TraceRequest {
                finalizing,
                expected_path,
            },
        );
        let (found, ending) =
            r.map_err(|e| settle(&self.m, &self.limits, after_startup(&self.m, e)))?;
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
            output: self.output,
            phase: Searched { _private: () },
            grant: PhantomData,
        };
        Ok((searched, exit))
    }

    /// Admits a compiled backend's finished search (`exit`) into this run's continuation,
    /// converting canonical states and lookups back to the run's interner so
    /// [`SearchedRun::finish`] runs TLC's single-owner ALIAS and POSTCONDITION pipeline
    pub fn accept_compiled_exit(
        self,
        exit: CompiledSearchExit<'run>,
    ) -> Result<(SearchedRun<'run, C>, VerifiedSearchExit<'run>), Stop> {
        // replay starts with the original machine, before importing any compiled effects or
        // lookups. Its search owns both failure order and the raw rows before ALIAS
        let replay = |claim: FailureClaim, path: Vec<Vec<CanonValue>>, ready: Self| {
            let wrong =
                || Stop::Unsupported("compiled failure does not match interpreter replay".into());
            if path.is_empty() || !exit.search_prints.is_empty() {
                return Err(wrong());
            }
            let expected = path
                .iter()
                .map(|s| {
                    if s.len() != ready.prog.hir.vars.len() {
                        return Err(wrong());
                    }
                    s.iter()
                        .map(|v| {
                            Value::from_canon(v, &ready.prog.interner, ready.m.budget())
                                .map_err(stop)
                        })
                        .collect::<Result<Vec<_>, _>>()
                })
                .collect::<Result<Vec<_>, _>>()?;
            let (searched, verified) = ready.search_path(Some(expected))?;
            let (verdict, stats, trace, ..) = &verified.found;
            if trace.is_none() || !claim.matches(verdict) {
                return Err(wrong());
            }
            match &exit.counts {
                CompiledCounts::AtStop(c)
                    if (c.generated, c.distinct) == (stats.generated, stats.distinct) => {}
                CompiledCounts::NotCounted
                    if matches!(claim, FailureClaim::Runtime(_)) || path.len() == 1 => {}
                _ => return Err(wrong()),
            }
            Ok((searched, verified))
        };
        match exit.outcome {
            CompiledOutcome::SafetyViolation { kind, path } => {
                return replay(FailureClaim::Safety(kind), path, self);
            }
            CompiledOutcome::RuntimeReplay { kind, path } => {
                return replay(FailureClaim::Runtime(kind), path, self);
            }
            CompiledOutcome::Passed | CompiledOutcome::LivenessViolation { .. } => {}
        }
        let stats = match exit.counts {
            CompiledCounts::AtStop(stats) => stats,
            CompiledCounts::LevelStart(_) | CompiledCounts::NotCounted => {
                return Err(Stop::Unsupported(
                    "a compiled search whose counts are not TLC's at its stop point".into(),
                ));
            }
        };
        let prog = self.prog;
        let interner = &prog.interner;
        let budget = self.m.budget();
        let var_count = prog.hir.vars.len();
        let convert_state = |state: &[CanonValue]| -> Result<Vec<Value>, Stop> {
            if state.len() != var_count {
                return Err(Stop::Unsupported(format!(
                    "compiled state has {} variables, expected {var_count}",
                    state.len()
                )));
            }
            state
                .iter()
                .map(|v| Value::from_canon(v, interner, budget).map_err(stop))
                .collect()
        };
        if let Some(d) = exit.diameter {
            self.m.diameter.set(Some(d));
        }
        if !exit.search_prints.is_empty() {
            self.m.prints.borrow_mut().extend(exit.search_prints);
        }
        let registers = match exit.registers {
            CompiledRegisters::Unused(proof) => Requirement::Unused(proof),
            CompiledRegisters::Supplied(entries) => {
                let mut map = HashMap::with_capacity(entries.len());
                for (k, v) in entries {
                    let key = match k {
                        StartupRegister::Index(i) => Register::Index(i),
                        StartupRegister::Named(n) => Register::Named(interner.atom(&n)),
                    };
                    let val = Value::from_canon(&v, interner, budget).map_err(stop)?;
                    map.insert(key, val);
                }
                Requirement::Supplied(RunRegisters {
                    brand: PhantomData,
                    registers: map,
                })
            }
        };
        let seen_states = match exit.seen_states {
            CompiledSeenStates::Replay => {
                return Err(Stop::Unsupported("no replay for this outcome".into()));
            }
            CompiledSeenStates::Unused(proof) => Requirement::Unused(proof),
            CompiledSeenStates::Supplied(states) => {
                let mut set = HashSet::with_capacity(states.len());
                for s in &states {
                    set.insert(convert_state(s)?);
                }
                Requirement::Supplied(RunSeenStates {
                    brand: PhantomData,
                    states: set,
                })
            }
        };
        let (verdict, ending) = match exit.outcome {
            CompiledOutcome::Passed => (Verdict::Passed, prog.finalizes.then_some(Ending::NoTrace)),
            CompiledOutcome::LivenessViolation {
                property,
                states,
                stem,
                close,
                lasso,
            } => {
                let decoded: Vec<List<Value>> = states
                    .iter()
                    .map(|s| {
                        let vals = convert_state(s)?;
                        budget.admit_items::<Value>(vals.len()).map_err(stop)?;
                        Ok(List::from(vals))
                    })
                    .collect::<Result<_, _>>()?;
                let ending = prog.finalizes.then_some(Ending::Lasso(LassoStates {
                    states: decoded,
                    stem,
                    close,
                }));
                (Verdict::LivenessViolated { property, lasso }, ending)
            }
            CompiledOutcome::SafetyViolation { .. } | CompiledOutcome::RuntimeReplay { .. } => {
                unreachable!("failure claims are replayed before importing search state")
            }
        };
        let found: Found = (verdict, stats, None, exit.under_symmetry, None, None);
        let verified = VerifiedSearchExit {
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
            output: self.output,
            phase: Searched { _private: () },
            grant: PhantomData,
        };
        Ok((searched, verified))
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
        let (report, finalized) = conclude(
            &self.m,
            self.prog,
            &self.limits,
            self.output.notes.clone(),
            r,
        )?;
        Ok(FinalReport { report, finalized })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_value::canon::{NameTable, Tree};

    #[test]
    fn freezing_and_declining_leave_both_random_streams_in_place() {
        use crate::{CompileRequest, Options, ProbePlatform, Recorded, capability, eval};

        let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/specs/SharedDraw");
        let prog = load(
            &path.with_extension("tla"),
            &path.with_extension("cfg"),
            &Options::default(),
            LoadMode::Finalized,
        )
        .unwrap();
        let m = Machine::with_limits(
            &prog,
            capability::grant(Recorded::default()),
            Cutoff::default(),
            Default::default(),
            eval::stack_for(None),
        );
        let mut notes = prog.notes.clone();
        let Begun::Searching(started) = run_startup(&m, &mut notes).unwrap() else {
            panic!("expected a search");
        };
        m.enter_stage(Stage::Search);
        let output = Arc::new(StartupOutput {
            prints: m.prints.borrow().clone(),
            notes,
        });
        // sample the Java stream's copy, never the stream on the machine
        let position = || {
            let mut stream = m.enumerable.get();
            (m.rng_state(), stream.index(1 << 30), stream.index(1 << 30))
        };
        let before = position();
        let snap = StartupSnapshot::freeze(&m, &started, output.clone()).unwrap();
        let request = CompileRequest::probe(ProbePlatform::Cpu);
        assert_eq!(
            snap.compiler_input(request).err(),
            Some(CompileDecline::StartupDraws)
        );
        assert_eq!(position(), before);

        m.cache
            .borrow_mut()
            .insert((started.init.id(), Value::Int(1)), Value::Int(2));
        assert_eq!(
            StartupSnapshot::freeze(&m, &started, output).err(),
            Some(CompileDecline::CacheFilled)
        );
        assert_eq!(position(), before);
    }

    #[test]
    fn reject_false_compiled_claims() {
        let dir = std::env::temp_dir().join(format!("warpspec-replay-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let spec = dir.join("Replay.tla");
        let cfg = spec.with_extension("cfg");
        std::fs::write(&spec,"---- MODULE Replay ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == x < 2\n====\n").unwrap();
        std::fs::write(&cfg, "INIT Init NEXT Next INVARIANT Inv").unwrap();
        for (states, name, generated) in [
            ([1, 1, 2], "Inv", 3),
            ([0, 0, 2], "Inv", 3),
            ([0, 1, 2], "Other", 3),
            ([0, 1, 2], "Inv", 4),
            ([0, 1, 2], "Inv", 3),
        ] {
            let result = startup(
                &spec,
                &cfg,
                RunConfig::recorded(crate::Options::default(), Limits::default()),
                |o| {
                    let StartupOutcome::Ready(ready) = o else {
                        panic!("expected ready machine")
                    };
                    let tree = Tree::new(NameTable::new([]));
                    let exit = CompiledSearchExit {
                        counts: CompiledCounts::AtStop(crate::Stats {
                            generated,
                            distinct: 3,
                            ..Default::default()
                        }),
                        diameter: Some(3),
                        outcome: CompiledOutcome::SafetyViolation {
                            kind: CompiledSafetyKind::Invariant { name: name.into() },
                            path: states.into_iter().map(|n| vec![tree.int(n)]).collect(),
                        },
                        search_prints: vec![],
                        registers: CompiledRegisters::Supplied(vec![]),
                        seen_states: CompiledSeenStates::Replay,
                        under_symmetry: None,
                    };
                    let (run, verified) = ready.accept_compiled_exit(exit)?;
                    Ok(run.finish(verified)?.report.verdict)
                },
            );
            if states == [0, 1, 2] && name == "Inv" && generated == 3 {
                assert_eq!(
                    result.unwrap(),
                    Verdict::Violated {
                        invariant: "Inv".into()
                    }
                );
            } else {
                assert!(matches!(result, Err(Stop::Unsupported(_))), "{result:?}")
            }
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
}
