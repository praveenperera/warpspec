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
//! ```compile_fail,E0521
//! use warpspec_interp::{FinalReport, RunGrant, SearchedRun, Stop, VerifiedSearchExit};
//!
//! fn mix<C: RunGrant>(run: SearchedRun<'_, C>) {
//!     let _ = |exit: VerifiedSearchExit<'_>| run.finish(exit);
//! }
//! ```
//!
//! A projection bound to one run cannot be read with another run's identity:
//!
//! ```compile_fail,E0521
//! use warpspec_interp::{BoundInput, RunIdentity};
//! fn mix(bound: BoundInput<'_, '_>) {
//!     let _ = |other: &RunIdentity<'_>| bound.input(other);
//! }
//! ```
//!
//! A phase's operation does not exist out of that phase: a searched machine has no second
//! search
//!
//! ```compile_fail,E0599
//! use warpspec_interp::{RunGrant, SearchedRun};
//!
//! fn again<'r, C: RunGrant>(run: SearchedRun<'r, C>) {
//!     let _ = run.search();
//! }
//! ```
//!
//! Live authority is lent by a run, never made by a caller:
//!
//! ```compile_fail,E0451
//! let _ = warpspec_interp::Live { host: todo!() };
//! ```
//!
//! A proof answers only the lookup it was made for: a proof that the finalizers never read the
//! seen states is no proof about the registers
//!
//! ```compile_fail,E0308
//! use warpspec_interp::{Registers, Requirement, SeenStates, UnusedProof};
//!
//! fn mix<'r>(proof: UnusedProof<'r, SeenStates>) -> Requirement<'r, Registers> {
//!     Requirement::Unused(proof)
//! }
//! ```
//!
//! nor one about another run
//!
//! ```compile_fail,E0521
//! use warpspec_interp::{Registers, Requirement, UnusedProof};
//!
//! fn cross<'a>(slot: &mut Option<Requirement<'a, Registers>>) {
//!     let _ = |proof: UnusedProof<'_, Registers>| *slot = Some(Requirement::Unused(proof));
//! }
//! ```
//!
//! and only a run that is ready to search proves anything: a searched run has no
//! `prove_unused`
//!
//! ```compile_fail,E0599
//! use warpspec_interp::{Registers, RunGrant, SearchedRun};
//!
//! fn late<'r, C: RunGrant>(run: &SearchedRun<'r, C>) {
//!     let _ = run.prove_unused::<Registers>();
//! }
//! ```

use std::cell::Cell;
use std::collections::{HashMap, HashSet};
use std::hash::{BuildHasher, RandomState};
use std::marker::PhantomData;
use std::num::NonZeroU64;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;
use warpspec_abi::wire::claim;
use warpspec_sema::startup::ModelPurpose;

use warpspec_abi::finalization::LassoClose;
use warpspec_sema::hir::{Expr, ExprKind};
use warpspec_sema::overrides::{JavaOverride, OverrideEffect};
use warpspec_value::canon::CanonValue;

use crate::capability::{RunGrant, host_of};
use crate::check::{
    BoundEvidence, ClaimReplay, DispatchCause, DispatchEnd, Ending, Finalizing, Found, Lasso,
    Limits, Lookups, PropertyKind, Report, SeenInput, Stats, Stop, TraceRequest, UnderSymmetry,
    Verdict, WireReplay, after_startup, conclude, run_started, settle, stop,
};
use crate::config::{AdmittedStack, RunConfig};
use crate::eval::{Machine, Register, Stage};
use crate::finalize::{Finalized, Finalizers, Postconditions, finish_search};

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
    model: String,
    brand: PhantomData<fn(&'run ()) -> &'run ()>,
}

impl RunIdentity<'_> {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let id = NEXT
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| n.checked_add(1))
            .expect("run identity exhausted");
        RunIdentity {
            model: format!("{id}:{}", RandomState::new().hash_one(id)),
            brand: PhantomData,
        }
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
    /// Reconstruct the full set from a dispatcher failure path or an uncounted failure's
    /// ordered recount. Wire claims and passes require supplied states or proof of nonuse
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

/// The sequential dispatcher’s evidence at its stop point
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
    startup_in(LoadMode::Finalized, spec, cfg, config, run)
}

fn startup_in<C, T>(
    mode: LoadMode,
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
            let prog = load(spec, cfg, &options, mode)?;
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
        roots.extend(plan.recovery_reads());
        roots
            .into_iter()
            .all(|e| !expr_reaches_pred(e, &hit, &makes))
            .then_some(proof)
    }

    /// TLC's search from where startup ended, on the run's own machine
    pub fn search(self) -> Result<(SearchedRun<'run, C>, VerifiedSearchExit<'run>), Stop> {
        self.complete(None)
    }

    fn complete(
        self,
        evidence: Option<BoundEvidence>,
    ) -> Result<(SearchedRun<'run, C>, VerifiedSearchExit<'run>), Stop> {
        let prog = self.prog;
        let unused_registers = self.prove_unused::<Registers>();
        let unused_seen = self.prove_unused::<SeenStates>();
        let finalizing = Finalizers::of(prog).map(Finalizing::new);
        let run = |started, finalizing, replay| {
            run_started(
                &self.m,
                prog,
                started,
                self.limits.clone(),
                self.start,
                |_, _| |_| {},
                TraceRequest { finalizing, replay },
            )
        };
        let r = match evidence {
            Some(BoundEvidence::Passed {
                mut stats,
                initial,
                lookups,
            }) => {
                lookups
                    .check_pass(&self.m, &self.phase.started.props)
                    .map_err(|f| after_startup(&self.m, stop(f)))?;
                self.m.distinct.set(Some(stats.distinct));
                self.m.diameter.set(Some(stats.depth));
                if let Some(regs) = lookups.registers {
                    *self.m.regs.borrow_mut() = regs;
                }
                if let SeenInput::Supplied(seen) = lookups.seen {
                    *self.m.seen_states.borrow_mut() = seen;
                }
                stats.seconds = self.start.elapsed().as_secs_f64();
                Ok((
                    (
                        Verdict::Passed,
                        stats,
                        None,
                        self.phase.started.under_symmetry,
                        None,
                        None,
                    ),
                    finalizing.map(|_| Ending::NoTrace { initial }),
                ))
            }
            Some(BoundEvidence::Witness(w)) => run(*self.phase.started, finalizing, Some(w)),
            None => run(*self.phase.started, finalizing, None),
        };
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
        let seen_states = match unused_seen {
            Some(proof) => Requirement::Unused(proof),
            None => Requirement::Supplied(RunSeenStates {
                brand: PhantomData,
                states: self.m.seen_states.take(),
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

    fn rejected(&self) -> Stop {
        after_startup(
            &self.m,
            Stop::Unsupported("compiled search lacks matching run evidence".into()),
        )
    }

    /// The request for this run's immutable verdict projection. Each variable occupies
    /// one word: a sign-extended TLC integer, or a high half of 1 (Boolean), 2 (string)
    /// or 3 (model value) and a low half of 0/1 or the startup name rank respectively
    /// Slots are startup action splits, with the first build at
    /// the empty cursor and later builds at their zero-based ordinal within that split
    pub fn claim_request(&self, input: &BoundInput<'run, '_>) -> Result<claim::Request, Stop> {
        if input.input.request.purpose() != ModelPurpose::VerdictReady
            || self.prog.dump.is_some()
            || self.prog.coverage
        {
            return Err(self.rejected());
        }
        Ok(claim::Request {
            model: self
                .identity
                .model
                .clone()
                .try_into()
                .map_err(|_| self.rejected())?,
            words: NonZeroU64::new(self.prog.hir.vars.len() as u64)
                .ok_or_else(|| self.rejected())?,
            deadlock: self.prog.check_deadlock,
            liveness: self.phase.started.plan.is_some(),
            search: if self.prog.continue_search {
                claim::Search::Continue
            } else {
                claim::Search::Bfs
            },
        })
    }

    /// Bind the wire evidence to the active checks before consuming the machine
    pub fn bind_claim(
        &self,
        input: &BoundInput<'run, '_>,
        claim: claim::ExitClaim,
        registers: CompiledRegisters<'run>,
        seen: CompiledSeenStates<'run>,
    ) -> Result<BoundClaim<'run>, Stop> {
        if claim.request() != &self.claim_request(input)? {
            return Err(self.rejected());
        }
        if matches!(seen, CompiledSeenStates::Replay) {
            return Err(self.rejected());
        }
        let value = self.decoder(input);
        let lookups = self.decode_lookups(registers, seen, value)?;
        let atoms = if matches!(
            claim.outcome(),
            claim::SearchExit::Bfs(claim::BfsExit::Finished(_))
        ) {
            Vec::new()
        } else {
            input
                .input
                .names
                .iter()
                .map(|name| self.prog.interner.get(name).ok_or_else(|| self.rejected()))
                .collect::<Result<_, _>>()?
        };
        let evidence =
            WireReplay::bind(claim, atoms, lookups).map_err(|f| after_startup(&self.m, stop(f)))?;
        Ok(BoundClaim {
            evidence,
            brand: PhantomData,
        })
    }

    /// Accept recorded totals or replay the witness on the started machine before finalization
    ///
    /// ```compile_fail,E0521
    /// use warpspec_interp::{ReadyRun, RunGrant, BoundInput};
    /// fn foreign<C:RunGrant>(run: ReadyRun<'_,C>) {
    ///     let _ = |input: BoundInput<'_, '_>| run.claim_request(&input);
    /// }
    /// ```
    ///
    /// ```compile_fail,E0308
    /// use warpspec_interp::{ReadyRun, RunGrant};
    /// use warpspec_abi::wire::claim::ExitClaim;
    /// fn unchecked<C:RunGrant>(run: ReadyRun<'_,C>, exit: ExitClaim) {
    ///     let _ = run.accept_claim(exit);
    /// }
    /// ```
    ///
    /// ```compile_fail,E0521
    /// use warpspec_interp::{ReadyRun, RunGrant, BoundInput, CompiledRegisters, CompiledSeenStates};
    /// use warpspec_abi::wire::claim::ExitClaim;
    /// fn cross<'a,C:RunGrant>(run:ReadyRun<'a,C>,input:BoundInput<'a,'_>,
    ///     claim:ExitClaim,seen:CompiledSeenStates<'a>) {
    ///     let _ = |regs: CompiledRegisters<'_>| run.bind_claim(&input,claim,regs,seen);
    /// }
    /// ```
    pub fn accept_claim(
        self,
        exit: BoundClaim<'run>,
    ) -> Result<(SearchedRun<'run, C>, VerifiedSearchExit<'run>), Stop> {
        self.complete(Some(exit.evidence))
    }

    fn decoder(
        &self,
        input: &BoundInput<'run, '_>,
    ) -> impl Fn(&CanonValue) -> Result<Value, Stop> + Copy {
        let store = input.input.startup.tree.names().id();
        move |v| {
            if v.store() != store {
                return Err(self.rejected());
            }
            Value::from_canon(v, &self.prog.interner, self.m.budget())
                .map_err(|f| after_startup(&self.m, stop(f)))
        }
    }

    fn decode_lookups(
        &self,
        registers: CompiledRegisters<'run>,
        seen: CompiledSeenStates<'run>,
        value: impl Fn(&CanonValue) -> Result<Value, Stop> + Copy,
    ) -> Result<Lookups, Stop> {
        let registers = match registers {
            CompiledRegisters::Unused(_) => None,
            CompiledRegisters::Supplied(entries) => {
                let mut map = HashMap::new();
                for (k, v) in entries {
                    let raw = match k {
                        StartupRegister::Index(i) => Value::Int(i),
                        StartupRegister::Named(n) => {
                            Value::Str(self.prog.interner.get(&n).ok_or_else(|| self.rejected())?)
                        }
                    };
                    let key = Register::of(&raw).ok_or_else(|| self.rejected())?;
                    let mut decoded = value(&v)?;
                    if self.prog.possible
                        && matches!(&key,Register::Named(n) if n.as_str()==crate::check::POSSIBLE_REGISTER)
                    {
                        // _Track builds a function, not a record, even for identifier keys
                        let Value::Rec(fields, _) = decoded else {
                            return Err(self.rejected());
                        };
                        if !fields
                            .iter()
                            .all(|(_, v)| matches!(v,Value::Int(n) if *n>=0))
                        {
                            return Err(self.rejected());
                        }
                        decoded = Value::Rec(fields, warpspec_tlc_value::RecordForm::Function);
                    }
                    if map.insert(key, decoded).is_some() {
                        return Err(self.rejected());
                    }
                }
                Some(map)
            }
        };
        if !matches!(seen, CompiledSeenStates::Unused(_))
            && (self.prog.plan.view.is_some() || self.prog.plan.symmetry.is_some())
        {
            return Err(self.rejected());
        }
        let seen = match seen {
            CompiledSeenStates::Replay => SeenInput::Reconstruct,
            CompiledSeenStates::Unused(_) => SeenInput::Unused,
            CompiledSeenStates::Supplied(states) => {
                let mut decoded = RunSeenStates {
                    brand: PhantomData,
                    states: HashSet::with_capacity(states.len()),
                };
                for row in states {
                    if row.len() != self.prog.hir.vars.len()
                        || !decoded
                            .states
                            .insert(row.iter().map(value).collect::<Result<Vec<_>, _>>()?)
                    {
                        return Err(self.rejected());
                    }
                }
                SeenInput::Supplied(decoded.states)
            }
        };
        if let Some(regs) = &registers {
            if !crate::par::search_uses_impure(self.prog) && *regs != *self.m.regs.borrow() {
                return Err(self.rejected());
            }
            if self.prog.possible
                && !regs.contains_key(&Register::Named(
                    self.prog.interner.atom(crate::check::POSSIBLE_REGISTER),
                ))
            {
                return Err(self.rejected());
            }
        }
        Ok(Lookups { registers, seen })
    }

    /// Admit an exact dispatcher result or recount a failure without stop counts
    ///
    /// A pass has no trace. A failure must replay its concrete path before recovery
    pub fn accept_compiled_exit(
        self,
        input: &BoundInput<'run, '_>,
        exit: CompiledSearchExit<'run>,
    ) -> Result<(SearchedRun<'run, C>, VerifiedSearchExit<'run>), Stop> {
        use CompiledOutcome::{Passed, RuntimeReplay, SafetyViolation};
        self.claim_request(input)?;
        if !exit.search_prints.is_empty()
            || exit.under_symmetry.is_some()
            || self.prog.continue_search
            || self.phase.started.plan.is_some()
            || self.prog.plan.view.is_some()
            || !self.phase.started.perms.is_empty()
        {
            return Err(self.rejected());
        }
        let value = self.decoder(input);
        let decode = |path: Vec<Vec<CanonValue>>| -> Result<Vec<Vec<Value>>, Stop> {
            if path.is_empty() {
                return Err(self.rejected());
            }
            path.into_iter()
                .map(|row| {
                    if row.len() != self.prog.hir.vars.len() {
                        return Err(self.rejected());
                    }
                    row.iter().map(value).collect()
                })
                .collect()
        };
        let lookups = self.decode_lookups(exit.registers, exit.seen_states, value)?;
        let passed = matches!(exit.outcome, Passed);
        let counts = match exit.counts {
            CompiledCounts::AtStop(c) => {
                let init = c.init.ok_or_else(|| self.rejected())?;
                let totals = warpspec_abi::search_counts::WorkerStop {
                    initial: init.generated,
                    generated: c.generated,
                    distinct: c.distinct,
                    queue: c.queue,
                    diameter: c.depth,
                };
                if exit.diameter != Some(c.depth)
                    || init.distinct > init.generated
                    || init.distinct > c.distinct
                    || (init.distinct == 0 && c.distinct != 0)
                    || c.distinct - init.distinct > c.generated.saturating_sub(init.generated)
                    || c.depth.saturating_sub(1) > c.distinct - init.distinct
                    || c.widest_level > c.distinct
                    || c.widest_level < init.distinct
                    || (passed
                        && (!totals.finished()
                            || (self.prog.check_deadlock
                                && c.generated - init.generated < c.distinct)
                            || c.widest_level.saturating_mul(c.depth) < c.distinct))
                    || (!passed && !totals.reachable())
                    || !lookups.seen.cardinality_matches(c.distinct)
                {
                    return Err(self.rejected());
                }
                Some(c)
            }
            CompiledCounts::NotCounted | CompiledCounts::LevelStart(_) if !passed => None,
            _ => return Err(self.rejected()),
        };
        let (cause, path) = match exit.outcome {
            Passed => {
                if matches!(lookups.seen, SeenInput::Reconstruct) {
                    return Err(self.rejected());
                }
                let stats = counts.ok_or_else(|| self.rejected())?;
                let initial = stats.init.ok_or_else(|| self.rejected())?.generated;
                return self.complete(Some(BoundEvidence::Passed {
                    stats,
                    initial,
                    lookups,
                }));
            }
            SafetyViolation { kind, path } => (DispatchCause::Safety(kind), decode(path)?),
            RuntimeReplay { kind, path } => (DispatchCause::Runtime(kind), decode(path)?),
            CompiledOutcome::LivenessViolation { .. } => return Err(self.rejected()),
        };
        let end = DispatchEnd {
            cause,
            path,
            counts,
            diameter: exit.diameter,
        };
        self.complete(Some(BoundEvidence::Witness(Box::new(
            ClaimReplay::dispatcher(end, lookups),
        ))))
    }
}

/// Wire evidence tied to one run and its sealed check set, not yet a search result
pub struct BoundClaim<'run> {
    evidence: BoundEvidence,
    brand: PhantomData<RunIdentity<'run>>,
}

impl<'run, C: RunGrant> ReferenceMachine<'run, Searched, C> {
    /// TLC's finalizers once the search ended at `exit`: the ALIAS on the printed trace, the
    /// counterexample a POSTCONDITION reads and the POSTCONDITIONs, then the check's report
    ///
    /// ```compile_fail,E0382
    /// use warpspec_interp::{SearchedRun, RunGrant, VerifiedSearchExit};
    /// fn twice<'r,C:RunGrant>(run:SearchedRun<'r,C>, exit:VerifiedSearchExit<'r>) {
    ///     let _ = run.finish(exit);
    ///     let _ = run.finish(exit);
    /// }
    /// ```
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
    fn possible_needs_the_search_register_even_without_a_postcondition() {
        use crate::{CompileRequest, CompileTarget, EffectGrant, Options, PostconditionHeld};
        use claim::{BfsExit, ExitClaim, SearchExit};
        use warpspec_abi::search_counts::WorkerStop;
        let dir = std::env::temp_dir().join(format!("claim-possible-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let spec = dir.join("CanReach.tla");
        let cfg = spec.with_extension("cfg");
        std::fs::write(&spec,"---- MODULE CanReach ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nZero == x = 0\n====").unwrap();
        std::fs::write(&cfg, "INIT Init NEXT Next _POSSIBLE Zero").unwrap();
        assert!(matches!(
            startup(
                &spec,
                &cfg,
                RunConfig::recorded(Options::default(), Limits::default()),
                |_| Ok(())
            ),
            Err(Stop::Unsupported(_))
        ));
        for supply in [false, true] {
            let result = startup_in(
                LoadMode::Bfs,
                &spec,
                &cfg,
                RunConfig::recorded(Options::default(), Limits::default()),
                |out| {
                    let StartupOutcome::Ready(ready) = out else {
                        panic!("expected search")
                    };
                    assert!(ready.prove_unused::<Registers>().is_none());
                    let snapshot = ready.snapshot().unwrap().clone();
                    let input = snapshot
                        .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                            EffectGrant::Runtime,
                        )))
                        .unwrap();
                    let bound = ready.bind_input(&input).unwrap();
                    let claim = ExitClaim::new(
                        ready.claim_request(&bound)?,
                        SearchExit::Bfs(BfsExit::Finished(WorkerStop {
                            initial: 1,
                            generated: 2,
                            distinct: 1,
                            queue: 0,
                            diameter: 1,
                        })),
                    )
                    .unwrap();
                    let tree = &input.startup.tree;
                    let registers = if supply {
                        let counts = tree
                            .record(vec![(tree.names().name("Zero"), tree.int(2))])
                            .unwrap();
                        vec![(StartupRegister::Named("s:_possible".into()), counts)]
                    } else {
                        vec![]
                    };
                    let exit = ready.bind_claim(
                        &bound,
                        claim,
                        CompiledRegisters::Supplied(registers),
                        CompiledSeenStates::Unused(ready.prove_unused().unwrap()),
                    )?;
                    let (searched, verified) = ready.accept_claim(exit)?;
                    searched.finish(verified)
                },
            );
            if supply {
                let r = result.unwrap();
                assert_eq!(r.report.verdict, Verdict::Passed);
                let Postconditions::Ran { outcomes } = r.finalized.postconditions else {
                    panic!("expected possible check")
                };
                assert_eq!(outcomes.len(), 1);
                assert_eq!(outcomes[0].held, PostconditionHeld::True);
            } else {
                assert!(matches!(result, Err(Stop::Unsupported(_))));
            }
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn reject_false_compiled_claims() {
        let dir = std::env::temp_dir().join(format!("warpspec-replay-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let spec = dir.join("Replay.tla");
        let cfg = spec.with_extension("cfg");
        std::fs::write(
            &spec,
            "---- MODULE Replay ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x < 2
Show == [n |-> x, picked |-> PickSuccessor(TRUE)]
====",
        )
        .unwrap();
        std::fs::write(&cfg, "INIT Init NEXT Next INVARIANT Inv ALIAS Show").unwrap();
        use crate::{CompileRequest, CompileTarget, EffectGrant};
        use claim::{
            Admission, BfsExit, Candidate, Check, Emission, ExitClaim, Expansion, ExpansionExit,
            ExpansionFault, History, Occurrence, Predicate, SearchExit, SuccessorCheck, Visit,
        };
        use warpspec_abi::check_order::Fate;
        for change in [
            "root",
            "step",
            "index",
            "name",
            "slot",
            "cursor",
            "copy",
            "cardinality",
            "request",
            "deadlock",
            "cause",
            "model",
            "pass",
            "register",
            "seen",
            "duplicate",
            "width",
            "bridge",
            "bad_queue",
            "bad_total",
            "foreign_register",
            "foreign",
            "missing",
            "valid",
        ] {
            let result = startup(
                &spec,
                &cfg,
                RunConfig::recorded(
                    crate::Options::default(),
                    Limits {
                        max_distinct: Some(1),
                        ..Limits::default()
                    },
                ),
                |o| {
                    let StartupOutcome::Ready(ready) = o else {
                        panic!("expected search")
                    };
                    let snapshot = ready.snapshot().unwrap().clone();
                    let input = snapshot
                        .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                            EffectGrant::Denied,
                        )))
                        .unwrap();
                    let bound = ready.bind_input(&input).unwrap();
                    assert!(ready.prove_unused::<SeenStates>().is_none());
                    if matches!(
                        change,
                        "bridge" | "foreign" | "bad_queue" | "bad_total" | "foreign_register"
                    ) {
                        let other = snapshot
                            .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                                EffectGrant::Denied,
                            )))
                            .unwrap();
                        let tree = if change == "foreign" {
                            &other.startup.tree
                        } else {
                            &input.startup.tree
                        };
                        let exit = CompiledSearchExit {
                            counts: CompiledCounts::AtStop(Stats {
                                init: Some(crate::InitCount {
                                    generated: 1,
                                    distinct: 1,
                                }),
                                generated: if change == "bad_total" { 2 } else { 3 },
                                distinct: 3,
                                depth: 3,
                                queue: u64::from(change == "bad_queue"),
                                widest_level: 1,
                                seconds: 0.0,
                            }),
                            diameter: Some(3),
                            outcome: CompiledOutcome::SafetyViolation {
                                kind: CompiledSafetyKind::Invariant { name: "Inv".into() },
                                path: (0..3).map(|x| vec![tree.int(x)]).collect(),
                            },
                            search_prints: vec![],
                            registers: CompiledRegisters::Supplied(
                                if change == "foreign_register" {
                                    vec![(StartupRegister::Index(1), other.startup.tree.int(7))]
                                } else {
                                    vec![]
                                },
                            ),
                            seen_states: CompiledSeenStates::Replay,
                            under_symmetry: None,
                        };
                        let (run, verified) = ready.accept_compiled_exit(&bound, exit)?;
                        let report = run.finish(verified)?.report;
                        assert_eq!((report.stats.generated, report.stats.distinct), (3, 3));
                        assert_eq!(
                            report.trace.unwrap().json["trace"]
                                .as_array()
                                .unwrap()
                                .len(),
                            3
                        );
                        return Ok(report.verdict);
                    }
                    let mut request = ready.claim_request(&bound)?;
                    if change == "request" {
                        request.liveness = !request.liveness;
                    }
                    if change == "deadlock" {
                        request.deadlock = !request.deadlock;
                    }
                    if change == "model" {
                        request.model = "foreign".to_owned().try_into().unwrap();
                    }
                    let candidate = |x| Candidate {
                        state: vec![x],
                        admission: Admission::New,
                    };
                    let history = History {
                        roots: vec![candidate(if change == "root" { 9 } else { 0 })],
                        rows: (0..2)
                            .map(|parent| Expansion {
                                parent,
                                visit: Visit::Dequeue,
                                emissions: vec![Emission {
                                    occurrence: Occurrence {
                                        slot: u32::from(change == "slot"),
                                        cursor: if change == "cursor" { vec![1] } else { vec![] },
                                        copy: u32::from(change == "copy"),
                                    },
                                    candidate: candidate(if change == "step" {
                                        parent + 4
                                    } else {
                                        parent + 1
                                    }),
                                }],
                            })
                            .collect(),
                    };
                    let failure = ExpansionFault::Check(SuccessorCheck::Invariant {
                        which: Check {
                            index: u32::from(change == "index"),
                            name: if change == "name" { "Other" } else { "Inv" }
                                .to_owned()
                                .try_into()
                                .unwrap(),
                        },
                        fate: Fate::Kept,
                        predicate: if change == "cause" {
                            Predicate::Raised {
                                fault: claim::Fault {
                                    site: 0,
                                    raised: warpspec_abi::RaisedKind::Core,
                                },
                            }
                        } else {
                            Predicate::Violated {}
                        },
                    });
                    let outcome = if change == "pass" {
                        BfsExit::Finished(warpspec_abi::search_counts::WorkerStop {
                            initial: 1,
                            generated: 4,
                            distinct: 3,
                            queue: 0,
                            diameter: 3,
                        })
                    } else {
                        BfsExit::ExpansionFailure(ExpansionExit { history, failure })
                    };
                    let claim = ExitClaim::new(request, SearchExit::Bfs(outcome)).unwrap();
                    let tree = &input.startup.tree;
                    let registers = CompiledRegisters::Supplied(if change == "register" {
                        vec![(StartupRegister::Index(1), tree.int(1))]
                    } else {
                        vec![]
                    });
                    let mut seen = vec![vec![tree.int(0)], vec![tree.int(1)], vec![tree.int(2)]];
                    match change {
                        "cardinality" => {
                            seen.pop();
                        }
                        "duplicate" => seen[2] = vec![tree.int(0)],
                        "seen" => seen[2] = vec![tree.int(8)],
                        "width" => seen[2].clear(),
                        _ => {}
                    }
                    let seen = if change == "missing" {
                        CompiledSeenStates::Replay
                    } else {
                        CompiledSeenStates::Supplied(seen)
                    };
                    let exit = ready.bind_claim(&bound, claim, registers, seen)?;
                    let (run, verified) = ready.accept_claim(exit)?;
                    Ok(run.finish(verified)?.report.verdict)
                },
            );
            if matches!(change, "valid" | "bridge") {
                assert_eq!(
                    result.unwrap(),
                    Verdict::Violated {
                        invariant: "Inv".into()
                    }
                );
            } else {
                assert!(
                    matches!(result, Err(Stop::Unsupported(_))),
                    "{change}: {result:?}"
                );
            }
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
}
