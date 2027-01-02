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

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::marker::PhantomData;
use std::num::NonZeroU64;
use std::path::Path;
use std::sync::{Arc, OnceLock};
use std::time::Instant;
use warpspec_abi::RunRegister;
use warpspec_abi::search_counts::ClosingTotals;
use warpspec_abi::wire::graph::GraphLog;
use warpspec_abi::wire::{PathRows, ProposedEffects, ProposedPrints, claim};
use warpspec_sema::startup::{ModelPurpose, PackedModel};

use warpspec_sema::hir::{Expr, ExprKind, Literal};
use warpspec_sema::overrides::{JavaOverride, OverrideEffect};
use warpspec_syntax::ReadPolicy;
use warpspec_value::canon::{CanonValue, MadeStrings};

use crate::capability::{RunGrant, host_of};
use crate::check::PrintLog;
use crate::check::{
    BoundEvidence, ClaimedOrbits, ClaimedRow, ClaimedRows, DumpedSets, Ending, Finalizing, Found,
    GraphEvidence, GraphWritten, Limits, Lookups, Report, SearchInput, SearchedEffects, SeenInput,
    StateWords, Stop, TraceRequest, UnderSymmetry, Verdict, WireReplay, after_startup, conclude,
    mismatch, settle_result, stop,
};
use crate::config::{AdmittedStack, RunConfig};
use crate::diag::LiveSteps;
use crate::eval::{Machine, Register, Stage};
use crate::finalize::{Finalized, Finalizers, Postconditions, finish_search};

use crate::load::{LoadMode, Options, Program, SourceDeps, load, load_under};
use crate::reach;
use crate::snapshot::{
    CompileDecline, CompilerInput, StartupOutput, StartupRegister, StartupSnapshot,
};
use crate::startup::{Begun, Started, StartupMode, run_startup};
use crate::value::{Cutoff, Dom, Value};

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
    execution: claim::ExecutionId,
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
    walk: Option<crate::WalkPlan>,
    started: Box<Started<'run>>,
    snapshot: Result<Arc<StartupSnapshot>, CompileDecline>,
}

/// The search is done; only the finalizers remain
pub struct Searched;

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
    /// Messages recorded before startup settled the check
    pub messages: crate::CheckMessages,
    pub verdict: Verdict,
    /// What startup printed before it settled
    pub prints: PrintLog,
    /// Why each PROPERTY is checked as it is, as far as startup got
    pub notes: Vec<String>,
    /// The temporal PROPERTIES under a SYMMETRY, where startup listed them
    pub under_symmetry: Option<UnderSymmetry>,
}

impl StartupReport {
    /// The same report without the lines the spec printed, for a caller that shows none of them
    pub fn without_prints(mut self) -> Self {
        self.prints = PrintLog::default();
        self
    }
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

/// How a simulation's behaviors are settled
enum Walks {
    /// By a compiled search's evidence
    Claimed(crate::simulate::Evidence),
    /// By walking them, all or those another search left
    Run(Option<crate::Resume>),
}

/// A finished check with what its finalizers did
#[derive(Debug)]
pub struct FinalReport {
    pub report: Report,
    pub finalized: Finalized,
    /// Walk counts instead of search totals for simulation and generation
    pub simulation: Option<crate::Simulation>,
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
    Supplied(Vec<Vec<CanonValue>>),
    Unused(UnusedProof<'run, SeenStates>),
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
    startup_in(
        |options| load(spec, cfg, options, LoadMode::Finalized),
        None,
        config,
        run,
    )
}

/// [`startup`] for a probe that runs beside the check's own run: it opens only files both can
/// read, and `loaded` gets the sources it loaded
pub(crate) fn startup_beside<C, T>(
    spec: &Path,
    cfg: &Path,
    config: RunConfig<C>,
    loaded: &OnceLock<Arc<SourceDeps>>,
    run: impl for<'run> FnOnce(StartupOutcome<'run, C>) -> Result<T, Stop> + Send,
) -> Result<T, Stop>
where
    C: RunGrant + Send,
    T: Send,
{
    let load = |options: &Options| {
        let policy = ReadPolicy::RereadableOnly;
        let prog = load_under(spec, cfg, options, LoadMode::Finalized, policy)?;
        loaded.get_or_init(|| Arc::clone(&prog.source_deps));
        Ok(prog)
    };
    startup_in(load, None, config, run)
}

/// Start a simulator with its own Init and temporal semantics on the run's machine
pub fn startup_walk<C: RunGrant + Send, T: Send>(
    spec: &Path,
    cfg: &Path,
    config: RunConfig<C>,
    plan: crate::WalkPlan,
    run: impl for<'run> FnOnce(StartupOutcome<'run, C>) -> Result<T, Stop> + Send,
) -> Result<T, Stop> {
    let mode = LoadMode::Simulate {
        seed: Some(plan.options.startup_seed),
    };
    startup_in(
        |options| load(spec, cfg, options, mode),
        Some(plan),
        config,
        run,
    )
}

fn startup_in<C, T>(
    load: impl FnOnce(&Options) -> Result<Program, Stop> + Send,
    walk: Option<crate::WalkPlan>,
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
            let prog = load(&options)?;
            let host = host_of(grant);
            let out = begin(&prog, &host, limits, stack, walk, run)?;
            prog.check_order().map_err(Stop::Unsupported)?;
            Ok(out)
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
    walk: Option<crate::WalkPlan>,
    run: impl FnOnce(StartupOutcome<'run, C>) -> Result<T, Stop>,
) -> Result<T, Stop> {
    let cutoff = Cutoff {
        deadline: Cell::new(limits.max_elapsed.map(|d| Instant::now() + d)),
        cancel: limits.cancel.clone(),
    };
    let m = Machine::with_limits(prog, host.authority(), cutoff, limits.memory, stack);
    let mut notes = prog.notes.clone();
    m.search
        .walk
        .set(walk.as_ref().map(|plan| crate::simulate::WalkContext {
            kind: plan.kind,
            traces: plan.configured_traces,
            depth: plan.options.depth,
            completed: None,
            seconds: None,
        }));
    let mode = match walk {
        Some(_) => StartupMode::RandomWalk,
        None => StartupMode::Search,
    };
    let begun = run_startup(&m, mode, &mut notes);
    let started = match settle_result(&m, &limits, begun)? {
        Begun::Settled {
            verdict,
            under_symmetry,
        } => {
            return run(StartupOutcome::Settled(StartupReport {
                messages: m.output.messages.take(),
                verdict,
                prints: m.output.prints.take(),
                notes,
                under_symmetry,
            }));
        }
        Begun::Searching(started) => started,
    };
    // what TLC computes once at startup is done; the snapshot is what it left
    m.enter_stage(Stage::Search);
    let output = Arc::new(StartupOutput {
        prints: m.output.prints.log().startup().cloned().collect(),
        notes,
    });
    let snapshot = StartupSnapshot::freeze(&m, &started, Arc::clone(&output)).map(Arc::new);
    run(StartupOutcome::Ready(ReferenceMachine {
        identity: RunIdentity::new(),
        m: Box::new(m),
        prog,
        limits,
        output,
        phase: Ready {
            started,
            snapshot,
            walk,
        },
        grant: PhantomData,
    }))
}

impl<'run, P: Phase, C: RunGrant> ReferenceMachine<'run, P, C> {
    /// The run's brand
    pub fn identity(&self) -> &RunIdentity<'run> {
        &self.identity
    }
}

/// What labels the nodes of a DOT graph
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NodeLabels {
    /// The state's variables, or nothing, where the run draws no graph
    Variables,
    /// The cfg's ALIAS, which reads nothing but the state and its level
    OfState,
    /// The cfg's ALIAS, which prints, draws, writes, or reads what only the running search has
    OfSearch,
}

impl<'run, C: RunGrant> ReferenceMachine<'run, Ready<'run>, C> {
    /// Whether each completed behavior must produce a trace file
    pub fn writes_behavior_files(&self) -> bool {
        self.phase
            .walk
            .as_ref()
            .is_some_and(|plan| plan.options.file.is_some())
    }

    /// Bind the active model and every choice of the random walk to the runner request
    pub fn walk_request(
        &self,
        input: &BoundInput<'run, '_>,
        model: &dyn PackedModel,
    ) -> Result<claim::Request, Stop> {
        let plan = self.phase.walk.as_ref().ok_or_else(|| self.rejected())?;
        let mut request = self.packed_request(input, model)?;
        let sim = &plan.options;
        let actions = u32::try_from(self.m.actions.get().expect("startup split").len())
            .map_err(|_| self.rejected())?;
        let w = claim::WalkRequest {
            seed: sim.seed,
            workers: std::num::NonZeroU32::new(sim.workers).ok_or_else(|| self.rejected())?,
            depth: NonZeroU64::new(sim.depth).ok_or_else(|| self.rejected())?,
            requested: NonZeroU64::new(sim.traces).ok_or_else(|| self.rejected())?,
            selected_walk: sim.replay,
            actions,
            refuse_draws: sim.refuse_draws,
            keep_behaviors: sim.file.is_some(),
        };
        request.search = match plan.kind {
            crate::WalkKind::Simulate => claim::Search::Simulate(w),
            crate::WalkKind::Generate => claim::Search::Generate(w),
        };
        Ok(request)
    }

    /// The trace files of `behaviors`, the first `completed` ones a compiled search finished
    fn claimed_files(
        &self,
        input: &BoundInput<'run, '_>,
        model: &dyn PackedModel,
        completed: u64,
        behaviors: &[claim::Path],
    ) -> Result<Vec<crate::HeldWrite>, Stop> {
        let plan = self.phase.walk.as_ref().ok_or_else(|| self.rejected())?;
        let sim = &plan.options;
        let Some(prefix) = &sim.file else {
            return match behaviors {
                [] => Ok(Vec::new()),
                _ => Err(self.rejected()),
            };
        };
        if behaviors.len() as u64 != completed {
            return Err(self.rejected());
        }
        let value = self.decoder(input, model.made_strings());
        let decode = |words: &[u64]| -> Result<Vec<Value>, Stop> {
            let row = model
                .decode(&input.input.startup.tree, words)
                .map_err(|_| self.rejected())?;
            value(&row)
        };
        let actions = self.m.actions.get().expect("startup split");
        behaviors
            .iter()
            .zip(sim.replay.unwrap_or(0)..)
            .map(|(path, id)| {
                let mut states = Vec::with_capacity(path.steps.len() + 1);
                states.push((decode(&path.initial.state)?, None));
                for step in &path.steps {
                    let action = actions
                        .get(step.occurrence.action as usize)
                        .ok_or_else(|| self.rejected())?;
                    states.push((decode(&step.state)?, Some(action.act.name.to_string())));
                }
                sim.behavior_file(&self.m, prefix, id, &states)
                    .map_err(crate::check::stop_without_verdict)
            })
            .collect()
    }

    /// Verify the runner's counts and decoded counterexample on this startup before finalizing.
    /// `behaviors` are those it completed, where the run writes each to a file. Accepting the
    /// claim makes what the walks did, none where the model does nothing, and nothing else
    /// makes it
    pub fn accept_walk(
        self,
        input: &BoundInput<'run, '_>,
        model: &dyn PackedModel,
        init: crate::InitCount,
        claim: claim::ExitClaim,
        done: Option<(CompiledRegisters<'run>, ProposedEffects)>,
        behaviors: &[claim::Path],
    ) -> Result<FinalReport, Stop> {
        if claim.request() != &self.walk_request(input, model)?
            || !model.matches_slots(&claim)
            || self.transcript_needs_interpreter()
        {
            return Err(self.rejected());
        }
        let claim::SearchExit::Simulate(exit) = claim.outcome() else {
            return Err(self.rejected());
        };
        // with every initial state pruned, no behavior starts and only one of them can fail
        let starts = init.distinct > 0 || matches!(exit.end, claim::WalkEnd::Init(_));
        if init.generated == 0 || exit.stats.initial != init.generated || !starts {
            return Err(self.rejected());
        }
        let files = self.claimed_files(input, model, exit.stats.completed_walks, behaviors)?;
        let value = self.decoder(input, model.made_strings());
        let done = match done {
            Some((registers, effects)) => self.decode_effects(registers, effects, false, value)?,
            None => SearchedEffects::default(),
        };
        let evidence = crate::simulate::Evidence::decode(
            exit,
            done,
            (init.distinct, claim.seconds()),
            |words| {
                let row = model
                    .decode(&input.input.startup.tree, words)
                    .map_err(|_| self.rejected())?;
                value(&row)
            },
        )?;
        self.finish_walk(Walks::Claimed(evidence), files)
    }

    /// Walk on the machine that evaluated the assumptions, then apply its finalizers once
    pub fn walk(self) -> Result<FinalReport, Stop> {
        self.finish_walk(Walks::Run(None), Vec::new())
    }

    /// As [`Self::walk`], from the first behavior a compiled search left unsettled.
    /// `behaviors` are those before it, where the run writes each to a file
    pub fn resume_walk(
        self,
        input: &BoundInput<'run, '_>,
        model: &dyn PackedModel,
        resume: crate::Resume,
        behaviors: &[claim::Path],
    ) -> Result<FinalReport, Stop> {
        if self.needs_tlc_runtime() {
            return Err(self.rejected());
        }
        let files = self.claimed_files(input, model, resume.before.completed_walks, behaviors)?;
        self.finish_walk(Walks::Run(Some(resume)), files)
    }

    fn finish_walk(
        self,
        walks: Walks,
        mut files: Vec<crate::HeldWrite>,
    ) -> Result<FinalReport, Stop> {
        let m = &self.m;
        let Some(mut context) = m.search.walk.get() else {
            return Err(self.rejected());
        };
        let plan = self.phase.walk.as_ref().ok_or_else(|| self.rejected())?;
        let sim = &plan.options;
        let found = settle_result(
            m,
            &self.limits,
            match walks {
                Walks::Claimed(evidence) => evidence.verify(m, *self.phase.started, plan),
                Walks::Run(resume) => crate::simulate::search(
                    m,
                    *self.phase.started,
                    sim,
                    context.kind,
                    &mut files,
                    resume,
                ),
            },
        )?;
        context.completed =
            matches!(found.verdict, Verdict::Passed).then_some(found.stats.traces_completed);
        context.seconds = Some(found.stats.seconds as u64);
        m.search.walk.set(Some(context));
        let stats = crate::Stats {
            init: found
                .stats
                .initial
                .map(|(generated, distinct)| crate::InitCount {
                    generated,
                    distinct,
                }),
            seconds: found.stats.seconds,
            ..Default::default()
        };
        let finalized = crate::finalize::finish_walk(m, &found)?;
        let result = Ok((
            (found.verdict, stats, found.trace, None, None, None),
            finalized,
        ));
        let (report, finalized) = conclude(
            m,
            self.prog,
            &self.limits,
            self.output.notes.clone(),
            result,
        )?;
        let simulation = Some(crate::Simulation {
            seed: sim.startup_seed,
            aril: plan.aril,
            traces: sim.traces,
            depth: sim.depth,
            stats: found.stats,
            files,
        });
        Ok(FinalReport {
            report,
            finalized,
            simulation,
        })
    }

    /// Consume this machine to match observations without repeating startup
    pub fn conform(
        self,
        options: &crate::ConformOptions<warpspec_abi::wire::observe::RawLog>,
    ) -> Result<serde_json::Value, crate::ConformStop> {
        crate::conform::run_started(&self.m, *self.phase.started, options, &self.limits)
    }

    /// Whether matching refuses this run's program, checked before any backend matches so a
    /// compiled runner cannot answer what [`Self::conform`] would refuse
    pub fn conform_refusal(&self) -> Result<(), crate::ConformStop> {
        crate::conform::refusal(self.prog)
    }

    /// The prints and notes made before search, even when freezing startup failed
    pub fn startup_output(&self) -> &StartupOutput {
        &self.output
    }

    /// Lines printed on this machine before search, even when a snapshot cannot be exported
    pub fn startup_prints(&self) -> PrintLog {
        self.m.output.prints.log().clone()
    }

    /// The facts startup found for TLC's messages before its search
    pub fn startup_messages(&self) -> crate::CheckMessages {
        self.m.output.messages.borrow().clone()
    }

    /// Whether startup observed run-level CLI settings (`TLCGet("config").worker`, or walk
    /// parameters in simulation mode) outside the spec's options
    pub fn startup_observed_run_config(&self) -> bool {
        self.m.startup.observed_run_config.get()
    }

    /// The exact filesystem dependencies (loaded files and absent-shadow candidates) recorded
    /// by the loader for this run
    pub fn source_deps(&self) -> &Arc<SourceDeps> {
        &self.prog.source_deps
    }

    /// Whether the spec has no state variables. The reference run then checks
    /// Init and any behavior over the empty state, with no compiled state layout.
    pub fn is_stateless(&self) -> bool {
        self.prog.hir.vars.is_empty()
    }

    /// Whether startup split Next into at least one action
    pub fn has_actions(&self) -> bool {
        !self.m.actions.get().expect("startup split").is_empty()
    }

    /// Whether the configured search checks deadlocks
    pub fn checks_deadlock(&self) -> bool {
        self.prog.check_deadlock
    }

    /// Whether the cfg startup read names a VIEW
    pub fn has_view(&self) -> bool {
        self.prog.plan.view.is_some()
    }

    /// What labels the nodes of the DOT graph this run draws
    pub fn node_labels(&self) -> NodeLabels {
        use crate::uses::Uses;
        let Some(alias) = self.prog.node_alias() else {
            return NodeLabels::Variables;
        };
        // a name that stands for no definition labels each node with TLC's error
        let uses = (alias.op()).map_or(Uses::NONE, |op| self.prog.uses.op(op));
        match uses.without(Uses::LEVEL).is_pure() {
            true => NodeLabels::OfState,
            false => NodeLabels::OfSearch,
        }
    }

    /// User checks that can observe names first made during search.
    pub fn has_user_finalizers(&self) -> bool {
        Finalizers::has_user_finalizers(self.prog)
    }

    /// Whether the coverage this run reports counts what TLC's liveness steps expand again,
    /// which takes the whole graph of a compiled search
    pub fn counts_revisits(&self) -> bool {
        let plan = self.phase.started.plan.as_ref();
        self.prog.coverage && plan.is_some_and(|p| p.steps() == LiveSteps::Revisit)
    }

    /// Whether startup selected a temporal graph
    pub fn has_liveness(&self) -> bool {
        self.phase.started.plan.is_some()
    }

    /// Whether a fixed fingerprint table (`--slots`) bounds this run's search
    pub fn bounded_by_slots(&self) -> bool {
        self.phase.started.props.bounded_by_slots()
    }

    /// Whether the continued search needs checks or effects absent from the wire history
    pub fn continue_needs_interpreter(&self) -> bool {
        self.prog.continue_search.is_some()
            && (!self.prog.prop_parts.is_empty()
                // the search reads what the ALIAS of each trace left, which only the
                // interpreter evaluates
                || Finalizers::alias_may_write_registers(self.prog)
                || self.transcript_needs_interpreter())
    }

    /// Whether the search touches anything of TLC's runtime, prints and registers included
    pub fn needs_tlc_runtime(&self) -> bool {
        self.transcript_needs_interpreter() || reach::observes_runtime(&self.m)
    }

    /// Whether TLC's message stream holds events that no compiled claim carries
    ///
    /// A claim carries the prints of its search and where each belongs. It has no temporal
    /// transcript, draws or host reads. Composition itself only needs the JVM property
    /// included in the startup projection.
    pub fn transcript_needs_interpreter(&self) -> bool {
        // a walk's PROPERTIES print nothing as it runs
        (self.phase.walk.is_none() && self.phase.started.plan.is_some())
            || matches!(self.snapshot(), Err(CompileDecline::ActionSplit))
            || reach::observes_host(&self.m)
    }

    /// Whether a walk stops where it depends on a draw of TLC's own
    pub fn refuses_draws(&self) -> bool {
        self.phase
            .walk
            .as_ref()
            .is_some_and(|walk| walk.options.refuse_draws)
    }

    /// How many temporal checks the PROPERTIES need
    pub fn temporal_checks(&self) -> usize {
        (self.phase.started.plan.as_ref()).map_or(0, |plan| plan.checks.len())
    }

    /// Whether the run checks a PROPERTY
    pub fn checks_properties(&self) -> bool {
        let Started { props, plan, .. } = &*self.phase.started;
        plan.is_some() || !props.init_props.is_empty() || !props.action_props.is_empty()
    }

    /// Bind a detached projection only if this machine ran its startup
    pub fn bind_input<'s>(&self, input: &'s CompilerInput<'s>) -> Option<BoundInput<'run, 's>> {
        input.belongs_to(self.startup_output()).then(|| BoundInput {
            execution: claim::ExecutionId::fresh(),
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
    /// before them evaluates ([`Machine::recovery_reads`]), through every operator,
    /// reference and wrapper. A name the cfg gives that defines nothing, or a built-in the
    /// call graph cannot follow, proves nothing
    pub fn prove_unused<K: LookupKind>(&self) -> Option<UnusedProof<'run, K>> {
        let prog = self.prog;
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
        let mut roots = Finalizers::resolved_roots(prog)?;
        roots.extend(self.m.recovery_reads());
        (!reach::roots_reach(prog.hir.ops.defs(), roots, makes)).then_some(proof)
    }

    /// TLC's search from where startup ended, on the run's own machine
    pub fn search(self) -> Result<(SearchedRun<'run, C>, VerifiedSearchExit<'run>), Stop> {
        self.search_with(|_| {})
    }

    /// [`Self::search`], giving `progress` the counts it has accepted as it goes on
    pub fn search_with(
        self,
        progress: impl FnMut(crate::Progress),
    ) -> Result<(SearchedRun<'run, C>, VerifiedSearchExit<'run>), Stop> {
        match self.prog.dfid {
            Some(depth) => {
                self.admit_dfid()?;
                self.complete(SearchInput::Dfid(depth), progress)
            }
            None => self.complete(SearchInput::Full, progress),
        }
    }

    /// Reject DFID requests that cannot run (liveness or invalid depth); colliding VIEWs are
    /// refused only when distinct states actually merge
    pub fn admit_dfid(&self) -> Result<(), Stop> {
        let Some(depth) = self.prog.dfid else {
            return Ok(());
        };
        if self.has_liveness() {
            return Err(Stop::Unsupported(
                "--dfid does not check temporal properties; rerun with --skip-liveness".into(),
            ));
        }
        if depth.get() < 2 {
            return Err(Stop::Unsupported(
                "DFID needs a depth of at least two states".into(),
            ));
        }
        Ok(())
    }

    /// An initial failure, or None when Init passed without expanding a successor.
    pub fn initial_only(
        self,
    ) -> Result<Option<(SearchedRun<'run, C>, VerifiedSearchExit<'run>)>, Stop> {
        self.until_boundary(SearchInput::InitialOnly, |_| {})
    }

    /// Whether initial invariants can read registers written by startup or Init
    pub fn checks_initial_registers(&self) -> bool {
        use crate::uses::Uses;
        let started = &self.phase.started;
        let uses = &self.prog.uses;
        (!self.m.registers.values.borrow().is_empty()
            || uses.expr(started.init).any_of(Uses::WRITES_REGISTERS))
            && started
                .props
                .invariants
                .iter()
                .any(|p| uses.scoped(p.expr, &p.env).any_of(Uses::READS_REGISTERS))
    }

    fn complete(
        self,
        evidence: SearchInput<(BoundEvidence, GraphEvidence)>,
        progress: impl FnMut(crate::Progress),
    ) -> Result<(SearchedRun<'run, C>, VerifiedSearchExit<'run>), Stop> {
        self.until_boundary(evidence, progress)?
            .ok_or_else(|| Stop::Fault("unexpected Init boundary".into()))
    }

    fn until_boundary(
        self,
        evidence: SearchInput<(BoundEvidence, GraphEvidence)>,
        progress: impl FnMut(crate::Progress),
    ) -> Result<Option<(SearchedRun<'run, C>, VerifiedSearchExit<'run>)>, Stop> {
        let prog = self.prog;
        let unused_registers = self.prove_unused::<Registers>();
        let unused_seen = self.prove_unused::<SeenStates>();
        let finalizing = Finalizers::of(prog).map(Finalizing::new);
        let run = |started, finalizing, input| {
            TraceRequest { finalizing, input }.run(
                &self.m,
                prog,
                started,
                self.limits.clone(),
                |_, _| progress,
            )
        };
        let r = match evidence {
            SearchInput::Compiled((
                BoundEvidence::Passed {
                    stats,
                    initial,
                    lookups,
                },
                graph,
            )) => {
                let (coverage, dump) = graph
                    .reports(&self.m)
                    .map_err(|f| after_startup(&self.m, stop(f)))?
                    .ok_or_else(|| Stop::Fault("a passing search that stopped in Init".into()))?;

                lookups
                    .check_pass(&self.m, &self.phase.started.props)
                    .map_err(|f| after_startup(&self.m, stop(f)))?;
                self.m
                    .print_proposed(lookups.done.prints.past_init())
                    .map_err(|f| after_startup(&self.m, stop(f)))?;
                let stats = stats.install(&self.m);
                if let Some(regs) = lookups.done.registers {
                    *self.m.registers.values.borrow_mut() = regs;
                    *self.m.registers.after_init.borrow_mut() = lookups.done.after_init;
                }
                if let SeenInput::Supplied(seen) = lookups.seen {
                    *self.m.seen_states.borrow_mut() = seen;
                }
                Ok(Some((
                    (
                        Verdict::Passed,
                        stats,
                        None,
                        self.phase.started.under_symmetry,
                        coverage,
                        dump,
                    ),
                    finalizing.map(|_| Ending::NoTrace { initial }),
                )))
            }
            SearchInput::Compiled((BoundEvidence::Witness(w), graph)) => {
                w.confirm_prints(&self.m);
                let answer = run(*self.phase.started, finalizing, SearchInput::Compiled(w));
                // the recovery of a failure writes to the dump after the search
                let logged = graph.reports(&self.m).map_err(stop);
                answer.and_then(|answer| {
                    let logged = logged?;
                    Ok(answer.map(
                        |((verdict, stats, trace, symmetry, coverage, dump), ending)| {
                            let (coverage, dump) = logged.unwrap_or((coverage, dump));
                            ((verdict, stats, trace, symmetry, coverage, dump), ending)
                        },
                    ))
                })
            }
            // only TLC's graph of orbits tells where its search meets an error on a merged state,
            // or stops before it, and what it expands again. No compiled search records one
            SearchInput::Compiled((BoundEvidence::Searched { dispatch, claimed }, _)) => {
                run(*self.phase.started, finalizing, SearchInput::Full).and_then(|answer| {
                    answer
                        .map(|(mut found, ending)| {
                            if !claimed.confirmed(&found.0, &found.1) {
                                return Err(stop(mismatch()));
                            }
                            found.1.dispatch = dispatch;
                            Ok((found, ending))
                        })
                        .transpose()
                })
            }
            SearchInput::Dfid(depth) => {
                run(*self.phase.started, finalizing, SearchInput::Dfid(depth))
            }
            SearchInput::Full => run(*self.phase.started, finalizing, SearchInput::Full),
            SearchInput::InitialOnly => {
                run(*self.phase.started, finalizing, SearchInput::InitialOnly)
            }
        };
        let Some((mut found, ending)) = settle_result(&self.m, &self.limits, r)? else {
            if self.m.expired() {
                return Err(after_startup(&self.m, Stop::Limit(self.limits.passed())));
            }
            return Ok(None);
        };
        if let (_, _, _, _, Some(coverage), _) = &mut found {
            coverage.add(&self.m.output.regenerated);
        }
        let registers = match unused_registers {
            Some(proof) => Requirement::Unused(proof),
            None => Requirement::Supplied(RunRegisters {
                brand: PhantomData,
                registers: self.m.registers.values.take(),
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
            output: self.output,
            phase: Searched,
            grant: PhantomData,
        };
        Ok(Some((searched, exit)))
    }

    fn rejected(&self) -> Stop {
        after_startup(
            &self.m,
            Stop::Fault("compiled search lacks matching run evidence".into()),
        )
    }

    /// The request for this run's immutable verdict projection. Each variable occupies
    /// one word: a sign-extended TLC integer, or a high half of 1 (Boolean), 2 (string)
    /// or 3 (model value) and a low half of 0/1 or the startup name rank respectively.
    pub fn claim_request(&self, input: &BoundInput<'run, '_>) -> Result<claim::Request, Stop> {
        self.request_with(input, None)
    }

    /// Select the verified decoder and width from this startup's compiled package
    pub fn packed_request(
        &self,
        input: &BoundInput<'run, '_>,
        model: &dyn PackedModel,
    ) -> Result<claim::Request, Stop> {
        self.request_with(input, Some(model))
    }

    /// Configured TLC `-maxSetSize` bound for this run
    pub fn max_set_size(&self) -> u64 {
        self.prog.max_set_size
    }

    fn request_with(
        &self,
        input: &BoundInput<'run, '_>,
        model: Option<&dyn PackedModel>,
    ) -> Result<claim::Request, Stop> {
        let identity = input.input.identity;
        let (words, encoding) = match model {
            Some(m) if m.startup() == identity && m.projection() == input.input.request => (
                m.words(),
                claim::Encoding::Packed {
                    artifact: m.artifact_id(),
                },
            ),
            Some(_) => return Err(self.rejected()),
            None => (self.prog.hir.vars.len() as u64, claim::Encoding::Scalar),
        };
        if input.input.request.purpose() != ModelPurpose::VerdictReady {
            return Err(self.rejected());
        }
        Ok(claim::Request {
            startup: identity.id,
            execution: input.execution,
            encoding,
            model: identity
                .name
                .clone()
                .try_into()
                .map_err(|_| self.rejected())?,
            words: NonZeroU64::new(words).ok_or_else(|| self.rejected())?,
            deadlock: self.prog.check_deadlock,
            liveness: (self.phase.started.plan.as_ref()).is_some_and(|plan| !plan.is_vacuous()),
            seen_states: self.prove_unused::<SeenStates>().is_none(),
            search: if let Some(depth) = self.prog.dfid {
                claim::Search::Dfid {
                    bound: depth.into(),
                    max_set_size: NonZeroU64::new(self.prog.max_set_size)
                        .ok_or_else(|| self.rejected())?,
                }
            } else if self.prog.continue_search.is_some() {
                claim::Search::Continue
            } else {
                claim::Search::Bfs
            },
        })
    }

    /// Bind the wire evidence, a word per variable ([`Self::claim_request`]), to the active
    /// checks before consuming the machine
    pub fn bind_claim(
        &self,
        input: &BoundInput<'run, '_>,
        claim: claim::ExitClaim,
        registers: CompiledRegisters<'run>,
        seen: CompiledSeenStates<'run>,
    ) -> Result<BoundClaim<'run>, Stop> {
        let effects = ProposedEffects::default();
        self.bind_claim_with(input, claim, registers, seen, effects, None)
    }

    /// Bind packed evidence using the same package that supplied the execution contract.
    /// Accepting the claim makes `effects`, and nothing else does
    pub fn bind_packed_claim(
        &self,
        input: &BoundInput<'run, '_>,
        model: &dyn PackedModel,
        claim: claim::ExitClaim,
        registers: CompiledRegisters<'run>,
        seen: CompiledSeenStates<'run>,
        effects: ProposedEffects,
    ) -> Result<BoundClaim<'run>, Stop> {
        self.bind_claim_with(input, claim, registers, seen, effects, Some(model))
    }

    fn bind_claim_with(
        &self,
        input: &BoundInput<'run, '_>,
        claim: claim::ExitClaim,
        registers: CompiledRegisters<'run>,
        seen: CompiledSeenStates<'run>,
        effects: ProposedEffects,
        packed: Option<&dyn PackedModel>,
    ) -> Result<BoundClaim<'run>, Stop> {
        let expected = self.request_with(input, packed)?;
        let matched = crate::check::MatchedClaim::admit(&expected, packed, claim)
            .ok_or_else(|| self.rejected())?;
        let claim = matched.claim();
        let made_strings = packed.map_or(MadeStrings::None, PackedModel::made_strings);
        let covers = !self.phase.started.perms.is_empty() && self.counts_revisits();
        if let Some(claimed) =
            ClaimedOrbits::of(claim, covers).map_err(|f| after_startup(&self.m, stop(f)))?
        {
            return Ok(BoundClaim {
                made_strings,
                evidence: BoundEvidence::Searched {
                    dispatch: claim.dispatch(),
                    claimed,
                },
                graph: GraphEvidence::Repeated,
                brand: PhantomData,
            });
        }
        let value = self.decoder(input, made_strings);
        let lookups =
            self.decode_lookups(registers, seen, effects, self.counts_witness(claim), value)?;
        let states = match packed {
            Some(decode) => {
                let vars = self.prog.hir.vars.len();
                let mut table = HashMap::new();
                for state in
                    WireReplay::claim_states(claim).map_err(|f| after_startup(&self.m, stop(f)))?
                {
                    let row = decode
                        .decode(&input.input.startup.tree, &state)
                        .map_err(|_| self.rejected())?;
                    if row.len() != vars {
                        return Err(self.rejected());
                    }
                    let row = value(&row)?;
                    table.insert(state, row);
                }
                StateWords::Packed(table)
            }
            None if matches!(
                claim.outcome(),
                claim::SearchExit::Bfs(claim::BfsExit::Finished { .. })
            ) =>
            {
                StateWords::Scalar(Vec::new())
            }
            None => StateWords::Scalar(
                input
                    .input
                    .names
                    .iter()
                    .map(|name| self.prog.interner.get(name).ok_or_else(|| self.rejected()))
                    .collect::<Result<_, _>>()?,
            ),
        };
        let graph = GraphEvidence::of(claim).map_err(|f| after_startup(&self.m, stop(f)))?;
        let evidence = WireReplay::bind(matched, states, lookups)
            .map_err(|f| after_startup(&self.m, stop(f)))?;
        Ok(BoundClaim {
            made_strings,
            evidence,
            graph,
            brand: PhantomData,
        })
    }

    /// Writes the coverage and the state dump this run asks for from the `log` of the search
    /// that `exit` claims, with the package that bound it, and shows the sets of a state as
    /// `sets` says
    pub fn record_graph(
        &self,
        input: &BoundInput<'run, '_>,
        model: &dyn PackedModel,
        exit: &mut BoundClaim<'run>,
        log: &GraphLog,
        sets: DumpedSets,
    ) -> Result<GraphWritten, Stop> {
        let vars = self.prog.hir.vars.len();
        let value = self.decoder(input, exit.made_strings);
        // the writer fails with its own faults. A state that does not decode stops the run as it
        // does where a claim carries it
        let undecoded = RefCell::new(None);
        let described = Cell::new(false);
        let decode = |words: &[u64]| {
            let row = model
                .decode(&input.input.startup.tree, words)
                .map_err(|_| self.rejected())
                .and_then(|row| value(&row))
                .and_then(|row| {
                    (row.len() == vars)
                        .then_some(row)
                        .ok_or_else(|| self.rejected())
                });
            let row = row.map_err(|stop| {
                *undecoded.borrow_mut() = Some(stop);
                crate::error::Fault::Internal("a logged state does not decode".into())
            })?;
            if sets == DumpedSets::AsTlc && row.iter().any(warpspec_tlc_value::may_print_described)
            {
                described.set(true);
                return Err(crate::error::Fault::Internal(
                    "a logged state has a set TLC may print otherwise".into(),
                ));
            }
            Ok(row)
        };
        let words = usize::try_from(model.words()).map_err(|_| self.rejected())?;
        let started = &self.phase.started;
        match exit.graph.write(&self.m, started, log, words, decode) {
            Ok(()) => Ok(GraphWritten::Yes),
            Err(_) if described.get() => Ok(GraphWritten::SetNotation),
            Err(f) => Err(undecoded
                .take()
                .unwrap_or_else(|| after_startup(&self.m, stop(f)))),
        }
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
        if exit.made_strings == MadeStrings::Some {
            self.prog.check_order().map_err(Stop::Unsupported)?;
        }
        self.complete(SearchInput::Compiled((exit.evidence, exit.graph)), |_| {})
    }

    /// Ends the run where a compiled search paused, having proposed `prints`: no verdict follows,
    /// and the lines happen now. Everything the run printed, startup's lines first
    pub fn pause(self, prints: ProposedPrints) -> Result<PrintLog, Stop> {
        if !prints.is_empty() && !crate::par::search_uses_impure(&self.m) {
            return Err(self.rejected());
        }
        self.m
            .print_proposed(prints.past_init())
            .map_err(|f| after_startup(&self.m, stop(f)))?;
        Ok(self.startup_prints())
    }

    /// The stop of a check whose compiled search filled its table, having proposed `prints`, which
    /// happen now
    pub fn full_table(self, prints: ProposedPrints) -> Stop {
        if !prints.is_empty() && !crate::par::search_uses_impure(&self.m) {
            return self.rejected();
        }
        match self.m.print_proposed(prints) {
            Ok(()) => Stop::TableFull(self.m.output.prints.take()),
            Err(f) => after_startup(&self.m, stop(f)),
        }
    }

    /// Reads the values of a state, or any others, a compiled search stored
    fn decoder(
        &self,
        input: &BoundInput<'run, '_>,
        made_strings: MadeStrings,
    ) -> impl Fn(&[CanonValue]) -> Result<Vec<Value>, Stop> + Copy {
        let names = input.input.startup.tree.names();
        let store = names.id();
        let interner = &self.prog.interner;
        if made_strings == MadeStrings::Some {
            interner.unknown_order("the compiled search did not record TLC's string order".into());
        }
        move |values| {
            if values.iter().any(|v| v.store() != store) {
                return Err(self.rejected());
            }
            if let Err(why) = names.made_strings() {
                return Err(match made_strings {
                    MadeStrings::None => Stop::Fault(why.to_string()),
                    MadeStrings::Some => Stop::Unsupported(why.to_string()),
                });
            }
            // the ALIAS that labels a graph's nodes may name a string between two states
            let prefix = interner.ranked();
            let mut decoded = Vec::with_capacity(values.len());
            for v in values {
                match Value::from_canon(v, interner, self.m.budget()) {
                    Ok(value) => decoded.push(value),
                    Err(f) => return Err(after_startup(&self.m, stop(f))),
                }
            }
            if made_strings == MadeStrings::None && interner.ranked() != prefix {
                return Err(Stop::Fault(
                    "decoded a new name without search string evidence".into(),
                ));
            }
            interner.check_order().map_err(Stop::Unsupported)?;
            Ok(decoded)
        }
    }

    /// Whether the claimed search counted a `_POSSIBLE` predicate for certain. Each is asked
    /// after every constraint of its kind, so a kept state proves it was: any kept state for a
    /// state predicate, and a kept successor for an action
    fn counts_witness(&self, claim: &claim::ExitClaim) -> bool {
        let (roots, _) = claim.history_widths();
        let kept = match claim.unverified_totals() {
            ClosingTotals::Bfs(t) => t.distinct,
            ClosingTotals::Dfid(_) | ClosingTotals::Unavailable => return true,
        };
        let written = &self.prog.written_constraints;
        (written.state.tracks() && kept > 0) || (written.action.tracks() && kept > roots)
    }

    fn decode_lookups(
        &self,
        registers: CompiledRegisters<'run>,
        seen: CompiledSeenStates<'run>,
        effects: ProposedEffects,
        counts_witness: bool,
        values: impl Fn(&[CanonValue]) -> Result<Vec<Value>, Stop> + Copy,
    ) -> Result<Lookups, Stop> {
        let done = self.decode_effects(registers, effects, counts_witness, values)?;
        if !matches!(seen, CompiledSeenStates::Unused(_))
            && (self.prog.plan.view.is_some() || self.prog.plan.symmetry.is_some())
        {
            return Err(self.rejected());
        }
        let seen = match seen {
            CompiledSeenStates::Unused(_) => SeenInput::Unused,
            CompiledSeenStates::Supplied(states) => {
                let mut decoded = RunSeenStates {
                    brand: PhantomData,
                    states: HashSet::with_capacity(states.len()),
                };
                for row in states {
                    if row.len() != self.prog.hir.vars.len()
                        || !decoded.states.insert(values(&row)?)
                    {
                        return Err(self.rejected());
                    }
                }
                SeenInput::Supplied(decoded.states)
            }
        };
        Ok(Lookups { done, seen })
    }

    /// What a compiled search printed and set, over the registers startup left. `counts_witness`
    /// says that it counted a `_POSSIBLE` predicate
    fn decode_effects(
        &self,
        registers: CompiledRegisters<'run>,
        effects: ProposedEffects,
        counts_witness: bool,
        values: impl Fn(&[CanonValue]) -> Result<Vec<Value>, Stop> + Copy,
    ) -> Result<SearchedEffects, Stop> {
        let ProposedEffects {
            registers: written,
            after_init,
            prints,
            rows,
        } = effects;
        let registers = match registers {
            CompiledRegisters::Unused(_) => None,
            CompiledRegisters::Supplied(entries) => {
                let (keys, stored): (Vec<_>, Vec<_>) = entries.into_iter().unzip();
                let mut map = HashMap::new();
                for (k, mut decoded) in keys.into_iter().zip(values(&stored)?) {
                    let raw = match k {
                        StartupRegister::Index(i) => Value::Int(i),
                        StartupRegister::Named(n) => {
                            Value::Str(self.prog.interner.get(&n).ok_or_else(|| self.rejected())?)
                        }
                    };
                    let key = Register::of(&raw).ok_or_else(|| self.rejected())?;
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
        // the registers the search wrote, over those startup set
        let over = |startup: &HashMap<Register, Value>, written: Vec<(i64, i64)>| {
            let mut all = startup.clone();
            let mut counts = Vec::new();
            for (key, v) in written {
                match RunRegister::of(key).ok_or_else(|| self.rejected())? {
                    RunRegister::Index(i) => {
                        all.insert(Register::Index(i64::from(i)), Value::Int(v));
                    }
                    RunRegister::Witnesses(place) => counts.push((place, v)),
                }
            }
            if let Some(counts) = self.witness_counts(counts)? {
                all.insert(self.possible_register(), counts);
            }
            Ok::<_, Stop>(all)
        };
        let startup = self.m.registers.values.borrow().clone();
        let rows = match rows {
            PathRows::Unsaid => ClaimedRows::Unsaid,
            PathRows::Alike => ClaimedRows::Alike,
            PathRows::Each(rows) => ClaimedRows::Each(
                rows.into_iter()
                    .map(|row| {
                        Ok(ClaimedRow {
                            registers: over(&startup, row.registers)?,
                            earlier: row.earlier,
                        })
                    })
                    .collect::<Result<_, Stop>>()?,
            ),
        };
        let after_init = after_init
            .map(|written| over(&startup, written))
            .transpose()?;
        let registers = registers
            .map(|startup| over(&startup, written))
            .transpose()?;
        let impure = crate::par::search_uses_impure(&self.m);
        if !impure && !prints.is_empty() {
            return Err(self.rejected());
        }
        if let Some(regs) = &registers {
            if !impure && *regs != *self.m.registers.values.borrow() {
                return Err(self.rejected());
            }
            // the first predicate counted writes the register, so a search that stopped before
            // it leaves none
            if self.prog.possible && counts_witness && !regs.contains_key(&self.possible_register())
            {
                return Err(self.rejected());
            }
        }
        Ok(SearchedEffects {
            registers,
            after_init,
            prints,
            rows,
        })
    }

    fn possible_register(&self) -> Register {
        Register::Named(self.prog.interner.atom(crate::check::POSSIBLE_REGISTER))
    }

    /// What `_Possible!_Track` leaves in its register once it counted `counts`, each by its
    /// predicate's place in the cfg, none where it counted nothing
    fn witness_counts(&self, counts: Vec<(u32, i64)>) -> Result<Option<Value>, Stop> {
        if counts.is_empty() {
            return Ok(None);
        }
        let preds = self.prog.possible_checks.as_ref().map(|p| &p.preds);
        let entries = counts
            .into_iter()
            .map(|(place, n)| {
                let pred = preds.and_then(|preds| preds.get(usize::try_from(place).ok()?));
                match pred.map(|p| &p.literal.kind) {
                    Some(ExprKind::Lit(Literal::Str(name))) if n >= 0 => {
                        Ok((Value::Str(self.prog.atom(*name).clone()), Value::Int(n)))
                    }
                    Some(_) | None => Err(self.rejected()),
                }
            })
            .collect::<Result<Vec<_>, _>>()?;
        Value::fun(entries, Dom::Listed, self.m.budget())
            .map(Some)
            .map_err(stop)
    }
}

/// Wire evidence tied to one run and its sealed check set, not yet a search result
pub struct BoundClaim<'run> {
    made_strings: MadeStrings,
    evidence: BoundEvidence,
    graph: GraphEvidence,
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
            *self.m.registers.values.borrow_mut() = r.registers;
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
        Ok(FinalReport {
            report,
            finalized,
            simulation: None,
        })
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
        let Begun::Searching(started) = run_startup(&m, StartupMode::Search, &mut notes).unwrap()
        else {
            panic!("expected a search");
        };
        m.enter_stage(Stage::Search);
        let output = Arc::new(StartupOutput {
            prints: m.output.prints.log().startup().cloned().collect(),
            notes,
        });
        // sample the Java stream's copy, never the stream on the machine
        let position = || {
            let mut stream = m.random.enumerable.get();
            (m.rng_state(), stream.index(1 << 30), stream.index(1 << 30))
        };
        let before = position();
        let snap = StartupSnapshot::freeze(&m, &started, output.clone()).unwrap();
        let request = CompileRequest::probe(ProbePlatform::Cpu);
        assert!(snap.compiler_input(request).is_ok());
        assert_eq!(position(), before);

        m.tlc_cache.values.borrow_mut().insert(
            crate::eval::CacheKey::Closure(started.init.id(), Value::Int(1)),
            Value::Int(2),
        );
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
        // the machine's own search counts the witness in the register the check reads
        let searched = startup(
            &spec,
            &cfg,
            RunConfig::recorded(Options::default(), Limits::default()),
            |out| {
                let StartupOutcome::Ready(ready) = out else {
                    panic!("expected search")
                };
                let (run, exit) = ready.search()?;
                run.finish(exit)
            },
        )
        .unwrap();
        assert_eq!(searched.report.verdict, Verdict::Passed);
        let Postconditions::Ran { outcomes } = searched.finalized.postconditions else {
            panic!("expected possible check")
        };
        assert_eq!(outcomes.len(), 1);
        assert_eq!(outcomes[0].held, PostconditionHeld::True);
        for supply in [false, true] {
            let result = startup(
                &spec,
                &cfg,
                RunConfig::recorded(Options::default(), Limits::default()),
                |out| {
                    let StartupOutcome::Ready(ready) = out else {
                        panic!("expected search")
                    };
                    assert!(ready.has_user_finalizers());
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
                        SearchExit::Bfs(BfsExit::Finished {
                            totals: WorkerStop {
                                initial: 1,
                                generated: 2,
                                distinct: 1,
                                queue: 0,
                                diameter: 1,
                            },
                            roots: 1,
                        }),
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
                assert!(matches!(result, Err(Stop::Fault(_))));
            }
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn continued_replay_requires_every_violation_in_order() {
        use crate::{CompileRequest, CompileTarget, EffectGrant, Options};
        use claim::{
            Admission, Candidate, Check, ContinueExit, Event, ExitClaim, Expansion, ExpansionExit,
            ExpansionFault, FatalEvent, FinishedCounts, History, InitialCheck, Predicate,
            SearchExit, Visit,
        };
        use warpspec_abi::check_order::Fate;
        let dir = std::env::temp_dir().join(format!("warpspec-continued-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let spec = dir.join("Replay.tla");
        let cfg = spec.with_extension("cfg");
        std::fs::write(&spec,"---- MODULE Replay ----\nVARIABLE x\nInit == x = 0\nNext == x = 1 /\\ x' = 0\nInv == x # 0\n====").unwrap();
        std::fs::write(&cfg, "INIT Init NEXT Next INVARIANT Inv").unwrap();
        for deadlock in [false, true] {
            for name in [Some("Inv"), Some("Wrong"), None] {
                let options = Options {
                    continue_search: true,
                    no_deadlock: !deadlock,
                    ..Options::default()
                };
                let result = startup(
                    &spec,
                    &cfg,
                    RunConfig::recorded(options, Limits::default()),
                    |out| {
                        let StartupOutcome::Ready(ready) = out else {
                            panic!("expected search")
                        };
                        let snapshot = ready.snapshot().unwrap().clone();
                        let input = snapshot
                            .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                                EffectGrant::Denied,
                            )))
                            .unwrap();
                        let bound = ready.bind_input(&input).unwrap();
                        let history = History {
                            roots: vec![Candidate {
                                state: vec![0],
                                admission: Admission::New,
                            }],
                            rows: vec![Expansion {
                                intermediates: 0,
                                parent: 0,
                                visit: Visit::Dequeue,
                                emissions: vec![],
                            }],
                        };
                        let violations = name
                            .into_iter()
                            .map(|n| Event::Initial {
                                ordinal: 0,
                                failure: InitialCheck::Invariant {
                                    which: Check {
                                        index: 0,
                                        name: n.to_owned().try_into().unwrap(),
                                    },
                                    fate: Fate::Kept,
                                    predicate: Predicate::Violated {},
                                },
                            })
                            .collect();
                        let exit = if deadlock {
                            ContinueExit::Interrupted {
                                earlier: violations,
                                terminal: Box::new(FatalEvent::Expansion(ExpansionExit {
                                    history,
                                    failure: ExpansionFault::Deadlock,
                                    step: None,
                                })),
                            }
                        } else {
                            ContinueExit::Finished {
                                violations,
                                counts: FinishedCounts::Recorded(history),
                            }
                        };
                        let claim = ExitClaim::new(
                            ready.claim_request(&bound)?,
                            SearchExit::Continue(exit),
                        )
                        .unwrap();
                        let exit = ready.bind_claim(
                            &bound,
                            claim,
                            CompiledRegisters::Unused(ready.prove_unused().unwrap()),
                            CompiledSeenStates::Unused(ready.prove_unused().unwrap()),
                        )?;
                        let (run, verified) = ready.accept_claim(exit)?;
                        Ok(run.finish(verified)?.report.verdict)
                    },
                );
                if name == Some("Inv") {
                    let Verdict::Continued(items) = result.unwrap() else {
                        panic!("missing violations")
                    };
                    assert_eq!(items.len(), 1 + usize::from(deadlock));
                    assert_eq!(items[0].kind, crate::ContinueKind::Invariant("Inv".into()));
                } else {
                    assert!(matches!(result, Err(Stop::Fault(_))), "{result:?}");
                }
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
            "foreign_register",
            "foreign",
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
                                intermediates: 0,
                                parent,
                                visit: Visit::Dequeue,
                                emissions: vec![Emission {
                                    occurrence: Occurrence {
                                        action: u32::from(change == "slot"),
                                        emission: u64::from(change == "cursor"),
                                        slot: 0,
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
                        BfsExit::Finished {
                            totals: warpspec_abi::search_counts::WorkerStop {
                                initial: 1,
                                generated: 4,
                                distinct: 3,
                                queue: 0,
                                diameter: 3,
                            },
                            roots: 1,
                        }
                    } else {
                        BfsExit::ExpansionFailure(ExpansionExit {
                            history,
                            failure,
                            step: None,
                        })
                    };
                    let claim = ExitClaim::new(request, SearchExit::Bfs(outcome))
                        .map_err(|e| Stop::Fault(e.to_string()))?;
                    let tree = &input.startup.tree;
                    // a second projection's values live in a store of their own
                    let other = snapshot
                        .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                            EffectGrant::Denied,
                        )))
                        .unwrap();
                    let registers = CompiledRegisters::Supplied(match change {
                        "register" => vec![(StartupRegister::Index(1), tree.int(1))],
                        "foreign_register" => {
                            vec![(StartupRegister::Index(1), other.startup.tree.int(7))]
                        }
                        _ => vec![],
                    });
                    let mut seen = vec![vec![tree.int(0)], vec![tree.int(1)], vec![tree.int(2)]];
                    match change {
                        "cardinality" => {
                            seen.pop();
                        }
                        "duplicate" => seen[2] = vec![tree.int(0)],
                        "seen" => seen[2] = vec![tree.int(8)],
                        "width" => seen[2].clear(),
                        "foreign" => seen[0] = vec![other.startup.tree.int(0)],
                        _ => {}
                    }
                    let exit = ready.bind_claim(
                        &bound,
                        claim,
                        registers,
                        CompiledSeenStates::Supplied(seen),
                    )?;
                    let (run, verified) = ready.accept_claim(exit)?;
                    Ok(run.finish(verified)?.report.verdict)
                },
            );
            if change == "valid" {
                assert_eq!(
                    result.unwrap(),
                    Verdict::Violated {
                        invariant: "Inv".into()
                    }
                );
            } else {
                assert!(
                    matches!(result, Err(Stop::Fault(_))),
                    "{change}: {result:?}"
                );
            }
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
}
