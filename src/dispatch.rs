//! Decide which search can run before it can produce any effects
//!
//! A check moves one way through these types, each built only by the step before it:
//!
//! 1. [`plan::preflight`] reads the command line into a [`Plan`]
//! 2. [`Plan::load`] joins it with the spec that loaded, which settles whether the interpreter
//!    may search ([`plan::MayInterpret`]) or an option bars it ([`plan::NeedsCompiled`])
//! 3. [`policy::Policy::of`] joins that with the CPU engine asked for
//! 4. a compiled attempt gives an answer, a [`Fallback`], or the compiler's
//!    [`DeclineReason`](pipeline::DeclineReason)
//! 5. [`policy::Policy::decide`] gives the interpreter the check or stops it. After a decline,
//!    [`policy::Policy::after_decline`] may also have it check the initial states alone
//!
//! Beside them tier 0's probe ([`tier0::Race`]) runs the interpreter with no effects while the
//! check's own machine ([`CheckEffects`]) keeps them. A compiled search makes none either: it
//! proposes what it printed and wrote to registers with its claim, and accepting the claim makes
//! those happen once. An attempt that gives no answer drops them, so whatever answers instead
//! starts from the effects of startup alone
use crate::cache::InputKey;
use crate::{
    engine::{self, Prepared},
    progress, report,
    request::{Backend, Cpu, Mode, Request},
    tlc::tool::UserOutput,
    trap::Places,
};
use std::{num::NonZeroU64, process::ExitCode, sync::Arc};
use warpspec_abi::wire::claim::{ExitClaim, Request as ClaimRequest, Stop as ClaimStop, TrapStage};
use warpspec_gen::pipeline::{
    self, CompileOptions, CompileRequest, CompileTarget, CompiledPackage, EffectGrant,
};
use warpspec_host::HostExit;
use warpspec_interp::{
    self as interp, LiveEffects, PackedModel, ReadyRun, RunConfig, StartupOutcome, Stop,
};
use warpspec_value::canon::MadeStrings;

mod build;
mod effects;
mod gpu_report;
mod places;
mod simulate;
mod warm;
mod withheld;
pub(crate) use effects::CheckEffects;

mod attempt;
mod overflow;
mod plan;
pub(crate) mod policy;
use attempt::execute;
use overflow::{InvariantOverflow, invariant_overflow, stats_at, stats_so_far};
use plan::{CpuOnly, DispatchPlan, MayInterpret, Plan, preflight};
pub(crate) use policy::lower_decline;
use policy::{claim_decline, interpret, interpret_only, name_symmetry, took_over};
use report::{Fallback, FallbackKind, Route};

pub(crate) fn check(r: Request) -> ExitCode {
    let output = report::Output::new(&r);
    check_with_output(r, output)
}

pub(crate) fn check_with_output(mut r: Request, mut output: report::Output) -> ExitCode {
    tier0::one_heap_under_an_address_limit();
    output.show_settings();
    // held for the whole check, so an upgrade waits for it and one that finished first stops it
    // before it reads or writes the cache or runs compiled code
    let pinned = match crate::install::Pinned::acquire() {
        Ok(pinned) => pinned,
        Err(e) => return output.replaced(&e),
    };
    let mut startup_prints = vec![];
    let plan = match preflight(&r) {
        Ok(plan) => plan,
        Err(reason) => {
            let mut stop = reason.stop();
            if let Backend::Gpu { cuda } = r.backend {
                stop = eligibility::mode_without_cpu(cuda, &stop.message(), &mut output);
            }
            return output.stop(stop);
        }
    };
    if let Some(platform) = r.features.gpu_report {
        return gpu_report::run(r, platform, &plan, output);
    }
    if r.features.build_only {
        let (store, keeping) = crate::cache::Store::for_check(&r, &pinned);
        output.keep_in(keeping);
        return build::run(r, &plan, store.as_ref(), output);
    }
    // nothing shares the printer before its search starts
    let user_output = if let Some(tlc) = output.tlc.as_mut().and_then(Arc::get_mut) {
        match tlc.open_user_files() {
            Ok(user) => user,
            Err(code) => return code,
        }
    } else {
        UserOutput::Console
    };
    // live progress writes startup's prints to it during the search
    if matches!(user_output, UserOutput::File(_)) {
        output.report_size_limit();
    }
    let dumps = std::mem::take(&mut r.dumps);
    r.options.coverage = dumps.coverage;
    r.options.command_checks = dumps.command;
    output.diff_trace = dumps.diff_trace;
    if let Some(dump) = dumps.state {
        match report::Staged::new(dump) {
            Ok(staged) => {
                r.options.dump = Some(interp::DumpOption {
                    path: staged.path().to_path_buf(),
                    shown: staged.dump.path.clone(),
                    format: staged.dump.format,
                });
                output.stage(staged);
            }
            Err(e) => {
                return output.stop(Stop::Fault(format!("cannot write the state dump: {e}")));
            }
        }
    }
    r.options.slots = plan.storage.slots.map(NonZeroU64::get);
    r.options.dfid = plan.depth;
    r.options.continue_search = matches!(r.mode, Mode::Continue);
    if r.options.continue_search
        && let Backend::Gpu { cuda } = r.backend
    {
        let stop =
            eligibility::mode_without_cpu(cuda, "--continue requires a CPU search", &mut output);
        return output.stop(stop);
    }
    if plan.depth.is_some() {
        r.options.workers = 1;
    }
    let walk_plan = match &r.mode {
        Mode::Walk(w) => match simulate::plan(w.clone(), &r.options, output.tlc.is_some()) {
            Ok(plan) => Some(plan),
            Err(stop) => return output.stop(stop),
        },
        Mode::Bfs | Mode::Continue | Mode::Dfid(_) => None,
    };
    let effects = match CheckEffects::with_user_output(user_output) {
        Ok(owner) => owner,
        Err(e) => return output.stop(Stop::Fault(format!("the check's effects: {e}"))),
    };
    output = match warm::try_run(&r, &plan, walk_plan.as_ref(), &pinned, output, &effects) {
        warm::WarmRun::Done(code) => return code,
        warm::WarmRun::Fallthrough(output) => *output,
    };
    let (cache, keeping) = crate::cache::Store::for_check(&r, &pinned);
    output.keep_in(keeping);
    if let Some(walk_plan) = walk_plan {
        return simulate::check(
            r,
            walk_plan,
            plan.cpu_only.first().copied(),
            output,
            &effects,
            cache.as_ref(),
        );
    }
    // tier 0's probe, if any, starts before the check's own run loads the spec
    let race = tier0::Race::begin(&r, plan.probes, &effects);
    // the one machine runs startup live, then searches or binds a compiled search's claim and
    // runs the finalizers, all through this owner
    output.reached(report::Stage::Startup);
    let model = eligibility::Modeled {
        compile: r.compile,
        spec: &r.spec,
        libraries: r.options.clone(),
        cache: &r.effects.cache,
    };
    let run = interp::startup(
        &r.spec,
        &r.cfg,
        RunConfig {
            grant: effects.grant(),
            limits: tier0::search_limits(),
            options: r.options,
        },
        |outcome| match outcome {
            StartupOutcome::Settled(done) => {
                if let Err(stop) = r.race_policy.admits(tier0::Alone::Startup) {
                    startup_prints = done.prints.into_values();
                    return Err(stop);
                }
                if let Backend::Gpu { cuda } = r.backend {
                    let found = output.settled_message(&done);
                    startup_prints = done.prints.into_values();
                    Err(eligibility::mode(
                        cuda,
                        &format!("startup settled the check before the GPU search: {found}"),
                        &mut output,
                    ))
                } else {
                    Ok(report::Completion::settled(done))
                }
            }
            StartupOutcome::Ready(ready) => {
                output.reached(report::Stage::Search);
                startup_prints = ready.startup_prints().into_values();
                let plan = match plan.load(&ready) {
                    Ok(plan) => plan,
                    Err(why) => return Ok(report::Completion::declined(why)),
                };
                if let Err(barred) = plan.interpreter() {
                    r.race_policy.admits(tier0::Alone::Compiled(barred))?;
                }
                if plan.graph_budget().is_some() {
                    r.race_policy.admits(tier0::Alone::GraphBudget)?;
                }
                output.graph_budget = plan.graph_budget();
                let mut race = race.beside(ready.source_deps(), plan.probe_answers());
                output.report_progress(&ready);
                let depth = plan.options.depth;
                output.dfid = depth.map(|bound| report::Dfid::new(bound, &ready));
                if !matches!(r.backend, Backend::Gpu { .. }) && depth.is_some() {
                    if ready.has_liveness() {
                        output.hint = Some(report::Hint::SafetyOnly);
                    }
                    ready.admit_dfid()?;
                }
                if let Some(route) = plan.interpreter_route(&ready, output.tlc.is_some()) {
                    r.race_policy.admits(tier0::Alone::Interpreter)?;
                    race.give_up();
                    output.record_fallback(FallbackKind::Routed(route));
                    return interpret_only(ready, plan.interpreter(), &mut output);
                }
                let engines = Engines {
                    cache: cache.as_ref(),
                    effects: &effects,
                    tier0: &mut race,
                    cpu_key: CacheKey::Uncomputed,
                };
                let outcome = if plan.options.storage.checkpoint.active() {
                    let cpu = match r.backend {
                        Backend::Automatic { cpu, .. } | Backend::Cpu(cpu) => cpu,
                        Backend::Gpu { cuda } => {
                            return Err(eligibility::mode(
                                cuda,
                                "checkpoint recovery requires the CPU",
                                &mut output,
                            ));
                        }
                    };
                    execute(ready, cpu, &plan, r.compile, engines, &mut output)
                } else {
                    eligibility::dispatch(ready, r.backend, &plan, &model, engines, &mut output)
                };
                race.finish_compare(outcome, &mut output)
            }
        },
    );
    output.show(run, startup_prints, &effects)
}

/// What a model compiled for the CPU may evaluate: `Print`, `TLCSet` and `TLCGet`, whose effects
/// its claim proposes ([`warpspec_abi::wire::ProposedEffects`])
pub(crate) const COMPILED_EFFECTS: EffectGrant = EffectGrant::Runtime;

/// What every CPU search is compiled for: a verdict
pub(crate) const CPU_REQUEST: CompileRequest =
    CompileRequest::verdict(CompileTarget::Cpu(COMPILED_EFFECTS));

/// How every CPU engine has a model compiled under `options`
pub(crate) fn cpu_plan(options: CompileOptions) -> pipeline::CompilePlan {
    pipeline::CompilePlan {
        options,
        successor_sink: pipeline::SuccessorSink::Streaming,
    }
}

#[path = "device/eligibility.rs"]
pub(crate) mod eligibility;

#[path = "tier0.rs"]
pub(crate) mod tier0;

/// Whether the JIT's pre-compile cache key has already been computed during GPU dispatch
pub(crate) enum CacheKey<'a> {
    /// Not yet computed; `execute` computes it once if needed
    Uncomputed,
    /// Already computed (possibly `None` if sources changed or cache disabled)
    Computed(Option<InputKey<'a>>),
}

/// What the engines of one check share: its code cache, the owner of its effects, tier 0's probe
/// with any compile-time deadline beside it, and any precomputed JIT cache key
pub(crate) struct Engines<'a> {
    pub(crate) cache: Option<&'a crate::cache::Store>,
    pub(crate) effects: &'a CheckEffects,
    pub(crate) tier0: &'a mut tier0::Race,
    pub(crate) cpu_key: CacheKey<'a>,
}

/// Fallback reason when automatic compilation hits an explicit `WARPSPEC_COMPILE_MAX_MS`
/// ceiling while tier 0 is still running
const COMPILE_DEADLINE_REASON: &str = "compilation exceeded the automatic time ceiling";

/// Whether the interpreter must search again before a claim of `model` is bound, where it `may`.
/// Binding interns the names a claim decodes, in an order a finalizer can observe, and the rerun
/// needs the strings as startup left them
fn before_decode(
    ready: &ReadyRun<'_, LiveEffects>,
    model: &dyn PackedModel,
    may: Option<MayInterpret>,
) -> Option<(MayInterpret, Fallback)> {
    let may = may?;
    (model.made_strings() == MadeStrings::Some && ready.has_user_finalizers()).then(|| {
        let why = "finalizers need the search's string order".into();
        (may, Fallback::new(FallbackKind::Unsettled, why))
    })
}

/// The run of a GPU that answered a check, or that was only built
#[derive(Clone)]
pub(crate) struct DeviceRun {
    pub(crate) backend: crate::device::Backend,
    /// The device's name
    pub(crate) name: String,
    pub(crate) work: DeviceWork,
    /// Why NVRTC compiled the model in place of direct PTX, when it did
    pub(crate) instead_of_ptx: Option<String>,
}

#[derive(Clone)]
pub(crate) enum DeviceWork {
    /// A search or walks, with the run's own report of its buffers
    Ran(serde_json::Value),
    /// Kernels that did not run, and where they are
    Built(String),
}

/// An engine that searches on the CPU
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CpuEngine {
    Compiled(Engine),
    Interpreter,
}

impl CpuEngine {
    /// As reports for people name it
    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::Compiled(Engine::Jit) => "Cranelift JIT",
            Self::Compiled(Engine::Rustc) => "rustc runner",
            Self::Interpreter => "interpreter",
        }
    }

    /// As `--cpu-backend` and a JSON report's `cpu_backend` spell it
    pub(crate) fn option(self) -> &'static str {
        match self {
            Self::Compiled(Engine::Jit) => "jit",
            Self::Compiled(Engine::Rustc) => "rustc",
            Self::Interpreter => "interp",
        }
    }
}

#[derive(Clone)]
pub(crate) enum Path {
<<<<<<< HEAD
    Device(DeviceRun),
    Compiled(Engine),
||||||| 3e86a7b80
    Device(crate::device::Backend, String),
    Compiled(Engine),
=======
    Device(crate::device::Backend, String),
    Compiled,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    Interpreter,
    Fallback(report::Fallback),
    /// The interpreter checked the initial states alone, in place of a search the compiler
    /// declined for this reason
    InitialStates(String),
}

impl Path {
    /// Announces the search about to run on this path, whose counts progress reports show. A
    /// device reports its counts only once its search is done, and initial states alone are no
    /// search
    pub(crate) fn search_starts(&self) {
        let (engine, reason) = match self {
            Self::Device(..) | Self::InitialStates(_) => return,
<<<<<<< HEAD
            Self::Compiled(engine) => (CpuEngine::Compiled(*engine), None),
            Self::Interpreter => (CpuEngine::Interpreter, None),
            Self::Fallback(fallback) => (CpuEngine::Interpreter, Some(fallback.why.clone())),
||||||| 3e86a7b80
            Self::Compiled(Engine::Jit) => ("Cranelift JIT", None),
            Self::Compiled(Engine::Rustc) => ("rustc runner", None),
            Self::Interpreter => ("interpreter", None),
            Self::Fallback(fallback) => ("interpreter", Some(fallback.why.clone())),
=======
            Self::Compiled => (engine::SEARCH, None),
            Self::Interpreter => ("interpreter", None),
            Self::Fallback(fallback) => ("interpreter", Some(fallback.why.clone())),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        };
        progress::search_starts(progress::Search {
            engine: engine.name(),
            reason,
        });
    }
}

/// Handles an explicit `WARPSPEC_COMPILE_MAX_MS` deadline during GPU compilation: what the
/// waited-for probe does not settle leaves the GPU for the CPU, whose compilation no deadline
/// bounds once the probe has ended
fn deadline_from_gpu(
    ready: ReadyRun<'_, LiveEffects>,
    backend: eligibility::Platform,
    plan: &DispatchPlan<'_>,
    opts: CompileOptions,
    engines: Engines<'_>,
    output: &mut report::Output,
) -> Result<report::Completion, Stop> {
    match engines.tier0.wait_after_deadline(output) {
        tier0::DeadlineOutcome::Settled(settled) => *settled,
        tier0::DeadlineOutcome::FallbackToInterp(may) => {
            output.decline = Some(eligibility::compile_deadline(backend));
            interpret(ready, may, Some(Fallback::compile_deadline()), output)
        }
        tier0::DeadlineOutcome::RetryCompiled => {
            output.decline = Some(eligibility::compile_deadline(backend));
            execute(ready, Cpu::Auto, plan, opts, engines, output)
        }
    }
}

#[cfg(test)]
mod test_support {
    use std::cell::RefCell;
    use std::sync::Arc;
    use std::sync::atomic::{AtomicUsize, Ordering};

    thread_local! {
        static COMPILE_COUNTER: RefCell<Option<Arc<AtomicUsize>>> = const { RefCell::new(None) };
    }

    pub(super) fn current_counter() -> Option<Arc<AtomicUsize>> {
        COMPILE_COUNTER.with(|c| c.borrow().clone())
    }

    pub(super) fn record(counter: &Option<Arc<AtomicUsize>>) {
        if let Some(c) = counter {
            c.fetch_add(1, Ordering::SeqCst);
        }
    }

    pub(super) fn count_compiles<T>(f: impl FnOnce() -> T) -> (usize, T) {
        let counter = Arc::new(AtomicUsize::new(0));
        let prev = COMPILE_COUNTER.with(|c| c.borrow_mut().replace(Arc::clone(&counter)));
        let out = f();
        COMPILE_COUNTER.with(|c| *c.borrow_mut() = prev);
        (counter.load(Ordering::SeqCst), out)
    }
}

/// Either a freshly compiled package or a validated warm-cached JIT model, sharing the same
/// search, arena installation, claim binding, and finalization path
enum ExecModel {
    Compiled(Box<CompiledPackage>),
    Cached(Box<crate::cache::CachedModel>),
}

impl ExecModel {
    /// What this model says of the places a run of it can have stopped at
    fn places(&self) -> Places<'_> {
        match self {
            Self::Compiled(p) => p.lir().map_or_else(Places::default, |m| Places {
                traps: &m.meta.trap_places,
                sites: &m.meta.sites,
            }),
            Self::Cached(c) => Places {
                traps: &c.trap_places,
                sites: &c.sites,
            },
        }
    }

    fn uses_intern(&self) -> bool {
        match self {
            Self::Compiled(p) => p.layout().uses_intern(),
            Self::Cached(c) => c.layout.uses_intern(),
        }
    }

    fn has_runtime(&self) -> bool {
        match self {
            Self::Compiled(p) => p.lir().is_none_or(|m| m.meta.runtime),
            Self::Cached(c) => c.meta.runtime.is_some(),
        }
    }

    /// Whether the compiled model owns an interned-value arena (`meta.intern.is_some()`),
    /// which forces row 0 of BFS through the ordered trace walk
    fn has_intern_arena(&self) -> bool {
        match self {
            Self::Compiled(p) => p.lir().is_none_or(|m| m.intern.is_some()),
            Self::Cached(c) => c.intern.is_some(),
        }
    }

    fn install_arena(&mut self, bytes: Option<&[u8]>) -> Result<(), String> {
        match self {
            Self::Compiled(p) => p.install_arena(bytes),
            Self::Cached(c) => c.install_arena(bytes),
        }
    }
}

/// Where a check's compiled model came from, with what only that origin has. A cached model
/// keeps the image it was read with, so it can never run another entry's code
enum Source {
    Generated(Box<CompiledPackage>),
    Cached(Box<crate::cache::WarmJit>),
}

impl Source {
    fn model(&self) -> &dyn PackedModel {
        match self {
            Self::Generated(package) => package.as_ref(),
            Self::Cached(warm) => &warm.model,
        }
    }

    fn has_view(&self) -> bool {
        match self {
            Self::Generated(package) => package.lir().is_some_and(|m| m.meta.view),
            Self::Cached(warm) => warm.model.meta.view,
        }
    }
}

/// Prepares a validated warm-cached model and its `.wscode` artifact to run,
/// deferring `pipeline::compile` until a trace walk, overflow diagnostic, or pruned decoder needs
/// the verified LIR module
fn prepare_cached_jit(
    cached: &crate::cache::CachedModel,
    artifact: warpspec_cranelift::wscode::Artifact,
    code: crate::cache::CodeUse,
    request: &ClaimRequest,
    snap: &Arc<interp::StartupSnapshot>,
    compilation: pipeline::CompilePlan,
) -> Result<Prepared, Run> {
    let lazy_snap = snap.clone();
    let expected_digest = cached.module_digest.clone();
    #[cfg(test)]
    let lazy_counter = test_support::current_counter();
    let lazy_module = move || {
        #[cfg(test)]
        test_support::record(&lazy_counter);
        let input = lazy_snap
            .compiler_input(CPU_REQUEST)
            .map_err(|e| e.to_string())?;
        let package = compilation.compile(&input).map_err(|e| format!("{e:?}"))?;
        let module = package
            .lir()
            .cloned()
            .ok_or_else(|| "lazy trace compilation produced a probe module".to_owned())?;
        let digest = warpspec_lir::wire::module_digest(module.module())?;
        if digest != expected_digest {
            return Err("lazy trace compilation produced a different module digest".into());
        }
        Ok(module)
    };
<<<<<<< HEAD
    let jit_inputs = crate::runner::jit::CachedInputs {
        name: cached.name(),
        startup_id: cached.startup().id,
        artifact_id: cached.artifact_id(),
        meta: &cached.meta,
        layout: &cached.layout,
        intern: cached.intern.as_ref(),
        init_stop: cached.init_stop.as_ref(),
        checks_liveness: cached.checks_liveness,
    };
    let jit = JitRun::from_cached(jit_inputs, artifact, request, lazy_module)?;
    Ok(Prepared::Jit(Box::new(jit), Some(code)))
||||||| 3e86a7b80
    let jit_inputs = crate::runner::jit::CachedInputs {
        name: cached.name(),
        startup_id: cached.startup().id,
        artifact_id: cached.artifact_id(),
        meta: &cached.meta,
        layout: &cached.layout,
        intern: cached.intern.as_ref(),
        init_stop: cached.init_stop.as_ref(),
        unkeyed_init: &cached.unkeyed_init,
        checks_liveness: cached.checks_liveness,
    };
    let jit = JitRun::from_cached(jit_inputs, artifact, request, lazy_module)?;
    Ok(Prepared::Jit(Box::new(jit), Some(code)))
=======
    Prepared::cached(cached, artifact, code, request, lazy_module)
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
}

impl PackedModel for ExecModel {
    fn made_strings(&self) -> MadeStrings {
        match self {
            Self::Compiled(p) => p.made_strings(),
            Self::Cached(c) => c.made_strings(),
        }
    }

    fn startup(&self) -> &warpspec_gen::pipeline::types::StartupIdentity {
        match self {
            Self::Compiled(p) => p.startup(),
            Self::Cached(c) => c.startup(),
        }
    }

    fn projection(&self) -> CompileRequest {
        match self {
            Self::Compiled(p) => p.projection(),
            Self::Cached(c) => c.projection(),
        }
    }

    fn artifact_id(&self) -> warpspec_abi::wire::claim::ArtifactId {
        match self {
            Self::Compiled(p) => p.artifact_id(),
            Self::Cached(c) => c.artifact_id(),
        }
    }

    fn matches_slots(&self, claim: &ExitClaim) -> bool {
        match self {
            Self::Compiled(p) => p.matches_slots(claim),
            Self::Cached(c) => c.matches_slots(claim),
        }
    }

    fn words(&self) -> u64 {
        match self {
            Self::Compiled(p) => p.words(),
            Self::Cached(c) => c.words(),
        }
    }

    fn decode(
        &self,
        tree: &warpspec_value::canon::Tree,
        state: &[u64],
    ) -> Result<Vec<warpspec_value::canon::CanonValue>, String> {
        match self {
            Self::Compiled(p) => p.decode(tree, state),
            Self::Cached(c) => c.decode(tree, state),
        }
    }
}

/// Why a compiled runner gave no exit
pub(crate) enum Run {
    /// Refused before any of the model's code ran, which the interpreter may answer instead
    Declined(String),
    /// The runner ran and failed, or gave evidence that cannot be admitted
    Failed(String),
}

/// A compiled image and the cache entry it came from
pub(crate) type CachedImage = (warpspec_cranelift::wscode::Artifact, crate::cache::CodeUse);

/// Where a compiled search finds the trace walks that order a row or rebuild a path
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum TraceWalks {
    /// Compiled when a search first needs them
    OnDemand,
    /// In the cached code image, beside the search itself
    InImage,
}

/// A runner's exit, and where the cached image left the next search's trace walks
<<<<<<< HEAD
struct Ran {
    exit: HostExit,
    traces: TraceWalks,
}

/// `package` made ready for `request` on `engine`, its native code `warm`'s where the caller
/// already read it from the cache, else from the cache entry `keyed` names when there is one,
/// compiled and kept with what `traces` asks for
fn prepare(
    engine: Engine,
    package: &CompiledPackage,
    request: &ClaimRequest,
    warm: Option<CachedImage>,
    keyed: Option<&crate::cache::Keyed<'_>>,
    traces: TraceWalks,
    output: &mut report::Output,
) -> Result<Prepared, Run> {
    let building = Instant::now();
    match engine {
        Engine::Jit => {
            let mut used = None;
            let image = || {
                let (artifact, code) = warm.or_else(|| {
                    let keyed = keyed?;
                    match traces {
                        TraceWalks::InImage => keyed.image_with_traced(),
                        TraceWalks::OnDemand => keyed.image(),
                    }
                })?;
                used = Some(code);
                Some(artifact)
            };
            let jit = JitRun::with_image(package, request, image)?;
            if !used.as_ref().is_some_and(|code| code.hit) {
                output.spent_building(building.elapsed());
            }
            Ok(Prepared::Jit(Box::new(jit), used))
        }
        Engine::Rustc => Ok(Prepared::Rustc(rustc::prepare(package, request)?)),
    }
}

/// The exit of `prepared`'s run on `storage`, decoded and bound to its request, with the
/// rustc runner built under the cache entry `keyed` names when there is one
fn run(
    prepared: Prepared,
    storage: &Storage,
    cache: Option<&crate::cache::Store>,
    keyed: Option<&crate::cache::Keyed<'_>>,
    output: &mut report::Output,
) -> Result<Ran, Run> {
    match prepared {
        Prepared::Jit(jit, used) => {
            output.start(Path::Compiled(Engine::Jit));
            let had_traced = jit.has_traced();
            if !had_traced && cache.is_some_and(crate::cache::Store::keeps_images) && used.is_some()
            {
                jit.capture_traced();
            }
            let drivers = progress::drivers();
            let exit = jit
                .search_with(storage)
                .map_err(|e| Run::Failed(format!("the JIT runner failed: {e}")))?;
            drop(drivers);
            output.spent_building(jit.compiled_on_demand());
            let internal_stop = matches!(
                exit.claim().outcome(),
                SearchExit::Stopped(warpspec_abi::wire::claim::EngineStop {
                    reason: ClaimStop::Internal { .. },
                    ..
                })
            );
            let traces = if had_traced {
                TraceWalks::InImage
            } else if !internal_stop
                && let Some(traced) = jit.take_built_traced()
                && let (Some(store), Some(code)) = (cache, used.as_ref())
                && store.persist_traced(&code.key, traced, keyed.map(crate::cache::Keyed::package))
            {
                TraceWalks::InImage
            } else {
                TraceWalks::OnDemand
            };
            output.cached(used);
            Ok(Ran { exit, traces })
        }
        Prepared::Rustc(source) => {
            output.start(Path::Compiled(Engine::Rustc));
            let ran = |exit| Ran {
                exit,
                traces: TraceWalks::OnDemand,
            };
            let take = progress::active().then_some(progress::runner_line as TakeLine);
            let run = |runner: &rustc::Runner, cwd: &std::path::Path| {
                let exit = runner.run_watched(cwd, storage, take);
                progress::pause();
                exit
            };
            let failed = |e: color_eyre::Report| match e.is::<rustc::NoCargo>() {
                true => Run::NoCargo,
                false => Run::Failed(format!("the rustc runner failed: {e:#}")),
            };
            let cwd = std::env::current_dir().map_err(|e| failed(e.into()))?;
            if let Some(keyed) = keyed.filter(|k| k.keeps_runners()) {
                let building = Instant::now();
                let held = keyed.runner(&source).map_err(failed)?;
                if !held.code.hit {
                    output.spent_building(building.elapsed());
                }
                let exit = run(&held.runner, &cwd).map_err(failed)?;
                output.cached(Some(held.code.clone()));
                return Ok(ran(exit));
            }
            let building = Instant::now();
            let scratch = crate::cache::RunnerDir::build_scratch(cache, &source).map_err(failed)?;
            output.spent_building(building.elapsed());
            run(&scratch.runner, &cwd).map_err(failed).map(ran)
        }
    }
||||||| 3e86a7b80
struct Ran {
    exit: HostExit,
    traces: TraceWalks,
}

/// `package` made ready for `request` on `engine`, its native code `warm`'s where the caller
/// already read it from the cache, else from the cache entry `keyed` names when there is one,
/// compiled and kept with what `traces` asks for
fn prepare(
    engine: Engine,
    package: &CompiledPackage,
    request: &ClaimRequest,
    warm: Option<CachedImage>,
    keyed: Option<&crate::cache::Keyed<'_>>,
    traces: TraceWalks,
    output: &mut report::Output,
) -> Result<Prepared, Run> {
    let building = Instant::now();
    match engine {
        Engine::Jit => {
            let mut used = None;
            let image = || {
                let (artifact, code) = warm.or_else(|| {
                    let keyed = keyed?;
                    match traces {
                        TraceWalks::InImage => keyed.image_with_traced(),
                        TraceWalks::OnDemand => keyed.image(),
                    }
                })?;
                used = Some(code);
                Some(artifact)
            };
            let jit = JitRun::with_image(package, request, image)?;
            if !used.as_ref().is_some_and(|code| code.hit) {
                output.spent_building(building.elapsed());
            }
            Ok(Prepared::Jit(Box::new(jit), used))
        }
        Engine::Rustc => Ok(Prepared::Rustc(rustc::prepare(package, request)?)),
    }
}

/// The exit of `prepared`'s run on `storage`, decoded and bound to its request, with the
/// rustc runner built under the cache entry `keyed` names when there is one
fn run(
    prepared: Prepared,
    storage: &Storage,
    cache: Option<&crate::cache::Store>,
    keyed: Option<&crate::cache::Keyed<'_>>,
    output: &mut report::Output,
) -> Result<Ran, Run> {
    match prepared {
        Prepared::Jit(jit, used) => {
            output.start(Path::Compiled(Engine::Jit));
            let had_traced = jit.has_traced();
            if !had_traced && cache.is_some_and(crate::cache::Store::keeps_images) && used.is_some()
            {
                jit.capture_traced();
            }
            let drivers = progress::drivers();
            let exit = jit
                .search_with(storage)
                .map_err(|e| Run::Failed(format!("the JIT runner failed: {e}")))?;
            drop(drivers);
            let internal_stop = matches!(
                exit.claim().outcome(),
                SearchExit::Stopped(warpspec_abi::wire::claim::EngineStop {
                    reason: ClaimStop::Internal { .. },
                    ..
                })
            );
            let traces = if had_traced {
                TraceWalks::InImage
            } else if !internal_stop
                && let Some(traced) = jit.take_built_traced()
                && let (Some(store), Some(code)) = (cache, used.as_ref())
                && store.persist_traced(&code.key, traced, keyed.map(crate::cache::Keyed::package))
            {
                TraceWalks::InImage
            } else {
                TraceWalks::OnDemand
            };
            output.cached(used);
            Ok(Ran { exit, traces })
        }
        Prepared::Rustc(source) => {
            output.start(Path::Compiled(Engine::Rustc));
            let ran = |exit| Ran {
                exit,
                traces: TraceWalks::OnDemand,
            };
            let take = progress::active().then_some(progress::runner_line as TakeLine);
            let run = |runner: &rustc::Runner, cwd: &std::path::Path| {
                let exit = runner.run_watched(cwd, storage, take);
                progress::pause();
                exit
            };
            let failed = |e: color_eyre::Report| match e.is::<rustc::NoCargo>() {
                true => Run::NoCargo,
                false => Run::Failed(format!("the rustc runner failed: {e:#}")),
            };
            let cwd = std::env::current_dir().map_err(|e| failed(e.into()))?;
            if let Some(keyed) = keyed.filter(|k| k.keeps_runners()) {
                let building = Instant::now();
                let held = keyed.runner(&source).map_err(failed)?;
                if !held.code.hit {
                    output.spent_building(building.elapsed());
                }
                let exit = run(&held.runner, &cwd).map_err(failed)?;
                output.cached(Some(held.code.clone()));
                return Ok(ran(exit));
            }
            let building = Instant::now();
            let scratch = crate::cache::RunnerDir::build_scratch(cache, &source).map_err(failed)?;
            output.spent_building(building.elapsed());
            run(&scratch.runner, &cwd).map_err(failed).map(ran)
        }
    }
=======
pub(crate) struct Ran {
    pub(crate) exit: HostExit,
    pub(crate) traces: TraceWalks,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
}

#[cfg(test)]
mod tests;
