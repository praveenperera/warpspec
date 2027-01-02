//! The Cranelift JIT runner: a verified CPU verdict package compiled in this process and searched
//! by the host's drivers ([`super::native`]), so checking it runs no rustc
//!
//! [`JitRun::new`] admits a package and a claim request before compiling anything: only a
//! verdict package compiled for the CPU, whose states the host's drivers take and the request
//! admits. It then compiles the package's verified module with `warpspec-cranelift`: the search's
//! entry points ([`CompiledModel`]), the trace walks ([`TracedModel`], compiled lazily when
//! needed) and, when the PROPERTIES
//! need the pass, the liveness atoms ([`LiveModel`]), all against one [`Hosts`], so the
//! checker's runtime and the model's interned-value arena are the same to each. The host calls
//! that code through [`CompiledCode`] and searches, and [`JitRun::search_with`] returns its
//! [`HostExit`] as the child runner's decoder admits it

use std::cell::RefCell;
use std::fmt;
use std::ops::ControlFlow;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::{Duration, Instant};

use color_eyre::eyre::eyre;
use warpspec_abi::FaultKind;
use warpspec_abi::wire::claim::{ArtifactId, Encoding, Request};
use warpspec_cranelift::{
    Arena, EntryPoints, FirstFailure, Forwarded, Hosts, LiveImage, LiveModel, Runtime, StateBuf,
    TracedModel,
};
use warpspec_gen::pipeline::{CompileTarget, CompiledPackage, ModelPurpose};
use warpspec_host::HostExit;
use warpspec_host::compiled::{
    CompiledCode, Entry, Fairness, InitOrder, LiveEntry, LivenessCheck, LivenessFacts, ModelArena,
    ModelFacts, ModelRuntime, PropertyAtom, PrunedFacts, RecoveryFacts, Solution, SuccessorChunk,
    TableauNode, ValueWriter, conform_alone, intern,
};
use warpspec_host::generated::{
    self, ArenaUnanswered, NextOverflow, OrderedBuild, OrderedWalk, OverflowAction,
};
use warpspec_host::rt::HOOKS;
use warpspec_host::trace::Kind;
use warpspec_lir::cpu::{CpuLowered, RuntimeHooks, lower_cpu_module};
use warpspec_lir::interp;
use warpspec_lir::ir::{ArenaFn, InitStop, VisitOp};
use warpspec_lir::meta::{LiveMeta, Liveness, ModelMeta};
use warpspec_lir::pruned::{ArenaHost, Decoder};
use warpspec_lir::traced::{Event as WalkEvent, TraceWalk};
use warpspec_lir::{Blocker, VerifiedModule};
use warpspec_trace::{Layout, Val};

use super::native::{Admission, Admitted, Checks};
pub use super::native::{NativeError, Refusal};

/// Why the JIT runner gave no [`HostExit`]
#[derive(Debug)]
pub enum JitError {
    /// A probe package, which carries no verdict
    Probe,
    /// A package compiled for a target other than the CPU's
    Target(CompileTarget),
    /// The host's drivers do not take the model's states, or the request is for another model
    Refused(Refusal),
    /// The CPU lowering refused the verified module: liveness atoms it cannot translate, or
    /// invariant codes not at the ABI's bits
    Lowering(Blocker),
    /// Cranelift could not compile the module
    Compile(warpspec_cranelift::Error),
    /// The host's search stopped with no exit
    Host(NativeError),
}

impl fmt::Display for JitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Probe => f.write_str("a probe package carries no verdict"),
            Self::Target(t) => write!(f, "the package was compiled for {t:?}, not the CPU"),
            Self::Refused(r) => r.fmt(f),
            Self::Lowering(b) => write!(f, "{b}"),
            Self::Compile(e) => write!(f, "compile the model with Cranelift: {e}"),
            Self::Host(e) => e.fmt(f),
        }
    }
}

impl std::error::Error for JitError {}

impl From<NativeError> for JitError {
    fn from(e: NativeError) -> Self {
        match e {
            NativeError::Refused(r) => Self::Refused(r),
            NativeError::Host(_) => Self::Host(e),
        }
    }
}

/// Validated cached model inputs passed to [`JitRun::from_cached`] without depending on
/// `crate::cache`, so integration tests that mount `src/runner/jit.rs` directly stay standalone
#[allow(
    dead_code,
    reason = "used by dispatch; standalone jit tests omit dispatch"
)]
pub(crate) struct CachedInputs<'a> {
    pub(crate) name: &'a str,
    pub(crate) startup_id: warpspec_abi::wire::claim::StartupId,
    pub(crate) meta: &'a ModelMeta,
    pub(crate) layout: &'a Layout,
    pub(crate) checks_liveness: bool,
}

/// A verified CPU package compiled for one claim request, ready for the host to search
pub struct JitRun {
    facts: Arc<ModelFacts>,
    model: Arc<JitModel>,
    request: Request,
    /// Whether the package checks temporal properties, which the request was admitted against
    liveness: bool,
}

impl JitRun {
    /// Admits `package` to the run `request` asks for, then compiles it under its startup name.
    /// Refuses, before lowering or compiling anything, a probe, a package compiled for another
    /// target than the CPU, and a model [`Admission`] refuses: a state wider than the host's
    /// drivers take, or a request whose width, deadlock, liveness or search disagrees with the
    /// package
    pub fn new(package: &CompiledPackage, request: &Request) -> Result<Self, JitError> {
        Self::with_image(package, request, || None)
    }

    pub(crate) fn with_image(
        package: &CompiledPackage,
        request: &Request,
        image: impl FnOnce() -> Option<warpspec_cranelift::wscode::Artifact>,
    ) -> Result<Self, JitError> {
        let target = package.request().target();
        if !matches!(target, CompileTarget::Cpu(_)) {
            return Err(JitError::Target(target));
        }
        if package.request().purpose() != ModelPurpose::VerdictReady {
            return Err(JitError::Probe);
        }
        let m = package.lir().ok_or(JitError::Probe)?;
        let name = package.name();
        let words = usize::try_from(m.meta.words)
            .map_err(|_| JitError::Refused(Refusal::Request("state width")))?;
        let checks = Checks {
            name,
            words,
            deadlock: m.meta.check_deadlock,
            liveness: package.checks_liveness(),
        };
        // admitted before cloning, lowering or compiling anything
        Admission::check(checks, request).map_err(JitError::Refused)?;
        if !package.matches_request(request) {
            return Err(JitError::Refused(Refusal::Request("startup or decoder")));
        }
        let CpuLowered { meta, .. } =
            lower_cpu_module(m.clone(), name).map_err(JitError::Lowering)?;
        let model = Arc::new(JitModel::compile(
            m,
            &meta,
            package.layout().clone(),
            image(),
        )?);
        let facts = Arc::new(facts(&model, &meta)?);
        Ok(Self {
            facts,
            model,
            request: request.clone(),
            liveness: checks.liveness,
        })
    }

    /// Admits a warm-cached JIT image and its validated metadata to `request` without running
    /// `pipeline::compile` up front; `lazy_module` compiles the verified LIR module on demand
    /// only if a trace walk, overflow diagnostic, or pruned decoder is actually invoked
    #[allow(
        dead_code,
        reason = "called by dispatch; standalone jit tests omit dispatch"
    )]
    pub(crate) fn from_cached(
        cached: CachedInputs<'_>,
        artifact: warpspec_cranelift::wscode::Artifact,
        request: &Request,
        lazy_module: impl FnOnce() -> Result<VerifiedModule, String> + Send + 'static,
    ) -> Result<Self, JitError> {
        let checks = Checks {
            name: cached.name,
            words: cached.meta.words,
            deadlock: cached.meta.check_deadlock,
            liveness: cached.checks_liveness,
        };
        Admission::check(checks, request).map_err(JitError::Refused)?;
        let artifact_id = ArtifactId::from_hex(artifact.model.module_digest())
            .map_err(|_| JitError::Refused(Refusal::Request("startup or decoder")))?;
        let encoding = Encoding::Packed {
            artifact: artifact_id,
        };
        if request.startup != cached.startup_id
            || request.model.as_str() != cached.name
            || request.encoding != encoding
        {
            return Err(JitError::Refused(Refusal::Request("startup or decoder")));
        }
        warpspec_lir::cpu::check_width(cached.meta.words).map_err(JitError::Lowering)?;
        let model = Arc::new(JitModel::from_cached(
            artifact,
            cached.meta,
            cached.layout.clone(),
            lazy_module,
        )?);
        let facts = Arc::new(facts(&model, cached.meta)?);
        Ok(Self {
            facts,
            model,
            request: request.clone(),
            liveness: checks.liveness,
        })
    }

    /// Whether this run already holds compiled trace walks (preloaded from `.wscode` or built
    /// lazily during execution)
    #[allow(
        dead_code,
        reason = "used by dispatch; standalone jit tests omit dispatch"
    )]
    pub(crate) fn has_traced(&self) -> bool {
        self.model.traced.get().is_some_and(Result::is_ok)
    }

    /// Retains any lazily compiled [`warpspec_cranelift::TracedImage`] so the caller can persist
    /// it back into the code cache after search finishes
    #[allow(
        dead_code,
        reason = "used by dispatch; standalone jit tests omit dispatch"
    )]
    pub(crate) fn capture_traced(&self) {
        self.model.capture_traced.store(true, Ordering::Relaxed);
    }

    /// Takes the relocatable trace-walk image lazily compiled during this run, if any
    #[allow(
        dead_code,
        reason = "used by dispatch; standalone jit tests omit dispatch"
    )]
    pub(crate) fn take_built_traced(&self) -> Option<warpspec_cranelift::TracedImage> {
        self.model
            .built_traced
            .lock()
            .ok()
            .and_then(|mut slot| slot.take())
    }

    /// Search with this run's explicit storage policy
    pub fn search_with(&self, storage: &warpspec_host::Storage) -> Result<HostExit, JitError> {
        let admitted = Admitted::new(
            Arc::clone(&self.facts),
            Arc::clone(&self.model) as Arc<dyn CompiledCode>,
            self.liveness,
            &self.request,
        )
        .map_err(JitError::Refused)?;
        let result = admitted.search_with(storage);
        // only replace an error or damaged search result so a valid row-0 violation from the
        // LIR interpreter is not discarded by an unused lookahead row's failed trace compile
        let damaged = match &result {
            Err(_) => true,
            Ok(exit) => matches!(
                exit.claim().outcome(),
                warpspec_abi::wire::claim::SearchExit::Stopped(
                    warpspec_abi::wire::claim::EngineStop {
                        reason: warpspec_abi::wire::claim::Stop::Internal { .. },
                        ..
                    }
                )
            ),
        };
        if damaged && let Some(err) = self.model.traced_error() {
            return Err(JitError::Compile(err));
        }
        Ok(result?)
    }

    /// Match a log on this admitted model
    pub fn conform(
        &self,
        log: warpspec_host::conform::Match<'_>,
    ) -> color_eyre::Result<serde_json::Value> {
        let result = conform_alone(
            Arc::clone(&self.facts),
            Arc::clone(&self.model) as Arc<dyn CompiledCode>,
            log,
        );
        if result.is_err()
            && let Some(err) = self.model.traced_error()
        {
            return Err(JitError::Compile(err).into());
        }
        result
    }

    /// How long this run has compiled code its search called for
    pub fn compiled_on_demand(&self) -> Duration {
        self.model.on_demand.total()
    }
}

type LazyModuleFn = Box<dyn FnOnce() -> Result<VerifiedModule, String> + Send>;

/// Verified LIR module held eagerly for cold runs or compiled lazily on demand for warm
/// cached runs when a trace walk, overflow diagnostic, or pruned decoder needs it
enum ModuleSource {
    Ready(VerifiedModule),
    Lazy {
        compile: Mutex<Option<LazyModuleFn>>,
        cell: OnceLock<Result<VerifiedModule, String>>,
    },
}

impl ModuleSource {
    fn get(&self) -> Result<&VerifiedModule, &str> {
        match self {
            Self::Ready(m) => Ok(m),
            Self::Lazy { compile, cell } => cell
                .get_or_init(|| {
                    let build = compile
                        .lock()
                        .expect("lazy module lock poisoned")
                        .take()
                        .expect("lazy module builder runs once");
                    on_big_stack("lazy-trace-compile", build)
                })
                .as_ref()
                .map_err(String::as_str),
        }
    }
}

/// The native code of one model in one [`Hosts`], with liveness atoms exactly when the model's
/// metadata has liveness tables for them
struct LoadedCode {
    model: warpspec_cranelift::CompiledModel,
    /// None until a trace walk compiles them, where the image held none
    traced: Option<TracedModel>,
    live: Option<LiveModel>,
}

impl LoadedCode {
    fn of_image(
        image: warpspec_cranelift::wscode::Artifact,
        meta: &ModelMeta,
        hosts: &Hosts,
    ) -> Result<Self, JitError> {
        let compile = JitError::Compile;
        let traced = image.model.load_traced_in(hosts).transpose();
        Self::of(
            image.model.load_in(hosts).map_err(compile)?,
            traced.map_err(compile)?,
            image.live,
            meta,
            hosts,
        )
    }

    fn of(
        model: warpspec_cranelift::CompiledModel,
        traced: Option<TracedModel>,
        live: Option<LiveImage>,
        meta: &ModelMeta,
        hosts: &Hosts,
    ) -> Result<Self, JitError> {
        if live.is_some() != matches!(meta.liveness, Some(Liveness::Lowered(_))) {
            return Err(JitError::Compile(warpspec_cranelift::Error {
                item: "live".into(),
                reason: "the liveness atoms and the model's liveness tables disagree".into(),
            }));
        }
        let live = live.map(|live| live.load_in(hosts)).transpose();
        Ok(Self {
            model,
            traced,
            live: live.map_err(JitError::Compile)?,
        })
    }
}

/// What a run reaches: the compiled code, all of it against the same runtime and arena, with
/// what decodes the model's states
struct JitModel {
    words: usize,
    entry: EntryPoints,
    /// Keeps `entry` valid
    _compiled: warpspec_cranelift::CompiledModel,
    /// Verified module retained for lazy trace compilation, row-0 ordered interpretation,
    /// and lazy pruned-state decoder construction
    module: ModuleSource,
    /// Compiled lazily on demand when trace walks, overflow diagnostics, or repeated ordered
    /// walks need native code
    traced: OnceLock<Result<TracedModel, warpspec_cranelift::Error>>,
    /// Relocatable trace-walk image built lazily during this run, kept when `capture_traced` is
    /// set so the caller can persist it into `.wscode` without recompiling
    built_traced: Mutex<Option<warpspec_cranelift::TracedImage>>,
    /// Whether a lazily compiled `TracedImage` should be retained for cache persistence
    capture_traced: AtomicBool,
    /// Number of ordered walks seen so far; the first call interprets the ordered walk
    /// directly when pure and bounded, avoiding Cranelift trace compilation on passing runs
    ordered_calls: AtomicUsize,
    live: Option<LiveModel>,
    layout: Layout,
    /// Where Init's evaluation stops after its states, as the module records it
    init_stop: Option<InitStop>,
    unkeyed_init: Vec<warpspec_abi::wire::claim::UnkeyedInit>,
    /// The checker's runtime, for a model that calls it
    runtime: Option<Runtime>,
    /// The model's interned-value arena, for a model that has one
    arena: Option<RunArena>,
    on_demand: OnDemand,
    /// The decoders of the states CONSTRAINT or ACTION_CONSTRAINT prunes, built lazily
    pruned: OnceLock<Result<Decoder, String>>,
}

/// The time in which a run compiles what its search calls for. Workers that wait for one compile,
/// or compile at the same time, count that time once, as it passes for the search
#[derive(Default)]
struct OnDemand(Mutex<Compiling>);

#[derive(Default)]
struct Compiling {
    /// How many callers compile or wait now
    callers: usize,
    /// When the first of them came
    since: Option<Instant>,
    total: Duration,
}

impl OnDemand {
    fn time<T>(&self, compile: impl FnOnce() -> T) -> T {
        {
            let mut now = self.now();
            now.callers += 1;
            now.since.get_or_insert_with(Instant::now);
        }
        let made = compile();
        let mut now = self.now();
        now.callers -= 1;
        if now.callers == 0
            && let Some(since) = now.since.take()
        {
            now.total += since.elapsed();
        }
        made
    }

    fn total(&self) -> Duration {
        self.now().total
    }

    /// No compile runs under the lock, so a panic in one leaves the count whole
    fn now(&self) -> MutexGuard<'_, Compiling> {
        self.0.lock().unwrap_or_else(PoisonError::into_inner)
    }
}

/// Runs `work` on a scoped thread with a large stack so recursive IR walks and Cranelift
/// compilation never overflow a search worker's default 2 MiB stack, falling back to smaller
/// stacks or inline execution if virtual address space limits prevent spawning. Passes the
/// obtained stack size in bytes (`None` when running inline) to `work`
fn on_big_stack_sized<T: Send>(name: &str, work: impl FnOnce(Option<usize>) -> T + Send) -> T {
    const STACKS: [usize; 3] = [256 << 20, 64 << 20, 16 << 20];
    let work = Mutex::new(Some(work));
    for bytes in STACKS {
        let spawned = std::thread::scope(|scope| {
            let work = &work;
            std::thread::Builder::new()
                .name(name.into())
                .stack_size(bytes)
                .spawn_scoped(scope, move || {
                    let f = work
                        .lock()
                        .expect("on_big_stack lock poisoned")
                        .take()
                        .expect("work runs once");
                    f(Some(bytes))
                })
                .map(|handle| {
                    handle
                        .join()
                        .unwrap_or_else(|payload| std::panic::resume_unwind(payload))
                })
        });
        if let Ok(result) = spawned {
            return result;
        }
    }
    let f = work
        .into_inner()
        .expect("on_big_stack lock poisoned")
        .expect("work was never spawned");
    f(None)
}

/// Runs `work` on a scoped thread with a large stack
fn on_big_stack<T: Send>(name: &str, work: impl FnOnce() -> T + Send) -> T {
    on_big_stack_sized(name, |_| work())
}

/// Safe LIR interpreter stack budget derived from the actual thread stack obtained, keeping a
/// quarter of the stack as headroom for caller and OS frames and falling back to the default
/// budget when running inline
fn stack_budget_for(stack_bytes: Option<usize>) -> usize {
    stack_bytes.map_or(interp::STACK_BUDGET, |bytes| {
        (bytes / 4 * 3).max(interp::STACK_BUDGET)
    })
}

impl JitModel {
    fn compile(
        m: &VerifiedModule,
        meta: &ModelMeta,
        layout: Layout,
        image: Option<warpspec_cranelift::wscode::Artifact>,
    ) -> Result<Self, JitError> {
        if (layout.uses_intern() && m.intern.is_none())
            || (m.intern.is_some()
                && m.meta.layout
                    != Some(warpspec_lir::ir::LayoutId::for_model(
                        &layout,
                        m.intern.as_ref(),
                    )))
        {
            return Err(JitError::Refused(Refusal::Request("arena layout")));
        }
        let compile = JitError::Compile;
        // one runtime and one arena for the search, its trace walks and its liveness atoms, so
        // a handle means the same value to each
        let hosts = Hosts::new(m, meta.runtime.is_some().then(runtime));
        let code = match image {
            Some(image) => LoadedCode::of_image(image, meta, &hosts)?,
            None => LoadedCode::of(
                warpspec_cranelift::CompiledModel::compile_in(m, &hosts).map_err(compile)?,
                None,
                LiveImage::compile(m).map_err(compile)?,
                meta,
                &hosts,
            )?,
        };
        Ok(Self {
            words: meta.words,
            entry: code.model.entry_points(),
            _compiled: code.model,
            module: ModuleSource::Ready(m.clone()),
            traced: code
                .traced
                .map_or_else(OnceLock::new, |t| OnceLock::from(Ok(t))),
            built_traced: Mutex::new(None),
            capture_traced: AtomicBool::new(false),
            ordered_calls: AtomicUsize::new(0),
            live: code.live,
            layout,
            init_stop: m.meta.init_stop.clone(),
            unkeyed_init: m.meta.unkeyed_init.clone(),
            runtime: hosts.runtime,
            arena: hosts.arena.map(RunArena),
            on_demand: OnDemand::default(),
            pruned: OnceLock::new(),
        })
    }

    fn from_cached(
        artifact: warpspec_cranelift::wscode::Artifact,
        meta: &ModelMeta,
        layout: Layout,
        lazy_module: impl FnOnce() -> Result<VerifiedModule, String> + Send + 'static,
    ) -> Result<Self, JitError> {
        let hosts = artifact.model.hosts(meta.runtime.is_some().then(runtime));
        let recorded = artifact.model.meta();
        if (layout.uses_intern() && hosts.arena.is_none())
            || (hosts.arena.is_some()
                && recorded.layout
                    != Some(warpspec_lir::ir::LayoutId::for_model(
                        &layout,
                        artifact.model.intern(),
                    )))
        {
            return Err(JitError::Refused(Refusal::Request("arena layout")));
        }
        let (init_stop, unkeyed_init) = (recorded.init_stop.clone(), recorded.unkeyed_init.clone());
        let code = LoadedCode::of_image(artifact, meta, &hosts)?;
        Ok(Self {
            words: meta.words,
            entry: code.model.entry_points(),
            _compiled: code.model,
            module: ModuleSource::Lazy {
                compile: Mutex::new(Some(Box::new(lazy_module))),
                cell: OnceLock::new(),
            },
            traced: code
                .traced
                .map_or_else(OnceLock::new, |t| OnceLock::from(Ok(t))),
            built_traced: Mutex::new(None),
            capture_traced: AtomicBool::new(false),
            ordered_calls: AtomicUsize::new(0),
            live: code.live,
            layout,
            init_stop,
            unkeyed_init,
            runtime: hosts.runtime,
            arena: hosts.arena.map(RunArena),
            on_demand: OnDemand::default(),
            pruned: OnceLock::new(),
        })
    }

    fn traced(&self) -> Result<&TracedModel, &warpspec_cranelift::Error> {
        let compile = || {
            let module = self
                .module
                .get()
                .map_err(|reason| warpspec_cranelift::Error {
                    item: "traced".into(),
                    reason: reason.to_owned(),
                })?;
            on_big_stack("traced-compile", || {
                let hosts = Hosts {
                    runtime: self.runtime,
                    arena: self.arena.as_ref().map(|a| a.0.clone()),
                };
                let image =
                    warpspec_cranelift::TracedImage::compile(module, hosts.runtime.is_some())?;
                let model = image.load_in(&hosts)?;
                if self.capture_traced.load(Ordering::Relaxed)
                    && let Ok(mut slot) = self.built_traced.lock()
                {
                    *slot = Some(image);
                }
                Ok(model)
            })
        };
        self.traced
            .get_or_init(|| self.on_demand.time(compile))
            .as_ref()
    }

    fn traced_error(&self) -> Option<warpspec_cranelift::Error> {
        let Err(err) = self.traced.get()? else {
            return None;
        };
        Some(warpspec_cranelift::Error {
            item: err.item.clone(),
            reason: err.reason.clone(),
        })
    }

    fn pruned(&self) -> Result<&Decoder, &String> {
        let build = || {
            let module = self.module.get().map_err(str::to_owned)?;
            on_big_stack("pruned-decoder", || Decoder::new(module.module()))
        };
        self.pruned
            .get_or_init(|| self.on_demand.time(build))
            .as_ref()
    }

    fn run_arena(&self) -> Option<&Arena> {
        self.arena.as_ref().map(|a| &*a.0)
    }

    /// Runs `TraceWalk::Ordered` once through the LIR interpreter for a pure, bounded,
    /// non-arena row so a passing parallel BFS check never compiles `TracedModel`. Skips models
    /// with an interned-value arena or runtime effects (buffering builds past TLC's stopping
    /// point could permanently taint `arena.unanswered()` or run extra runtime effects), buffers
    /// builds before calling `visit`, and falls back to compiled `TracedModel` on any limit or
    /// failure
    fn interpret_ordered(
        &self,
        st: &[u64],
        visit: &mut dyn FnMut(OrderedBuild<'_, [u64]>) -> bool,
    ) -> Option<u32> {
        const MAX_INTERP_BUILDS: usize = 1024;
        const INTERP_ORDERED_FUEL: u64 = 1_000_000;

        if self.run_arena().is_some() || self.runtime.is_some() {
            return None;
        }

        struct BufferedBuild {
            slot: u32,
            copies: u32,
            outcome: warpspec_lir::traced::Outcome,
            cursor: Vec<u64>,
            state: Vec<u64>,
        }

        struct OrderedSink {
            builds: Vec<BufferedBuild>,
            overflowed: bool,
            malformed: bool,
        }

        impl interp::Sink for OrderedSink {
            fn generated(&mut self) {
                self.malformed = true;
            }
            fn overflow(&mut self) {
                self.malformed = true;
            }
            fn emit(&mut self, _: interp::Value) {
                self.malformed = true;
            }
            fn pruned(&mut self, _: u32) {
                self.malformed = true;
            }
            fn arena(
                &mut self,
                f: ArenaFn,
                _: &[interp::Value],
            ) -> Result<interp::Value, interp::Error> {
                Err(interp::Error::Malformed(format!(
                    "gm::{}: buffered ordered walk declines interned-value arena calls",
                    f.name()
                )))
            }
            fn trace(&mut self, ev: WalkEvent<'_>) -> Result<bool, interp::Error> {
                let WalkEvent::Build {
                    slot,
                    copies,
                    outcome,
                    cursor,
                    state,
                } = ev
                else {
                    self.malformed = true;
                    return Ok(true);
                };
                if self.builds.len() >= MAX_INTERP_BUILDS {
                    self.overflowed = true;
                    return Ok(true);
                }
                self.builds.push(BufferedBuild {
                    slot,
                    copies,
                    outcome,
                    cursor: cursor.to_vec(),
                    state: state.to_vec(),
                });
                Ok(false)
            }
        }

        let module = self.on_demand.time(|| self.module.get()).ok()?.module();
        let (builds, total) = on_big_stack_sized("ordered-interp", |stack_bytes| {
            let interpreter = interp::Interp::new(module)
                .ok()?
                .with_fuel(INTERP_ORDERED_FUEL)
                .with_stack_budget(stack_budget_for(stack_bytes));
            let mut args = [interp::Value::Array(
                st.iter()
                    .map(|&w| interp::Value::Int(warpspec_lir::ir::Int::U64, i128::from(w)))
                    .collect(),
            )];
            let mut sink = OrderedSink {
                builds: Vec::new(),
                overflowed: false,
                malformed: false,
            };
            let ret = interpreter
                .call(TraceWalk::Ordered.name(), &mut args, Some(&mut sink))
                .ok()?;
            if sink.overflowed || sink.malformed {
                return None;
            }
            let interp::Value::Int(warpspec_lir::ir::Int::U32, total) = ret else {
                return None;
            };
            let total = u32::try_from(total).ok()?;
            Some((sink.builds, total))
        })?;
        let mut counted = 0u32;
        for build in &builds {
            counted = counted.saturating_add(build.copies);
            let stop = visit(OrderedBuild {
                slot: build.slot,
                copies: build.copies,
                cursor: &build.cursor,
                outcome: build.outcome,
                state: &build.state,
            });
            if stop {
                return Some(counted);
            }
        }
        debug_assert_eq!(counted, total);
        Some(total)
    }
}

/// What the host reads of the model beside its code
fn facts(model: &JitModel, meta: &ModelMeta) -> Result<ModelFacts, JitError> {
    let words = model.layout.words();
    if words != meta.words {
        return Err(JitError::Compile(warpspec_cranelift::Error {
            item: "module".into(),
            reason: format!("a {words}-word state layout for {}-word states", meta.words),
        }));
    }
    let pruned = match meta.checks.verdict() {
        Ok(warpspec_lir::PrunedChecks::Lowered(codes)) => PrunedFacts::Checked {
            init_codes: codes.init.clone(),
        },
        Ok(warpspec_lir::PrunedChecks::NotNeeded) => PrunedFacts::NotNeeded,
        // a verdict image holds every check, so its metadata names none missing
        Err(_) => {
            return Err(JitError::Lowering(Blocker::construct(
                "Cranelift",
                "the module left out a check TLC makes",
            )));
        }
    };
    let liveness = match &meta.liveness {
        Some(Liveness::Lowered(t)) => Some(liveness_facts(t)),
        Some(Liveness::Unsupported(_)) | None => None,
    };
    let init_stop = model.init_stop.as_ref().map(|stop| match stop {
        InitStop::View => generated::InitStop::View,
        InitStop::Eval(why) => generated::InitStop::Eval(intern(why)),
        InitStop::Constraint(why) => generated::InitStop::Constraint(intern(why)),
        InitStop::Generation { fault, message } => generated::InitStop::Generation {
            message: intern(message),
            fault: *fault,
        },
    });
    Ok(ModelFacts {
        name: meta.name.clone(),
        words,
        check_deadlock: meta.check_deadlock,
        symmetry: meta.symmetry,
        view: meta.view,
        init: meta.init.clone(),
        init_generated: meta.init_generated,
        init_order: InitOrder::Placed(meta.init_at.clone()),
        init_stop,
        unkeyed_init: model.unkeyed_init.clone(),
        var_names: model.layout.var_names().map(str::to_owned).collect(),
        slot_names: model.layout.slot_names().to_vec(),
        actions: Some(meta.tlc_action_ids.clone()),
        traces_copies: true,
        invariant_names: meta.invariant_names.clone(),
        inv_one_code: meta.inv_one_code,
        dense_key_bits: meta.dense_key_bits,
        pruned,
        runtime: meta.runtime.as_ref().map(|rt| ModelRuntime {
            one_worker: rt.one_worker,
            prints: rt.prints,
            recovery: rt.recovery.as_ref().map(|r| RecoveryFacts {
                seeds: r.seeds,
                init_reads: r.init_reads,
                through: r.through.clone(),
            }),
        }),
        liveness,
    })
}

/// The liveness pass's tables as the host reads them
fn liveness_facts(t: &LiveMeta) -> LivenessFacts {
    let props = |ps: &[(String, u32)]| {
        ps.iter()
            .map(|(property, atom)| PropertyAtom {
                property: property.clone(),
                atom: *atom,
            })
            .collect()
    };
    LivenessFacts {
        state_atoms: t.state_atoms,
        step_atoms: t.step_atoms,
        atom_names: t.atom_names.clone(),
        fairness: t
            .fair
            .iter()
            .map(|f| Fairness {
                strong: f.strong,
                enabled_atom: f.enabled,
                step_atom: f.step,
            })
            .collect(),
        init: props(&t.init),
        action: props(&t.action),
        checks: t
            .checks
            .iter()
            .map(|c| LivenessCheck {
                property: c.property.clone(),
                nodes: c
                    .nodes
                    .iter()
                    .map(|n| TableauNode {
                        initial: n.init,
                        literals: n.lits.clone(),
                        successors: n.succ.clone(),
                    })
                    .collect(),
                accepting: c.accept.clone(),
            })
            .collect(),
        solutions: t
            .solutions
            .iter()
            .map(|s| Solution {
                action: s.action.clone(),
                state: s.state.clone(),
                init_nodes: s.init_nodes,
                nodes: s.nodes.clone(),
            })
            .collect(),
        tableau_atoms: Some(t.tableau_atoms.clone()),
        safety_sinks: t.safety_sinks.clone(),
    }
}

/// The host's runtime functions, which the compiled code calls by address, each typed as the
/// signature `warpspec_lir::ir::HostFn::sig` gives it
fn runtime() -> Runtime {
    Runtime::from(RuntimeHooks {
        level: HOOKS.level,
        reg_has: HOOKS.reg_has,
        reg_get: HOOKS.reg_get,
        reg_set: HOOKS.reg_set,
        pr_begin: HOOKS.pr_begin,
        pr_text: HOOKS.pr_text,
        pr_int: HOOKS.pr_int,
        pr_next: HOOKS.pr_next,
        pr_end: HOOKS.pr_end,
        expand_begin: HOOKS.expand_begin,
        draw: warpspec_host::rt::draw,
    })
}

/// The run's arena as the host's checkpoints reach it
struct RunArena(Arc<Arena>);

impl ModelArena for RunArena {
    fn export(&self) -> Result<Vec<u8>, ArenaUnanswered> {
        self.0
            .checkpoint()
            .map(|saved| saved.to_bytes())
            .map_err(|why| ArenaUnanswered::from_checkpoint(&why))
    }

    fn install(&self, bytes: &[u8]) -> Result<(), String> {
        self.0.install(bytes).map_err(|why| why.to_string())
    }

    fn unanswered(&self) -> Option<ArenaUnanswered> {
        self.0.unanswered().map(ArenaUnanswered::from_intern)
    }
}

warpspec_intern::arena_reader!(arena_val, Val, '_, str::to_owned);

/// The search's arena, as a pruned state's decoders reach it
struct JitArena<'a>(&'a Arena);

impl ArenaHost for JitArena<'_> {
    fn call(&self, f: ArenaFn, args: &[interp::Value]) -> Result<interp::Value, String> {
        self.0.eval(f, args)
    }

    fn visit(&self, h: u32, out: &mut Vec<VisitOp>) -> Result<(), String> {
        val_ops(&arena_val(self.0.get(), h).map_err(|e| e.to_string())?, out);
        Ok(())
    }
}

/// The visitor calls that decode `val`, depth first
fn val_ops(val: &Val, out: &mut Vec<VisitOp>) {
    match val {
        Val::Int(i) => out.push(VisitOp::Int(*i)),
        Val::Bool(b) => out.push(VisitOp::Bool(*b)),
        Val::Str(s) => out.push(VisitOp::String(s.clone())),
        Val::Model(s) => out.push(VisitOp::ModelValue(s.clone())),
        Val::Set(xs) | Val::Seq(xs) => {
            out.push(VisitOp::Open(if matches!(val, Val::Set(_)) {
                warpspec_abi::KIND_SET
            } else {
                warpspec_abi::KIND_SEQ
            }));
            xs.iter().for_each(|x| val_ops(x, out));
            out.push(VisitOp::Close);
        }
        Val::Rec(fs) => {
            out.push(VisitOp::Open(warpspec_abi::KIND_REC));
            for (n, x) in fs {
                out.push(VisitOp::Field(n.clone()));
                val_ops(x, out);
            }
            out.push(VisitOp::Close);
        }
        Val::Fun(ps) => {
            out.push(VisitOp::Open(warpspec_abi::KIND_FUN));
            for (k, x) in ps {
                val_ops(k, out);
                val_ops(x, out);
            }
            out.push(VisitOp::Close);
        }
    }
}

/// Writes a decoder's visitor calls to the host's value
fn write_ops(ops: &[VisitOp], out: &mut ValueWriter) -> color_eyre::Result<()> {
    for op in ops {
        match op {
            VisitOp::Int(i) => out.int(*i),
            VisitOp::Bool(b) => out.boolean(*b),
            VisitOp::String(s) => out.string(s),
            VisitOp::ModelValue(s) => out.model_value(s),
            VisitOp::Open(code) => out.open(
                Kind::from_code(*code)
                    .ok_or_else(|| eyre!("a decoder opened a value of unknown kind {code}"))?,
            ),
            VisitOp::Field(s) => out.field(s),
            VisitOp::Close => out.close(),
        }
    }
    Ok(())
}

thread_local! {
    /// Each search thread's successor buffer, reused between calls
    static BUF: RefCell<Option<StateBuf>> = const { RefCell::new(None) };
}

/// Clears the thread's buffer for reuse, replacing it when another run's states had another
/// width
fn prepare_buf(buf: &mut Option<StateBuf>, words: usize) -> &mut StateBuf {
    if buf.as_ref().is_some_and(|b| b.state_words() != words) {
        *buf = None;
    }
    buf.get_or_insert_with(|| StateBuf::new(words))
}

/// The build a walk found failing, as the host names it: a cut is a value the encoding cannot
/// hold, whatever error a later build raises
fn failed_build(found: &FirstFailure) -> OverflowAction {
    let (slot, fault, site) = match *found {
        FirstFailure::Overflow {
            slot, fault, site, ..
        } => (slot, fault, (site != warpspec_abi::NO_SITE).then_some(site)),
        FirstFailure::Pruned { slot } => (
            slot,
            FaultKind::EncodingLimit,
            Some(warpspec_abi::TRUNCATED_SITE),
        ),
    };
    OverflowAction::Slot {
        slot,
        fault: fault.cause().into(),
        site,
        stage: fault.stage().into(),
    }
}

impl JitModel {
    /// The compiled trace walks, or why they did not compile
    fn walks(&self) -> color_eyre::Result<&TracedModel> {
        self.traced()
            .map_err(|e| eyre!("compile the trace walks: {e}"))
    }

    /// The first build of `s` that fails, in Next's order and a family's copy by copy
    fn failure(&self, s: &[u64], truncated: bool) -> color_eyre::Result<Option<FirstFailure>> {
        let pruned = truncated.then_some(warpspec_abi::PRUNED_TRUNCATED);
        Ok(self.walks()?.first_failure(s, pruned))
    }
}

// SAFETY: `entry`'s functions are code this model keeps loaded, compiled from its verified
// module to read whole states of `words` words and to write a word per 64 atoms; the code
// shares only the arena and the host's runtime, whose operations are synchronized, and keeps
// no other state
unsafe impl CompiledCode for JitModel {
    fn compiled_on_demand(&self) -> Duration {
        self.on_demand.total()
    }

    fn entry(&self) -> Entry {
        Entry {
            invariants_hold: self.entry.invariants_hold,
            invariant_failed: self.entry.invariant_failed,
            fingerprint: self.entry.fingerprint,
            fingerprint_hi: self.entry.fingerprint_hi,
            liveness: self.live.as_ref().map(|live| {
                let (state, step) = live.entry_points();
                LiveEntry {
                    state,
                    step,
                    init: live.init_entry(),
                    tableau: live.tableau_entry(),
                    step_fault: live.step_fault_entry(),
                    atom_fault: live.atom_fault_entry(),
                }
            }),
        }
    }

    fn successors(&self, s: &[u64], deliver: &mut dyn FnMut(SuccessorChunk<'_>)) {
        assert_eq!(s.len(), self.words, "a state of another width");
        BUF.with_borrow_mut(|buf| {
            let buf = prepare_buf(buf, self.words);
            let mut each = |event: Forwarded<'_>| {
                deliver(match event {
                    Forwarded::State(states) => SuccessorChunk::Kept(states),
                    Forwarded::Overflow => SuccessorChunk::Overflow,
                    Forwarded::Constrained => SuccessorChunk::Constrained,
                    Forwarded::Pruned(code) => SuccessorChunk::Pruned(code),
                })
            };
            // SAFETY: `s` is one state outside the buffer, and compiled code keeps the sink
            // contract
            unsafe {
                buf.forward_chunks(&mut each, |sink| {
                    (self.entry.successors)(s.as_ptr(), sink);
                })
            };
        });
    }

    fn traced_successors(
        &self,
        s: &[u64],
        visit: &mut dyn FnMut(u32, &[u64]),
    ) -> color_eyre::Result<()> {
        self.walks()?.traced_successors(s, visit);
        Ok(())
    }

    fn ordered_builds(
        &self,
        s: &[u64],
        visit: &mut dyn FnMut(OrderedBuild<'_, [u64]>) -> bool,
    ) -> OrderedWalk {
        if self.traced.get().is_none()
            && self.ordered_calls.fetch_add(1, Ordering::Relaxed) == 0
            && let Some(copies) = self.interpret_ordered(s, visit)
        {
            return OrderedWalk::Walked(copies);
        }
        // the search reads the row's walk alone as damaged, and drops the damage with a row past
        // the one it stops at; [`JitModel::traced_error`] says why it did not compile
        let Ok(walks) = self.traced() else {
            return OrderedWalk::Malformed;
        };
        let mut malformed = false;
        let copies = walks.walk(TraceWalk::Ordered, s, &mut |ev| {
            let WalkEvent::Build {
                slot,
                copies,
                outcome,
                cursor,
                state,
            } = ev
            else {
                // the ordered walk reports builds alone
                malformed = true;
                return ControlFlow::Break(());
            };
            let build = OrderedBuild {
                slot,
                copies,
                cursor,
                outcome,
                state,
            };
            if visit(build) {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        });
        if malformed {
            OrderedWalk::Malformed
        } else {
            OrderedWalk::Walked(copies)
        }
    }

    fn traced_pruned(
        &self,
        s: &[u64],
        visit: &mut dyn FnMut(u32, u32, &[u64]),
    ) -> color_eyre::Result<()> {
        self.walks()?.traced_pruned(s, visit);
        Ok(())
    }

    fn first_failure(&self, s: &[u64], truncated: bool) -> color_eyre::Result<OverflowAction> {
        self.failure(s, truncated)?
            .as_ref()
            .map(failed_build)
            .ok_or_else(|| eyre!("the trace walks met no failed build"))
    }

    fn first_next_failure(&self, s: &[u64]) -> color_eyre::Result<NextOverflow> {
        let found = self.walks()?.first_failure_skipping(
            s,
            Some(warpspec_abi::PRUNED_TRUNCATED),
            warpspec_abi::FAULT_PRUNING,
        );
        Ok(found.as_ref().map_or(NextOverflow::None, |found| {
            NextOverflow::Action(failed_build(found))
        }))
    }

    fn decode_var(&self, s: &[u64], var: usize, out: &mut ValueWriter) -> color_eyre::Result<()> {
        let decoded = match self.run_arena() {
            Some(a) => self
                .layout
                .try_decode_var_with(s, var, &|x| arena_val(a.get(), x).ok()),
            None => self.layout.try_decode_var(s, var),
        };
        let mut ops = Vec::new();
        val_ops(&decoded.map_err(|e| eyre!("{e}"))?, &mut ops);
        write_ops(&ops, out)
    }

    fn decode_pruned_var(
        &self,
        s: &[u64],
        slot: u32,
        it: &[u64],
        var: usize,
        out: &mut ValueWriter,
    ) -> color_eyre::Result<()> {
        let decoder = self.pruned().map_err(|why| eyre!("{why}"))?;
        let arena = self.run_arena().map(JitArena);
        let host = arena.as_ref().map(|a| a as &dyn ArenaHost);
        let ops = decoder
            .successor_var_in(s, slot, it, var, host)
            .map_err(|why| eyre!("{why}"))?;
        write_ops(&ops, out)
    }

    fn decode_init_pruned_var(
        &self,
        j: usize,
        var: usize,
        out: &mut ValueWriter,
    ) -> color_eyre::Result<()> {
        // a variable the generator could not print writes nothing, as its Rust decoder does
        let decoder = self.pruned().map_err(|why| eyre!("{why}"))?;
        write_ops(decoder.init_var(j, var), out)
    }

    fn decode_failed_var(
        &self,
        s: &[u64],
        var: usize,
        out: &mut ValueWriter,
    ) -> color_eyre::Result<()> {
        match self.failure(s, true)? {
            Some(FirstFailure::Overflow {
                slot, fault, it, ..
            }) if fault.is_pruning() => self.decode_pruned_var(s, slot, &it, var, out),
            Some(FirstFailure::Overflow { .. } | FirstFailure::Pruned { .. }) | None => Err(eyre!(
                "no CONSTRAINT or ACTION_CONSTRAINT stopped the build"
            )),
        }
    }

    fn arena(&self) -> Option<&dyn ModelArena> {
        self.arena.as_ref().map(|a| a as &dyn ModelArena)
    }

    fn start_runtime(&self) {
        if let Some(start) = self.entry.rt_start {
            // SAFETY: the compiled `rt_start` takes nothing and calls only the runtime
            unsafe { start() };
        }
    }
}

#[cfg(test)]
#[path = "jit/tests.rs"]
mod tests;
