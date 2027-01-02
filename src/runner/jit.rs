//! The Cranelift JIT runner: a verified CPU verdict package compiled in this process and searched
//! by the host's drivers through the model ABI ([`super::native`]), so checking it runs no rustc
//!
//! [`JitRun::new`] admits a package and a claim request before compiling anything: only a
//! verdict package compiled for the CPU, whose states the host's drivers take and the request
//! admits. It then compiles the package's verified module with `warpspec-cranelift`: the search's
//! entry points ([`CompiledModel`]), the trace walks ([`TracedModel`], compiled lazily when
//! needed) and, when the PROPERTIES
//! need the pass, the liveness atoms ([`LiveModel`]), all against one [`Hosts`], so the
//! checker's runtime and the model's interned-value arena are the same to each. The table this
//! module builds only forwards the host's calls to that code; the host searches, and
//! [`JitRun::search`] returns its [`HostExit`] as the child runner's decoder admits it
//!
//! Everything the table points at lives in the [`JitRun`], which outlives the one run the host
//! installs it for and is freed after it, so no run sees another's code, names or initial states

use std::any::Any;
use std::cell::RefCell;
use std::ffi::c_void;
use std::fmt;
use std::ops::ControlFlow;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, MutexGuard, OnceLock, PoisonError};
use std::time::{Duration, Instant};

use warpspec_abi::FaultKind;
use warpspec_abi::wire::claim::Request;
use warpspec_cranelift::{
    EntryPoints, FirstFailure, Forwarded, Hosts, LiveImage, LiveModel, Runtime, StateBuf,
    TracedModel,
};
use warpspec_gen::pipeline::{CompileTarget, CompiledPackage, ModelPurpose};
use warpspec_host::HostExit;
use warpspec_host::generated::{FAULT_PRUNING, Fault, ModelCode, TRUNCATED_SITE};
use warpspec_host::model_abi::{
    ABI_VERSION, EmitBuild, EmitPruned, EmitState, EmitSuccessor, EmitTraced, Extras, Fairness,
    KIND_FUN, KIND_REC, KIND_SEQ, KIND_SET, LiveSolutionAbi, LiveSolutions, LivenessCheck,
    LivenessTables, ModelAbiMeta, ModelIntern, ModelPruned, ModelRuntime, ModelVTable,
    PRUNED_TRUNCATED, ParticleAbi, PropertyAtom, SUCC_CONSTRAINED, SUCC_KEPT, SUCC_OVERFLOW,
    SUCC_PRUNED, StrRef, SuccessorChunk, TableauAbi, TableauNode, U32Slice, ValueVisitor,
    WriteBytes,
};
use warpspec_host::rt::{HOOKS, Hooks};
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
    pub(crate) artifact_id: warpspec_abi::wire::claim::ArtifactId,
    pub(crate) meta: &'a ModelMeta,
    pub(crate) layout: &'a Layout,
    pub(crate) intern: Option<&'a warpspec_lir::ir::Intern>,
    pub(crate) init_stop: Option<&'a InitStop>,
    pub(crate) checks_liveness: bool,
}

/// A verified CPU package compiled for one claim request, ready for the host to search
pub struct JitRun {
    tables: Tables,
    /// Reference-counted so moving `JitRun` never invalidates the raw `ctx` pointer held by `tables.vt`
    model: Arc<JitModel>,
    request: Request,
    /// What the package checks, which the request was admitted against
    deadlock: bool,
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
        let tables = Tables::new(&model, &meta)?;
        Ok(Self {
            tables,
            model,
            request: request.clone(),
            deadlock: checks.deadlock,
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
        let encoding = warpspec_abi::wire::claim::Encoding::Packed {
            artifact: cached.artifact_id,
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
            cached.intern.cloned(),
            cached.init_stop.cloned(),
            lazy_module,
        )?);
        let tables = Tables::new(&model, cached.meta)?;
        Ok(Self {
            tables,
            model,
            request: request.clone(),
            deadlock: checks.deadlock,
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
        let extras = self.extras();
        // SAFETY: the table and everything it points at live in `self`, which outlives the
        // call, and its callbacks keep the ABI's contract over the model's own states
        let admitted = unsafe {
            Admitted::new(
                &self.tables.vt,
                Checks {
                    name: &self.tables.name,
                    words: self.model.words,
                    deadlock: self.deadlock,
                    liveness: self.liveness,
                },
                // the checkpoint uses the verified artifact identity in the request
                ModelCode::Library(0),
                extras,
                &self.request,
            )
        }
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

    /// Match a log on this admitted model while the host owns its table
    pub fn conform(
        &self,
        log: warpspec_host::conform::Match<'_>,
    ) -> color_eyre::Result<serde_json::Value> {
        use warpspec_host::model_abi::{Width, conform_alone};
        let width = Width::of(self.model.words).map_err(|e| color_eyre::eyre::eyre!("{e}"))?;
        // SAFETY: self owns the table and all callbacks for the scoped installation
        let result = unsafe {
            conform_alone(
                &self.tables.vt,
                width,
                ModelCode::Library(0),
                self.extras(),
                log,
            )
        };
        if result.is_err()
            && let Some(err) = self.model.traced_error()
        {
            return Err(JitError::Compile(err).into());
        }
        result
    }

    /// What the host knows of the model beside its table
    fn extras(&self) -> Extras {
        let live = self.model.live.as_ref();
        Extras {
            stream: Some(stream_successors),
            init_generation: match &self.model.init_stop {
                Some(InitStop::Generation { fault, .. }) => Some(*fault),
                _ => None,
            },
            unkeyed_init: self.model.unkeyed_init.clone(),
            init_error: self.tables.view_init_error,
            inv_one_code: self.tables.inv_one_code,
            dense_key_bits: self.tables.dense_key_bits,
            live_init: live.and_then(LiveModel::init_entry),
            live_atom_fault: live.and_then(LiveModel::atom_fault_entry),
            compiled_on_demand: Some(compiled_on_demand),
        }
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

/// What the callbacks reach through the table's context: the compiled code, all of it against
/// one [`Hosts`], with what decodes the model's states
struct JitModel {
    words: usize,
    entry: EntryPoints,
    /// Keeps `entry` valid
    _compiled: warpspec_cranelift::CompiledModel,
    /// Verified module retained for lazy trace compilation, row-0 ordered interpretation,
    /// and lazy pruned-state decoder construction
    module: ModuleSource,
    /// Whether the model calls the checker's runtime (`meta.runtime`)
    has_runtime: bool,
    /// Compiled lazily on demand when trace walks, overflow diagnostics, or repeated ordered
    /// walks need native code
    traced: OnceLock<Result<TracedModel, warpspec_cranelift::Error>>,
    /// Relocatable trace-walk image built lazily during this run, kept when `capture_traced` is
    /// set so the caller can persist it into `.wscode` without recompiling
    built_traced: Mutex<Option<warpspec_cranelift::TracedImage>>,
    /// Whether a lazily compiled `TracedImage` should be retained for cache persistence
    capture_traced: AtomicBool,
    /// Number of `traced_ordered` calls seen so far; the first call interprets the ordered walk
    /// directly when pure and bounded, avoiding Cranelift trace compilation on passing runs
    ordered_calls: AtomicUsize,
    live: Option<LiveModel>,
    layout: Layout,
    init: Vec<u64>,
    /// Where Init's evaluation stops after its states, as the module records it
    init_stop: Option<InitStop>,
    unkeyed_init: Vec<warpspec_abi::wire::claim::UnkeyedInit>,
    hosts: Hosts,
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
            has_runtime: m.meta.runtime,
            traced: code
                .traced
                .map_or_else(OnceLock::new, |t| OnceLock::from(Ok(t))),
            built_traced: Mutex::new(None),
            capture_traced: AtomicBool::new(false),
            ordered_calls: AtomicUsize::new(0),
            live: code.live,
            layout,
            init: meta.init.clone(),
            init_stop: m.meta.init_stop.clone(),
            unkeyed_init: m.meta.unkeyed_init.clone(),
            hosts,
            on_demand: OnDemand::default(),
            pruned: OnceLock::new(),
        })
    }

    fn from_cached(
        artifact: warpspec_cranelift::wscode::Artifact,
        meta: &ModelMeta,
        layout: Layout,
        intern: Option<warpspec_lir::ir::Intern>,
        init_stop: Option<InitStop>,
        lazy_module: impl FnOnce() -> Result<VerifiedModule, String> + Send + 'static,
    ) -> Result<Self, JitError> {
        let hosts = artifact.model.hosts(meta.runtime.is_some().then(runtime));
        if (layout.uses_intern() && hosts.arena.is_none())
            || (hosts.arena.is_some() != intern.is_some())
            || (intern.is_some()
                && artifact.model.meta().layout
                    != Some(warpspec_lir::ir::LayoutId::for_model(
                        &layout,
                        intern.as_ref(),
                    )))
        {
            return Err(JitError::Refused(Refusal::Request("arena layout")));
        }
        let code = LoadedCode::of_image(artifact, meta, &hosts)?;
        Ok(Self {
            words: meta.words,
            entry: code.model.entry_points(),
            _compiled: code.model,
            module: ModuleSource::Lazy {
                compile: Mutex::new(Some(Box::new(lazy_module))),
                cell: OnceLock::new(),
            },
            has_runtime: meta.runtime.is_some(),
            traced: code
                .traced
                .map_or_else(OnceLock::new, |t| OnceLock::from(Ok(t))),
            built_traced: Mutex::new(None),
            capture_traced: AtomicBool::new(false),
            ordered_calls: AtomicUsize::new(0),
            live: code.live,
            layout,
            init: meta.init.clone(),
            init_stop,
            unkeyed_init: meta.unkeyed_init.clone(),
            hosts,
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
                let image =
                    warpspec_cranelift::TracedImage::compile(module, self.hosts.runtime.is_some())?;
                let model = image.load_in(&self.hosts)?;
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

    fn arena(&self) -> Option<&warpspec_cranelift::Arena> {
        self.hosts.arena.as_deref()
    }

    /// Runs `TraceWalk::Ordered` once through the LIR interpreter for a pure, bounded,
    /// non-arena row so a passing parallel BFS check never compiles `TracedModel`. Skips models
    /// with an interned-value arena or runtime effects (buffering builds past TLC's stopping
    /// point could permanently taint `arena.unanswered()` or run extra runtime effects), buffers
    /// builds before calling `emit`, and falls back to compiled `TracedModel` on any limit or
    /// failure
    ///
    /// # Safety
    /// `emit` and `user` must follow the model ABI's `traced_ordered` contract
    unsafe fn interpret_ordered(
        &self,
        st: &[u64],
        emit: EmitBuild,
        user: *mut c_void,
    ) -> Option<u32> {
        const MAX_INTERP_BUILDS: usize = 1024;
        const INTERP_ORDERED_FUEL: u64 = 1_000_000;

        if self.arena().is_some() || self.has_runtime {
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
            let (outcome, code, site) = build.outcome.operands();
            // SAFETY: the ABI's emit contract: cursor and state outlive the call
            let stop = unsafe {
                emit(
                    user,
                    build.slot,
                    build.copies,
                    outcome,
                    code,
                    site,
                    build.cursor.as_ptr(),
                    build.cursor.len(),
                    build.state.as_ptr(),
                )
            };
            if stop != 0 {
                return Some(counted);
            }
        }
        debug_assert_eq!(counted, total);
        Some(total)
    }
}

/// The table and everything it points at, owned here so it is freed with the run
struct Tables {
    vt: ModelVTable,
    name: String,
    view_init_error: bool,
    inv_one_code: bool,
    dense_key_bits: u32,
    /// The allocations the table's pointers point into
    _hold: Hold,
}

impl Tables {
    fn new(model: &Arc<JitModel>, meta: &ModelMeta) -> Result<Self, JitError> {
        let mut h = Hold::default();
        let liveness = match &meta.liveness {
            Some(Liveness::Lowered(t)) => Some(t),
            _ => None,
        };
        let live_tables = liveness.map_or(std::ptr::null(), |t| h.liveness(t));
        let (var_names, n_vars) = h.names(model.layout.var_names());
        let (slot_names, n_slots) = h.names(model.layout.slot_names().iter().map(String::as_str));
        let (invariant_names, n_invariants) =
            h.names(meta.invariant_names.iter().map(String::as_str));
        let name = h.str(&meta.name);
        let abi_meta = h.one(ModelAbiMeta {
            words: meta.words,
            name,
            check_deadlock: meta.check_deadlock,
            has_symmetry: meta.symmetry,
            has_view: meta.view,
            init_generated: meta.init_generated,
            var_names,
            n_vars,
            slot_names,
            n_slots,
            invariant_names,
            n_invariants,
            liveness: live_tables,
        });
        let live = model.live.as_ref();
        let live_tableau = live.and_then(LiveModel::tableau_entry);
        if meta.view
            && liveness.is_some_and(|t| !t.tableau_atoms.is_empty())
            && live_tableau.is_none()
        {
            return Err(JitError::Compile(warpspec_cranelift::Error {
                item: "live".into(),
                reason: "the model checks liveness under its VIEW and its atoms do not test the tableaux's alone".into(),
            }));
        }
        let m = model.layout.words();
        if m != meta.words {
            return Err(JitError::Compile(warpspec_cranelift::Error {
                item: "module".into(),
                reason: format!("a {m}-word state layout for {}-word states", meta.words),
            }));
        }
        let pruned = match meta.checks.verdict() {
            Ok(warpspec_lir::PrunedChecks::Lowered(codes)) => {
                let init_codes = h.u32s(&codes.init);
                h.one(ModelPruned {
                    init_codes,
                    traced: Some(traced_pruned),
                    decode_var: Some(decode_pruned_var),
                    decode_init_var: Some(decode_init_pruned_var),
                })
            }
            Ok(warpspec_lir::PrunedChecks::NotNeeded) => std::ptr::null(),
            // a verdict image holds every check, so its metadata names none missing
            Err(_) => {
                return Err(JitError::Lowering(Blocker::construct(
                    "Cranelift",
                    "the module left out a check TLC makes",
                )));
            }
        };
        let runtime = match &meta.runtime {
            Some(rt) => {
                let recovery_through = h.u32s(rt.recovery.as_ref().map_or(&[], |r| &r.through));
                let revisits = rt.recovery.as_ref().and_then(|r| r.revisits.as_ref());
                let checks = (rt.recovery.as_ref()).map_or_else(Default::default, |r| r.checks);
                let tableaux: Vec<TableauAbi> = revisits
                    .map_or(&[][..], |r| &r.tableaux)
                    .iter()
                    .map(|t| {
                        let particles: Vec<ParticleAbi> = t
                            .particles
                            .iter()
                            .map(|p| ParticleAbi {
                                literals: h.u32s(&p.literals),
                                next: h.u32s(&p.next),
                                blocked: p.blocked,
                                accepting: p.accepting,
                            })
                            .collect();
                        let (particles, n_particles) = h.slice(particles);
                        TableauAbi {
                            particles,
                            n_particles,
                            init: t.init,
                            safety: t.safety,
                        }
                    })
                    .collect();
                let (revisits_tableaux, n_revisits_tableaux) = h.slice(tableaux);
                let (revisits_counters, n_revisits_counters) =
                    h.slice(revisits.map_or_else(Vec::new, |r| r.counters.clone()));
                h.one(ModelRuntime {
                    install: Some(rt_install),
                    start: Some(rt_start),
                    one_worker: rt.one_worker,
                    prints: rt.prints,
                    recovery_known: rt.recovery.is_some(),
                    seeds: rt.recovery.as_ref().map_or(0, |r| r.seeds),
                    init_reads: rt.recovery.as_ref().is_some_and(|r| r.init_reads),
                    recovery_through,
                    constraint_effects: checks.constraints,
                    invariant_effects: checks.invariants,
                    revisits_counters,
                    n_revisits_counters,
                    revisits_tableaux,
                    n_revisits_tableaux,
                })
            }
            None => std::ptr::null(),
        };
        let intern = if model.arena().is_some() {
            h.one(ModelIntern {
                export: Some(intern_export),
                install: Some(intern_install),
                unanswered: Some(intern_unanswered),
            })
        } else {
            std::ptr::null()
        };
        let live_solutions = match liveness {
            Some(t) => {
                let solutions: Vec<LiveSolutionAbi> = t
                    .solutions
                    .iter()
                    .map(|s| {
                        let nodes: Vec<U32Slice> = s.nodes.iter().map(|n| h.u32s(n)).collect();
                        let (nodes, n_nodes) = h.slice(nodes);
                        LiveSolutionAbi {
                            action: h.u32s(&s.action),
                            state: h.u32s(&s.state),
                            init_nodes: s.init_nodes,
                            nodes,
                            n_nodes,
                        }
                    })
                    .collect();
                let (solutions, n_solutions) = h.slice(solutions);
                h.one(LiveSolutions {
                    solutions,
                    n_solutions,
                })
            }
            None => std::ptr::null(),
        };
        // a VIEW's error on Init reaches the host beside the table ([`Extras::init_error`])
        let (init_error, init_constraint_error) = match &model.init_stop {
            Some(InitStop::Eval(why) | InitStop::Generation { message: why, .. }) => {
                (h.str(why), h.str(""))
            }
            Some(InitStop::Constraint(why)) => (h.str(""), h.str(why)),
            Some(InitStop::View) | None => (h.str(""), h.str("")),
        };
        let entry = model.entry;
        let vt = ModelVTable {
            abi_version: ABI_VERSION,
            meta: abi_meta,
            ctx: Arc::as_ptr(model).cast_mut().cast(),
            init: Some(init),
            successors: Some(successors),
            traced_successors: Some(traced_successors),
            // the compiled code takes the table's context first and ignores it, so the table
            // points at it with no call in between
            invariants_hold: Some(entry.invariants_hold),
            decode_var: Some(decode_var),
            fingerprint: Some(entry.fingerprint),
            canonicalize: None,
            live_state: live.map(|l| l.entry_points().0),
            live_step: live.map(|l| l.entry_points().1),
            overflow_slot: Some(overflow_slot),
            runtime,
            pruned,
            invariant_failed: entry.invariant_failed,
            intern,
            overflow_fault: Some(overflow_fault),
            action_fault: live.and_then(LiveModel::step_fault_entry),
            init_error,
            successors_batch: None,
            overflow_site: Some(overflow_site),
            // under a VIEW only: the host tests the tableaux's atoms alone on each successor
            live_tableau: if meta.view { live_tableau } else { None },
            init_at: h.u32s(&meta.init_at),
            live_solutions,
            decode_overflow_var: Some(decode_overflow_var),
            overflow_next: Some(overflow_next),
            init_constraint_error,
            live_safety_sinks: h.u32s(liveness.map_or(&[], |t| &t.safety_sinks)),
            fingerprint_hi: entry.fingerprint_hi,
            tlc_action_ids: h.u32s(&meta.tlc_action_ids),
            traced_ordered: Some(traced_ordered),
        };
        Ok(Self {
            vt,
            name: meta.name.clone(),
            view_init_error: meta.view_init_error,
            inv_one_code: meta.inv_one_code,
            dense_key_bits: meta.dense_key_bits,
            _hold: h,
        })
    }
}

/// Allocations a table points into: each lives behind an `Arc` so moving the holder never
/// retags or invalidates the raw pointers stored in `ModelVTable`
#[derive(Default)]
struct Hold(Vec<Arc<dyn Any>>);

impl Hold {
    /// `v`, kept; its pointer and length
    fn slice<T: 'static>(&mut self, v: Vec<T>) -> (*const T, usize) {
        let a: Arc<[T]> = Arc::from(v);
        let out = (Arc::as_ptr(&a).cast::<T>(), a.len());
        self.0.push(Arc::new(a));
        out
    }

    /// `v`, kept; its pointer
    fn one<T: 'static>(&mut self, v: T) -> *const T {
        let a: Arc<T> = Arc::new(v);
        let p = Arc::as_ptr(&a);
        self.0.push(a);
        p
    }

    fn str(&mut self, s: &str) -> StrRef {
        let (ptr, len) = self.slice(s.as_bytes().to_vec());
        StrRef { ptr, len }
    }

    fn u32s(&mut self, xs: &[u32]) -> U32Slice {
        let (ptr, len) = self.slice(xs.to_vec());
        U32Slice { ptr, len }
    }

    fn names<'a>(&mut self, names: impl Iterator<Item = &'a str>) -> (*const StrRef, usize) {
        let refs: Vec<StrRef> = names.map(|n| self.str(n)).collect();
        self.slice(refs)
    }

    /// The liveness pass's tables as the model ABI reads them
    fn liveness(&mut self, l: &LiveMeta) -> *const LivenessTables {
        let props = |h: &mut Self, ps: &[(String, u32)]| {
            let v: Vec<PropertyAtom> = ps
                .iter()
                .map(|(p, atom)| PropertyAtom {
                    property: h.str(p),
                    atom: *atom,
                })
                .collect();
            h.slice(v)
        };
        let fairness: Vec<Fairness> = l
            .fair
            .iter()
            .map(|f| Fairness {
                strong: f.strong,
                enabled_atom: f.enabled,
                step_atom: f.step,
            })
            .collect();
        let (fairness, n_fairness) = self.slice(fairness);
        let checks: Vec<LivenessCheck> = l
            .checks
            .iter()
            .map(|c| {
                let nodes: Vec<TableauNode> = c
                    .nodes
                    .iter()
                    .map(|n| TableauNode {
                        initial: n.init,
                        literals: self.u32s(&n.lits),
                        successors: self.u32s(&n.succ),
                    })
                    .collect();
                let (nodes, n_nodes) = self.slice(nodes);
                let accepting: Vec<U32Slice> = c.accept.iter().map(|a| self.u32s(a)).collect();
                let (accepting, n_accepting) = self.slice(accepting);
                LivenessCheck {
                    property: self.str(&c.property),
                    nodes,
                    n_nodes,
                    accepting,
                    n_accepting,
                }
            })
            .collect();
        let (checks, n_checks) = self.slice(checks);
        let (atom_names, _) = self.names(l.atom_names.iter().map(String::as_str));
        let (init, n_init) = props(self, &l.init);
        let (action, n_action) = props(self, &l.action);
        let (tableau_atoms, n_tableau_atoms) = self.slice(l.tableau_atoms.clone());
        self.one(LivenessTables {
            n_state_atoms: l.state_atoms as usize,
            n_step_atoms: l.step_atoms as usize,
            atom_names,
            fairness,
            n_fairness,
            init,
            n_init,
            action,
            n_action,
            checks,
            n_checks,
            tableau_atoms,
            n_tableau_atoms,
        })
    }
}

/// The host's runtime functions, which the compiled code calls by address, each typed as the
/// signature `warpspec_lir::ir::HostFn::sig` gives it
fn runtime() -> Runtime {
    let h: &Hooks = &HOOKS;
    Runtime::from(RuntimeHooks {
        level: h.level,
        reg_has: h.reg_has,
        reg_get: h.reg_get,
        reg_set: h.reg_set,
        pr_begin: h.pr_begin,
        pr_text: h.pr_text,
        pr_int: h.pr_int,
        pr_next: h.pr_next,
        pr_end: h.pr_end,
        expand_begin: h.expand_begin,
        draw: warpspec_host::rt::draw,
    })
}

fn model<'a>(ctx: *mut c_void) -> &'a JitModel {
    // SAFETY: `ctx` is the `Arc<JitModel>` address the table was built with, which outlives the run
    unsafe { &*ctx.cast::<JitModel>() }
}

/// The `words` words at `s`
///
/// # Safety
/// `s` must point at a state of the model, as the ABI's callbacks are passed
unsafe fn state<'a>(m: &JitModel, s: *const u64) -> &'a [u64] {
    // SAFETY: the caller's contract
    unsafe { std::slice::from_raw_parts(s, m.words) }
}

/// The model's arena, which the ABI asks for only when the table has `intern`
fn arena_of<'a>(ctx: *mut c_void) -> &'a warpspec_cranelift::Arena {
    model(ctx)
        .arena()
        .expect("the table has intern only with an arena")
}

unsafe extern "C" fn intern_export(ctx: *mut c_void, write: WriteBytes, user: *mut c_void) -> u32 {
    let Ok(saved) = arena_of(ctx).checkpoint() else {
        return 1;
    };
    let bytes = saved.to_bytes();
    // SAFETY: the ABI's export contract; `bytes` outlives the call
    unsafe { write(user, bytes.as_ptr(), bytes.len()) };
    0
}

unsafe extern "C" fn intern_unanswered(
    ctx: *mut c_void,
    write: WriteBytes,
    user: *mut c_void,
) -> u32 {
    let Some(why) = arena_of(ctx).unanswered() else {
        return 0;
    };
    let status = match why {
        warpspec_intern::Unanswered::Declined(_) | warpspec_intern::Unanswered::Stopped(_) => 1,
        warpspec_intern::Unanswered::InvalidHandle(_) => 2,
    };
    let why = why.to_string();
    // SAFETY: the ABI's unanswered contract; `why` outlives the call
    unsafe { write(user, why.as_ptr(), why.len()) };
    status
}

unsafe extern "C" fn intern_install(ctx: *mut c_void, bytes: *const u8, len: usize) -> u32 {
    let bytes = if len == 0 {
        &[][..]
    } else {
        // SAFETY: the ABI's install contract: `len` readable bytes
        unsafe { std::slice::from_raw_parts(bytes, len) }
    };
    match arena_of(ctx).install(bytes) {
        Ok(()) => 0,
        Err(_) => 1,
    }
}

warpspec_intern::arena_reader!(arena_val, Val, '_, str::to_owned);

/// The search's arena, as a pruned state's decoders reach it
struct JitArena<'a>(&'a warpspec_cranelift::Arena);

impl ArenaHost for JitArena<'_> {
    fn call(&self, f: ArenaFn, args: &[interp::Value]) -> Result<interp::Value, String> {
        self.0.eval(f, args)
    }

    fn visit(&self, h: u32, out: &mut Vec<VisitOp>) -> Result<(), String> {
        val_ops(&arena_val(self.0.get(), h).map_err(|e| e.to_string())?, out);
        Ok(())
    }
}

/// The visitor calls that decode `val`, in the order [`visit`] makes them
fn val_ops(val: &Val, out: &mut Vec<VisitOp>) {
    match val {
        Val::Int(i) => out.push(VisitOp::Int(*i)),
        Val::Bool(b) => out.push(VisitOp::Bool(*b)),
        Val::Str(s) => out.push(VisitOp::String(s.clone())),
        Val::Model(s) => out.push(VisitOp::ModelValue(s.clone())),
        Val::Set(xs) | Val::Seq(xs) => {
            out.push(VisitOp::Open(if matches!(val, Val::Set(_)) {
                KIND_SET
            } else {
                KIND_SEQ
            }));
            xs.iter().for_each(|x| val_ops(x, out));
            out.push(VisitOp::Close);
        }
        Val::Rec(fs) => {
            out.push(VisitOp::Open(KIND_REC));
            for (n, x) in fs {
                out.push(VisitOp::Field(n.clone()));
                val_ops(x, out);
            }
            out.push(VisitOp::Close);
        }
        Val::Fun(ps) => {
            out.push(VisitOp::Open(KIND_FUN));
            for (k, x) in ps {
                val_ops(k, out);
                val_ops(x, out);
            }
            out.push(VisitOp::Close);
        }
    }
}

/// The code was compiled against the host's own runtime, so there is nothing to install
unsafe extern "C" fn rt_install(_ctx: *mut c_void, _runtime: *const Hooks) {}

unsafe extern "C" fn rt_start(ctx: *mut c_void) {
    if let Some(start) = model(ctx).entry.rt_start {
        // SAFETY: the compiled `rt_start` takes nothing and calls only the runtime
        unsafe { start() };
    }
}

unsafe extern "C" fn init(ctx: *mut c_void, emit: EmitState, user: *mut c_void) -> u32 {
    let m = model(ctx);
    for s in m.init.chunks_exact(m.words) {
        // SAFETY: the ABI's emit contract; `s` is one aligned state
        unsafe { emit(user, s.as_ptr()) };
    }
    0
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

unsafe extern "C" fn successors(
    ctx: *mut c_void,
    s: *const u64,
    emit: EmitSuccessor,
    user: *mut c_void,
) -> u32 {
    let words = model(ctx).words;
    // SAFETY: the ABI passes a state and a callback that copies its inputs during emit
    unsafe {
        stream_successors(ctx, s, &mut |chunk| match chunk {
            SuccessorChunk::Kept(states) => {
                for state in states.chunks_exact(words) {
                    emit(user, SUCC_KEPT, state.as_ptr());
                }
            }
            SuccessorChunk::Overflow => emit(user, SUCC_OVERFLOW, std::ptr::null()),
            SuccessorChunk::Constrained => emit(user, SUCC_CONSTRAINED, std::ptr::null()),
            SuccessorChunk::Pruned(code) => emit(user, SUCC_PRUNED, &u64::from(code)),
        });
    }
    0
}

unsafe fn stream_successors(
    ctx: *mut c_void,
    s: *const u64,
    deliver: &mut dyn FnMut(SuccessorChunk<'_>),
) {
    let m = model(ctx);
    BUF.with_borrow_mut(|buf| {
        let buf = prepare_buf(buf, m.words);
        let mut each = |event: Forwarded<'_>| {
            deliver(match event {
                Forwarded::State(states) => SuccessorChunk::Kept(states),
                Forwarded::Overflow => SuccessorChunk::Overflow,
                Forwarded::Constrained => SuccessorChunk::Constrained,
                Forwarded::Pruned(code) => SuccessorChunk::Pruned(code),
            })
        };
        // SAFETY: s is one state outside the buffer and compiled code keeps the sink contract
        unsafe {
            buf.forward_chunks(&mut each, |sink| {
                (m.entry.successors)(s, sink);
            })
        };
    });
}

/// SAFETY: `ctx` is the installed table's [`JitModel`]
unsafe fn compiled_on_demand(ctx: *mut c_void) -> Duration {
    // SAFETY: the caller's contract
    unsafe { &*ctx.cast::<JitModel>() }.on_demand.total()
}

unsafe extern "C" fn traced_successors(
    ctx: *mut c_void,
    s: *const u64,
    emit: EmitTraced,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    let Ok(traced) = m.traced() else {
        return 1;
    };
    traced.traced_successors(st, &mut |slot, t| {
        // SAFETY: the ABI's emit contract
        unsafe { emit(user, slot, t.as_ptr()) }
    });
    0
}

/// The ordered walk over one state: every enabled build, in Next's order, handed to the host
/// as the shared walk reports it, until the host stops it
unsafe extern "C" fn traced_ordered(
    ctx: *mut c_void,
    s: *const u64,
    emit: EmitBuild,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    if m.traced.get().is_none()
        && m.ordered_calls.fetch_add(1, Ordering::Relaxed) == 0
        && let Some(count) = unsafe { m.interpret_ordered(st, emit, user) }
    {
        return count;
    }
    let Ok(traced) = m.traced() else {
        // mark the walk malformed rather than returning 0 (which the host reads as a deadlock)
        // or unwinding across FFI
        // SAFETY: the ABI's emit contract; `s` points at a live state and invalid slot, zero
        // copies and invalid outcome cause the host to report `OrderedWalk::Malformed`
        unsafe { emit(user, u32::MAX, 0, u32::MAX, 0, 0, std::ptr::null(), 0, s) };
        return u32::MAX;
    };
    traced.walk(TraceWalk::Ordered, st, &mut |ev| {
        let WalkEvent::Build {
            slot,
            copies,
            outcome,
            cursor,
            state,
        } = ev
        else {
            // the ordered walk reports builds alone; the host refuses a walk that stops early
            // with fewer copies than it counted
            return ControlFlow::Break(());
        };
        let (outcome, code, site) = outcome.operands();
        // SAFETY: the ABI's emit contract: the cursor and the state outlive the call
        let stop = unsafe {
            emit(
                user,
                slot,
                copies,
                outcome,
                code,
                site,
                cursor.as_ptr(),
                cursor.len(),
                state.as_ptr(),
            )
        };
        if stop == 0 {
            ControlFlow::Continue(())
        } else {
            ControlFlow::Break(())
        }
    })
}

/// The first build, in Next's order and a family's copy by copy, whose action from `st`
/// overflows or raises an error, or whose pruned successor has a sequence its slot cut short,
/// which the CPU search, checking pruned states, counts as an overflow too; with its slot,
/// what stopped it and the site its failed check names
fn first_overflow(traced: &TracedModel, st: &[u64]) -> Option<(u32, FaultKind, u64)> {
    Some(match traced.first_failure(st, Some(PRUNED_TRUNCATED))? {
        FirstFailure::Overflow {
            slot, fault, site, ..
        } => (slot, fault, site),
        // a cut is a value the encoding cannot hold, whatever error a later build raises
        FirstFailure::Pruned { slot } => (slot, FaultKind::EncodingLimit, TRUNCATED_SITE),
    })
}

unsafe extern "C" fn overflow_slot(ctx: *mut c_void, s: *const u64) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    let Ok(traced) = m.traced() else {
        // out-of-range slot makes the host fault instead of degrading to an unnamed overflow
        return u32::MAX;
    };
    first_overflow(traced, st).map_or(0, |(k, ..)| k + 1)
}

unsafe extern "C" fn overflow_fault(ctx: *mut c_void, s: *const u64) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    let Ok(traced) = m.traced() else {
        return 0;
    };
    first_overflow(traced, st).map_or(0, |(_, fault, _)| fault.to_code())
}

unsafe extern "C" fn overflow_site(ctx: *mut c_void, s: *const u64) -> u64 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    let Ok(traced) = m.traced() else {
        return 0;
    };
    // the model's NO_SITE names none, as 0 does here
    first_overflow(traced, st)
        .and_then(|(_, _, site)| site.checked_add(1))
        .unwrap_or(0)
}

unsafe extern "C" fn overflow_next(ctx: *mut c_void, s: *const u64, slot_out: *mut u32) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state and a writable slot_out
    let st = unsafe { state(m, s) };
    let Ok(traced) = m.traced() else {
        // nonzero code with out-of-range slot makes the host fault instead of assuming Next had
        // no failure
        // SAFETY: the ABI's overflow_next contract
        unsafe { *slot_out = u32::MAX };
        return 1;
    };
    match traced.first_failure_skipping(st, Some(PRUNED_TRUNCATED), FAULT_PRUNING) {
        Some(FirstFailure::Overflow {
            slot, fault, site, ..
        }) => {
            // SAFETY: the ABI's overflow_next contract
            unsafe { *slot_out = slot };
            warpspec_abi::fault::NextFault::from_build(fault.to_code(), Some(site)).code()
        }
        Some(FirstFailure::Pruned { slot }) => {
            // SAFETY: the ABI's overflow_next contract
            unsafe { *slot_out = slot };
            Fault::Overflow.code()
        }
        None => 0,
    }
}

unsafe extern "C" fn traced_pruned(
    ctx: *mut c_void,
    s: *const u64,
    emit: EmitPruned,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    let Ok(traced) = m.traced() else {
        return 1;
    };
    traced.traced_pruned(st, &mut |slot, code, it| {
        // SAFETY: the ABI's emit contract
        unsafe { emit(user, slot, code, it.as_ptr(), it.len()) }
    });
    0
}

/// Hands a decoder's visitor calls to the ABI's visitor
///
/// # Safety
/// `v`'s callbacks must accept `user`
unsafe fn visit_ops(ops: &[VisitOp], v: &ValueVisitor, user: *mut c_void) {
    for op in ops {
        // SAFETY: the caller's contract
        unsafe {
            match op {
                VisitOp::Int(i) => (v.int)(user, *i),
                VisitOp::Bool(b) => (v.boolean)(user, *b),
                VisitOp::String(s) => (v.string)(user, str_ref(s)),
                VisitOp::ModelValue(s) => (v.model_value)(user, str_ref(s)),
                VisitOp::Open(k) => (v.open)(user, *k),
                VisitOp::Field(s) => (v.field)(user, str_ref(s)),
                VisitOp::Close => (v.close)(user),
            }
        }
    }
}

/// Decodes variable `var` of the successor `slot` builds from `st` with its cursor at `it`
///
/// # Safety
/// As [`visit_ops`]
unsafe fn decode_successor(
    m: &JitModel,
    st: &[u64],
    slot: u32,
    it: &[u64],
    var: usize,
    v: &ValueVisitor,
    user: *mut c_void,
) -> u32 {
    let Ok(decoder) = m.pruned() else {
        return 1;
    };
    let arena = m.arena().map(JitArena);
    let host = arena.as_ref().map(|a| a as &dyn ArenaHost);
    match decoder.successor_var_in(st, slot, it, var, host) {
        Ok(ops) => {
            // SAFETY: the caller's contract
            unsafe { visit_ops(&ops, v, user) };
            0
        }
        Err(_) => 1,
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "the model ABI's callback signature"
)]
unsafe extern "C" fn decode_pruned_var(
    ctx: *mut c_void,
    s: *const u64,
    slot: u32,
    it: *const u64,
    it_len: usize,
    var: usize,
    v: *const ValueVisitor,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state, `it_len` cursor words and a valid visitor
    unsafe {
        let it = if it_len == 0 {
            &[][..]
        } else {
            std::slice::from_raw_parts(it, it_len)
        };
        decode_successor(m, state(m, s), slot, it, var, &*v, user)
    }
}

unsafe extern "C" fn decode_overflow_var(
    ctx: *mut c_void,
    s: *const u64,
    var: usize,
    v: *const ValueVisitor,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state
    let st = unsafe { state(m, s) };
    let Ok(traced) = m.traced() else {
        return 1;
    };
    // the build `overflow_slot` names, which `overflow_fault` flags FAULT_PRUNING when its
    // check ran on the successor Next built
    let Some(FirstFailure::Overflow {
        slot, fault, it, ..
    }) = traced.first_failure(st, Some(PRUNED_TRUNCATED))
    else {
        return 1;
    };
    if !fault.is_pruning() {
        return 1;
    }
    // SAFETY: the ABI passes a valid visitor
    unsafe { decode_successor(m, st, slot, &it, var, &*v, user) }
}

unsafe extern "C" fn decode_init_pruned_var(
    ctx: *mut c_void,
    j: usize,
    var: usize,
    v: *const ValueVisitor,
    user: *mut c_void,
) -> u32 {
    let Ok(decoder) = model(ctx).pruned() else {
        return 1;
    };
    // a variable the generator could not print visits nothing, as its Rust decoder does
    // SAFETY: the ABI passes a valid visitor
    unsafe { visit_ops(decoder.init_var(j, var), &*v, user) };
    0
}

unsafe extern "C" fn decode_var(
    ctx: *mut c_void,
    s: *const u64,
    var: usize,
    v: *const ValueVisitor,
    user: *mut c_void,
) -> u32 {
    let m = model(ctx);
    // SAFETY: the ABI passes one state and a valid visitor
    let (st, v) = unsafe { (state(m, s), &*v) };
    let decoded = match m.arena() {
        Some(a) => m
            .layout
            .try_decode_var_with(st, var, &|x| arena_val(a.get(), x).ok()),
        None => m.layout.try_decode_var(st, var),
    };
    match decoded {
        Ok(val) => {
            // SAFETY: the visitor's callbacks take what the ABI says
            unsafe { visit(&val, v, user) };
            0
        }
        Err(_) => 1,
    }
}

fn str_ref(s: &str) -> StrRef {
    StrRef {
        ptr: s.as_ptr(),
        len: s.len(),
    }
}

/// Visits `val` depth first, as the ABI's `decode_var` does
///
/// # Safety
/// `v`'s callbacks must accept `user`
unsafe fn visit(val: &Val, v: &ValueVisitor, user: *mut c_void) {
    let mut ops = Vec::new();
    val_ops(val, &mut ops);
    // SAFETY: the caller's contract
    unsafe { visit_ops(&ops, v, user) }
}

#[cfg(test)]
#[path = "jit/tests.rs"]
mod tests;
