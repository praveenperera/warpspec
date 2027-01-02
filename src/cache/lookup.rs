//! One check's cache keys and the entries they find

use super::{
    Store,
    entry::EntryFile,
    image::{CacheOutcome, ImageEntry, StoredImage, TraceCode, VerdictPackage},
    key::{self, Key},
    lease::SharedLayout,
    meta::cached_request,
    model::{CachedModel, WarmJit},
};
use std::path::{Path, PathBuf};
use warpspec_abi::wire::claim::StartupId;
use warpspec_cranelift::wscode::Artifact;
use warpspec_gen::pipeline::{
    CompileOptions, CompilePlan, CompileRequest, CompiledPackage, SuccessorSink,
    types::StartupIdentity,
};
use warpspec_interp::{CompilerInput, PackedModel, SourceDeps};

/// The entry a check's compiled code came from, as its report names it
#[derive(Clone)]
pub(crate) struct CodeUse {
    pub(crate) key: Key,
    /// The cache already held the code, so nothing was compiled
    pub(crate) hit: bool,
    /// The code image area for a JIT image, or a runner's own entry directory
    pub(crate) dir: PathBuf,
}

impl CodeUse {
    /// The image under `key` of the cache at `root`
    fn image(root: &Path, key: &Key, hit: bool) -> Self {
        Self {
            key: key.clone(),
            hit,
            dir: EntryFile::Code.dir(root).path(),
        }
    }
}

/// One check's pre-compile cache key, computed once from the sources its startup loaded and
/// startup input so a warm JIT cache hit can skip racing tier 0 and later bind the compiled
/// package without rereading the source files
pub(crate) struct InputKey<'s> {
    store: &'s Store,
    key: Key,
    startup: StartupId,
    successor_sink: SuccessorSink,
}

/// Outcome of probing the warm JIT cache for an input key
pub(crate) enum WarmLookup {
    /// Both `.wscode` and `.wsmeta` validated and fit the requested compile budgets
    Hit(Box<WarmJit>),
    /// Validated cached metadata requires more temporaries than `opts.max_temps` allows, so
    /// the caller must compile under `opts` (preserving automatic fallback or requested limits)
    BudgetExceeded,
    /// Missing, corrupt, incompatible, or disabled warm entry; fall back to compiling
    Miss,
}

impl Store {
    /// The pre-compile cache key of `input` and `plan` for the run whose startup loaded
    /// `sources`, none when it cannot be computed or an input can be read only once, which
    /// leaves the check uncached. It hashes the text that run loaded, whatever the files hold
    /// by now
    pub(crate) fn input_key(
        &self,
        sources: &SourceDeps,
        input: &CompilerInput<'_>,
        plan: CompilePlan,
    ) -> Option<InputKey<'_>> {
        let rereadable = [&self.spec, &self.cfg]
            .into_iter()
            .chain(sources.files.iter().map(|(path, _)| path))
            .all(|path| warpspec_syntax::is_rereadable(path));
        if !rereadable {
            return None;
        }
        let key = key::Sources::of(&self.spec, sources, &self.options)
            .input_key(input, plan)
            .ok()?;
        // feed_compiler_input hashes CheckerOptions, including expansion policy
        // bind this lookup to that snapshot, not another run of the same sources
        Some(InputKey {
            store: self,
            key,
            startup: input.identity.id,
            successor_sink: plan.successor_sink,
        })
    }

    /// The entry of `package` for the run whose startup loaded `sources`, none when its key
    /// cannot be computed, which leaves the check uncached
    pub(crate) fn keyed<'s>(
        &'s self,
        sources: &SourceDeps,
        input: &CompilerInput<'_>,
        plan: CompilePlan,
        package: &'s CompiledPackage,
    ) -> Option<Keyed<'s>> {
        self.input_key(sources, input, plan)?.bind(input, package)
    }
}

impl<'s> InputKey<'s> {
    /// The pre-compile cache key
    pub(crate) fn key(&self) -> &Key {
        &self.key
    }

    /// Whether the code cache already holds a valid current-target `.wscode` image for this key
    /// that fits within `opts` (with no `max_code_bytes` limit, and when `opts.max_temps` is set,
    /// with paired validated `.wsmeta` proving the cached temporary count fits the budget)
    pub(crate) fn has_cached_image(&self, opts: CompileOptions) -> bool {
        if !self.store.limits.serves_images(opts) {
            return false;
        }
        let Ok(layout) = SharedLayout::hold(&self.store.root) else {
            return false;
        };
        let Some(image) = StoredImage::read(&layout, &self.key).filter(StoredImage::is_native)
        else {
            return false;
        };
        // an image whose temporary count is unproven keeps tier 0 alive
        opts.max_temps.is_none()
            || image
                .meta()
                .is_some_and(|meta| !meta.exceeds_temp_budget(opts))
    }

    /// Loads a validated warm JIT `.wscode` image and its paired metadata for `input`, returning
    /// [`WarmLookup::BudgetExceeded`] when the cached model exceeds `opts.max_temps`, or
    /// [`WarmLookup::Miss`] when either file is missing, corrupt, mismatched, or incompatible so
    /// the caller cleanly falls back to compiling
    pub(crate) fn warm_jit(&self, input: &CompilerInput<'_>, opts: CompileOptions) -> WarmLookup {
        let jit_plan = crate::dispatch::Engine::Jit.compilation(opts);
        if !self.store.limits.serves_images(opts)
            || self.successor_sink != jit_plan.successor_sink
            || input.identity.id != self.startup
            || input.request != cached_request()
        {
            return WarmLookup::Miss;
        }
        let Ok(layout) = SharedLayout::hold(&self.store.root) else {
            return WarmLookup::Miss;
        };
        load_warm_jit(
            &layout,
            &self.key,
            input.identity.clone(),
            input.request,
            opts,
        )
    }

    /// Binds this pre-compile key to `package` once it is verified against `input`, reusing
    /// the key without rereading source files
    pub(crate) fn bind<'p>(
        self,
        input: &CompilerInput<'_>,
        package: &'p CompiledPackage,
    ) -> Option<Keyed<'p>>
    where
        's: 'p,
    {
        if self.successor_sink != package.successor_sink()
            || input.identity.id != self.startup
            || package.startup() != input.identity
        {
            return None;
        }
        let verdict = VerdictPackage::of(package)?;
        Some(Keyed {
            runner_key: key::package_key(&self.key, package),
            code_key: self.key,
            store: self.store,
            verdict,
        })
    }
}

/// The model the cache holds under `key`, once its image and metadata prove to be one pair
pub(super) fn load_warm_jit(
    layout: &SharedLayout,
    key: &Key,
    startup: StartupIdentity,
    request: CompileRequest,
    opts: CompileOptions,
) -> WarmLookup {
    let Some(image) = StoredImage::read(layout, key) else {
        return WarmLookup::Miss;
    };
    let Some(meta) = image.meta() else {
        return WarmLookup::Miss;
    };
    if meta.exceeds_temp_budget(opts) {
        return WarmLookup::BudgetExceeded;
    }
    let Some(artifact) = image.load() else {
        return WarmLookup::Miss;
    };
    let Some(model) = CachedModel::of_pair(meta, &artifact, startup, request) else {
        return WarmLookup::Miss;
    };
    image.touch();
    image.touch_meta();
    WarmLookup::Hit(Box::new(WarmJit {
        artifact,
        model,
        code: CodeUse::image(layout.root(), key, true),
    }))
}

/// One check's compiled package under its cache keys
pub(crate) struct Keyed<'s> {
    verdict: VerdictPackage<'s>,
    pub(super) store: &'s Store,
    /// Pre-compile key for JIT `.wscode` images (verified against the package's module on load)
    code_key: Key,
    /// Package-bound key for cached rustc runners
    pub(super) runner_key: Key,
}

impl Keyed<'_> {
    /// The compiled package bound to this cache key
    pub(crate) fn package(&self) -> &CompiledPackage {
        self.verdict.compiled()
    }

    /// The JIT code image the cache already holds, none on a miss: a warm check starts its
    /// search without compiling native code
    pub(crate) fn cached(&self) -> Option<(Artifact, CodeUse)> {
        self.held(TraceCode::Lazy)
    }

    /// As [`Self::cached`], requiring precompiled trace walks when the module defines slot
    /// functions
    pub(crate) fn cached_with_traced(&self) -> Option<(Artifact, CodeUse)> {
        self.held(TraceCode::Eager)
    }

    /// The JIT code image of `package`, from the cache or compiled and written there; none
    /// when the code cache is off or cannot be used, which leaves the JIT to compile it
    pub(crate) fn image(&self) -> Option<(Artifact, CodeUse)> {
        self.held_or_compiled(TraceCode::Lazy)
    }

    /// As [`Self::image`], compiling and persisting trace walks alongside the model image so
    /// warm walks skip recompiling `TraceWalk::Ordered`
    pub(crate) fn image_with_traced(&self) -> Option<(Artifact, CodeUse)> {
        self.held_or_compiled(TraceCode::Eager)
    }

    /// Whether rustc runners may be kept ([`Store::keeps_runners`])
    pub(crate) fn keeps_runners(&self) -> bool {
        self.store.keeps_runners()
    }

    fn held(&self, trace: TraceCode) -> Option<(Artifact, CodeUse)> {
        let artifact = self.entry().cached(trace).ok()??;
        Some((artifact, self.image_use(true)))
    }

    fn held_or_compiled(&self, trace: TraceCode) -> Option<(Artifact, CodeUse)> {
        if !self.store.keeps_images() {
            return None;
        }
        let (artifact, outcome) = self.entry().cached_or_compiled(trace).ok()?;
        let hit = match outcome {
            CacheOutcome::Hit => true,
            CacheOutcome::Published
            | CacheOutcome::LostRace
            | CacheOutcome::TooLarge
            | CacheOutcome::Disabled
            | CacheOutcome::NotKept => false,
        };
        Some((artifact, self.image_use(hit)))
    }

    fn entry(&self) -> ImageEntry<'_> {
        ImageEntry {
            root: &self.store.root,
            key: &self.code_key,
            verdict: self.verdict,
            limits: self.store.limits,
        }
    }

    fn image_use(&self, hit: bool) -> CodeUse {
        CodeUse::image(&self.store.root, &self.code_key, hit)
    }
}
