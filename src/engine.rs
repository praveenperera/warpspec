//! The engine that runs a compiled CPU search: the model's Cranelift code, in this process
//!
//! Everything `dispatch` and `conform` know of a compiled engine is here: the names a user sees,
//! what the code cache keeps for it, and a [`Prepared`] model ready to run. `crates/reference`
//! puts a module of the same shape in this one's place, so its rustc engine goes through the
//! product's own dispatch and report

use crate::{
    cache::{CachedModel, CodeUse, InputKey, Keyed, Store},
    dispatch::{CachedImage, Path, Ran, Run, TraceWalks, cpu_plan},
    progress, report,
    runner::{
        Conformance,
        jit::{CachedInputs, JitError, JitRun},
        native::Refusal,
        storage::Storage,
    },
};
use color_eyre::eyre::Result as EyreResult;
use serde::de::DeserializeOwned;
use std::time::Instant;
use warpspec_abi::wire::claim::{EngineStop, Request, SearchExit, Stop};
use warpspec_cranelift::wscode::Artifact;
use warpspec_gen::pipeline::{CompileOptions, CompiledPackage};
use warpspec_host::{HostExit, conform::Match};
use warpspec_interp::{CompilerInput, LiveEffects, PackedModel, ReadyRun};
use warpspec_lir::VerifiedModule;

/// What `--cpu-backend` and a report's `cpu_backend` call the engine
pub(crate) const NAME: &str = "jit";
/// Other names `--cpu-backend` takes for it
pub(crate) const ALIASES: [&str; 1] = ["cranelift"];
/// What progress lines call its search
pub(crate) const SEARCH: &str = "Cranelift JIT";
/// What messages call its runner
pub(crate) const RUNNER: &str = "JIT";

/// The key `cache` files the engine's code for `input` under, none where it keeps none
pub(crate) fn input_key<'a>(
    cache: Option<&'a Store>,
    ready: &ReadyRun<'_, LiveEffects>,
    input: &CompilerInput<'_>,
    opts: CompileOptions,
) -> Option<InputKey<'a>> {
    cache.filter(|store| store.keeps_images())?.input_key(
        ready.source_deps(),
        input,
        cpu_plan(opts),
    )
}

/// A model and request the engine admitted, before any of the model's code runs
pub(crate) struct Prepared {
    jit: Box<JitRun>,
    /// The cache entry that holds the code, if any
    code: Option<CodeUse>,
}

impl Prepared {
    /// `package` made ready for `request`, its native code `warm`'s where the caller already
    /// read it from the cache, else from the cache entry `keyed` names when there is one,
    /// compiled and kept with what `traces` asks for
    pub(crate) fn of(
        package: &CompiledPackage,
        request: &Request,
        warm: Option<CachedImage>,
        keyed: Option<&Keyed<'_>>,
        traces: TraceWalks,
        output: &mut report::Output,
    ) -> Result<Self, Run> {
        let building = Instant::now();
        let prepared = Self::compiled(package, request, warm, keyed, traces)?;
        if !prepared.code.as_ref().is_some_and(|code| code.hit) {
            output.spent_building(building.elapsed());
        }
        Ok(prepared)
    }

    /// As [`Self::of`], for a model that matches a log and makes no check's report
    pub(crate) fn conforming(
        package: &CompiledPackage,
        request: &Request,
        keyed: Option<&Keyed<'_>>,
    ) -> Result<Self, Run> {
        Self::compiled(package, request, None, keyed, TraceWalks::OnDemand)
    }

    fn compiled(
        package: &CompiledPackage,
        request: &Request,
        warm: Option<CachedImage>,
        keyed: Option<&Keyed<'_>>,
        traces: TraceWalks,
    ) -> Result<Self, Run> {
        let mut code = None;
        let image = || {
            let (artifact, used) = warm.or_else(|| {
                let keyed = keyed?;
                match traces {
                    TraceWalks::InImage => keyed.image_with_traced(),
                    TraceWalks::OnDemand => keyed.image(),
                }
            })?;
            code = Some(used);
            Some(artifact)
        };
        let jit = JitRun::with_image(package, request, image)?;
        Ok(Self {
            jit: Box::new(jit),
            code,
        })
    }

    /// A model the cache holds whole, which calls `lazy_module` only where a trace walk, an
    /// overflow diagnostic or a pruned decoder needs the verified module
    pub(crate) fn cached(
        model: &CachedModel,
        artifact: Artifact,
        code: CodeUse,
        request: &Request,
        lazy_module: impl FnOnce() -> Result<VerifiedModule, String> + Send + 'static,
    ) -> Result<Self, Run> {
        let inputs = CachedInputs {
            name: model.name(),
            startup_id: model.startup().id,
            artifact_id: model.artifact_id(),
            meta: &model.meta,
            layout: &model.layout,
            intern: model.intern.as_ref(),
            init_stop: model.init_stop.as_ref(),
            checks_liveness: model.checks_liveness,
        };
        Ok(Self {
            jit: Box::new(JitRun::from_cached(inputs, artifact, request, lazy_module)?),
            code: Some(code),
        })
    }

    /// The exit of the search on `storage`, bound to its request
    pub(crate) fn search(&self, storage: &Storage) -> Result<HostExit, Run> {
        self.jit
            .search_with(storage)
            .map_err(|e| Run::Failed(format!("the JIT runner failed: {e}")))
    }

    /// [`Self::search`] announced to `output`, with the trace walks it compiled kept in the
    /// `cache` beside the code it ran
    pub(crate) fn run(
        self,
        storage: &Storage,
        cache: Option<&Store>,
        keyed: Option<&Keyed<'_>>,
        output: &mut report::Output,
    ) -> Result<Ran, Run> {
        output.start(Path::Compiled);
        let Self { jit, code } = &self;
        let had_traced = jit.has_traced();
        if !had_traced && cache.is_some_and(Store::keeps_images) && code.is_some() {
            jit.capture_traced();
        }
        let drivers = progress::drivers();
        let exit = self.search(storage)?;
        drop(drivers);
        output.spent_building(jit.compiled_on_demand());
        let internal_stop = matches!(
            exit.claim().outcome(),
            SearchExit::Stopped(EngineStop {
                reason: Stop::Internal { .. },
                ..
            })
        );
        let traces = if had_traced {
            TraceWalks::InImage
        } else if !internal_stop
            && let Some(traced) = jit.take_built_traced()
            && let (Some(store), Some(code)) = (cache, code)
            && store.persist_traced(&code.key, traced, keyed.map(Keyed::package))
        {
            TraceWalks::InImage
        } else {
            TraceWalks::OnDemand
        };
        output.cached(self.code);
        Ok(Ran { exit, traces })
    }

    /// The cache entry `--build-only` left the code in, none with the cache off
    pub(crate) fn built(self, _: &mut report::Output) -> Result<Option<CodeUse>, Run> {
        Ok(self.code)
    }

    /// The reply of matching a log on the model. The second argument is the log as read, which
    /// an engine in another process parses for itself
    pub(crate) fn conform<T: DeserializeOwned>(
        &self,
        job: Match<'_>,
        _: &str,
    ) -> EyreResult<Conformance<T>> {
        Ok(serde_json::from_value(self.jit.conform(job)?)?)
    }
}

impl From<JitError> for Run {
    fn from(e: JitError) -> Self {
        match e {
            JitError::Lowering(_) | JitError::Refused(Refusal::Width(_)) => {
                Self::Declined(e.to_string())
            }
            JitError::Host(_)
            | JitError::Compile(_)
            | JitError::Probe
            | JitError::Target(_)
            | JitError::Refused(
                Refusal::Request(_) | Refusal::Model { .. } | Refusal::Words { .. },
            ) => Self::Failed(e.to_string()),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_probe_offered_as_a_runner_is_a_failure_and_no_decline() {
        assert!(matches!(Run::from(JitError::Probe), Run::Failed(_)));
    }
}
