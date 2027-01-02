//! The engine the reference runs a compiled CPU search on, in the place of the product's
//! `src/engine.rs`: a runner rustc builds, from the store every run of this checkout shares. It
//! keeps nothing in the product's code cache and reads no code there

use crate::{
    cache::{CachedModel, CodeUse, InputKey, Keyed, Store as CodeCache, key::Key},
    dispatch::{CachedImage, Path, Ran, Run, TraceWalks},
    progress, report,
    runner::{Conformance, storage::Storage},
    rustc::{self, Refused, Source, child},
    store::{Store, Stored},
};
use color_eyre::eyre::{Report, Result as EyreResult};
use serde::de::DeserializeOwned;
use std::time::Instant;
use warpspec_abi::wire::claim::Request;
use warpspec_cranelift::wscode::Artifact;
use warpspec_gen::pipeline::{CompileOptions, CompiledPackage};
use warpspec_host::{HostExit, conform::Match};
use warpspec_interp::{CompilerInput, LiveEffects, ReadyRun};
use warpspec_lir::VerifiedModule;

pub(crate) const NAME: &str = "rustc";
pub(crate) const ALIASES: [&str; 0] = [];
pub(crate) const SEARCH: &str = "rustc runner";
pub(crate) const RUNNER: &str = "rustc";

pub(crate) fn input_key<'a>(
    _: Option<&'a CodeCache>,
    _: &ReadyRun<'_, LiveEffects>,
    _: &CompilerInput<'_>,
    _: CompileOptions,
) -> Option<InputKey<'a>> {
    None
}

/// The generated model of an admitted package and request, before rustc builds it
pub(crate) struct Prepared(Source);

impl Prepared {
    pub(crate) fn of(
        package: &CompiledPackage,
        request: &Request,
        _: Option<CachedImage>,
        _: Option<&Keyed<'_>>,
        _: TraceWalks,
        _: &mut report::Output,
    ) -> Result<Self, Run> {
        Ok(Self(rustc::prepare(package, request)?))
    }

    pub(crate) fn conforming(
        package: &CompiledPackage,
        request: &Request,
        _: Option<&Keyed<'_>>,
    ) -> Result<Self, Run> {
        Ok(Self(rustc::prepare(package, request)?))
    }

    /// Refuses code of the product's cache, which the caller then compiles the model without
    pub(crate) fn cached(
        _: &CachedModel,
        _: Artifact,
        _: CodeUse,
        _: &Request,
        _: impl FnOnce() -> Result<VerifiedModule, String> + Send + 'static,
    ) -> Result<Self, Run> {
        Err(Run::Declined("the reference runs no cached code".into()))
    }

    pub(crate) fn search(&self, storage: &Storage) -> Result<HostExit, Run> {
        search(&self.stored().map_err(failed)?, storage)
    }

    pub(crate) fn run(
        self,
        storage: &Storage,
        _: Option<&CodeCache>,
        _: Option<&Keyed<'_>>,
        output: &mut report::Output,
    ) -> Result<Ran, Run> {
        output.start(Path::Compiled);
        let stored = self.build(output)?;
        let exit = search(&stored, storage)?;
        output.cached(entry(stored));
        Ok(Ran {
            exit,
            traces: TraceWalks::OnDemand,
        })
    }

    pub(crate) fn built(self, output: &mut report::Output) -> Result<Option<CodeUse>, Run> {
        self.build(output).map(entry)
    }

    pub(crate) fn conform<T: DeserializeOwned>(
        &self,
        job: Match<'_>,
        text: &str,
    ) -> EyreResult<Conformance<T>> {
        child::conform_child(&self.stored()?.runner, job, text)
    }

    fn build(&self, output: &mut report::Output) -> Result<Stored, Run> {
        let building = Instant::now();
        let stored = self.stored().map_err(failed)?;
        if !stored.hit {
            output.spent_building(building.elapsed());
        }
        Ok(stored)
    }

    fn stored(&self) -> EyreResult<Stored> {
        Store::of_checkout()?.runner(&self.0)
    }
}

fn search(stored: &Stored, storage: &Storage) -> Result<HostExit, Run> {
    let cwd = std::env::current_dir().map_err(|e| failed(e.into()))?;
    let take = progress::active().then_some(progress_line as child::TakeLine);
    let exit = stored.runner.run_watched(&cwd, storage, take);
    progress::pause();
    exit.map_err(failed)
}

/// The store's entry as a report names a cache entry
fn entry(Stored { key, dir, hit, .. }: Stored) -> Option<CodeUse> {
    Key::parse(&key).map(|key| CodeUse { key, hit, dir })
}

fn failed(e: Report) -> Run {
    Run::Failed(format!("the rustc runner failed: {e:#}"))
}

/// Takes a line of a runner's stderr: a progress line is recorded and consumed (true), and
/// any other is left for the runner's log (false)
fn progress_line(line: &str) -> bool {
    match warpspec_host::progress::Event::parse(line) {
        Some(Some(event)) => progress::from_drivers(event),
        Some(None) => {}
        None => return false,
    }
    true
}

impl From<Refused> for Run {
    fn from(e: Refused) -> Self {
        match e {
            Refused::Emit(_) => Self::Declined(e.to_string()),
            Refused::Probe | Refused::Target(_) | Refused::Request(_) => {
                Self::Failed(e.to_string())
            }
        }
    }
}
