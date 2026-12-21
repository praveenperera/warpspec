//! Compile explicit backend test inputs without repeating startup for each request

use std::{fmt, fs, io, sync::Arc};

use warpspec_gen::pipeline::{
    self, CompileOptions, CompileRequest, CompiledPackage, lower::LowerError,
};
use warpspec_interp::{
    CompileDecline, Limits, Options, RunConfig, StartupOutcome, StartupReport, StartupSnapshot,
    Stop, startup,
};

/// Why startup did not produce a reusable snapshot
#[derive(Debug)]
pub enum StartupError {
    /// The source files could not be prepared
    Files(io::Error),
    /// The interpreter could not load or start the check
    Stopped(Stop),
    /// Startup itself gave the verdict, before a search was possible
    Settled(Box<StartupReport>),
    /// The interpreter could not freeze startup
    Declined(CompileDecline),
}

impl fmt::Display for StartupError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Files(error) => write!(f, "fixture files: {error}"),
            Self::Stopped(stop) => write!(f, "startup stopped: {stop:?}"),
            Self::Settled(report) => write!(f, "startup verdict: {:?}", report.verdict),
            Self::Declined(reason) => write!(f, "snapshot declined: {reason}"),
        }
    }
}

/// Why a recorded fixture did not produce a package for a request
#[derive(Debug)]
pub enum CompileError {
    /// The snapshot cannot supply the requested compiler input
    Input(CompileDecline),
    /// The compiler declined the input or found an internal error
    Compile(LowerError),
}

impl fmt::Display for CompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Input(reason) => write!(f, "compiler input declined: {reason}"),
            Self::Compile(error) => write!(f, "{error}"),
        }
    }
}

/// One recorded startup shared by all compilations of this fixture
pub struct Fixture(Arc<StartupSnapshot>);

impl Fixture {
    /// Start a module under its own file name so the real loader checks its header
    pub fn load(name: &str, tla: &str, cfg: &str) -> Result<Self, StartupError> {
        Self::load_with(name, tla, cfg, Options::default())
    }

    /// [`Fixture::load`] under the checker options `options`, such as TLC's `-maxSetSize`
    pub fn load_with(
        name: &str,
        tla: &str,
        cfg: &str,
        options: Options,
    ) -> Result<Self, StartupError> {
        if name.is_empty() || !name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
            return Err(StartupError::Files(io::Error::new(
                io::ErrorKind::InvalidInput,
                "expected a module name",
            )));
        }
        let dir = tempfile::tempdir().map_err(StartupError::Files)?;
        let spec = dir.path().join(format!("{name}.tla"));
        let config = dir.path().join(format!("{name}.cfg"));
        fs::write(&spec, tla).map_err(StartupError::Files)?;
        fs::write(&config, cfg).map_err(StartupError::Files)?;
        startup(
            &spec,
            &config,
            RunConfig::recorded(options, Limits::default()),
            |outcome| {
                Ok(match outcome {
                    StartupOutcome::Settled(report) => Err(StartupError::Settled(Box::new(report))),
                    StartupOutcome::Ready(ready) => ready
                        .snapshot()
                        .map(Arc::clone)
                        .map(Self)
                        .map_err(|reason| StartupError::Declined(reason.clone())),
                })
            },
        )
        .map_err(StartupError::Stopped)?
    }

    /// Compile for exactly the requested purpose, target and effect grant
    pub fn compile(
        &self,
        request: CompileRequest,
        options: CompileOptions,
    ) -> Result<CompiledPackage, CompileError> {
        let input = self
            .0
            .compiler_input(request)
            .map_err(CompileError::Input)?;
        pipeline::compile(&input, options).map_err(CompileError::Compile)
    }
}
