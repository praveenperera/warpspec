//! Run a model compiled in this process under the host's own claim search
//! (`warpspec_host::compiled::claim_alone`), settled through the child runner's decoder ([`super::in_process`])
//!
//! This module walks no state and builds no trace: the host's drivers search, and the
//! supervisor alone turns the [`HostExit`] into a report. It owns what admits a model to a
//! run ([`Admission`]): the state width the host's drivers take, and the request's model,
//! width, deadlock and liveness checking and search, all checked before any of the model's
//! code is compiled or runs. The host keeps one installed model per process, so a run holds it
//! alone and leaves nothing installed behind it

use std::any::Any;
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Arc;

use color_eyre::eyre::{Report, eyre};
use warpspec_abi::wire::claim::{Request, SearchRefusal};
use warpspec_host::HostExit;
use warpspec_host::compiled::{self, CompiledCode, ModelFacts, Width, WidthRefusal};

/// Why a model was refused before any of its code ran
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The model's states are wider than the host's drivers hold
    Width(WidthRefusal),
    /// The request admitted another state width than the model's
    Words { request: u64, model: usize },
    /// The request names another model
    Model { request: String, model: String },
    /// The request disagrees with the package on what it checks
    Request(&'static str),
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Width(w) => w.fmt(f),
            Self::Words { request, model } => write!(
                f,
                "the request admits {request}-word states and the model's are {model} words"
            ),
            Self::Model { request, model } => {
                write!(f, "the request names model {request}, not {model}")
            }
            Self::Request(why) => write!(f, "the request does not match the package: {why}"),
        }
    }
}

impl From<SearchRefusal> for Refusal {
    fn from(r: SearchRefusal) -> Self {
        Self::Request(r.what())
    }
}

/// Why a native run gave no [`HostExit`]
#[derive(Debug)]
pub enum NativeError {
    /// Refused before any of the model's code ran
    Refused(Refusal),
    /// The host stopped, or the model broke its contract
    Host(Report),
}

impl fmt::Display for NativeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Refused(r) => r.fmt(f),
            Self::Host(e) => write!(f, "{e:#}"),
        }
    }
}

impl std::error::Error for NativeError {}

impl From<Refusal> for NativeError {
    fn from(r: Refusal) -> Self {
        Self::Refused(r)
    }
}

/// What a model checks, as its package says, which a claim request must match
#[derive(Clone, Copy, Debug)]
pub struct Checks<'a> {
    /// The model's name, which the host finds it by
    pub name: &'a str,
    /// Words per state
    pub words: usize,
    /// Whether the model checks for deadlock
    pub deadlock: bool,
    /// Whether a run of the model checks temporal properties
    pub liveness: bool,
}

impl Checks<'_> {
    /// Whether `request` asks for exactly what the model checks, or its first mismatch: the
    /// request's width, its model, its deadlock and liveness checking, then its search
    /// ([`Request::admit_search`]). Every CPU runner admits a request through this alone
    pub fn admit(&self, request: &Request) -> Result<(), Refusal> {
        if request.words.get() != self.words as u64 {
            return Err(Refusal::Words {
                request: request.words.get(),
                model: self.words,
            });
        }
        if request.model.as_str() != self.name {
            return Err(Refusal::Model {
                request: request.model.as_str().to_owned(),
                model: self.name.to_owned(),
            });
        }
        if request.deadlock != self.deadlock {
            return Err(Refusal::Request("deadlock checking"));
        }
        if request.liveness != self.liveness {
            return Err(Refusal::Request("liveness checking"));
        }
        request.admit_search()?;
        Ok(())
    }
}

/// A model of [`Checks`] admitted to one claim request: the host's drivers take its width,
/// and the request names it and asks for exactly what it checks, in a search a runner answers
#[derive(Clone, Copy, Debug)]
pub struct Admission(());

impl Admission {
    /// Admits a model checking `checks` to `request`, or refuses it with the first mismatch:
    /// the state width the host's drivers take, then what [`Checks::admit`] checks
    pub fn check(checks: Checks<'_>, request: &Request) -> Result<Self, Refusal> {
        Width::of(checks.words).map_err(Refusal::Width)?;
        checks.admit(request)?;
        Ok(Self(()))
    }
}

/// A model compiled in this process, admitted to one claim request ([`Admission`])
pub struct Admitted {
    facts: Arc<ModelFacts>,
    code: Arc<dyn CompiledCode>,
    request: Request,
}

impl Admitted {
    /// Admits the model of `facts` and `code` to the run `request` asks for, or refuses it, before
    /// any of its code runs. `liveness` is whether its package checks temporal properties
    pub fn new(
        facts: Arc<ModelFacts>,
        code: Arc<dyn CompiledCode>,
        liveness: bool,
        request: &Request,
    ) -> Result<Self, Refusal> {
        let checks = Checks {
            name: &facts.name,
            words: facts.words,
            deadlock: facts.check_deadlock,
            liveness,
        };
        Admission::check(checks, request)?;
        Ok(Self {
            facts,
            code,
            request: request.clone(),
        })
    }

    /// Runs the host's claim search over the model, alone in this process, and settles its
    /// exit through the child runner's decoder; a panic in host code stops the run with no
    /// exit and leaves no model installed
    pub fn search(&self) -> Result<HostExit, NativeError> {
        self.search_with(&warpspec_host::Storage::default())
    }

    /// Search with this run's explicit storage policy
    pub fn search_with(&self, storage: &warpspec_host::Storage) -> Result<HostExit, NativeError> {
        // only the claim needs the child's strict decoder. The steps of a state graph are as
        // many as the search took, and their reader checks them
        let mut graph = None;
        let settled = super::in_process(&self.request, |request| {
            let storage = storage.clone().resolve()?;
            let mut exit = catch_unwind(AssertUnwindSafe(|| {
                compiled::claim_alone(
                    Arc::clone(&self.facts),
                    Arc::clone(&self.code),
                    &request,
                    &storage,
                )
            }))
            .map_err(|p| eyre!("the model stopped the host: {}", panic_text(p.as_ref())))??;
            graph = exit.take_graph();
            exit.encode()
        });
        settled
            .map(|exit| exit.with_graph(graph))
            .map_err(NativeError::Host)
    }
}

/// What a panic said, when it said it as text
fn panic_text(p: &(dyn Any + Send)) -> &str {
    p.downcast_ref::<&str>()
        .copied()
        .or_else(|| p.downcast_ref::<String>().map(String::as_str))
        .unwrap_or("a panic with no message")
}
