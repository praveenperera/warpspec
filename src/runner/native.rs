//! Run a model built in this process through the host's model ABI: the host's own claim
//! search (`warpspec_host::model_abi::claim_alone`) over a table whose callbacks call code
//! compiled here, settled through the child runner's decoder ([`super::in_process`])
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

use color_eyre::eyre::{Report, eyre};
use warpspec_abi::wire::claim::{Request, SearchRefusal};
use warpspec_host::HostExit;
use warpspec_host::generated::ModelCode;
use warpspec_host::model_abi::{self, Extras, ModelVTable, Width, WidthRefusal};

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
    /// The host stopped, or the model broke the ABI's contract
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
pub struct Admission {
    width: Width,
}

impl Admission {
    /// Admits a model checking `checks` to `request`, or refuses it with the first mismatch:
    /// the state width the host's drivers take, then what [`Checks::admit`] checks
    pub fn check(checks: Checks<'_>, request: &Request) -> Result<Self, Refusal> {
        let width = Width::of(checks.words).map_err(Refusal::Width)?;
        checks.admit(request)?;
        Ok(Self { width })
    }

    /// The width the host's drivers run the model at
    pub fn width(self) -> Width {
        self.width
    }
}

/// A model ABI table built in this process, admitted to one claim request ([`Admission`])
pub struct Admitted<'t> {
    vt: &'t ModelVTable,
    width: Width,
    code: ModelCode,
    extras: Extras,
    request: Request,
}

impl<'t> Admitted<'t> {
    /// Admits the table `vt` of a model checking `checks` to the run `request` asks for, or
    /// refuses it, before any callback of the table runs
    ///
    /// # Safety
    /// `vt` and everything it points at, and `extras`' callbacks, must follow the host's model
    /// ABI (`warpspec_host::model_abi::install_with`) for as long as `'t` lasts, over
    /// `checks.words`-word states, with `code` naming the model's code
    pub unsafe fn new(
        vt: &'t ModelVTable,
        checks: Checks<'_>,
        code: ModelCode,
        extras: Extras,
        request: &Request,
    ) -> Result<Self, Refusal> {
        let width = Admission::check(checks, request)?.width();
        Ok(Self {
            vt,
            width,
            code,
            extras,
            request: request.clone(),
        })
    }

    /// The width the host's drivers run the model at
    pub fn width(&self) -> Width {
        self.width
    }

    /// The request the table was admitted to
    pub fn request(&self) -> &Request {
        &self.request
    }

    /// Runs the host's claim search over the model, alone in this process, and settles its
    /// exit through the child runner's decoder; a panic in host code stops the run with no
    /// exit and leaves no model installed (the table's `extern "C"` callbacks cannot unwind
    /// across FFI)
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
                // SAFETY: `new`'s contract keeps the table valid for `'t`, which this borrow
                // is within, and the session calls none of it after it returns
                unsafe {
                    model_abi::claim_alone(
                        self.vt,
                        self.width,
                        self.code,
                        self.extras.clone(),
                        &request,
                        &storage,
                    )
                }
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
