//! Run a model built in this process through the host's model ABI: the host's own claim
//! search (`warpspec_host::model_abi::claim_alone`) over a table whose callbacks call code
//! compiled here, settled through the child runner's decoder ([`super::in_process`])
//!
//! This module walks no state and builds no trace: the host's drivers search, and the
//! supervisor alone turns the [`HostExit`] into a report. It owns what admits a table to a
//! run: the state width the host's drivers take and the model the request names, both checked
//! before any of the model's code runs. The host keeps one installed model per process, so a
//! run holds it alone and leaves nothing installed behind it

use std::any::Any;
use std::fmt;
use std::panic::{AssertUnwindSafe, catch_unwind};

use color_eyre::eyre::{Report, eyre};
use warpspec_abi::wire::claim::Request;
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

/// A model ABI table built in this process, admitted to one claim request: its width is one the
/// host's drivers take and the request's, and the request names it
pub struct Admitted<'t> {
    vt: &'t ModelVTable,
    width: Width,
    code: ModelCode,
    extras: Extras,
    request: Request,
}

impl<'t> Admitted<'t> {
    /// Admits the table `vt` of a model named `name` whose states are `words` words to the run
    /// `request` asks for, or refuses it, before any callback of the table runs
    ///
    /// # Safety
    /// `vt` and everything it points at, and `extras`' callbacks, must follow the host's model
    /// ABI (`warpspec_host::model_abi::install_with`) for as long as `'t` lasts, over
    /// `words`-word states, with `code` naming the model's code
    pub unsafe fn new(
        vt: &'t ModelVTable,
        name: &str,
        words: usize,
        code: ModelCode,
        extras: Extras,
        request: &Request,
    ) -> Result<Self, Refusal> {
        let width = Width::of(words).map_err(Refusal::Width)?;
        if request.words.get() != words as u64 {
            return Err(Refusal::Words {
                request: request.words.get(),
                model: words,
            });
        }
        if request.model.as_str() != name {
            return Err(Refusal::Model {
                request: request.model.as_str().to_owned(),
                model: name.to_owned(),
            });
        }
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
        super::in_process(&self.request, |request| {
            let exit = catch_unwind(AssertUnwindSafe(|| {
                // SAFETY: `new`'s contract keeps the table valid for `'t`, which this borrow
                // is within, and the session calls none of it after it returns
                unsafe {
                    model_abi::claim_alone(self.vt, self.width, self.code, self.extras, &request)
                }
            }))
            .map_err(|p| eyre!("the model stopped the host: {}", panic_text(p.as_ref())))??;
            exit.encode()
        })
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
