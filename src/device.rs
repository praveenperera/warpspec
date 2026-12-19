//! The one request and outcome boundary every GPU backend shares with the dispatcher
//!
//! Metal, CUDA through direct PTX and CUDA through NVRTC each run the plain breadth-first
//! search of `warpspec_gpu::bfs` and, when it stops at a check, the ordered trace walk of
//! `warpspec_trace`. A [`DeviceRequest`] binds a run to the supervisor's claim request and to
//! the verified artifact, its kernel code and metadata, before any kernel runs, so a run never
//! settles against a model or options it was not admitted for. [`settle`] is the single
//! owner that turns what the device reported into the canonical [`ExitClaim`] or a typed
//! [`DeviceStop`]
//!
//! [`ExitClaim`]: warpspec_abi::wire::claim::ExitClaim

use std::fmt;
use std::num::NonZeroU64;

use warpspec_abi::wire::NonEmpty;
use warpspec_abi::wire::claim::{Check, Request, Search};
use warpspec_lir::RunnableGpu;
use warpspec_lir::meta::{ChecksRefusal, ModelMeta, check_model_checks};

// each test crate that includes this boundary drives only its own backend's runner
#[allow(dead_code, unused_imports)]
#[path = "device/cuda.rs"]
pub mod cuda;
#[allow(dead_code, unused_imports)]
#[path = "device/metal.rs"]
pub mod metal;
#[path = "device/result.rs"]
mod result;

pub use result::{
    DeviceExit, DeviceStop, Disagreement, Evidence, LevelProgress, settle, settle_with,
};

/// The GPU backend a run uses
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backend {
    /// Apple's Metal, from MSL
    Metal,
    /// NVIDIA's CUDA, through the compiler that produced its kernels
    Cuda(CudaCompiler),
}

/// How the CUDA kernels were compiled
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CudaCompiler {
    /// PTX emitted directly from the lowered IR
    DirectPtx,
    /// CUDA C++ compiled at run time by NVRTC
    Nvrtc,
}

/// Names of the cfg's constraints, in configuration order, which the model's metadata does
/// not carry and a failure on a constraint must name
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ConstraintNames {
    /// `CONSTRAINT`
    pub state: Vec<NonEmpty>,
    /// `ACTION_CONSTRAINT`
    pub action: Vec<NonEmpty>,
}

/// Why a model's metadata cannot support a verdict
#[derive(Debug, PartialEq, Eq)]
pub enum Metadata {
    /// The initial-state evidence is malformed or incomplete
    Init(warpspec_lir::meta::InitError),
    /// The kernels skip or lack a check TLC makes
    Checks(ChecksRefusal),
    /// An invariant has no name to report it by
    UnnamedInvariant(usize),
}

impl From<ChecksRefusal> for Metadata {
    fn from(refusal: ChecksRefusal) -> Self {
        match refusal {
            ChecksRefusal::Init(e) => Self::Init(e),
            ChecksRefusal::SkippedPruned
            | ChecksRefusal::DroppedChecks
            | ChecksRefusal::MissingLiveness(_)
            | ChecksRefusal::PrunedLiveness
            | ChecksRefusal::SymmetryLiveness => Self::Checks(refusal),
        }
    }
}

impl fmt::Display for Metadata {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Init(e) => write!(f, "{e}"),
            Self::Checks(r) => write!(f, "{r}"),
            Self::UnnamedInvariant(i) => write!(f, "invariant {} has no name", i + 1),
        }
    }
}

/// How the supervisor's request differs from the model the device runs
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mismatch {
    /// The device runs only the plain breadth-first search
    Search(Search),
    /// The request's state width is not the model's
    Words { request: u64, model: usize },
    /// The request checks deadlock where the model does not, or the other way round
    Deadlock { request: bool, model: bool },
    /// Temporal verdicts do not cross this boundary
    Liveness,
    /// The request was admitted for another backend than the runner's
    Backend { request: Backend, runner: Backend },
    /// The runner was handed a model other than the verified one the request admitted
    Model,
    /// The request binds only the model's metadata, which no GPU runner runs: equal metadata
    /// does not make equal kernels
    Unbound,
}

impl fmt::Display for Mismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Search(s) => write!(f, "the GPU runs a breadth-first search, not {s:?}"),
            Self::Words { request, model } => write!(
                f,
                "the request has {request} words per state and the model {model}"
            ),
            Self::Deadlock { request, model } => write!(
                f,
                "the request checks deadlock {request} and the model {model}"
            ),
            Self::Liveness => f.write_str("the GPU search reports no temporal verdict"),
            Self::Backend { request, runner } => write!(
                f,
                "the request was admitted for {request:?}, not the {runner:?} runner"
            ),
            Self::Model => f.write_str(
                "the runner's model is not the verified GPU artifact the request admitted",
            ),
            Self::Unbound => {
                f.write_str("the request admitted metadata alone, not a verified GPU artifact")
            }
        }
    }
}

/// What a request was admitted for
#[derive(Clone, Copy, Debug)]
enum Admitted<'m> {
    /// Metadata alone, which settles a device's report but binds no kernel code
    Meta(&'m ModelMeta),
    /// The verified artifact whose code and metadata a runner must run
    Runnable(&'m RunnableGpu),
}

/// A GPU run bound to the supervisor's request and to the model it was admitted for
#[derive(Debug)]
pub struct DeviceRequest<'m> {
    backend: Backend,
    claim: Request,
    admitted: Admitted<'m>,
    invariants: Vec<NonEmpty>,
    constraints: ConstraintNames,
    trace_limit: NonZeroU64,
}

impl<'m> DeviceRequest<'m> {
    /// Admits `claim` on `backend` for the verified artifact `gpu`, before any kernel runs,
    /// as [`Self::new`] admits its metadata. A runner runs only the artifact whose dialect, code
    /// and metadata are this one's ([`Self::binds`])
    pub fn for_runnable(
        backend: Backend,
        claim: Request,
        gpu: &'m RunnableGpu,
        constraints: ConstraintNames,
        trace_limit: NonZeroU64,
    ) -> Result<Self, DeviceStop> {
        Self::admit(
            backend,
            claim,
            Admitted::Runnable(gpu),
            constraints,
            trace_limit,
        )
    }

    /// Admits `claim` on `backend` for the model `meta`, before any kernel runs: the model
    /// must keep every check TLC makes, name each invariant, and match the request's width
    /// and deadlock setting, and the request must be a breadth-first search without temporal
    /// checks. `trace_limit` bounds the states an ordered trace walk keeps. Metadata alone
    /// settles a device's report, but no GPU runner admits it: see [`Self::for_runnable`]
    pub fn new(
        backend: Backend,
        claim: Request,
        meta: &'m ModelMeta,
        constraints: ConstraintNames,
        trace_limit: NonZeroU64,
    ) -> Result<Self, DeviceStop> {
        Self::admit(
            backend,
            claim,
            Admitted::Meta(meta),
            constraints,
            trace_limit,
        )
    }

    fn admit(
        backend: Backend,
        claim: Request,
        admitted: Admitted<'m>,
        constraints: ConstraintNames,
        trace_limit: NonZeroU64,
    ) -> Result<Self, DeviceStop> {
        let meta = admitted.meta();
        check_model_checks(meta).map_err(|r| DeviceStop::Metadata(r.into()))?;
        let invariants = meta
            .invariant_names
            .iter()
            .enumerate()
            .map(|(i, name)| {
                NonEmpty::try_from(name.clone())
                    .map_err(|_| DeviceStop::Metadata(Metadata::UnnamedInvariant(i)))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let mismatch = match &claim.search {
            Search::Bfs => None,
            other @ (Search::Dfid { .. }
            | Search::Continue
            | Search::Simulate(_)
            | Search::Generate(_)) => Some(Mismatch::Search(other.clone())),
        }
        .or_else(|| {
            (claim.words.get() != meta.words as u64).then_some(Mismatch::Words {
                request: claim.words.get(),
                model: meta.words,
            })
        })
        .or_else(|| {
            (claim.deadlock != meta.check_deadlock).then_some(Mismatch::Deadlock {
                request: claim.deadlock,
                model: meta.check_deadlock,
            })
        })
        .or_else(|| claim.liveness.then_some(Mismatch::Liveness));
        if let Some(m) = mismatch {
            return Err(DeviceStop::Request(m));
        }
        Ok(Self {
            backend,
            claim,
            admitted,
            invariants,
            constraints,
            trace_limit,
        })
    }

    /// The backend the run uses
    pub fn backend(&self) -> Backend {
        self.backend
    }

    /// The supervisor's request every claim of this run binds to
    pub fn claim(&self) -> &Request {
        &self.claim
    }

    /// The model the run was admitted for
    pub fn meta(&self) -> &'m ModelMeta {
        self.admitted.meta()
    }

    /// Whether a runner may run `gpu` under this request: the request was admitted for a
    /// verified artifact, and `gpu` has its dialect, kernel code and metadata. A request for
    /// metadata alone binds no artifact
    pub fn binds(&self, gpu: &RunnableGpu) -> Result<(), Mismatch> {
        match self.admitted {
            Admitted::Meta(_) => Err(Mismatch::Unbound),
            Admitted::Runnable(admitted) => {
                let same = admitted.dialect() == gpu.dialect()
                    && admitted.code() == gpu.code()
                    && admitted.meta() == gpu.meta();
                if same { Ok(()) } else { Err(Mismatch::Model) }
            }
        }
    }

    /// The most states an ordered trace walk keeps
    pub fn trace_limit(&self) -> NonZeroU64 {
        self.trace_limit
    }

    fn invariant(&self, index: usize) -> Result<Check, DeviceStop> {
        named(&self.invariants, index, Evidence::UnknownInvariant(index))
    }

    fn constraint(&self, index: u32) -> Result<Check, DeviceStop> {
        named(
            &self.constraints.state,
            index as usize,
            Evidence::UnnamedConstraint(index),
        )
    }

    fn action_constraint(&self, index: u32) -> Result<Check, DeviceStop> {
        named(
            &self.constraints.action,
            index as usize,
            Evidence::UnnamedActionConstraint(index),
        )
    }
}

impl<'m> Admitted<'m> {
    fn meta(self) -> &'m ModelMeta {
        match self {
            Self::Meta(meta) => meta,
            Self::Runnable(gpu) => gpu.meta(),
        }
    }
}

fn named(names: &[NonEmpty], index: usize, missing: Evidence) -> Result<Check, DeviceStop> {
    let name = names.get(index).ok_or(DeviceStop::Evidence(missing))?;
    let index = u32::try_from(index).map_err(|_| DeviceStop::Evidence(Evidence::Index))?;
    Ok(Check {
        index,
        name: name.clone(),
    })
}
