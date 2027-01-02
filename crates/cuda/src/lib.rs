//! CUDA breadth-first search and simulation on NVIDIA GPUs
//!
//! [`Model::from_module`] derives the host tables from verified IR. [`compile_direct`]
//! emits PTX from that same IR. [`compile`] lowers it to CUDA C++ on demand and
//! invokes NVRTC. Both load their kernels through the CUDA driver at run time.

#![warn(clippy::dbg_macro, clippy::todo, clippy::fn_params_excessive_bools)]

pub mod compile;
pub mod driver;
pub mod live;
pub mod nvrtc;
#[cfg(feature = "planted")]
pub mod planted;
pub mod search;
pub mod sim;
mod spill;
pub mod trace;

use std::fmt;
use std::sync::OnceLock;
use warpspec_lir::gpu::{Blocker, step_rule_source};
use warpspec_lir::meta::{ChecksRefusal, check_model_checks};
use warpspec_lir::{Dialect, GpuModule, RunnableGpu, VerdictReady, program_head};
use warpspec_store::cset;

pub use compile::{
    CompileError, Compiler, Kernels, compile, compile_direct, compile_direct_program,
    compile_program,
};
pub use warpspec_cachefile::CacheDir;
pub use warpspec_gpu::sim::StepRule;
pub use warpspec_lir::meta::{ModelMeta, Stop};

/// Types and helpers every model sees, after [`program_head`]; `WS_HOST` builds it for
/// a host C++ compiler instead of NVRTC
pub const PRELUDE: &str = include_str!("../cu/prelude.cuh");
/// The BFS kernels, compiled after the model
pub const KERNELS: &str = include_str!("../cu/bfs.cuh");
/// The random-walk kernels of `--simulate`, compiled after the model in place of the BFS's
pub const SIM_KERNELS: &str = include_str!("../cu/sim.cuh");

/// Which kernels a model's program holds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Program {
    /// The breadth-first search's, cu/bfs.cuh
    Search,
    /// The random walks of `--simulate` and `--generate`, cu/sim.cuh, choosing each step by a
    /// rule fixed when they compile
    Simulate(StepRule),
}

/// Wrap CUDA C++ model source with its word count, constants, prelude and the search kernels for
/// raw NVRTC compilation checks outside verdict execution
pub fn format_program_source(words: usize, ordered_seed: bool, cu: &str) -> String {
    wrap(words, ordered_seed, cu, "", KERNELS)
}

/// `rule` holds what the kernels read after the model
fn wrap(words: usize, ordered_seed: bool, cu: &str, rule: &str, kernels: &str) -> String {
    format!(
        "{}#define WS_ORDERED_SEED {}\n{PRELUDE}\n{cu}\n{rule}{kernels}",
        program_head(words, Dialect::Cuda),
        u8::from(ordered_seed),
    )
}

/// Why a verified GPU module seals into no CUDA model a verdict can come from
#[derive(Debug, PartialEq, Eq)]
pub enum ModelRefusal {
    /// The kernels skip or lack a check TLC makes
    Checks(ChecksRefusal),
    /// The module maps no slot to a TLC action, so no trace can name the action of a step
    NoSlots,
}

impl fmt::Display for ModelRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Checks(r) => write!(f, "{r}"),
            Self::NoSlots => f.write_str("the model maps no slot to a TLC action"),
        }
    }
}

impl std::error::Error for ModelRefusal {}

#[derive(Clone, Debug)]
enum ModelInner {
    Verified {
        module: Box<GpuModule<VerdictReady>>,
        meta: Box<ModelMeta>,
        source: OnceLock<Result<String, Blocker>>,
    },
    #[cfg(test)]
    Raw { meta: Box<ModelMeta>, cu: String },
}

/// A verdict-ready CUDA model sealed from a verified GPU module. Code,
/// host metadata, and verified LIR remain bound together and read-only.
///
/// ```compile_fail
/// use warpspec_cuda::{Model, ModelMeta};
/// fn forge(meta: ModelMeta, cu: String) -> Model {
///     Model { meta, cu }
/// }
/// ```
///
/// ```compile_fail
/// use warpspec_cuda::Model;
/// fn mutate(mut model: Model, probe: String) {
///     model.cu = probe;
/// }
/// ```
#[derive(Clone, Debug)]
pub struct Model {
    inner: ModelInner,
}

impl Model {
    /// Bind the host tables to the verified module without emitting CUDA C++, refused when
    /// they skip a check TLC makes or map no slot to an action, so a sealed model always
    /// carries its own checks
    pub fn from_module(module: GpuModule<VerdictReady>, name: &str) -> Result<Self, ModelRefusal> {
        let model = Self::verified(module, name, OnceLock::new());
        let meta = model.meta();
        check_model_checks(meta).map_err(ModelRefusal::Checks)?;
        if meta.tlc_action_ids.is_empty() {
            return Err(ModelRefusal::NoSlots);
        }
        Ok(model)
    }

    fn verified(
        module: GpuModule<VerdictReady>,
        name: &str,
        source: OnceLock<Result<String, Blocker>>,
    ) -> Self {
        let meta = ModelMeta::new(
            name,
            &module,
            warpspec_lir::meta::Liveness::of_module(&module.live),
        );
        Self {
            inner: ModelInner::Verified {
                module: Box::new(module),
                meta: Box::new(meta),
                source,
            },
        }
    }

    /// Build a CUDA model from a sealed verdict-ready GPU artifact, refusing any other dialect
    pub fn from_runnable(gpu: &RunnableGpu) -> Result<Self, warpspec_lir::DialectMismatch> {
        gpu.require_dialect(Dialect::Cuda)?;
        Ok(Self::verified(
            gpu.module().clone(),
            &gpu.meta().name,
            OnceLock::from(Ok(gpu.code().to_owned())),
        ))
    }

    /// `module` bound to host tables that may disagree with it, as no constructor allows
    #[cfg(test)]
    pub(crate) fn mismatched_for_test(module: GpuModule<VerdictReady>, meta: ModelMeta) -> Self {
        Self {
            inner: ModelInner::Verified {
                module: Box::new(module),
                meta: Box::new(meta),
                source: OnceLock::new(),
            },
        }
    }

    #[cfg(test)]
    pub(crate) fn raw_for_test(meta: ModelMeta, cu: String) -> Self {
        Self {
            inner: ModelInner::Raw {
                meta: Box::new(meta),
                cu,
            },
        }
    }

    /// Host tables bound to this sealed model
    pub fn meta(&self) -> &ModelMeta {
        match &self.inner {
            ModelInner::Verified { meta, .. } => meta,
            #[cfg(test)]
            ModelInner::Raw { meta, .. } => meta,
        }
    }

    /// The model's CUDA C++, lowered only when a caller first needs it
    pub fn try_cu(&self) -> Result<&str, Blocker> {
        match &self.inner {
            ModelInner::Verified {
                module,
                meta,
                source,
            } => source
                .get_or_init(|| {
                    warpspec_lir::lower_module(
                        module.as_ref().clone().into_verified(),
                        &meta.name,
                        Dialect::Cuda,
                    )
                    .map(|output| output.code().to_owned())
                })
                .as_deref()
                .map_err(Clone::clone),
            #[cfg(test)]
            ModelInner::Raw { cu, .. } => Ok(cu),
        }
    }

    /// Verified GPU LIR module bound to this sealed model, None for a test's raw source
    pub fn module(&self) -> Option<&warpspec_lir::GpuModule<warpspec_lir::VerdictReady>> {
        match &self.inner {
            ModelInner::Verified { module, .. } => Some(module),
            #[cfg(test)]
            ModelInner::Raw { .. } => None,
        }
    }

    /// The whole program NVRTC compiles: the word count and seed order, prelude, model and
    /// kernels. Under SYMMETRY or VIEW the seed kernel inserts Init's states in order
    /// (`ws_seed` on one thread), as TLC keeps the first state Init lists for a fingerprint
    pub fn source(&self) -> Result<String, Blocker> {
        self.program_source(Program::Search)
    }

    /// The whole program for `program`'s kernels, refused when the module does not lower to
    /// CUDA C++ or the walks cannot take its steps
    pub fn program_source(&self, program: Program) -> Result<String, Blocker> {
        let meta = self.meta();
        let (rule, kernels) = match program {
            Program::Search => (String::new(), KERNELS),
            Program::Simulate(rule) => (
                step_rule_source(rule, &meta.tlc_action_ids, Dialect::Cuda)?,
                SIM_KERNELS,
            ),
        };
        Ok(wrap(
            meta.words,
            meta.needs_ordered_representatives(),
            self.try_cu()?,
            &rule,
            kernels,
        ))
    }

    /// The tables of the liveness pass the PROPERTIES need, when its atoms lowered
    pub fn live_meta(&self) -> Option<&warpspec_lir::meta::LiveMeta> {
        match &self.meta().liveness {
            Some(warpspec_lir::meta::Liveness::Lowered(m)) => Some(m),
            _ => None,
        }
    }
}
