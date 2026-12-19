//! The CUDA C++ backend of warpspec: breadth-first model checking on NVIDIA GPUs with no
//! per-spec rustc
//!
//! A model is CUDA C++ (the generator's `--emit-cuda` output, lowered by warpspec-lir) plus
//! [`ModelMeta`], the facts the host needs. [`compile`] puts it together with cu/prelude.cuh
//! and cu/bfs.cuh and compiles that in-process with NVRTC, which [`nvrtc`] loads at run time,
//! caching the PTX on disk; the search drives the kernels through the CUDA driver API, which
//! [`driver`] loads the same way. Nothing of CUDA is linked, so warpspec builds and runs
//! where no toolkit is installed until a check needs the GPU. [`compile_direct_program`]
//! writes the kernels as PTX with warpspec-ptx instead, which the driver compiles itself: the
//! CLI's default, which needs no NVRTC at all. `--simulate` compiles the model with
//! cu/sim.cuh in place of cu/bfs.cuh, or has warpspec-ptx write the same kernels
//! ([`Program::Simulate`]), whose threads each walk one random behavior ([`sim::run`]). A
//! violation the search finds is traced on the GPU by its trace kernels ([`trace`])

pub mod compile;
pub mod driver;
pub mod live;
pub mod nvrtc;
pub mod search;
pub mod sim;
mod spill;
pub mod trace;

// the compact visited set the --compact search keeps, shared with host/ and kernels/
use warpspec_store::cset;

pub use compile::{
    CompileError, Compiler, Kernels, compile, compile_direct, compile_direct_program,
    compile_program,
};
pub use warpspec_cachefile::CacheDir;
pub use warpspec_lir::meta::{ModelMeta, Stop};

/// Types and helpers every model sees, after `#define WS_W <words>`; `WS_HOST` builds it for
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
    /// The random walks of `--simulate`, cu/sim.cuh
    Simulate,
}

/// Wrap CUDA C++ model source with its word-count macros, prelude, and kernel definitions for
/// raw NVRTC compilation checks outside verdict execution
pub fn format_program_source(words: usize, symmetry: bool, cu: &str, program: Program) -> String {
    let kernels = match program {
        Program::Search => KERNELS,
        Program::Simulate => SIM_KERNELS,
    };
    format!(
        "#define WS_W {words}\n#define WS_ORDERED_SEED {}\n{PRELUDE}\n{cu}\n{kernels}",
        u8::from(symmetry),
    )
}

#[derive(Clone, Debug)]
enum ModelInner {
    Runnable(Box<warpspec_lir::RunnableGpu>),
    #[cfg(test)]
    Raw {
        meta: Box<ModelMeta>,
        cu: String,
    },
}

/// A verdict-ready CUDA model sealed from a verified [`warpspec_lir::RunnableGpu`]. Code,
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
    /// Build a CUDA model from a sealed verdict-ready GPU artifact, refusing any other dialect
    pub fn from_runnable(
        gpu: &warpspec_lir::RunnableGpu,
    ) -> Result<Self, warpspec_lir::DialectMismatch> {
        gpu.require_dialect(warpspec_lir::Dialect::Cuda)?;
        Ok(Self {
            inner: ModelInner::Runnable(Box::new(gpu.clone())),
        })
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
            ModelInner::Runnable(gpu) => gpu.meta(),
            #[cfg(test)]
            ModelInner::Raw { meta, .. } => meta,
        }
    }

    /// CUDA C++ source bound to this sealed model
    pub fn cu(&self) -> &str {
        match &self.inner {
            ModelInner::Runnable(gpu) => gpu.code(),
            #[cfg(test)]
            ModelInner::Raw { cu, .. } => cu,
        }
    }

    /// Verified GPU LIR module bound to this sealed model
    pub(crate) fn module(&self) -> Option<&warpspec_lir::GpuModule<warpspec_lir::VerdictReady>> {
        match &self.inner {
            ModelInner::Runnable(gpu) => Some(gpu.module()),
            #[cfg(test)]
            ModelInner::Raw { .. } => None,
        }
    }

    /// The whole program NVRTC compiles: the word count and seed order, prelude, model and
    /// kernels. Under SYMMETRY the seed kernel inserts Init's states in order (`ws_seed` on one
    /// thread), as TLC keeps the first state Init lists for an orbit
    pub fn source(&self) -> String {
        self.program_source(Program::Search)
    }

    /// The whole program for `program`'s kernels
    pub fn program_source(&self, program: Program) -> String {
        let meta = self.meta();
        format_program_source(meta.words, meta.symmetry, self.cu(), program)
    }

    /// The tables of the liveness pass the PROPERTIES need, when its atoms lowered
    pub fn live_meta(&self) -> Option<&warpspec_lir::meta::LiveMeta> {
        match &self.meta().liveness {
            Some(warpspec_lir::meta::Liveness::Lowered(m)) => Some(m),
            _ => None,
        }
    }
}
