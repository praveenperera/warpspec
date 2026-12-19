//! Typed model IR shared by the interpreter, native compiler and GPU emitters

pub mod analysis;
pub mod build;
pub mod c;
pub mod cpu;
pub mod gpu;
pub mod interp;
pub mod ir;
pub mod meta;
pub mod opt;
pub mod pruned;
pub mod rust_emit;
pub mod traced;
pub mod verify;
pub mod wire;

pub use c::{Dialect, emit};
pub use cpu::{CpuLowered, lower_cpu_module};
pub use gpu::Blocker;
pub use meta::ModelMeta;
pub use rust_emit::{
    EmittedFeatures, EmittedRust, PrunedDecoders, RustOptions, emit_rust, emit_rust_with,
};
#[cfg(feature = "runner")]
pub use rust_emit::{RunnerSource, emit_runner};
pub use verify::{
    GpuModule, Probe, ProbeModule, Purpose, VerdictReady, Verified, VerifiedModule, VerifyError,
    verify, verify_probe,
};

/// Why a backend cannot run a model's liveness pass
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LiveOff {
    /// The backend has no liveness pass (cuda-oxide, whose checks hand liveness to the CPU)
    Backend,
    /// The atoms are outside what the lowering translates, for the reason given
    Atoms(String),
    /// The cfg has a SYMMETRY: the GPU passes do not search twice, by orbits for the counts and
    /// by states for the temporal checks, as the CPU's does
    Symmetry,
}

impl LiveOff {
    /// The reason, as the metadata gives it, for the backend `dialect` targets
    pub fn why(&self, dialect: Dialect) -> String {
        match self {
            LiveOff::Backend => format!("the {} backend has no liveness pass", dialect.backend()),
            LiveOff::Atoms(why) => why.clone(),
            LiveOff::Symmetry => format!(
                "the {} liveness pass does not check the temporal PROPERTIES of a cfg with a SYMMETRY over every state",
                dialect.backend()
            ),
        }
    }
}

/// Whether `dialect`'s backend runs the liveness pass: Metal's runs msl/live.metal, and
/// CUDA's the liveness kernels warpspec-ptx writes from typed IR (NVRTC's kernels have
/// none, so a model with liveness PROPERTIES that NVRTC compiles checks on the CPU)
pub fn has_liveness_pass(dialect: Dialect) -> bool {
    matches!(dialect, Dialect::Msl | Dialect::Cuda)
}

pub use gpu::{Lowered, RunnableGpu};

/// Emit a model with all required checks and trace entry points for a verdict
pub fn lower_module(
    module: VerifiedModule,
    name: &str,
    dialect: Dialect,
) -> Result<Lowered, Blocker> {
    gpu::lower(GpuModule::try_from(module)?, name, dialect)
}

/// Emit a non-verdict probe, which may omit checks on pruned states
pub fn lower_module_skipping_pruned_checks(
    module: ProbeModule,
    name: &str,
    dialect: Dialect,
) -> Result<Lowered<Probe>, Blocker> {
    gpu::lower(GpuModule::try_from(module)?, name, dialect)
}
