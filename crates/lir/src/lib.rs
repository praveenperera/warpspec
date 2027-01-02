//! Typed model IR shared by the interpreter, native compiler and GPU emitters
//!
//! [`build`] constructs a [`ir::Module`], [`verify()`] admits it, and a backend takes what it
//! returns: [`interp`] evaluates it, [`c`] writes MSL and CUDA C++, [`rust_emit`] writes Rust,
//! and [`opt`] prepares it for Cranelift and PTX. The crate's README maps each rule to the module
//! that owns it and the tests that check it

pub mod admission;
pub mod analysis;
pub mod budget;
pub mod build;
pub mod c;
pub mod coverage;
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
mod walk;
pub mod wire;

pub use analysis::Division;
pub use c::{Dialect, define_constants, emit, kernel_constants, program_head};
pub use coverage::{CheckCoverage, MissingChecks, PrunedChecks, PrunedCodes};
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

pub use gpu::{DialectMismatch, Lowered, RunnableGpu};

/// Emit a model with all required checks and trace entry points for a verdict; models whose
/// required liveness pass is unsupported or incompatible with GPU liveness (under `SYMMETRY`
/// or with checked pruned states) are refused outright
pub fn lower_module(
    module: VerifiedModule,
    name: &str,
    dialect: Dialect,
) -> Result<Lowered, Blocker> {
    gpu::lower(GpuModule::try_from(module)?, name, dialect)
}

/// Emit a non-verdict probe, which may omit checks on pruned states; models whose required
/// liveness pass is unsupported or paired with `SYMMETRY` are still refused outright
pub fn lower_module_skipping_pruned_checks(
    module: ProbeModule,
    name: &str,
    dialect: Dialect,
) -> Result<Lowered<Probe>, Blocker> {
    gpu::lower(GpuModule::try_from(module)?, name, dialect)
}
