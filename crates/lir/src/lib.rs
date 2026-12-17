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

/// A model lowered to a dialect, with the facts its host needs
#[derive(Clone, Debug)]
pub struct Lowered {
    pub code: String,
    /// The module `code` was written from, before verification wrote its trace walks in,
    /// which `wire` writes for the backends that load and verify it again
    pub module: ir::Module,
    pub meta: ModelMeta,
    /// Why the backend cannot run the liveness pass the cfg's PROPERTIES need, if it cannot
    pub live_off: Option<LiveOff>,
}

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

/// Emit a model with all required checks and trace entry points, for a run that reports a
/// verdict
pub fn lower_module(
    module: VerifiedModule,
    name: &str,
    dialect: Dialect,
) -> Result<Lowered, Blocker> {
    // the liveness kernels record the graph of the kept states only
    if module.meta.pruned_checks
        && has_liveness_pass(dialect)
        && matches!(module.live, ir::Liveness::Lowered(_))
    {
        return Err(Blocker::pruned_checks_in_liveness(dialect.backend()));
    }
    lower_gpu(GpuModule::try_from(module)?.into(), name, dialect)
}

/// Emit for non-verdict probes, even when pruned checks are absent
pub fn lower_module_skipping_pruned_checks(
    module: ProbeModule,
    name: &str,
    dialect: Dialect,
) -> Result<Lowered, Blocker> {
    lower_gpu(GpuModule::try_from(module)?, name, dialect)
}

fn lower_gpu(module: GpuModule<Probe>, name: &str, dialect: Dialect) -> Result<Lowered, Blocker> {
    let has_pass = has_liveness_pass(dialect);
    let emit = |m: &GpuModule<Probe>| emit(m, dialect);
    let mut module = module;
    if !has_pass && module.live != ir::Liveness::Off {
        module = module.without_liveness(LiveOff::Backend.why(dialect));
    }
    // both GPU backends reconstruct counterexample traces on the GPU, from the slot that
    // built each state, by the model's trace walk
    if module.func(traced::TraceWalk::Full.name()).is_none() {
        return Err(Blocker::new(
            gpu::Kind::UnsupportedConstruct,
            "the counterexample kernels cannot be lowered: the model has no slot functions to walk",
            "none in the spec: report it with the spec",
        ));
    }
    let code = match emit(&module) {
        // atoms the dialect cannot hold, such as a 128-bit value, cost the liveness pass only
        Err(b) if matches!(module.live, ir::Liveness::Lowered(_)) => {
            module = module.without_liveness(b.reason);
            emit(&module)?
        }
        r => r?,
    };
    let unsupported = |off: LiveOff| {
        let why = off.why(dialect);
        (Some(off), Some(meta::Liveness::Unsupported(why)))
    };
    let (live_off, liveness) = match &module.live {
        ir::Liveness::Off => (None, None),
        _ if !has_pass => unsupported(LiveOff::Backend),
        ir::Liveness::Unsupported(why) => unsupported(LiveOff::Atoms(why.clone())),
        // the CPU pass counts a SYMMETRY model by orbits and checks its temporal PROPERTIES
        // over every state, which the GPU passes do not do
        ir::Liveness::Lowered(_) if module.meta.symmetry => unsupported(LiveOff::Symmetry),
        // the tables serialize as the host reads them
        ir::Liveness::Lowered(l) => match l.meta() {
            Ok(l) => (None, Some(meta::Liveness::Lowered(l))),
            Err(e) => unsupported(LiveOff::Atoms(e)),
        },
    };
    let meta = ModelMeta::new(name, &*module, liveness);
    Ok(Lowered {
        code,
        module: module.into_verified().into_module(),
        meta,
        live_off,
    })
}
