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
mod traced;
pub mod wire;

pub use c::{Dialect, emit};
pub use cpu::{CpuLowered, lower_cpu_module};
pub use gpu::Blocker;
pub use meta::ModelMeta;
pub use rust_emit::{EmittedFeatures, EmittedRust, RustOptions, emit_rust, emit_rust_with};

/// A model lowered to a dialect, with the facts its host needs
#[derive(Clone, Debug)]
pub struct Lowered {
    pub code: String,
    /// The module `code` was written from, which `wire` writes for the backends that load it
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

/// Emit a model with all required checks and trace entry points
pub fn lower_module(module: ir::Module, name: &str, dialect: Dialect) -> Result<Lowered, Blocker> {
    if module.meta.pruned_checks {
        if !module.meta.pruned_lowered {
            return Err(Blocker::pruned_checks(dialect.backend()));
        }
        // the liveness kernels record the graph of the kept states only
        if has_liveness_pass(dialect) && matches!(module.live, ir::Liveness::Lowered(_)) {
            return Err(Blocker::pruned_checks_in_liveness(dialect.backend()));
        }
    }
    lower_module_skipping_pruned_checks(module, name, dialect)
}

/// Emit for non-verdict probes, even when pruned checks are absent
pub fn lower_module_skipping_pruned_checks(
    mut module: ir::Module,
    name: &str,
    dialect: Dialect,
) -> Result<Lowered, Blocker> {
    let has_pass = has_liveness_pass(dialect);
    let emit = |m: &ir::Module| emit(m, dialect);
    if !has_pass && module.live != ir::Liveness::Off {
        module.live = ir::Liveness::Unsupported(LiveOff::Backend.why(dialect));
    }
    let mut code = match emit(&module) {
        // atoms the dialect cannot hold, such as a 128-bit value, cost the liveness pass only
        Err(b) if matches!(module.live, ir::Liveness::Lowered(_)) => {
            module.live = ir::Liveness::Unsupported(b.reason);
            emit(&module)?
        }
        r => r?,
    };
    // both GPU backends reconstruct counterexample traces on the GPU, from the slot that
    // built each state
    code += &traced::traced_successors(&module, dialect)?;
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
    let meta = ModelMeta::new(name, &module, liveness);
    Ok(Lowered {
        code,
        module,
        meta,
        live_off,
    })
}
