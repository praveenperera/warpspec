//! The optimized module, checked for its purpose and for each GPU

use warpspec_lir::budget::NodeBudget;
use warpspec_lir::ir::Pass;
use warpspec_lir::{verify, verify_probe};
use warpspec_value::canon::Tree;

use super::super::control::{ControlledError, Polling};
use super::super::core_ir::VerifiedCore;
use super::super::types::{
    CompiledArtifact, DeclineReason, DeclineRule, ModelPurpose, StateSchema,
};
use super::stop::LowerError;
use super::weight::Weight;
use super::{build_raw, ranked};

/// How the lowering writes a statement the program repeats
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(in crate::pipeline) enum Repeats {
    /// At each place, which runs fastest
    #[default]
    InPlace,
    /// As a call of one function, for a program too large otherwise
    Called,
}

impl Repeats {
    /// The fewest leaves a part of a state has a function to read or write it for
    pub(in crate::pipeline) fn packed(self) -> usize {
        match self {
            Self::InPlace => 8,
            Self::Called => 2,
        }
    }

    /// The fewest parts a form has a function to compare its values for
    pub(in crate::pipeline) fn compared(self) -> usize {
        match self {
            Self::InPlace => 8,
            Self::Called => 4,
        }
    }

    /// How a function takes what it only reads. The CPU's code generator writes the body of one
    /// taking a reference out at every call, which a call meant to save code may not do
    pub(in crate::pipeline) fn pass(self) -> Pass {
        match self {
            Self::InPlace => Pass::Ref,
            Self::Called => Pass::Value,
        }
    }
}

/// An optimized module, how its states decode and what compiling it takes
pub(in crate::pipeline) type Optimized = (warpspec_lir::ir::Module, warpspec_trace::Layout, Weight);

/// The optimized module of `core`, how its states decode and what compiling it takes, within
/// the limit on code
pub(in crate::pipeline) fn optimized(
    core: &VerifiedCore<'_, '_>,
    repeats: Repeats,
    control: Polling<'_>,
) -> Result<Optimized, ControlledError> {
    let mut budget = core.budget;
    let (raw, decoder) = build_raw(core, repeats, &mut budget, control)?;
    let m = match raw {
        CompiledArtifact::Verdict(m) => m.into_module(),
        CompiledArtifact::Probe(m) => m.into_module(),
    };
    control.check()?;
    let optimized = warpspec_lir::opt::optimize_lowered(&m);
    let (expressions, statements) = warpspec_lir::opt::node_counts(&optimized);
    // the backend works through the optimized module, whatever building it took
    NodeBudget::default()
        .charge(u64::try_from(expressions.saturating_add(statements)).unwrap_or(u64::MAX))
        .map_err(DeclineReason::from)?;
    let weight = Weight::of(&optimized);
    Ok((optimized, decoder, weight))
}

/// Declines a module a GPU target cannot run as compiled: one whose kernels reach the
/// checker's runtime, the interned-value arena or a CPU-only function, or whose metadata
/// leaves out a check TLC makes. A GPU target never runs a module with fewer checks than its
/// purpose needs, so what the GPU refuses is declined here rather than dropped
pub(in crate::pipeline) fn gpu_admitted(artifact: &CompiledArtifact) -> Result<(), DeclineReason> {
    let refused =
        |why: String| DeclineRule::GpuTargetRefusal.with_detail(format!("a GPU target: {why}"));
    let blocker = |b: warpspec_lir::Blocker| {
        if b.kind == warpspec_lir::gpu::Kind::InternedHandle {
            DeclineReason::InternedHandle { variable: None }
        } else {
            refused(b.to_string())
        }
    };
    match artifact {
        CompiledArtifact::Verdict(m) => {
            let m = warpspec_lir::GpuModule::try_from(m.clone()).map_err(blocker)?;
            gpu_checks::<warpspec_lir::VerdictReady>(&m)
        }
        CompiledArtifact::Probe(m) => {
            let m = warpspec_lir::GpuModule::try_from(m.clone()).map_err(blocker)?;
            gpu_checks::<warpspec_lir::Probe>(&m)
        }
    }
}

/// The checks a GPU host makes on `m`'s metadata before it runs or emits a kernel, each of
/// which parses Init's evidence against the states Init generated
fn gpu_checks<P: warpspec_lir::Purpose>(
    m: &warpspec_lir::GpuModule<P>,
) -> Result<(), DeclineReason> {
    use warpspec_lir::meta::ChecksRefusal;
    let refused =
        |why: String| DeclineRule::GpuTargetRefusal.with_detail(format!("a GPU target: {why}"));
    let live = warpspec_lir::meta::Liveness::of_module(&m.live);
    let meta = warpspec_lir::ModelMeta::new("model", m, live);
    if P::VERDICT {
        warpspec_lir::meta::check_model_checks(&meta).map_err(|refusal| match refusal {
            ChecksRefusal::NoLiveness
            | ChecksRefusal::UnsupportedLiveness(_)
            | ChecksRefusal::PrunedLiveness
            | ChecksRefusal::SymmetryLiveness
            | ChecksRefusal::ViewLiveness
            | ChecksRefusal::SafetyTemporal => DeclineReason::DeviceLiveness(refusal),
            ChecksRefusal::Init(_)
            | ChecksRefusal::SkippedPruned
            | ChecksRefusal::DroppedChecks => refused(refusal.to_string()),
        })?;
    } else {
        meta.init_evidence().map_err(|e| refused(e.to_string()))?;
    }
    Ok(())
}

pub(in crate::pipeline) fn verified(
    m: warpspec_lir::ir::Module,
    purpose: ModelPurpose,
) -> Result<CompiledArtifact, LowerError> {
    let malformed = |e: warpspec_lir::VerifyError| {
        LowerError::Internal(format!("the LIR module does not verify: {e}"))
    };
    match purpose {
        ModelPurpose::VerdictReady => verify(m).map(CompiledArtifact::Verdict),
        ModelPurpose::Probe => verify_probe(m).map(CompiledArtifact::Probe),
    }
    .map_err(malformed)
}

/// Checks the layout contract on `schema`: every leaf inside the state and apart from
/// every other, and every record field it names ranked in the startup name table. The rest
/// (enumerations, widths) [`Field::loaded`](super::state::Field::loaded) checks as it
/// places each part
pub(in crate::pipeline) fn check_schema(
    schema: &StateSchema,
    tree: &Tree,
) -> Result<(), LowerError> {
    let mut taken = vec![0u64; usize::try_from(schema.state_words).unwrap_or(usize::MAX)];
    for v in &schema.vars {
        let mut wrong = None;
        v.placement().each(0, &mut |leaf| {
            let width = leaf.width().bits();
            if width == 0 {
                return;
            }
            let held = (u64::MAX >> (64 - width)) << leaf.offset();
            match usize::try_from(leaf.word())
                .ok()
                .and_then(|w| taken.get_mut(w))
            {
                None => wrong = Some("past the state's last word"),
                Some(word) if *word & held != 0 => wrong = Some("over another part"),
                Some(word) => *word |= held,
            }
        });
        if let Some(wrong) = wrong {
            return Err(LowerError::Internal(format!(
                "the layout places a part of {} {wrong}",
                v.name
            )));
        }
        ranked(&v.repr, tree)?;
    }
    Ok(())
}
