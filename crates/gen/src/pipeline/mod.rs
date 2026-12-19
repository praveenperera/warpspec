//! The clean multi-pass compiler pipeline, each pass taking the artifact the one before it
//! made, by value:
//!
//! `CompilerInput` (`warpspec-sema` HIR, `CanonStartup`, the active checks, Next's actions
//! and the `CompileRequest`)
//!   -> [`analysis::analyze`] -> `Solved` (Class A/B/C/D, SCCs, effects, reachable covers)
//!   -> [`schema::infer_schema`] -> `Layout` (`Sort -> Bounds -> VarRepr` with checked `Width`)
//!   -> [`specialize::specialize`] -> `Specialized` (region program with ordered checks and
//!      effects)
//!   -> [`core_ir::verify_core`] -> `VerifiedCore`
//!   -> [`lower::lower`] -> [`CompiledPackage`] (`VerifiedModule` or `ProbeModule`, with its
//!      request and layout)
//!
//! A later pass cannot be handed another check's layout or program, and what the model is for
//! and where it runs comes only from the input's request. Every pass returns a typed value or
//! [`DeclineReason`].
//! Nothing in this module imports `warpspec-tlc-value`, tracks TLC heap history, emits raw
//! Rust text, or retries through a feedback side channel

pub mod analysis;
pub mod core_ir;
pub mod lower;
pub mod schema;
pub mod specialize;
pub mod types;

pub use types::{
    Analysis, Bounds, CheckKind, CompileOptions, CompileRequest, CompileTarget, CompiledArtifact,
    CompiledPackage, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, DeclineReason, EffectGrant,
    EffectSummary, ExprClass, FaultSite, FaultSiteId, LayoutPlan, ModelPurpose, ProbePlatform,
    RecursionKind, Sort, StateSchema, TempId, VarLayout, VarRepr, Width,
};

use lower::LowerError;
use warpspec_sema::startup::CompilerInput;
use warpspec_trace::{
    Layout,
    layout::{Lay, Pos, Ty, Var},
};

/// Compile one input without changing its target, checks or startup bindings
pub fn compile(
    input: &CompilerInput<'_>,
    options: CompileOptions,
) -> Result<CompiledPackage, LowerError> {
    if input.request.target() == CompileTarget::Gpu {
        return Err(DeclineReason::UnsupportedFeature {
            why: "GPU execution".into(),
        }
        .into());
    }
    let solved = analysis::analyze(input, options)?;
    let layout = schema::infer_schema(solved)?;
    let specialized = specialize::specialize(layout)?;
    let core =
        core_ir::verify_core(specialized).map_err(|e| LowerError::Internal(format!("{e:?}")))?;
    let package = lower::lower(core)?;
    package.layout()?;
    Ok(package)
}

impl CompiledPackage {
    /// Verified verdict code, never probe code
    pub fn lir(&self) -> Option<&warpspec_lir::VerifiedModule> {
        match self.artifact() {
            CompiledArtifact::Verdict(m) => Some(m),
            CompiledArtifact::Probe(_) => None,
        }
    }

    /// The state decoder derived from the same packed fields as the model
    pub fn layout(&self) -> Result<Layout, LowerError> {
        decoder(self.plan())
    }
}

fn decoder(plan: &LayoutPlan) -> Result<Layout, LowerError> {
    let unsupported = || {
        LowerError::from(DeclineReason::UnsupportedFeature {
            why: "a state without a packed scalar decoder".into(),
        })
    };
    let vars = plan
        .schema
        .vars
        .iter()
        .map(|v| {
            let (ty, expected) = match v.repr {
                VarRepr::Bool => (Ty::Bool, 1),
                VarRepr::Int { min, bits } => (Ty::Int { lo: min }, bits.bits()),
                _ => return Err(unsupported()),
            };
            let placement = v.placement();
            if !placement.ends_at(v.bit_offset, v.bit_width) {
                return Err(LowerError::Internal(format!(
                    "the placement of {} disagrees with its span",
                    v.name
                )));
            }
            let (Some(pos), 1) = (placement.get(0), placement.len()) else {
                return Err(LowerError::Internal(format!(
                    "the scalar {} does not have one placement position",
                    v.name
                )));
            };
            let width = pos.width().bits();
            if width != expected {
                return Err(LowerError::Internal(format!(
                    "the placement width {width} of {} disagrees with its representation width {expected}",
                    v.name
                )));
            }
            // zero-width leaves occupy no bits; Layout::new still checks word < state_words
            let at = if width == 0 {
                Pos {
                    word: 0,
                    off: 0,
                    width: 0,
                }
            } else {
                let word = usize::try_from(pos.word()).map_err(|_| unsupported())?;
                Pos {
                    word,
                    off: pos.offset(),
                    width,
                }
            };
            Ok(Var {
                name: v.name.clone(),
                lay: Lay::Leaf { at, ty },
            })
        })
        .collect::<Result<Vec<_>, LowerError>>()?;
    Layout::new(
        usize::try_from(plan.schema.state_words).map_err(|_| unsupported())?,
        vars,
        vec![],
        vec![],
    )
    .map_err(LowerError::Internal)
}
