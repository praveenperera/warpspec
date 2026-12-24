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
//!
//! A GPU target runs through the same passes: the analysis declines any effect the search
//! reaches, the layout any value with no packed shape, and lowering any module whose kernels
//! reach the checker's runtime, the interned-value arena or a CPU-only function, or whose
//! metadata leaves out a check TLC makes. A GPU package is then sealed for emission through
//! [`CompiledPackage::gpu_module`] and [`CompiledPackage::runnable_gpu`], never by a probe or
//! a fallback that drops checks.
//!
//! A SYMMETRY's permutations are parsed once, before the solve, into the group (`symmetry`) that
//! the solve closes its covers over and lowering canonicalizes each state with.
//! Nothing in this module imports `warpspec-tlc-value`, tracks TLC heap history, emits raw
//! Rust text, or retries through a feedback side channel

pub mod analysis;
pub mod core_ir;
pub mod lower;
pub mod schema;
pub mod specialize;
pub mod survey;
mod symmetry;
pub mod types;

pub use survey::{GpuRefusal, Survey};
pub use types::{
    Analysis, Bounds, CompileOptions, CompileRequest, CompileTarget, CompiledArtifact,
    CompiledPackage, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, DeclineReason, EffectGrant,
    EffectSummary, ExprClass, FaultSite, FaultSiteId, LayoutPlan, ModelPurpose, OpFacts,
    ProbePlatform, RecursionKind, Sort, StateSchema, TempId, VarLayout, VarRepr, Width,
};

use lower::LowerError;
use warpspec_lir::{Blocker, Dialect, GpuModule, RunnableGpu, VerdictReady};
use warpspec_sema::startup::CompilerInput;

/// Compile one input for its own target, without changing its target, checks or startup
/// bindings
pub fn compile(
    input: &CompilerInput<'_>,
    options: CompileOptions,
) -> Result<CompiledPackage, LowerError> {
    package(analysis::analyze(input, options)?)
}

/// The passes after the analysis, whose first decline is the check's
fn package(solved: analysis::Solved<'_, '_>) -> Result<CompiledPackage, LowerError> {
    if matches!(
        solved.proof(solved.search.init.id()),
        analysis::Proof::Proven {
            may_fault: true,
            ..
        }
    ) && matches!(
        schema::state_shape(&solved),
        schema::StateShape::Unassigned { .. }
    ) {
        return Err(DeclineReason::InitialEvaluation.into());
    }
    let layout = schema::infer_schema(solved)?;
    let specialized = specialize::specialize(layout)?;
    let core =
        core_ir::verify_core(specialized).map_err(|e| LowerError::Internal(format!("{e:?}")))?;
    lower::lower(core)
}

impl CompiledPackage {
    /// Verified verdict code, never probe code
    pub fn lir(&self) -> Option<&warpspec_lir::VerifiedModule> {
        match self.artifact() {
            CompiledArtifact::Verdict(m) => Some(m),
            CompiledArtifact::Probe(_) => None,
        }
    }

    /// Whether a run of the package checks temporal properties: a PROPERTY needs TLC's
    /// liveness checker, or the verdict module lost its liveness lowering. PROPERTIES that are
    /// only state predicates on the initial states and `[][A]_v` conjuncts are checked by the
    /// search itself. Every runner admits a claim request's `liveness` against this alone
    pub fn checks_liveness(&self) -> bool {
        self.plan().has_liveness
            || self
                .lir()
                .is_some_and(|m| matches!(m.live, warpspec_lir::ir::Liveness::Unsupported(_)))
    }

    /// The verdict module sealed for the GPU emitters, when the package was compiled for a
    /// GPU verdict: lowering admitted it already, so a package compiled for the GPU always
    /// has one, and a CPU or probe package never does
    pub fn gpu_module(&self) -> Option<GpuModule<VerdictReady>> {
        if !self.request().target().is_gpu() {
            return None;
        }
        GpuModule::try_from(self.lir()?.clone()).ok()
    }

    /// The verdict kernel and host tables for `dialect`; a refusal
    /// names why the GPU cannot run the package as compiled
    pub fn runnable_gpu(&self, dialect: Dialect) -> Result<RunnableGpu, Blocker> {
        let not_gpu = |why: &str| Blocker::construct(dialect.backend(), why);
        if self.request().target() != CompileTarget::Gpu {
            return Err(not_gpu("the package was compiled for a CPU target"));
        }
        let Some(m) = self.lir() else {
            return Err(not_gpu("a probe package carries no verdict"));
        };
        Ok(warpspec_lir::lower_module(m.clone(), self.name(), dialect)?.into_runnable())
    }
}
