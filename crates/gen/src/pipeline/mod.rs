//! The clean multi-pass compiler pipeline, each pass taking the artifact the one before it
//! made, by value:
//!
//! `CompilerInput` (`warpspec-sema` HIR, `CanonStartup`, the active checks, Next's actions
//! and the `CompileRequest`)
//!   -> `analysis::analyze` -> `PipelineFacts` (what holds of every run, and layout hints)
//!   -> [`schema::infer_schema`] -> `Layout` (`Sort -> Bounds -> VarRepr` with checked `Width`,
//!      and what holds of every run; the hints end here)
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
//! A SYMMETRY's permutations are parsed once into the group (`symmetry`) that lowering
//! canonicalizes each state with. A layout hint only sizes storage: every stored value is
//! checked against its stored form, and a path the compiler cannot vouch for is a [`Trap`]
//! that stops the run without an answer. A caller may end a compilation early through a
//! [`CompileControl`]. Nothing in this module imports
//! `warpspec-tlc-value`, tracks TLC heap history, emits raw Rust text, or retries through a
//! feedback side channel

mod admission;
pub mod analysis;
pub mod control;
pub mod core_ir;
pub mod decline;
mod input_key;
pub mod lower;
mod options;
mod package;
#[cfg(feature = "fixtures")]
pub mod passes;
pub mod schema;
pub mod specialize;
pub mod survey;
mod symmetry;
pub mod types;

pub use survey::{GpuRefusal, Survey};
pub use types::{
    Bounds, CompileOptions, CompilePlan, CompileRequest, CompileTarget, CompiledArtifact,
    CompiledPackage, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, DeclineReason, DeclineRule,
    EffectGrant, FaultSite, FaultSiteId, LayoutDecision, LayoutPlan, ModelPurpose, ProbePlatform,
    Room, SiteCause, Slots, Sort, StateSchema, SuccessorSink, TempId, Trap, TrapReason, VarRepr,
    Width,
};

use std::rc::Rc;

use analysis::PipelineFacts;
use control::{CompileControl, ControlledError, PollState, Polling, Unbounded};
use lower::Weight;
use specialize::Specialized;
use types::LowerError;
use warpspec_lir::{Blocker, Dialect, GpuModule, RunnableGpu, VerdictReady};
use warpspec_sema::startup::CompilerInput;

/// Compile one input for its own target, without changing its target, checks or startup
/// bindings
pub fn compile(
    input: &CompilerInput<'_>,
    options: CompileOptions,
) -> Result<CompiledPackage, LowerError> {
    compile_under(input, options, &Unbounded).map_err(ControlledError::unbounded)
}

/// [`compile`] that asks `control` now and then whether to go on, and ends with
/// [`ControlledError::Halted`] where it says to stop
pub fn compile_under(
    input: &CompilerInput<'_>,
    options: CompileOptions,
    control: &dyn CompileControl,
) -> Result<CompiledPackage, ControlledError> {
    CompilePlan::from(options).compile_under(input, control)
}

impl CompilePlan {
    /// Compile an input for this runner
    pub fn compile(self, input: &CompilerInput<'_>) -> Result<CompiledPackage, LowerError> {
        self.compile_under(input, &Unbounded)
            .map_err(ControlledError::unbounded)
    }

    /// Compile for this runner until completion or cancellation
    pub fn compile_under(
        self,
        input: &CompilerInput<'_>,
        control: &dyn CompileControl,
    ) -> Result<CompiledPackage, ControlledError> {
        let state = PollState::default();
        let control = Polling::new(control, &state);
        package(analysis::analyze_under(input, self, control)?, control)
    }
}

/// [`compile`] with the program it lowered, for a comparison of what later passes make of it
pub fn compile_with_core<'i, 's>(
    input: &'i CompilerInput<'s>,
    options: CompileOptions,
) -> Result<(CompiledPackage, core_ir::VerifiedCore<'i, 's>), LowerError> {
    let state = PollState::default();
    let control = Polling::new(&Unbounded, &state);
    analysis::analyze_under(input, options.into(), control)
        .and_then(|facts| chosen(facts, control, |package, core| (package, core)))
        .map_err(ControlledError::unbounded)
}

/// The passes after the analysis, whose first decline is the check's
fn package(
    facts: PipelineFacts<'_, '_>,
    control: Polling<'_>,
) -> Result<CompiledPackage, ControlledError> {
    chosen(facts, control, |package, _| package)
}

/// What `keep` takes of the package and of the specialization it was lowered from
fn chosen<'i, 's, T>(
    facts: PipelineFacts<'i, 's>,
    control: Polling<'_>,
    keep: impl Fn(CompiledPackage, core_ir::VerifiedCore<'i, 's>) -> T,
) -> Result<T, ControlledError> {
    control.check()?;
    let layout = Rc::new(schema::infer_schema(facts)?);
    let (kept, weight) = specialize::unrolled(
        layout,
        control,
        specialize::UNROLLS,
        |specialized| {
            let (package, weight, core) = written(specialized, control)?;
            Ok((keep(package, core), weight))
        },
        |(_, weight)| weight.light(),
        |(_, weight), (_, least)| weight.under(*least),
    )?;
    if weight.heavy() {
        return Err(DeclineRule::LoweringCapacityLimit
            .with_detail("a function too large to compile in the memory a check may take")
            .into());
    }
    Ok(kept)
}

/// Lower a complete specialization and measure its size
fn written<'i, 's>(
    specialized: Specialized<'i, 's>,
    control: Polling<'_>,
) -> Result<(CompiledPackage, Weight, core_ir::VerifiedCore<'i, 's>), ControlledError> {
    let tree = &specialized.layout().input().startup.tree;
    // a run would report the error, but the interpreter owns what TLC shows of it
    if core_ir::init_only_fails(&specialized.program().init, tree, control)? {
        return Err(DeclineReason::InitialEvaluation.into());
    }
    control.check()?;
    let core =
        core_ir::verify_core(specialized).map_err(|e| LowerError::Internal(format!("{e:?}")))?;
    control.check()?;
    let (package, weight) = lower::lower_under(&core, control)?;
    Ok((package, weight, core))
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
