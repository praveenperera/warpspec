//! The names callers and passes share, each re-exported from the module that owns it

pub use super::admission::{Budget, DeclineReason, EncodingLimit, LowerError, TrapReason};
pub use super::analysis::BoundProof;
pub use super::core_ir::{
    ArenaOp, BitOp, Collect, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, FaultSite, FaultSiteId,
    SetExpr, SetOp, SetSource, SiteCause, TempId, Trap,
};
pub use super::decline::DeclineRule;
pub use super::input_key::feed_compiler_input;
pub use super::options::{
    CompileOptions, CompilePlan, GenerationLimit, LimitSource, SuccessorSink,
};
pub use super::package::{CompiledArtifact, CompiledPackage, canon};
pub(crate) use super::schema::INT_SET;
pub use super::schema::{
    Bounds, LayoutDecision, LayoutPlan, Loss, LossKind, Part, Reason, Sort, StateSchema, VarRepr,
    Width,
};
pub use warpspec_sema::run_constants::{
    ConfigField, RunConstant, RunConstantOutcome, RunConstantValue, RunConstants,
};
pub use warpspec_sema::startup::{
    CheckerOptions, CompileRequest, CompileTarget, EffectGrant, ExpansionPolicy, ModelPurpose,
    ProbePlatform, StartupIdentity, StateAdmission, WalkKind as ConfigWalkKind, WalkOptions,
};
