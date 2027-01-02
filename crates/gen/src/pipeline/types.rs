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
    CompileOptions, CompilePlan, GenerationLimit, LimitSource, Room, SuccessorSink,
};
pub use super::package::{CompiledArtifact, CompiledPackage, canon};
pub(crate) use super::schema::INT_SET;
pub use super::schema::{
    Bounds, Guess, Guesses, LayoutDecision, LayoutPlan, Loss, LossKind, Part, Reason, SeqLength,
    Size, Slots, Sort, StateSchema, VarRepr, Width,
};
pub use warpspec_sema::startup::{
    CompileRequest, CompileTarget, EffectGrant, ModelPurpose, ProbePlatform, StartupIdentity,
};
