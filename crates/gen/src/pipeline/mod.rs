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
