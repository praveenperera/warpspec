//! The clean multi-pass compiler pipeline:
//!
//! `CompilerInput` (`warpspec-sema` HIR + `CanonStartup`)
//!   -> `Analysis` (Class A/B/C/D, SCCs, effect summaries)
//!   -> `LayoutPlan` (monotone abstract fixpoint `Sort -> Bounds -> VarRepr` + checked `Width`)
//!   -> `CoreModel` (ANF with explicit ordered `Check`, `Effect`, `Fork`, `Thunk`/`Force`)
//!   -> `VerifiedModule` / `ProbeModule` (`warpspec-lir`)
//!
//! Every pass consumes immutable inputs and returns a typed value or [`DeclineReason`].
//! Nothing in this module imports `warpspec-tlc-value`, tracks TLC heap history, emits raw
//! Rust text, or retries through a feedback side channel

pub mod analysis;
pub mod core_ir;
pub mod lower;
pub mod schema;
pub mod specialize;
pub mod types;

pub use types::{
    Analysis, Bounds, CompileOptions, CompiledArtifact, CoreBinOp, CoreEffect, CoreExpr, CoreModel,
    CoreSlot, CoreStmt, CoreUnOp, CoreVal, DeclineReason, EffectSummary, ExprClass, FaultSite,
    FaultSiteId, LayoutPlan, ModelPurpose, RecursionKind, Sort, StateSchema, TempId, ThunkId,
    VarLayout, VarRepr, Width,
};
