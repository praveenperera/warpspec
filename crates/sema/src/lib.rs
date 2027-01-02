#![warn(
    clippy::fn_params_excessive_bools,
    clippy::match_wildcard_for_single_variants,
    clippy::wildcard_in_or_patterns,
    clippy::unneeded_field_pattern
)]

//! Shared TLA+ semantic core for `warpspec`:
//!
//! - [`order`]: TLC `UniqueString` interning order (`NameRanks`, `TlcNameOrder`,
//!   `Atom`, `Interner`, `model_type`).
//! - [`overrides`]: Java operator identities, effects and binding precedence
//! - [`shadow`]: what each loaded module is: built in, a changed copy, bound by TLC's Java or
//!   refused (`ModuleResolutions`, `Loaded`, `same_module_text`).
//! - [`mod@cfg`]: TLC `.cfg` parsing, tables, and normalized override entries.
//! - [`scopes`]: SANY lexical scope resolution across `EXTENDS`, `LOCAL`, and bare `INSTANCE`
//!   copies.
//! - [`liveness`]: TLC property classification, specification assumptions and setup order.
//! - [`messages`]: TLC's wording for the errors more than one engine raises.
//! - [`level`]: the level of an expression under SANY's rules or TLC's bound
//!   (`LevelSemantics`), one walk every engine shares.
//! - [`binding`]: what the cfg binds each declaration and body to, in TLC's order and with
//!   TLC's errors (`SpecProcessor::plan`, `InitialBindings`), which every engine reads.
//! - [`hir`]: the resolved program every engine reads (`Expr`, `ExprId`, `OpId`, `BuiltinId`),
//!   with no evaluated value and no cache in it, and the one walk through its calls (`CallFacts`).
//! - [`builtin`]: what evaluating a built-in does, and what code does through its calls (`Reach`).
//! - [`resolve`]: binds the lowered tree's names into [`hir`] once, when the spec loads.
//! - [`plan`]: the resolved program and the cfg parts a check evaluates against it
//!   (`ResolvedProgram`, `CheckPlan`), what each cfg field may name (`ConfigField`) and TLC's
//!   startup order (`StartupPlan`).
//! - [`startup`]: what startup hands the compiler (`CompilerInput`).
//! - [`scoped`]: where a lowered definition was written, which a module-scoped cfg entry names.
//! - [`actions`]: the actions TLC splits a next-state relation into (`Tool.getActions`), in
//!   TLC's order, with their names and what kept each whole.
//! - [`alias`]: shared variable-alias and `UNCHANGED`/`ENABLED UNCHANGED` walker matching TLC.
//! - [`symmetry`]: single owner of `SYMMETRY` group decomposition, exact order, and factor
//!   separability (`SymmetryGroup`, `Factor`, `GroupOrder`, `FactorSupport`, `SymmetryError`).

pub mod actions;
pub mod alias;
pub mod binding;
pub mod builtin;
pub mod cfg;
pub mod evaluation;
pub mod hir;
pub mod jvm;
pub mod let_instance;
pub mod level;
pub mod liveness;
pub mod messages;
pub mod order;
pub mod overrides;
pub mod plan;
pub mod projection;
pub mod resolve;
pub mod scoped;
pub mod scopes;
pub mod shadow;
pub mod startup;
pub mod symmetry;

pub use actions::{
    Action, ActionHost, Body, CallThrew, Callee, HostAction, HostError, Lookup, Overridden,
    Refusal, SplitError, Step, Stop, Thrown, Written,
};
pub use binding::{
    Binding, InitialBindings, LoadedModules, LookupSite, Meaning, PlanError, PlanRefusal,
    Resolution, Source, SpecProcessor,
};
pub use cfg::{Cfg, CfgBase, CfgError, ParsedCfg, ScopedValue, Table, cfg_names};
pub use jvm::{JvmProfile, JvmProperties, JvmPropertyError, OVERRIDES_PROPERTY};
pub use level::{Level, LevelSemantics, MAX_SPLIT_DEPTH, MAX_UNFOLD_DEPTH, java_min_level};
pub use order::{Atom, Interner, MadeAt, NameRanks, TlcNameOrder, model_type};
pub use scopes::{DeclId, Node, Scopes, Sym, SymKind};
pub use shadow::{
    JAVA_STANDARD, Loaded, PROOF, PROOF_OR_REALS, STANDARD, TLC_TRACE_MODULE,
    check_user_module_overrides, is_te_spec_file, same_module_text, shadowed_tlc_trace,
};
pub use startup::{
    CanonStartup, CheckerOptions, CompilerInput, IntegerPolicy, StartupOutput, StartupRegister,
};
pub use symmetry::{
    Factor, FactorSupport, GroupOrder, MAX_GROUP, SymmetryError, SymmetryGroup,
};
