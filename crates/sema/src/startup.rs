//! The typed startup handoff shared between the reference machine (`warpspec-interp`) and the
//! compiler (`warpspec-gen`): resolved HIR, check plan, TLC's string/model-value order,
//! canonical startup values, checker options, and startup output, with no host handle,
//! interner, evaluation cache, or TLC object-model type

use warpspec_value::canon::{AdmissionError, CanonValue, Tree};

use crate::plan::{CheckPlan, ResolvedProgram};

/// A register's key as it crosses from startup to a worker or compiler, its name apart from
/// any interner
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StartupRegister {
    Index(i64),
    Named(String),
}

/// Startup's constant values, operator memos, recursive domains and registers projected once
/// into a single [`Tree`] ranked in TLC's intern order
pub struct CanonStartup {
    /// Store owning every canonical value in this startup, seeded with TLC's intern order
    pub tree: Tree,
    /// Configured constant values, indexed by [`crate::hir::ConstId`]
    pub cfg: Vec<Result<CanonValue, AdmissionError>>,
    /// Memoized constant-level operator values, indexed by [`crate::hir::OpId`]
    pub memos: Vec<Option<Result<CanonValue, AdmissionError>>>,
    /// Memoized recursive function domains, indexed by [`crate::hir::OpId`]
    pub rec_doms: Vec<Option<Vec<Result<CanonValue, AdmissionError>>>>,
    /// Registers left set by startup, in deterministic key order
    pub registers: Vec<(StartupRegister, Result<CanonValue, AdmissionError>)>,
    /// Whether startup printed, wrote files, set registers, or drew random values
    pub had_effects: bool,
}

/// What startup printed and noted, which no later phase changes
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StartupOutput {
    /// A line of strings for each Print or PrintT startup made
    pub prints: Vec<Vec<String>>,
    /// Why each PROPERTY is checked as it is
    pub notes: Vec<String>,
}

/// The checker options the run was loaded with, as TLC's command line gives them
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckerOptions {
    /// TLC's `-workers`
    pub workers: u32,
    /// TLC's `-fp`, none where the run picks the polynomial
    pub fp: Option<u8>,
    /// TLC's `-seed`
    pub seed: Option<u64>,
    /// Whether the check reports deadlocks
    pub check_deadlock: bool,
    /// TLC's `-maxSetSize`
    pub max_set_size: u64,
}

/// What a compiler reads of a run's startup: the resolved program, the cfg's plan, startup's
/// strings, model values and canonical values in TLC's order, the run's options and its output.
/// It holds no host handle, interner, evaluation cache, or TLC object-model type
pub struct CompilerInput<'s> {
    pub program: &'s ResolvedProgram,
    pub plan: &'s CheckPlan,
    /// Every string startup left interned, in TLC's order
    pub names: &'s [String],
    /// The model values startup made, in the order it made them, after the cfg's own
    pub made_models: &'s [String],
    /// Canonical startup constants, memos, recursive domains and registers
    pub startup: CanonStartup,
    pub config: &'s CheckerOptions,
    pub output: &'s StartupOutput,
}
