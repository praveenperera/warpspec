//! Loading a spec and its cfg into a [`Program`]: SANY's checks, each loaded module lowered,
//! its INSTANCEs expanded, every definition in one namespace and compiled, and the cfg's
//! constants, behavior and checks bound
//!
//! Anything the interpreter does not evaluate as TLC does is refused with
//! [`Fault::Unsupported`] rather than guessed: a spec SANY rejects, a cfg it cannot read or
//! that names what the spec does not define, a parameterized or unexpandable INSTANCE that is
//! used, two definitions of one name that mean different things, scoped and point overrides,
//! and the operators TLC computes in Java. A PROPERTY's temporal conjuncts and the
//! SPECIFICATION's fairness are kept as written for the liveness pass (`live.rs`), which
//! refuses what it does not check as TLC does

use std::collections::{BTreeSet, HashMap, HashSet};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

use warpspec_sema::MAX_SPLIT_DEPTH;
use warpspec_sema::cfg::cfg_names;
use warpspec_sema::evaluation::DefinitionSlot;
use warpspec_sema::level::{
    self, AstLevelContext, Global, JavaOp, Level, LevelSemantics, LexScope, ModuleNames, Resolved,
};
use warpspec_sema::liveness::{self, Property, SpecBox};
use warpspec_sema::scoped::{ReplacedBodies, ScopedOverrides};
use warpspec_sema::scopes::{
    DeclId, Node, Scopes, local_names, sany_levels, unkept_modules, visible_names,
};
use warpspec_sema::shadow::{
    JAVA_STANDARD, Loaded, PROOF_OR_REALS as PROOF, STANDARD, modified_java_bundled_in,
};
use warpspec_sema::{BindingPlan, PlanError, SanyTables, SpecProcessor};
use warpspec_syntax::cfg::{self, Config, Constant};
use warpspec_syntax::lower::{self, Ast, Def, Module};
use warpspec_syntax::{Library, SearchDir, check_file};

use crate::bundled;
use crate::check::Stop;
use crate::error::{Fault, R};
use crate::eval::{CachePlan, Env, OpCache};
use crate::value::{Atom, Budget, Interner, Items, Value};
use warpspec_sema::hir::{
    BuiltinId, ConstId, Expr, ExprId, ExprKind, JavaNative, Literal, Name, NameTable, OpDef, OpId,
    Ops, VarId,
};
use warpspec_sema::plan::{
    CfgOp, CfgTarget, CheckPlan, ResolvedProgram, StartupKind, StartupOrder, StartupStep,
    SubstituteFailure,
};
use warpspec_sema::resolve::{AstSite, DefScope, FreshScopes, Globals, Resolver, Scope};

mod locals;

/// Source location reported by `TLCGet("spec")` entries (`[beginLine, beginColumn, endLine,
/// endColumn, module]`).
#[derive(Clone, Debug)]
pub(crate) struct SpecLoc {
    pub(crate) module: String,
    pub(crate) begin_line: u32,
    pub(crate) begin_col: u32,
    pub(crate) end_line: u32,
    pub(crate) end_col: u32,
}

/// What TLC prints for an Init conjunct and its call stack
#[derive(Clone, Debug)]
pub(crate) struct InitSource {
    pub text: String,
    pub position: String,
    pub parts: Vec<Option<InitSource>>,
    pub literal: bool,
}

/// Origin of a set that TLC fingerprints only when Init emits its state
#[derive(Clone, Debug, PartialEq)]
pub enum FingerprintSource {
    /// A definition already evaluated before CallStackTool replay
    Constant,
    /// An expression evaluated during replay
    Expression(String),
}

/// One action/predicate/variable entry inside `TLCGet("spec")`.
#[derive(Clone, Debug)]
pub(crate) struct SpecEntry {
    pub(crate) name: String,
    pub(crate) loc: SpecLoc,
}

/// Metadata returned by `TLCGet("spec")`: each field is `Some` only when warpspec knows TLC's
/// exact entries (without `--coverage`), and `None` when TLC's action splitting or context
/// entries are not modeled so `TLCGet("spec").<field>` refuses instead of guessing.
#[derive(Clone, Debug, Default)]
pub(crate) struct SpecInfo {
    pub(crate) inits: Option<Vec<SpecEntry>>,
    pub(crate) actions: Option<Vec<SpecEntry>>,
    pub(crate) temporals: Option<Vec<SpecEntry>>,
    pub(crate) invariants: Option<Vec<SpecEntry>>,
    pub(crate) impliedinits: Option<Vec<SpecEntry>>,
    pub(crate) impliedactions: Option<Vec<SpecEntry>>,
    pub(crate) impliedtemporals: Option<Vec<SpecEntry>>,
    pub(crate) variables: Option<Vec<SpecEntry>>,
    pub(crate) actionconstraints: Option<Vec<SpecEntry>>,
    pub(crate) constraints: Option<Vec<SpecEntry>>,
}

/// A spec and its cfg, ready to check, as one machine reads it: the [`FrozenProgram`] every
/// machine of the run shares, and what this machine alone holds of it, its interner, the atoms
/// of the program's strings in that interner, the cfg constants' values and its caches
pub struct Program {
    frozen: Arc<FrozenProgram>,
    pub(crate) interner: Interner,
    /// The atom of each string the program states, by [`Name`], in this program's interner
    atoms: Vec<Atom>,
    /// What the machine keeps of each operator between evaluations, by its id's index
    pub(crate) caches: Vec<crate::eval::OpCache>,
    /// The values the cfg gives constants, by [`ConstId`]
    pub(crate) consts: Vec<Value>,
}

impl std::ops::Deref for Program {
    type Target = FrozenProgram;

    fn deref(&self) -> &FrozenProgram {
        &self.frozen
    }
}

impl Program {
    /// One machine's program over `frozen`, whose interner starts with the strings the machine
    /// that froze `store` had interned, in their order, which keeps every string this machine
    /// meets in the same TLC order. Its caches start empty, for `store` to fill once the
    /// machine exists
    pub(crate) fn instance(
        frozen: Arc<FrozenProgram>,
        store: &crate::snapshot::FrozenSemanticStore,
    ) -> R<Self> {
        let names = store.names();
        let interner = Interner::with_order(names.iter().cloned());
        let ranked: Vec<Atom> = names.iter().map(|n| interner.atom(n)).collect();
        let consts = store.cfg_constants(&ranked, &interner)?;
        let atoms = frozen.hir.names.texts().map(|t| interner.atom(t)).collect();
        let caches = frozen.cache_plan.iter().map(OpCache::of).collect();
        Ok(Program {
            frozen,
            interner,
            atoms,
            caches,
            consts,
        })
    }

    /// What this program shares with every machine of the run
    pub(crate) fn frozen(&self) -> &Arc<FrozenProgram> {
        &self.frozen
    }
}

// every machine of a run reads the one frozen program from its own thread, so nothing of a
// single machine may enter it
const _: () = {
    const fn shared_across_threads<T: Send + Sync>() {}
    shared_across_threads::<FrozenProgram>();
};

/// What loading a spec and its cfg decided that no evaluation changes, which every machine of
/// a run shares, on any thread: no value, interner or cache of one machine is in it
pub struct FrozenProgram {
    /// The spec's names bound once: variables, operators and the cfg's constants
    pub(crate) hir: ResolvedProgram,
    /// The cfg's parts the check evaluates, and TLC's startup order
    pub(crate) plan: CheckPlan,
    /// Which values a machine keeps of each operator, by its id's index
    pub(crate) cache_plan: Vec<CachePlan>,
    pub(crate) init_sources: Vec<InitSource>,
    pub(crate) fingerprint_source: Option<FingerprintSource>,
    /// The SPECIFICATION's conjuncts that name a constant, in order, which TLC evaluates as it
    /// reads the spec
    pub(crate) spec_checks: Vec<SpecConstant>,
    pub(crate) action_source: crate::action::split::Source,
    /// The cfg's INVARIANTs, then its PROPERTYs, that are constant definitions TLC computes
    /// at startup, which fail the cfg when the value computed is FALSE
    pub(crate) constant_checks: Vec<ConstantCheck>,
    /// The cfg's PROPERTY parts, in cfg order, resolved into invariants, initial predicates,
    /// action properties, and temporal formulas once startup has run
    pub(crate) prop_parts: Vec<PropPart>,
    /// Source locations of heap-allocated `And` conjuncts and `\A` bodies reachable from
    /// `PropPart::Opaque`, keyed by the node's [`ExprId`]
    pub(crate) prop_locs: HashMap<ExprId, String>,
    /// Where each POSTCONDITION's definition is written, in the cfg's order, as TLC names it in
    /// its errors; none where the cfg names no definition
    pub(crate) postcondition_locations: Vec<Option<String>>,
    /// The `_POSSIBLE` checks TLC evaluates before the POSTCONDITIONs, none where the cfg
    /// names no `_POSSIBLE` predicate
    pub(crate) possible_checks: Option<PossibleChecks>,
    /// Source names of `CallLocal` / `Local` sites reachable from `PropPart::Opaque` (operator
    /// parameter names as TLC's `processConfigProps` threads them), keyed by the node's [`ExprId`]
    pub(crate) prop_call_names: HashMap<ExprId, String>,
    /// Whether `--skip-liveness` is active (only `[]P` invariants from PROPERTYs are checked)
    pub(crate) skip_liveness: bool,
    /// The CONSTRAINTs' conjuncts, in the order TLC asks them
    pub(crate) conjuncts: Vec<crate::early::Conjunct>,
    /// How many leading entries of `conjuncts` come from user `CONSTRAINT`s (before `_POSSIBLE`)
    pub(crate) user_conjuncts: usize,
    /// How many leading entries of `action_constraints` come from user `ACTION_CONSTRAINT`s
    /// (before `_POSSIBLE`)
    pub(crate) user_action_constraints: usize,
    /// Whether the cfg names `_POSSIBLE` predicates, whose `_Track` the constraints end with
    pub(crate) possible: bool,
    /// Whether the generator can read the printed states back as values
    pub(crate) replay_trace: bool,
    /// Whether Init, Next, the VIEW, the fairness or a temporal PROPERTY reaches one of TLC's
    /// runtime operators, whose effects or values depend on when TLC evaluates them
    pub(crate) live_runtime: bool,
    /// How the temporal PROPERTIES are checked under `symmetry`
    pub(crate) symmetry_liveness: SymmetryLiveness,
    /// TLC's `-fp` ([`Options::fp`])
    pub(crate) fp: Option<u8>,
    /// TLC's `-seed` ([`Options::seed`])
    pub(crate) seed: Option<u64>,
    /// The simulator also knows the seed when the user supplied none
    pub(crate) simulation_seed: Option<u64>,
    /// TLC's `-workers` ([`Options::workers`])
    pub(crate) workers: u32,
    /// The model values the cfg defines, which CBOR's decoder reads back
    pub(crate) model_values: HashSet<String>,
    /// The model values the cfg defines, in cfg order (0-based TLC model indices)
    pub(crate) model_order: Vec<String>,
    /// Whether any search-phase expression reaches `TLCExt!Trace`
    pub(crate) uses_trace: bool,
    /// Whether `Next` reaches any `Randomization` operator, so each state seeds its RNG from
    /// `(run_seed, state_hash)` for deterministic trace recovery
    pub(crate) uses_random_search: bool,
    /// Metadata for `TLCGet("spec")`
    pub(crate) spec_info: SpecInfo,
    /// Per state variable, whether `view` can read that variable
    pub(crate) view_reads_var: Vec<bool>,
    /// Whether `view` can read checker context (`TLCGet`, `Trace`, or impure operators)
    pub(crate) view_uses_ctx: bool,
    /// Whether any `ACTION_CONSTRAINT` reaches `TLCExt!PickSuccessor`
    pub(crate) uses_pick_successor: bool,
    /// How many strings and names were interned when the spec loaded, before evaluation
    /// made any
    pub(crate) interned_at_load: usize,
    /// Whether a record TLC prints unnormalized may show another order than tier 0's
    pub(crate) record_order: RecordOrder,
    pub(crate) check_deadlock: bool,
    /// The fixed fingerprint table the compiled checker would fill (`--slots`)
    pub(crate) slots: Option<SlotBound>,
    /// What Next does with its conjuncts once every variable is assigned
    pub(crate) after_assigned: AfterAssigned,
    /// TLC's `-maxSetSize` bound on constructed enumerated sets (default 1,000,000)
    pub(crate) max_set_size: u64,
    pub(crate) observe_counterexample: warpspec_abi::trace_recovery::WorkerObservers,
    /// Whether the check runs the cfg's ALIAS and POSTCONDITIONs itself ([`FinalizerOwner`])
    pub(crate) finalizes: bool,
    /// Collect per-action coverage counts (`--coverage`)
    pub(crate) coverage: bool,
    /// Write explored states / state graph (`--dump-dot`, `--dump-states`)
    pub(crate) dump: Option<crate::diag::DumpOption>,
    /// Continue searching past invariant/deadlock violations (`--continue`)
    pub(crate) continue_search: bool,
    /// True when running under `--simulate`, so `TLCGet("config").mode` returns `"simulate"`
    pub(crate) simulate_mode: bool,
    /// Java system properties (`-Dname=value`) and profile (`Native` vs `Java`), controlling
    /// `TLCGet("-D...")` and action composition (`\cdot`)
    pub(crate) jvm: warpspec_sema::JvmProperties,
    /// Why each PROPERTY is checked as it is, as the generator words it
    pub(crate) notes: Vec<String>,
}

/// The `--slots` bound on the distinct states a fixed fingerprint table holds, and what the
/// compiled checker does once it is full
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct SlotBound {
    pub(crate) max: u64,
    pub(crate) on_full: OnFull,
}

/// What a search does with a distinct state past a full fixed table
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OnFull {
    /// Stops at once: a model with runtime operators, whose later prints and register writes
    /// would run out of TLC's order, or with a SYMMETRY or VIEW, where a state with no slot may
    /// stand for one dropped earlier, which TLC never checks
    Stop,
    /// Checks the rest of the level in TLC's order, the states with no slot included, so a
    /// failure there is TLC's first, and stops with `table full` at the level's end
    EndOfLevel,
}

/// Whether `e` calls one of TLC's runtime operators, whose effects or values depend on when
/// TLC evaluates them
fn calls_runtime(e: &Expr) -> bool {
    if matches!(&e.kind, ExprKind::Builtin(bi, _) if bi.impure()) {
        return true;
    }
    let mut any = false;
    e.each_child(&mut |c| any = any || calls_runtime(c));
    any
}

/// A conjunct of the SPECIFICATION that names a constant, which TLC evaluates as it reads the
/// spec (`SpecProcessor.processConfigSpec`): it drops one that is TRUE and stops with "The
/// spec is trivially false" on one that is FALSE
#[derive(Clone, Debug)]
pub(crate) enum SpecConstant {
    /// `FALSE`, or a constant the cfg gives the value FALSE, by the name the spec gives it
    False(String),
    /// A constant definition TLC computes at startup, by the name the spec gives it
    Def(String, OpId),
    /// A LET definition TLC reads as the value of its body, a numeral or a string, which
    /// startup gave the literal: no Boolean, so not a spec, by the name the spec gives it,
    /// with the value as TLC prints it
    Equals(String, String),
    /// `[]P` in SPECIFICATION where `P` is a SANY `OpApplNode` at constant or state level
    /// (`SpecProcessor.processConfigSpec`, `EC.TLC_LIVE_CANNOT_HANDLE_FORMULA`, exit 255)
    CannotHandleFormula { spec: String, loc: String },
    /// The subscript of `[][Next]_vars` forms a cycle in TLC's `SpecProcessor.SubscriptCollector`,
    /// where TLC unconditionally throws `StackOverflowError` (exit 255) before checking states
    SubscriptCycle,
}

/// How TLC reads a conjunct of the SPECIFICATION that is not temporal, through the LETs and
/// operator applications `SpecProcessor.processConfigSpec` sees through: the constants it
/// evaluates at startup, in its order, and whether a part is a state predicate, which puts
/// the conjunct in the initial predicate; a conjunct of constant TRUEs alone is dropped
#[derive(Default)]
struct SpecConjunct {
    source: Option<InitSource>,
    checks: Vec<SpecConstant>,
    state: bool,
}

/// What a name in the scope of a SPECIFICATION conjunct TLC unfolds is bound to
enum SpecBound<'b> {
    /// A parameter of an applied operator, bound to the argument in the caller's scope
    Param(&'b str, &'b Ast, SpecScope<'b>),
    /// A LET definition, whose body is read in the scope of its LET
    Let(&'b Arc<Def>, SpecScope<'b>),
}

/// The parameters and LET definitions around a part of a SPECIFICATION conjunct, innermost
/// first; TLA+ forbids shadowing, so a name is bound once
type SpecScope<'b> = Option<Rc<SpecFrame<'b>>>;

struct SpecFrame<'b> {
    bound: SpecBound<'b>,
    up: SpecScope<'b>,
}

fn spec_lookup<'s, 'b>(scope: &'s SpecScope<'b>, n: &str) -> Option<&'s SpecBound<'b>> {
    let mut at = scope.as_deref();
    while let Some(f) = at {
        let named = match &f.bound {
            SpecBound::Param(p, ..) => *p,
            SpecBound::Let(d, _) => d.name.as_str(),
        };
        if named == n {
            return Some(&f.bound);
        }
        at = f.up.as_deref();
    }
    None
}

/// `scope` with the definitions of a LET, each read where it is defined: after the ones
/// before it; a RECURSIVE one that names a later one sees it as a name TLC leaves whole
fn spec_let<'b>(scope: &SpecScope<'b>, defs: &'b [Arc<Def>]) -> SpecScope<'b> {
    defs.iter().fold(scope.clone(), |up, d| {
        spec_bind(up.clone(), SpecBound::Let(d, up))
    })
}

fn spec_bind<'b>(up: SpecScope<'b>, bound: SpecBound<'b>) -> SpecScope<'b> {
    Some(Rc::new(SpecFrame { bound, up }))
}

/// One part of a cfg PROPERTY, in cfg order, ready to be resolved after startup
pub(crate) enum PropPart {
    /// `[]P` for a state predicate P, checked on every state as an invariant
    Always { name: String, expr: Expr },
    /// A state predicate, checked on the initial states
    Init {
        property: String,
        name: String,
        expr: Expr,
    },
    /// `[A]_v` of a `[][A]_v`, checked on every transition
    Action { name: String, expr: Expr },
    /// A temporal conjunct checked over the state graph
    Live { property: String, expr: Expr },
    /// A conjunct under a quantifier, LET, or operator call, resolved by
    /// `SpecProcessor.processConfigProps` rules once startup has run
    Opaque {
        property: String,
        name: String,
        whole: bool,
        expr: Box<Expr>,
    },
}

impl PropPart {
    pub(crate) fn expr(&self) -> &Expr {
        match self {
            Self::Always { expr, .. }
            | Self::Init { expr, .. }
            | Self::Action { expr, .. }
            | Self::Live { expr, .. } => expr,
            Self::Opaque { expr, .. } => expr,
        }
    }
}

/// An INVARIANT, PROPERTY, CONSTRAINT or ACTION_CONSTRAINT that TLC checks at startup as it
/// reads the cfg (`SpecProcessor.processConfig`)
pub(crate) struct ConstantCheck {
    pub(crate) kind: CheckKind,
    /// The name the cfg gives it
    pub(crate) name: String,
    pub(crate) target: ConstantTarget,
}

/// Either a constant-level definition, a cfg-assigned value (`Name = val`) as TLC shows it,
/// or a name the spec does not define
pub(crate) enum ConstantTarget {
    Op(OpId),
    Valued(String),
    Undefined,
}

/// Which cfg entry a [`ConstantCheck`] is, as TLC's message names it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum CheckKind {
    Invariant,
    Property,
    Constraint,
    ActionConstraint,
}

impl CheckKind {
    /// How TLC's message names the entry
    pub(crate) fn word(self) -> &'static str {
        match self {
            CheckKind::Invariant => "invariant",
            CheckKind::Property => "property",
            CheckKind::Constraint => "constraint",
            CheckKind::ActionConstraint => "action constraint",
        }
    }

    /// How the cfg names the entry
    pub(crate) fn cfg_word(self) -> &'static str {
        match self {
            CheckKind::Invariant => "INVARIANT",
            CheckKind::Property => "PROPERTY",
            CheckKind::Constraint => "CONSTRAINT",
            CheckKind::ActionConstraint => "ACTION_CONSTRAINT",
        }
    }
}

/// A conjunct of a PROPERTY that TLC checks as it searches, rather than in its liveness pass,
/// with the name TLC reports its violation by (`SpecProcessor.processConfigProps`): the
/// PROPERTY's, where the innermost conjunct holding it is written, or the innermost definition
/// it was unfolded from, whichever TLC met last
enum Part<'a> {
    /// `[]P` for a state predicate P, which TLC checks on every state as an invariant: under
    /// P's name when P is a bare name, else under the name the `[]` was reached by
    Always(String, &'a Ast),
    /// A state predicate, which TLC checks on the initial states
    Init(String, &'a Ast),
    /// `[A]_v` of a `[][A]_v`, which TLC checks on every step it generates
    Action(String, &'a Ast),
    /// A temporal conjunct that only a liveness check decides
    Live(&'a Ast),
    /// A conjunct under a quantifier, an operator's application, a LET or another form the
    /// split does not see through, resolved at startup by `SpecProcessor.processConfigProps`
    Opaque {
        name: String,
        whole: bool,
        ast: &'a Ast,
    },
}

/// TLC's default `-maxSetSize` limit (`TLCGlobals.setBound`) on constructed sets
pub use warpspec_value::DEFAULT_MAX_SET_SIZE;

/// How to load and check a spec, beyond the spec and cfg themselves
#[derive(Clone, Debug)]
pub struct Options {
    /// Directories searched for modules before the spec's own, in order, as TLC searches its
    /// working directory first
    pub lib_first: Vec<PathBuf>,
    /// Directories searched for modules after the spec's own, in order
    pub libs: Vec<PathBuf>,
    /// Leave the PROPERTIES that need the liveness pass unchecked, with a note, rather than
    /// refuse the spec (`--skip-liveness`)
    pub skip_liveness: bool,
    /// Report no deadlock whatever the cfg says (`--no-deadlock`)
    pub no_deadlock: bool,
    /// Keep at most this many distinct states, as a fixed fingerprint table of this many
    /// slots does, stopping with [`Stop::TableFull`] past it (`--slots`)
    pub slots: Option<u64>,
    /// What Next does with its conjuncts once every variable is assigned
    pub after_assigned: AfterAssigned,
    /// TLC's `-maxSetSize` bound on constructed enumerated sets (default 1,000,000)
    pub max_set_size: u64,
    /// A finalizer the caller runs after a breadth-first check consumes the worker
    /// counterexample or its register writes ([`LoadMode::Bfs`]; a run that finalizes in the
    /// interpreter reads its cfg instead)
    pub counterexample: bool,
    /// Who runs the cfg's ALIAS and POSTCONDITIONs once a breadth-first check ends
    pub finalizers: FinalizerOwner,
    /// How the temporal PROPERTIES are checked under the cfg's SYMMETRY
    pub symmetry_liveness: SymmetryLiveness,
    /// TLC's `-fp`, the fingerprint polynomial whose hash codes order TLC's Java hash maps
    /// and `TLCGet("config").fingerprint` reports, at random where it is not given
    pub fp: Option<u8>,
    /// TLC's `-seed`, as the bits of its Java long, which `TLCGet("config").seed` reports, at
    /// random where it is not given
    pub seed: Option<u64>,
    /// TLC's `-workers`, which `TLCGet("config").worker` reports
    pub workers: u32,
    /// Collect per-action coverage counts (`--coverage`)
    pub coverage: bool,
    /// Write explored states / state graph (`--dump-dot`, `--dump-states`)
    pub dump: Option<crate::diag::DumpOption>,
    /// Continue searching past invariant/deadlock violations (`--continue`)
    pub continue_search: bool,
    /// True when running under `--simulate`, so `TLCGet("config").mode` returns `"simulate"`
    pub simulate_mode: bool,
    /// Java system properties (`-Dname=value`) and profile (`Native` vs `Java`), controlling
    /// `TLCGet("-D...")` and action composition (`\cdot`)
    pub jvm: warpspec_sema::JvmProperties,
    /// Whether TLC loads `_TLCTrace.tla` at startup for trace-exploration spec generation
    /// (`false` under `-noGenerateSpecTE` / `-noTE` / `-noGenerateSpecTEBin` / `-noTEBin` /
    /// `-tool` / `-continue` or for `*_TTrace*` spec files)
    pub generate_spec_te: bool,
}

/// How the temporal PROPERTIES are checked under a SYMMETRY
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum SymmetryLiveness {
    /// Over every state, after a search by orbits that gives the counts and the safety
    /// verdicts, so the verdict and counterexample are those of the spec without SYMMETRY, as
    /// `warpspec check` checks them
    #[default]
    Unreduced,
    /// Over the symmetry-reduced graph, as TLC checks them, where no check needs a tableau,
    /// which the interpreter refuses; a check that needs one is still checked over every state
    Orbits,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            lib_first: Vec::new(),
            libs: Vec::new(),
            skip_liveness: false,
            no_deadlock: false,
            slots: None,
            after_assigned: AfterAssigned::default(),
            max_set_size: DEFAULT_MAX_SET_SIZE,
            counterexample: false,
            finalizers: FinalizerOwner::Interpreter,
            symmetry_liveness: SymmetryLiveness::default(),
            fp: None,
            seed: None,
            workers: 1,
            coverage: false,
            dump: None,
            continue_search: false,
            simulate_mode: false,
            jvm: warpspec_sema::JvmProperties::default(),
            generate_spec_te: true,
        }
    }
}

/// What TLC's successor walk does with the conjuncts left once every variable is assigned,
/// which its `-nowarning` flag decides (Tool.java `getNextStates0`, `TLCGlobals.warn`)
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum AfterAssigned {
    /// Evaluates each as a Boolean, as TLC does by default: a disjunction or `\E` there
    /// yields one successor, and a disjunct after one that holds is never evaluated
    #[default]
    Test,
    /// Keeps walking them as an action, as TLC does under `-nowarning`: each disjunct that
    /// holds yields a successor of its own
    Walk,
}

/// A load's result: a refusal, or an error in the spec or cfg as TLC reports it
type L<T> = Result<T, Stop>;

/// One ordered item extracted from a SPECIFICATION conjunction
enum SpecItem<'b> {
    Conjunct(&'b Ast),
    BoxSub(&'b Ast),
}

/// A SPECIFICATION's ordered items (including `[][Next]_v`), next-state action (or `None` when a
/// `[]P` refusal stops `processConfigSpec` early), fairness conjuncts, and optional `[]P` refusal
/// location
type SpecParts<'b> = (
    Vec<SpecItem<'b>>,
    Option<&'b Ast>,
    Vec<&'b Ast>,
    Option<String>,
);

fn unsupported(why: impl Into<String>) -> Stop {
    Stop::Unsupported(why.into())
}

/// An error in the cfg, which TLC reports before it checks anything (exit 151)
fn config(why: impl Into<String>) -> Stop {
    Stop::Config(why.into())
}

/// Whether `e` calls or references global operator `target` directly
fn expr_calls_op(e: &Expr, target: OpId) -> bool {
    let mut hit = false;
    fn walk(e: &Expr, target: OpId, hit: &mut bool) {
        if *hit {
            return;
        }
        if matches!(&e.kind, ExprKind::Call(id, _) | ExprKind::OpRef(id) if *id == target) {
            *hit = true;
            return;
        }
        e.each_child(&mut |c| walk(c, target, hit));
    }
    walk(e, target, &mut hit);
    hit
}

/// The refusal of a SPECIFICATION or PROPERTY that names itself through its definitions
fn cyclic(what: &str) -> Stop {
    unsupported(format!(
        "a {what} whose definitions name each other more than {MAX_SPLIT_DEPTH} deep"
    ))
}

fn value_err(f: Fault) -> Stop {
    unsupported(f.message().to_string())
}

/// Which interpreter runner is loading the spec, which governs whether `_POSSIBLE` is admitted
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LoadMode {
    /// Breadth-first search (`check::run`), which tracks `_POSSIBLE` predicates during search
    /// and reports per-worker register snapshots (except under `--continue` or `--simulate`).
    /// Its caller finalizes it, and says whether a finalizer reads the counterexample
    /// ([`Options::counterexample`])
    Bfs,
    /// Breadth-first search whose finalizers are the cfg's own, run in the interpreter
    /// ([`crate::run`]): a POSTCONDITION reads the counterexample. It checks no `_POSSIBLE`
    Finalized,
    /// Random-walk simulation (`simulate::run`), which does not check `_POSSIBLE` witnesses,
    /// whose draws start from `seed` where the simulator knows it
    Simulate { seed: Option<u64> },
    /// Trace conformance (`conform::run`), which does not check `_POSSIBLE` witnesses
    Conform,
}

/// Loads the spec `spec` under the cfg `cfg` for `mode`
pub(crate) fn load(spec: &Path, cfg_path: &Path, opts: &Options, mode: LoadMode) -> L<Program> {
    let cfg_name = cfg_path.display().to_string();
    let cfg_text = std::fs::read_to_string(cfg_path)
        .map_err(|e| config(format!("cannot read {cfg_name}: {e}")))?;
    load_inner(spec, &cfg_name, &cfg_text, opts, mode)
}

/// The parsed syntax trees of the modules `checked` loaded beyond the standard ones, and of
/// the modules nested in them, by name
fn parsed_modules(
    checked: &warpspec_syntax::Checked,
) -> HashMap<String, Rc<warpspec_syntax::ast::Module>> {
    fn add(
        m: &Rc<warpspec_syntax::ast::Module>,
        out: &mut HashMap<String, Rc<warpspec_syntax::ast::Module>>,
    ) {
        out.insert(m.name.name.to_string(), m.clone());
        for u in &m.units {
            if let warpspec_syntax::ast::Unit::Module(inner) = u {
                add(&Rc::new((**inner).clone()), out);
            }
        }
    }
    let mut out = HashMap::new();
    for f in checked.sources().iter().filter(|f| !f.standard) {
        add(&f.module, &mut out);
    }
    out
}

fn load_inner(
    spec: &Path,
    cfg_name: &str,
    cfg_text: &str,
    opts: &Options,
    mode: LoadMode,
) -> L<Program> {
    let cfg = cfg::parse(cfg_name, cfg_text).map_err(|d| {
        match cfg::out_of_range_numeral(&d.diagnostic) {
            Some(n) => too_big(n),
            None => config(d.to_string()),
        }
    })?;
    // only plain breadth-first search evaluates `_POSSIBLE` witnesses and reports their counts;
    // conformance, simulation, and `--continue` must refuse `_POSSIBLE` rather than skip witness checks
    let allow_possible = mode == LoadMode::Bfs && !opts.continue_search && !opts.simulate_mode;
    if !allow_possible && !cfg.possible.is_empty() {
        return Err(unsupported("the cfg's _POSSIBLE"));
    }
    let base_library = {
        let path = opts
            .lib_first
            .iter()
            .cloned()
            .map(SearchDir::Dir)
            .chain([SearchDir::RootDir])
            .chain(opts.libs.iter().cloned().map(SearchDir::Dir))
            .collect();
        bundled::all().fold(Library::with_path(path), |lib, (n, src)| {
            lib.with_module(n, src)
        })
    };
    // TLC parses the module it builds for the cfg's _POSSIBLE predicates after the spec,
    // extending the root module and `_Possible`, whose operators wrap them
    let library = match cfg.possible.is_empty() {
        true => base_library.clone(),
        false => base_library.clone().beside(POSSIBLE_MODULE),
    };
    let checked = check_file(spec, &library);
    if !checked.accepted() {
        let errors: Vec<String> = checked.errors().iter().map(ToString::to_string).collect();
        return Err(Stop::Spec(errors.join("\n")));
    }
    // standard and proof modules follow the same shared rule as `warpspec-gen` (`Loaded::of`):
    // unmodified copies (per `same_module_text`) are built-in, local proof modules holding only
    // theorems and non-shadowing definitions (`Loaded::Theorems`, e.g. an older `TLAPS.tla`)
    // are accepted, and any other local copy of a standard/proof module is refused
    let is_native_op = |op: &str| {
        op == "Range"
            || BuiltinId::named(op).is_some()
            || JavaNative::has_op_name(op)
            || warpspec_sema::resolve::is_java_override_name(op)
    };
    for f in checked.sources() {
        if let Loaded::Ignored(why) = Loaded::of(f, is_native_op) {
            return Err(unsupported(format!(
                "the local copy of the standard module {}: {why}",
                f.name
            )));
        }
    }
    // TLC binds the Java of Bags and Java-backed CommunityModules by module and operator name,
    // whatever a local copy or its transitive dependencies define, so modified copies of those
    // modules (or of any non-standard module they extend/instantiate) are refused; pure TLA+
    // bundled modules (such as `Relation`) not depended on by any loaded Java-backed module are
    // lowered from their actual local source, matching TLC
    if let Some((owner, dep)) =
        modified_java_bundled_in(checked.sources(), bundled::source, JavaNative::overrides)
    {
        let msg = if owner == dep {
            format!(
                "the local copy of the module {owner}, which differs from the built-in one whose operators TLC computes in Java"
            )
        } else {
            format!(
                "the local copy of the module {dep}, which {owner} depends on and differs from the built-in one whose operators TLC computes in Java"
            )
        };
        return Err(unsupported(msg));
    }
    if let Some(index) = opts.jvm.custom_override_index() {
        return Err(unsupported(format!(
            "custom Java module override property -D{}={index:?} changes the default override index, which the interpreter does not execute",
            warpspec_sema::OVERRIDES_PROPERTY,
        )));
    }
    {
        let mut search_dirs: Vec<PathBuf> = opts.lib_first.clone();
        if let Some(dir) = spec.parent() {
            search_dirs.push(dir.to_path_buf());
        }
        search_dirs.extend(opts.libs.iter().cloned());
        if let Some((module, class_path)) =
            warpspec_sema::user_module_override(checked.sources(), &search_dirs)
        {
            return Err(unsupported(format!(
                "local Java module override {} overrides module {module}, which the interpreter does not execute",
                class_path.display()
            )));
        }
        if opts.generate_spec_te
            && let Some((module, path)) =
                warpspec_sema::shadowed_tlc_trace(checked.sources(), &search_dirs)
        {
            return Err(unsupported(format!(
                "local copy {} shadows built-in {module}, which TLC loads implicitly at startup; remove it, keep it unmodified, or pass -noGenerateSpecTE",
                path.display()
            )));
        }
    }
    // a selector `I!Def!lab` is defined in the module that defines Def, so each module defines
    // the selections every loaded module writes
    let mut selections = lower::Selections::default();
    for file in checked.sources() {
        if !STANDARD.contains(&&*file.name)
            && let Ok(s) = lower::Selections::of(&file.module)
        {
            selections.extend(s);
        }
    }
    let mut sources: HashMap<String, Result<Module, String>> = HashMap::new();
    let mut standard_mods: HashMap<String, (Module, bool)> = HashMap::new();
    for file in checked.sources() {
        if STANDARD.contains(&&*file.name) {
            if let Ok(m) = lower::lower(&file.module) {
                let java = JAVA_STANDARD.contains(&&*file.name);
                standard_mods.insert(file.name.to_string(), (m, java));
            }
            continue;
        }
        let lowered = lower::lower_selecting(&file.module, &selections);
        // TLC reads every numeral of the modules it loads before it computes a state
        let numeral = match &lowered {
            Err(e) => lower::too_big_numeral(e).map(str::to_string),
            Ok(m) => numeral_past_i32(m).map(|n| n.to_string()),
        };
        if let Some(n) = numeral {
            return Err(too_big(&n));
        }
        let mut lowered = lowered.map_err(|e| e.to_string());
        if let Ok(m) = &mut lowered {
            warpspec_sema::overrides::lower_callbacks(m);
        }
        if let Ok(m) = &lowered {
            let mut inner: Vec<&Module> = m.inner.iter().collect();
            while let Some(x) = inner.pop() {
                inner.extend(&x.inner);
                if STANDARD.contains(&x.name.as_str()) || sources.contains_key(&x.name) {
                    return Err(unsupported(format!(
                        "a nested module is named {}, as another loaded module is",
                        x.name
                    )));
                }
                sources.insert(x.name.clone(), Ok(x.clone()));
            }
        }
        sources.entry(file.name.to_string()).or_insert(lowered);
    }

    let clashes = locals::Clashes::of(&sources, checked.root());
    let mut out = Vec::new();
    let scopes = Scopes::new(&sources, &standard_mods, checked.root());
    let mut scope = LoadScope {
        let_overrides: scopes.let_overrides(cfg.constants.iter().filter_map(|c| match c {
            Constant::Replace {
                name, module: None, ..
            }
            | Constant::Point {
                name, module: None, ..
            } => Some(name.name.as_str()),
            _ => None,
        })),
        sources: &sources,
        standard: &standard_mods,
        clashes: &clashes,
        scoping: Scoping::default(),
        apart: Apart::new(),
        substitutions: HashSet::new(),
        instance_params: HashMap::new(),
        substituted_copies: HashSet::new(),
    };
    if !cfg.possible.is_empty() {
        load_module(&mut scope, POSSIBLE_MODULE, &mut out)?;
    }
    load_module(&mut scope, checked.root(), &mut out)?;
    scope.let_overrides.install(&mut out, checked.root());
    let scoping = scope.scoping;
    let apart = scope.apart;
    let substitutions = scope.substitutions;
    let instance_params = scope.instance_params;
    let scopes = Scopes::new(&sources, &standard_mods, checked.root());
    // internal reference reads the override exactly when it stands for the root's declaration
    // TLC checks the cfg against the spec once, in its own order, before anything reads it
    let lowered = warpspec_sema::cfg::from_config(cfg.clone()).map_err(|e| match e {
        warpspec_sema::CfgError::Config(m) => config(m),
        warpspec_sema::CfgError::TooBig(n) => too_big(&n),
        warpspec_sema::CfgError::Unsupported(m) => unsupported(m),
    })?;
    let plan = {
        let sany = checked
            .spec()
            .map(|s| SanyTables::of(&s))
            .unwrap_or_default();
        SpecProcessor::plan(&scopes, &sany, &lowered.base, &lowered.scoped_values).map_err(|e| {
            match e {
                PlanError::Config(m) => config(m),
                PlanError::Refusal(m) => unsupported(m),
            }
        })?
    };
    let installed = {
        let declared: HashSet<&str> = out
            .iter()
            .flat_map(|m| &m.constants)
            .map(String::as_str)
            .collect();
        let unscoped: Vec<&str> = cfg
            .constants
            .iter()
            .filter_map(|c| match c {
                Constant::Value {
                    name, module: None, ..
                }
                | Constant::Replace {
                    name, module: None, ..
                } if !declared.contains(name.name.as_str()) => Some(name.name.as_str()),
                _ => None,
            })
            .collect();
        follow_internal_refs(&mut out, &scopes, &unscoped, &instance_params)?;
        apply_scoped_replacements(
            &mut out,
            &scopes,
            checked.root(),
            &cfg,
            &lowered.base,
            &plan,
            &unscoped,
        )?
    };
    let locals = local_names(&sources, checked.root());
    // the cfg sees only what the root module defines or imports, never another module's
    // LOCAL definition
    let visible = visible_names(&sources, checked.root());
    let hidden: HashSet<String> = locals.difference(&visible).cloned().collect();

    let interner = {
        // TLC parses and interns the spec's tokens and string literals before
        // `SpecProcessor.processConfigPossible` loads `_Possible`, so `_Possible`'s
        // names must come after the spec's own interned strings
        let spec_names = warpspec_syntax::tlc_interned_names_with_spec_te(
            spec,
            &base_library,
            opts.generate_spec_te,
        );
        let possible_names = (!cfg.possible.is_empty())
            .then(|| {
                warpspec_syntax::tlc_interned_names_with_spec_te(
                    spec,
                    &library,
                    opts.generate_spec_te,
                )
            })
            .into_iter()
            .flatten();
        Interner::with_order(
            cfg_names(&cfg)
                .into_iter()
                .chain(spec_names)
                .chain(possible_names),
        )
    };
    // TLC puts a standard module's Java methods into its cfg table over the root's own
    // definitions of the same names when an INSTANCE loads the module, which the one
    // namespace does not model
    let instantiates_java = sources
        .iter()
        .filter(|(name, _)| name.as_str() != POSSIBLE_MODULE)
        .filter_map(|(_, m)| m.as_ref().ok())
        .any(|m| {
            m.instantiated_modules()
                .into_iter()
                .any(|i| STANDARD.contains(&i) && !PROOF.contains(&i))
        });
    if instantiates_java
        && let Some(n) = out
            .iter()
            .flat_map(|m| m.defs.iter().map(|d| &d.name).chain(&m.constants))
            .find(|n| is_standard_op(n))
    {
        return Err(unsupported(format!(
            "{n}, which the spec defines beside an INSTANCE of a standard module that TLC computes {n} for in Java"
        )));
    }
    let fresh = unkept_modules(&sources);
    let standard = StandardScope {
        // the standard operators SANY has in scope in some loaded module, which TLC's cfg
        // may replace and does not find otherwise
        ops: checked
            .spec()
            .into_iter()
            .flat_map(|s| s.modules().collect::<Vec<_>>())
            .flat_map(|m| {
                m.definitions()
                    .map(|d| d.name().to_string())
                    .collect::<Vec<_>>()
            })
            .filter(|n| is_standard_op(n))
            .collect(),
        library: checked
            .sources()
            .iter()
            .map(|f| f.name.to_string())
            .filter(|n| {
                !STANDARD.contains(&n.as_str())
                    && !PROOF.contains(&n.as_str())
                    && bundled::source(n).is_some()
            })
            .collect(),
    };
    let mut loader = Loader::new(
        &cfg, &out, &scopes, scoping, &locals, hidden, standard, interner, installed,
    )?;
    loader.bind_scopes(&apart);
    loader.proof = checked.sources().iter().any(|f| PROOF.contains(&&*f.name));
    loader.sany_levels = sany_levels(&checked);
    loader.substitutions = substitutions;
    loader.substituted_copies = scope.substituted_copies;
    loader.parsed = parsed_modules(&checked);
    loader.finish(&cfg, opts, mode, &fresh)
}

/// A numeral outside TLC's 32-bit integers, which TLC rejects as it reads the spec or cfg and
/// the compiled pipeline reports in TLC's words under `--tlc-ints`, else encodes
fn too_big(numeral: &str) -> Stop {
    unsupported(format!(
        "the numeral {numeral}, outside TLC's 32-bit integers, which TLC rejects before it computes a state"
    ))
}

/// The first numeral of `m`, or of a module nested in it, outside TLC's 32-bit integers
fn numeral_past_i32(m: &Module) -> Option<i64> {
    fn walk(a: &Ast) -> Option<i64> {
        match a {
            Ast::Num(n) if i32::try_from(*n).is_err() => Some(*n),
            _ => lower::children(a).into_iter().find_map(walk),
        }
    }
    m.defs
        .iter()
        .map(|d| &d.body)
        .chain(m.assumes.iter().map(|a| &a.expr))
        .chain(
            m.instances
                .iter()
                .flat_map(|i| i.subs.iter().map(|(_, e)| e)),
        )
        .find_map(walk)
        .or_else(|| m.inner.iter().find_map(numeral_past_i32))
}

/// The substituted variables an `ENABLED` stated in a definition an INSTANCE copied primes as
/// variables of their own, by the module holding the copy and its name there: those of each
/// instance that encloses the statement, as TLC primes an instantiated module's own variables
/// apart from what the instance substitutes for them (`gen`'s `Uses::fresh`). A variable an
/// instance substitutes is named by its substitution's definition, `I!__sub_x`, and one it
/// substitutes implicitly by a definition or constant of the same name by that name
type Apart = HashMap<(String, String), BTreeSet<String>>;

/// What [`load_module`] reads across the modules it loads
struct LoadScope<'s> {
    let_overrides: warpspec_sema::let_instance::LetOverrides,
    sources: &'s HashMap<String, Result<Module, String>>,
    standard: &'s HashMap<String, (Module, bool)>,
    clashes: &'s locals::Clashes<'s>,
    /// What it records as it loads them
    scoping: Scoping,
    /// The variables each copy's ENABLED primes apart
    apart: Apart,
    /// Definitions an expansion makes for an instance's substitutions (`I!__sub_x`, and their
    /// copies in an enclosing instance)
    substitutions: HashSet<String>,
    /// Leading parameter count of each parameterized INSTANCE copy, by (module, def name)
    instance_params: HashMap<(String, String), usize>,
    substituted_copies: HashSet<String>,
}

/// Which names of the loaded modules do not mean what they say in the one namespace
#[derive(Default)]
struct Scoping {
    /// The instances that do not expand, whose uses are refused where they are evaluated
    skipped: HashSet<String>,
    /// Each definition a module other than the root sees alone renamed apart, by its new
    /// name: that module and the definition's name there
    renamed: HashMap<String, (String, String)>,
}

/// Loads module `name` and those it extends into `out`, expanding its instances; one that
/// does not expand is named in `scope.scoping.skipped`, so its uses are refused where they are
/// evaluated, the variables each copy's ENABLED primes apart are recorded in `scope.apart`,
/// and substitution definitions are named in `scope.substitutions`
fn load_module(scope: &mut LoadScope<'_>, name: &str, out: &mut Vec<Module>) -> L<()> {
    let sources = scope.sources;
    if out.iter().any(|m| m.name == name) || STANDARD.contains(&name) {
        return Ok(());
    }
    let mut m = match sources.get(name) {
        Some(Ok(m)) => m.clone(),
        Some(Err(e)) => return Err(unsupported(format!("module {name}: {e}"))),
        None => return Err(unsupported(format!("module {name} not found"))),
    };
    // `THEOREM T == e` is the definition `T!:`; TLA+ also lets `T` name e
    let theorems: Vec<Arc<Def>> = m
        .defs
        .iter()
        .filter_map(|d| {
            let n = d.name.strip_suffix(lower::THEOREM_STATEMENT)?;
            (!m.defs.iter().any(|x| x.name == n)).then(|| {
                Arc::new(Def {
                    name: n.to_string(),
                    params: vec![],
                    op_arity: vec![],
                    body: d.body.clone(),
                    in_recursive: d.in_recursive,
                    instance: d.instance,
                    origin: d.origin.clone(),
                })
            })
        })
        .collect();
    m.defs.extend(theorems);
    for e in m.extends.clone() {
        load_module(scope, &e, out)?;
    }
    // the definitions an expansion copied from the instantiated modules, whose symbols are
    // resolved there already
    let mut copied: Vec<Range<usize>> = Vec::new();
    let mut wrapped_actions = Vec::new();
    // the names a bare LOCAL INSTANCE copied in, which `m` alone sees
    let mut imported: Vec<String> = Vec::new();
    for (instance_index, inst) in m.instances.clone().into_iter().enumerate() {
        let key = if inst.name.is_empty() {
            inst.module.clone()
        } else {
            inst.name.clone()
        };
        let mut group = Vec::new();
        if load_module(scope, &inst.module, &mut group).is_err() {
            scope.scoping.skipped.insert(key);
            continue;
        }
        // a parameterized instance's definitions take its parameters first; one of a module
        // with variables is left unexpanded, as a parameter may then stand for a variable,
        // which the substitutions here do not thread through
        let expanded = scope
            .let_overrides
            .check_context(&inst, &group)
            .and_then(|_| {
                if inst.params.is_empty() {
                    lower::expand(&inst, &group)
                } else if group.iter().any(|g| !g.variables.is_empty()) {
                    Err(format!("INSTANCE {} declares variables", inst.module))
                } else {
                    lower::pinst::expand(&inst, &group)
                }
            });
        match expanded {
            Ok(x) => {
                record_apart(&inst, &group, &m, out, &x.defs, &mut scope.apart);
                // the expansion renames the group's definitions with the instance's prefix,
                // a substitution's among them
                let prefix = if inst.name.is_empty() {
                    String::new()
                } else {
                    format!("{}!", inst.name)
                };
                let copies: Vec<String> = group
                    .iter()
                    .flat_map(|g| &g.defs)
                    .filter(|d| scope.substitutions.contains(&d.name))
                    .map(|d| format!("{prefix}{}", d.name))
                    .collect();
                scope.substitutions.extend(copies);
                scope
                    .substitutions
                    .extend(x.defs[..inst.subs.len()].iter().map(|d| d.name.clone()));
                let start = m.defs.len();
                let subs = inst.subs.len();
                copied.push(start + subs..start + x.defs.len());
                if inst.local && inst.name.is_empty() {
                    imported.extend(x.defs[subs..].iter().map(|d| d.name.clone()));
                }
                if !inst.params.is_empty() {
                    for d in x.defs.iter().skip(subs) {
                        scope
                            .instance_params
                            .insert((m.name.clone(), d.name.clone()), inst.params.len());
                    }
                }
                // Record SANY's declaration-wrapping metadata for INSTANCE copies, matching
                // `gen/src/frontend.rs` so unscoped cfg overrides bind to the exact same
                // declarations as TLC
                let substitutes = group
                    .iter()
                    .any(|g| !g.constants.is_empty() || !g.variables.is_empty());
                if substitutes {
                    wrapped_actions.push(start + subs..start + x.defs.len());
                }
                let mut wrapped: HashMap<String, Vec<String>> = x.wrapped_by.into_iter().collect();
                if prefix.is_empty() {
                    let copied_in: HashMap<String, String> = x.copied_by.into_iter().collect();
                    let origins_in: HashMap<&str, &str> = x
                        .origins
                        .iter()
                        .map(|(n, (om, _))| (n.as_str(), om.as_str()))
                        .collect();
                    for d in x.defs.iter().skip(subs) {
                        let owner = wrapped
                            .get(&d.name)
                            .and_then(|v| v.last())
                            .map(String::as_str)
                            .or_else(|| origins_in.get(d.name.as_str()).copied())
                            .unwrap_or(&inst.module);
                        let wraps =
                            substitutes && module_has_params(scope.sources, scope.standard, owner);
                        if wraps || inst.local {
                            m.copied_by.insert(d.name.clone(), m.name.clone());
                        } else if let Some(by) = copied_in.get(&d.name) {
                            m.copied_by.insert(d.name.clone(), by.clone());
                        }
                        if wraps {
                            wrapped
                                .entry(d.name.clone())
                                .or_default()
                                .push(m.name.clone());
                        }
                    }
                } else {
                    m.copied_by.extend(x.copied_by);
                    m.named_copies
                        .extend(x.defs.iter().skip(subs).map(|d| d.name.clone()));
                }
                m.wrapped_by.extend(wrapped);
                m.internal_refs.extend(x.internal_refs);
                m.record_instance_order(instance_index, &group, &x.defs, &prefix);
                m.defs.extend(x.defs);
                m.origins.extend(x.origins);
            }
            Err(_) => {
                scope.scoping.skipped.insert(key);
            }
        }
    }
    locals::rename_local_clashes(&mut m, &imported, scope.clashes, &mut scope.scoping.renamed);
    // Keep `apart` keyed by each definition's renamed name when a local or bare LOCAL INSTANCE
    // definition was renamed apart within `m`.
    let renamed_here: HashMap<&str, &str> = scope
        .scoping
        .renamed
        .iter()
        .filter(|(_, (mod_name, _))| mod_name == &m.name)
        .map(|(new_name, (_, old_name))| (old_name.as_str(), new_name.as_str()))
        .collect();
    if !renamed_here.is_empty() {
        let moved: Vec<_> = scope
            .apart
            .keys()
            .filter(|(mod_name, _)| mod_name == &m.name)
            .cloned()
            .collect();
        for key in moved {
            let set = scope.apart.remove(&key).expect("present");
            let new_key_name = renamed_here
                .get(key.1.as_str())
                .map_or(key.1, |n| (*n).to_string());
            let new_set: BTreeSet<String> = set
                .into_iter()
                .map(|v| renamed_here.get(v.as_str()).map_or(v, |n| (*n).to_string()))
                .collect();
            scope.apart.insert((key.0, new_key_name), new_set);
        }
    }
    // lowering the module alone resolved the operator symbols it binds itself; those the
    // modules it extends or instantiates bind are resolved here
    let visible: HashSet<String> = out
        .iter()
        .chain(std::iter::once(&m))
        .flat_map(|x| {
            x.defs
                .iter()
                .map(|d| d.name.clone())
                .chain(x.constants.iter().cloned())
        })
        .collect();
    let user = |n: &str| visible.contains(n);
    m.defs = m
        .defs
        .iter()
        .enumerate()
        .map(|(k, d)| {
            if copied.iter().any(|r| r.contains(&k)) {
                d.clone()
            } else {
                Arc::new(lower::resolve_def_symbols(d, &user))
            }
        })
        .collect();
    for a in &mut m.assumes {
        a.expr = lower::resolve_symbols(&a.expr, &user);
    }
    expand_let_instances(scope, &mut m);
    for range in wrapped_actions {
        scope
            .substituted_copies
            .extend(m.defs[range].iter().map(|d| d.name.clone()));
    }
    out.push(m);
    Ok(())
}

/// Expands every `LET`-scoped [`Ast::LetInstance`] in `m` into a local [`Ast::Let`] in place,
/// after `m`'s own operator symbols have been resolved and without touching module-level definitions
fn expand_let_instances(scope: &mut LoadScope<'_>, m: &mut Module) {
    fn has_let_instance(a: &Ast) -> bool {
        matches!(a, Ast::LetInstance(..)) || lower::children(a).into_iter().any(has_let_instance)
    }
    fn load_group<'g>(
        scope: &mut LoadScope<'_>,
        groups: &'g mut HashMap<String, Option<Vec<Module>>>,
        module: &str,
    ) -> Option<&'g [Module]> {
        if !groups.contains_key(module) {
            let mut group = Vec::new();
            let loaded = load_module(scope, module, &mut group).ok().map(|()| group);
            groups.insert(module.to_string(), loaded);
        }
        groups.get(module).and_then(|g| g.as_deref())
    }
    fn collect_inst_info(
        scope: &mut LoadScope<'_>,
        groups: &mut HashMap<String, Option<Vec<Module>>>,
        a: &Ast,
        ext_names: &mut HashSet<String>,
        decl_params: &mut HashMap<String, HashSet<String>>,
    ) {
        if let Ast::LetInstance(inst, _) = a
            && !decl_params.contains_key(&inst.module)
            && let Some(group) = load_group(scope, groups, &inst.module)
        {
            ext_names.extend(lower::free_external_names(group));
            decl_params.insert(inst.module.clone(), lower::declared_params(group));
        }
        for c in lower::children(a) {
            collect_inst_info(scope, groups, c, ext_names, decl_params);
        }
    }
    fn walk(
        scope: &mut LoadScope<'_>,
        groups: &mut HashMap<String, Option<Vec<Module>>>,
        a: &Ast,
    ) -> Ast {
        match a {
            Ast::LetInstance(inst, body) => {
                let subs = inst
                    .subs
                    .iter()
                    .map(|(x, e)| (x.clone(), walk(scope, groups, e)))
                    .collect();
                let mut inst = lower::Instance {
                    subs,
                    ..(**inst).clone()
                };
                let body = walk(scope, groups, body);
                let key = if inst.name.is_empty() {
                    inst.module.clone()
                } else {
                    inst.name.clone()
                };
                let Some(group) = load_group(scope, groups, &inst.module) else {
                    scope.scoping.skipped.insert(key);
                    return Ast::Let(Vec::new(), Box::new(body));
                };
                match scope.let_overrides.expand(&mut inst, group, &body) {
                    Ok(x) => Ast::Let(x.defs, Box::new(body)),
                    _ => {
                        scope.scoping.skipped.insert(key);
                        Ast::Let(Vec::new(), Box::new(body))
                    }
                }
            }
            _ => lower::map_children(a, &mut |c| walk(scope, groups, c)),
        }
    }
    if !m.defs.iter().any(|d| has_let_instance(&d.body))
        && !m.assumes.iter().any(|a| has_let_instance(&a.expr))
    {
        return;
    }
    let mut groups: HashMap<String, Option<Vec<Module>>> = HashMap::new();
    let mut ext_names = HashSet::new();
    let mut decl_params = HashMap::new();
    for d in &m.defs {
        if has_let_instance(&d.body) {
            collect_inst_info(
                scope,
                &mut groups,
                &d.body,
                &mut ext_names,
                &mut decl_params,
            );
        }
    }
    for a in &m.assumes {
        if has_let_instance(&a.expr) {
            collect_inst_info(
                scope,
                &mut groups,
                &a.expr,
                &mut ext_names,
                &mut decl_params,
            );
        }
    }
    m.defs = m
        .defs
        .iter()
        .map(|d| {
            if !has_let_instance(&d.body) {
                return d.clone();
            }
            let cleaned = lower::alpha_rename_let_instance_shadows(d, &ext_names, &decl_params);
            Arc::new(Def {
                name: cleaned.name,
                params: cleaned.params,
                op_arity: cleaned.op_arity,
                in_recursive: cleaned.in_recursive,
                body: walk(scope, &mut groups, &cleaned.body),
                instance: cleaned.instance,
                origin: cleaned.origin,
            })
        })
        .collect();
    for a in &mut m.assumes {
        if has_let_instance(&a.expr) {
            let cleaned =
                lower::alpha_rename_let_instance_shadows_ast(&a.expr, &ext_names, &decl_params);
            a.expr = walk(scope, &mut groups, &cleaned);
        }
    }
}

/// Whether `module` or any module it transitively EXTENDS declares a constant or variable,
/// matching when SANY wraps definitions owned by `module` in a `SubstInNode` on a substituting
/// bare INSTANCE
fn module_has_params(
    sources: &HashMap<String, Result<Module, String>>,
    standard: &HashMap<String, (Module, bool)>,
    module: &str,
) -> bool {
    let mut todo = vec![module.to_string()];
    let mut seen = HashSet::new();
    while let Some(n) = todo.pop() {
        if !seen.insert(n.clone()) {
            continue;
        }
        let m = match (sources.get(&n), standard.get(&n)) {
            (Some(Ok(m)), _) | (_, Some((m, _))) => m,
            _ => continue,
        };
        if !m.constants.is_empty() || !m.variables.is_empty() {
            return true;
        }
        todo.extend(m.extends.iter().cloned());
    }
    false
}

/// The module and name the definition `d` of module `md` was written as
fn written_as(md: &Module, d: &Def) -> (String, String) {
    match md.origins.get(&d.name) {
        Some((om, on)) => (om.clone(), on.clone()),
        None => (md.name.clone(), d.name.clone()),
    }
}

/// (module index, definition index) of every loaded definition that is the declaration `id`,
/// matching TLC's unscoped override target (never a named instance's copy, which SANY declares
/// apart)
fn declaration_defs(modules: &[Module], id: &DeclId) -> Vec<(usize, usize)> {
    let holds = |md: &Module, d: &Def| {
        let named = md.named_copies.contains(&d.name);
        let by = md.copied_by.get(&d.name);
        let (from, ok) = match &id.at {
            Node::Written(e) => (e, !named && by.is_none()),
            Node::Copied { by: b, from } => (from, by == Some(b) && !named),
        };
        ok && written_as(md, d) == (from.clone(), id.name.clone())
    };
    let mut held = Vec::new();
    for (i, md) in modules.iter().enumerate() {
        for (j, d) in md.defs.iter().enumerate() {
            if holds(md, d) {
                held.push((i, j));
            }
        }
    }
    held
}

/// What the cfg's module-scoped overrides left for the loader to bind
#[derive(Default)]
struct ScopedInstalled {
    /// The values the cfg scopes to a module whose body a scoped replacement wins,
    /// `(module, name)`, which the loader skips
    superseded_values: HashSet<(String, String)>,
    /// The definitions whose body a scoped replacement took over, which bind no Java method
    replaced: ReplacedBodies,
}

/// Installs the cfg's module-scoped replacements `X <-[M] Y` in the loaded modules, through
/// the one owner every engine shares ([`warpspec_sema::scoped`]), as `plan` bound them, before
/// the loader binds names. A read TLC makes past a scoped value or replacement, by a
/// definition's written body, is refused: the one body per definition here cannot hold it
/// beside the override
fn apply_scoped_replacements(
    out: &mut [Module],
    scopes: &Scopes<'_>,
    root: &str,
    cfg: &Config,
    lowered: &warpspec_sema::CfgBase,
    plan: &BindingPlan,
    unscoped: &[&str],
) -> L<ScopedInstalled> {
    let any_scoped = cfg.constants.iter().any(|c| {
        matches!(
            c,
            Constant::Replace {
                module: Some(_),
                ..
            } | Constant::Value {
                module: Some(_),
                ..
            }
        )
    });
    if !any_scoped {
        return Ok(ScopedInstalled::default());
    }
    let overrides = ScopedOverrides::new(plan);
    overrides
        .refuse_written_reads(scopes, root, lowered)
        .map_err(unsupported)?;
    let unscoped: HashSet<String> = unscoped.iter().map(|n| n.to_string()).collect();
    let replaced = overrides
        .apply_replacements(out, scopes, &unscoped)
        .map_err(unsupported)?;
    let superseded_values = cfg
        .constants
        .iter()
        .filter_map(|c| match c {
            Constant::Value {
                name,
                module: Some(m),
                ..
            } if overrides.replaces(scopes, &m.name, &name.name) => {
                Some((m.name.clone(), name.name.clone()))
            }
            _ => None,
        })
        .collect();
    Ok(ScopedInstalled {
        superseded_values,
        replaced,
    })
}

/// Points each INSTANCE copy's internal reference at the unscoped override TLC reads there,
/// matching `gen/src/frontend.rs::follow_internal_refs`
fn follow_internal_refs(
    modules: &mut [Module],
    scopes: &Scopes<'_>,
    unscoped: &[&str],
    instance_params: &HashMap<(String, String), usize>,
) -> L<()> {
    struct Overridden<'n> {
        name: &'n str,
        id: DeclId,
        held: Vec<(usize, usize)>,
    }
    let overridden: Vec<Overridden> = unscoped
        .iter()
        .filter_map(|&name| {
            let id = scopes.root_node(name)?;
            let held = declaration_defs(modules, &id);
            (!held.is_empty()).then_some(Overridden { name, id, held })
        })
        .collect();
    if overridden.is_empty() {
        return Ok(());
    }
    for (i, md) in modules.iter_mut().enumerate() {
        for r in md.internal_refs.clone() {
            let Some(x) = md.defs.iter().rposition(|d| d.name == r.def) else {
                continue;
            };
            let at = match &r.copied_by {
                Some(by) => Node::Copied {
                    by: by.clone(),
                    from: r.module.clone(),
                },
                None => Node::Written(r.module.clone()),
            };
            let stands_for = DeclId {
                name: r.name.clone(),
                at,
            };
            let follows = overridden
                .iter()
                .find(|o| o.id == stands_for)
                .map(|o| o.name);
            let reads = md
                .defs
                .iter()
                .rposition(|d| d.name == r.names)
                .and_then(|c| {
                    overridden
                        .iter()
                        .find(|o| o.held.contains(&(i, c)))
                        .map(|o| o.name)
                });
            let d = md.defs[x].clone();
            let unread = |body: &Ast| lower::rename(body, &r.names, "\0").is_ok_and(|b| b == *body);
            match (follows, reads) {
                (Some(n), Some(m)) if n == m => {}
                (Some(n), _) => {
                    if unread(&d.body) {
                        continue;
                    }
                    let twice = md.defs.iter().filter(|e| e.name == r.def).count() > 1;
                    let leading = instance_params
                        .get(&(md.name.clone(), r.names.clone()))
                        .copied()
                        .unwrap_or(0);
                    if twice || leading > 0 || d.params.iter().any(|p| p == n) {
                        return Err(unsupported(format!(
                            "CONSTANT {n}: {} reads the root's {n} through {}, which TLC overrides there and the interpreter cannot point it at",
                            r.def, r.names
                        )));
                    }
                    let body = lower::rename(&d.body, &r.names, n)
                        .map_err(|w| unsupported(format!("CONSTANT {n}: {}: {w}", r.def)))?;
                    md.defs[x] = Arc::new(Def {
                        name: d.name.clone(),
                        params: d.params.clone(),
                        op_arity: d.op_arity.clone(),
                        body,
                        in_recursive: d.in_recursive,
                        instance: d.instance,
                        origin: d.origin.clone(),
                    });
                }
                (None, Some(m)) if !unread(&d.body) => {
                    return Err(unsupported(format!(
                        "CONSTANT {m}: {} reads {}, which an INSTANCE copied apart from the declaration {} was written against, so TLC does not read the override there",
                        r.def, r.names, r.def
                    )));
                }
                _ => {}
            }
        }
    }
    Ok(())
}

/// Records in `apart` the variables an ENABLED stated in each definition instance `inst` of
/// the modules `group` copies into module `m` primes apart (see [`Apart`]): the instance's
/// own substituted variables, and those of the instances the copied definition's module
/// made, renamed as the copy names them. The substitutions' definitions are stated in `m`,
/// so none is recorded for them
fn record_apart(
    inst: &lower::Instance,
    group: &[Module],
    m: &Module,
    out: &[Module],
    copies: &[Arc<Def>],
    apart: &mut Apart,
) {
    let owner = if inst.name.is_empty() {
        &inst.module
    } else {
        &inst.name
    };
    let prefix = if inst.name.is_empty() {
        String::new()
    } else {
        format!("{}!", inst.name)
    };
    // the modules whose names the instance sees: `m` and those it extends
    let mut here: Vec<&Module> = vec![m];
    let mut k = 0;
    while k < here.len() {
        for e in &here[k].extends {
            if let Some(x) = out.iter().find(|x| x.name == *e)
                && !here.iter().any(|h| h.name == x.name)
            {
                here.push(x);
            }
        }
        k += 1;
    }
    let vars: BTreeSet<&String> = group.iter().flat_map(|g| &g.variables).collect();
    let mut direct = BTreeSet::new();
    for v in vars {
        if inst.subs.iter().any(|(x, _)| x == v) {
            direct.insert(format!("{owner}!__sub_{v}"));
        } else if here.iter().any(|h| {
            h.constants.contains(v) || h.defs.iter().any(|d| d.name == *v && d.params.is_empty())
        }) {
            // substituted implicitly by a constant or definition of the same name; one by a
            // variable of the same name is that variable, primed as it is anyway
            direct.insert(v.clone());
        }
    }
    let own: HashSet<String> = inst
        .subs
        .iter()
        .map(|(x, _)| format!("{owner}!__sub_{x}"))
        .collect();
    for d in copies {
        let Some(inner) = d.name.strip_prefix(&prefix) else {
            continue;
        };
        if own.contains(&d.name) {
            continue;
        }
        let carried = group
            .iter()
            .find(|g| g.defs.iter().any(|gd| gd.name == inner))
            .and_then(|g| apart.get(&(g.name.clone(), inner.to_string())))
            .into_iter()
            .flatten()
            .map(|v| format!("{prefix}{v}"));
        let set: BTreeSet<String> = direct.iter().cloned().chain(carried).collect();
        if !set.is_empty() {
            apart.insert((m.name.clone(), d.name.clone()), set);
        }
    }
}

/// The definition a cfg substitution (`C <- D`) makes for the declared constant `C`: a copy
/// of `D`, which TLC computes anew at each use of `C`
struct Substitution {
    /// The constant, `C`
    constant: String,
    /// The definition substituted for it, `D`, by name
    by: String,
    /// The copy, which `C` names
    copy: OpId,
    /// `D` itself
    of: OpId,
}

/// The definitions of every loaded module in one namespace, and the cfg's bindings
struct Loader<'a> {
    modules: &'a [Module],
    defs: Vec<Arc<Def>>,
    /// Each definition's module of origin and its name there
    origins: Vec<(String, String)>,
    /// Whether each definition is an INSTANCE's copy, which TLC keeps once computed whatever
    /// module it came from
    copied: Vec<bool>,
    /// The loaded module each definition is first defined in, by its place in `modules`,
    /// where TLC's startup reaches it; `None` for a copy a substitution makes
    homes: Vec<Option<usize>>,
    /// The variables an ENABLED stated in each definition primes apart ([`Apart`])
    scopes: Vec<DefScope>,
    index: HashMap<String, OpId>,
    ambiguous: HashMap<String, String>,
    vars: HashMap<String, u32>,
    var_names: Vec<String>,
    consts: HashMap<String, Value>,
    replace: HashMap<String, String>,
    skipped: HashSet<String>,
    /// The definitions another module makes LOCAL, which the cfg cannot name
    hidden: HashSet<String>,
    /// The names a cfg value or replacement may reach more than one declaration by, which
    /// TLC tells apart and the one namespace does not, each with why
    shared: HashMap<String, String>,
    /// Whether a standard module the interpreter skips is loaded, whose definitions a cfg
    /// name the spec does not define may be
    proof: bool,
    /// The definitions an INSTANCE expansion makes for its substitutions
    substitutions: HashSet<String>,
    substituted_copies: HashSet<String>,
    standard: StandardScope,
    interner: Interner,
    /// The strings the resolved program states, named as the resolver meets them
    names: NameTable,
    /// The values the cfg scopes to a module, `(module, name)`, whose body a scoped
    /// replacement wins, as TLC installs replacements after values
    superseded_values: HashSet<(String, String)>,
    /// The definitions whose body a module-scoped replacement took over, which TLC installs
    /// over a standard operator's Java method
    scoped_bodies: HashSet<OpId>,
    /// SANY's level of each zero-argument definition, by the loaded module it is in scope of
    /// and its name there (0 constant, 1 state, 2 action, 3 temporal)
    sany_levels: HashMap<(String, String), u8>,
    /// Each definition a module other than the root sees alone renamed apart, by its new
    /// name: that module and the definition's name there
    renamed: HashMap<String, (String, String)>,
    /// Nullary definition copies created for cfg `CONSTANT X <- Y` replacements (whose
    /// `self.replace` entry is removed once copied)
    replaced_defs: HashSet<OpId>,
    /// Names whose cfg `CONSTANT X <- literal/const` replacement was folded into `self.consts`
    replaced_consts: HashSet<String>,
    /// Resolved `(origin_module, origin_name)` targets overridden in `cfg.constants`, including
    /// overrides scoped to inheriting modules, so `LET INSTANCE` bindings never bypass them
    cfg_overrides: HashSet<(Option<String>, String)>,
    /// The parsed syntax trees of the loaded modules beyond the standard ones, nested ones
    /// too, by name, which say where a lowered expression is written ([`Self::locate`])
    parsed: HashMap<String, Rc<warpspec_syntax::ast::Module>>,
}

/// What a cfg replacement of a standard operator, `Seq <- LimitedSeq`, may reach
struct StandardScope {
    /// The standard operators some loaded module has in scope
    ops: HashSet<String>,
    /// The loaded library modules beyond the standard ones: TLC computes some of their
    /// operators in Java, past a replacement of a standard operator their definitions read,
    /// where the interpreter may evaluate the definition
    library: HashSet<String>,
}

impl<'a> Loader<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        cfg: &Config,
        modules: &'a [Module],
        scopes: &Scopes<'_>,
        scoping: Scoping,
        locals: &HashSet<String>,
        hidden: HashSet<String>,
        standard: StandardScope,
        interner: Interner,
        installed: ScopedInstalled,
    ) -> L<Self> {
        let ScopedInstalled {
            superseded_values,
            replaced,
        } = installed;
        let Scoping { skipped, renamed } = scoping;
        let cfg_overrides =
            scopes.let_instance_cfg_overrides(cfg.constants.iter().filter_map(|c| match c {
                Constant::Replace {
                    name, module: None, ..
                }
                | Constant::Point {
                    name, module: None, ..
                } if scopes.let_operator(&name.name).is_some() => None,
                Constant::Value { name, module, .. }
                | Constant::Replace { name, module, .. }
                | Constant::Point { name, module, .. } => {
                    Some((module.as_ref().map(|m| m.name.as_str()), name.name.as_str()))
                }
            }));
        let mut l = Loader {
            modules,
            defs: Vec::new(),
            origins: Vec::new(),
            copied: Vec::new(),
            homes: Vec::new(),
            scopes: Vec::new(),
            index: HashMap::new(),
            ambiguous: HashMap::new(),
            vars: HashMap::new(),
            var_names: Vec::new(),
            consts: HashMap::new(),
            replace: HashMap::new(),
            skipped,
            hidden,
            shared: HashMap::new(),
            proof: false,
            substitutions: HashSet::new(),
            substituted_copies: HashSet::new(),
            standard,
            interner,
            names: NameTable::default(),
            superseded_values,
            scoped_bodies: HashSet::new(),
            sany_levels: HashMap::new(),
            renamed,
            replaced_defs: HashSet::new(),
            replaced_consts: HashSet::new(),
            cfg_overrides,
            parsed: HashMap::new(),
        };
        for (mi, m) in modules.iter().enumerate() {
            for d in &m.defs {
                let (om, on) = m
                    .origins
                    .get(&d.name)
                    .cloned()
                    .unwrap_or_else(|| (m.name.clone(), d.name.clone()));
                // a LOCAL definition renamed apart is still its module's, by the name it was
                // written as, which a scoped override names
                let origin = match l.renamed.get(&on) {
                    Some((owner, x)) if *owner == om => (om, x.clone()),
                    _ => (om, on),
                };
                match l.index.get(&d.name) {
                    // two modules defining a name alike share one definition here, where
                    // TLC keeps a declaration in each
                    Some(&id) if *l.defs[id.index()] == **d => {
                        l.shared.entry(d.name.clone()).or_insert_with(|| {
                            format!("{}, which two loaded modules define", d.name)
                        });
                    }
                    // a LOCAL definition may share its name with another module's, and each
                    // module reads its own, which one namespace cannot tell apart
                    Some(_) => {
                        l.ambiguous.insert(
                            d.name.clone(),
                            format!("{}, which two loaded modules define differently", d.name),
                        );
                    }
                    None => {
                        let id = OpId::from_index(l.defs.len());
                        if replaced.contains(&m.name, &d.name) {
                            l.scoped_bodies.insert(id);
                        }
                        l.index.insert(d.name.clone(), id);
                        l.defs.push(d.clone());
                        l.origins.push(origin);
                        l.copied.push(m.origins.contains_key(&d.name));
                        l.homes.push(Some(mi));
                    }
                }
            }
            for v in &m.variables {
                if !l.vars.contains_key(v) {
                    l.vars.insert(v.clone(), l.var_names.len() as u32);
                    l.var_names.push(v.clone());
                }
            }
        }
        // the cfg cannot name another module's LOCAL definition, which shares its name here
        // with any other definition of it
        for n in locals {
            l.shared.entry(n.clone()).or_insert_with(|| {
                format!("{n}, which a module other than the root defines LOCALly")
            });
        }
        // a LOCAL definition named like a standard operator is its own module's, and the
        // standard one everyone else's, which one namespace cannot tell apart
        for n in locals.iter().filter(|n| is_standard_op(n)) {
            l.ambiguous.insert(
                n.clone(),
                format!("{n}, which a module defines LOCALly while others read the standard {n}"),
            );
        }
        let declared: HashSet<&str> = modules
            .iter()
            .flat_map(|m| m.constants.iter().chain(&m.variables))
            .map(String::as_str)
            .collect();
        if let Some(d) = l.defs.iter().find(|d| declared.contains(d.name.as_str())) {
            return Err(unsupported(format!(
                "{} is both declared and defined by the loaded modules",
                d.name
            )));
        }
        l.bind_constants(cfg, scopes)?;
        Ok(l)
    }

    /// Binds the scope of each definition, before any copy a substitution makes: where two
    /// modules define a name alike inside different instances, whose ENABLEDs would prime
    /// different variables apart, neither is read there ([`DefScope::Ambiguous`])
    fn bind_scopes(&mut self, apart: &Apart) {
        let mut scopes: Vec<Option<DefScope>> = vec![None; self.defs.len()];
        for m in self.modules {
            for d in &m.defs {
                let Some(&id) = self.index.get(&d.name) else {
                    continue;
                };
                if *self.defs[id.index()] != **d {
                    continue;
                }
                let scope = match apart.get(&(m.name.clone(), d.name.clone())) {
                    Some(vs) => DefScope::Inside(Rc::new(vs.clone())),
                    None => DefScope::Outside,
                };
                let at = &mut scopes[id.index()];
                *at = match at.take() {
                    Some(was) if was != scope => Some(DefScope::Ambiguous),
                    _ => Some(scope),
                };
            }
        }
        self.scopes = scopes
            .into_iter()
            .map(|s| s.unwrap_or(DefScope::Outside))
            .collect();
    }

    /// The cfg's `X = v` and `X <- Y`, after checking every declared constant has one
    fn bind_constants(&mut self, cfg: &Config, scopes: &Scopes<'_>) -> L<()> {
        // a declared constant is one declaration, which every copy substitutes or reads
        let declared: HashSet<&str> = self
            .modules
            .iter()
            .flat_map(|m| &m.constants)
            .map(String::as_str)
            .collect();
        for c in &cfg.constants {
            let n = c.name().name.as_str();
            // a value scoped to a module reaches every copy, as `scoped_defs` finds them, and a
            // scoped replacement every body sharing it (`apply_scoped_replacements`)
            if matches!(
                c,
                Constant::Value {
                    module: Some(_),
                    ..
                } | Constant::Replace {
                    module: Some(_),
                    ..
                }
            ) {
                continue;
            }
            if let Some(why) = self.shared.get(n).filter(|_| !declared.contains(n)) {
                return Err(unsupported(format!(
                    "the cfg's entry for {why}, which TLC gives to some of its declarations alone"
                )));
            }
            // If an unscoped override targets a loaded definition named `n`, every loaded
            // definition with that name must be the root's declaration (`scopes.root_node(n)`),
            // matching TLC's per-declaration scoping
            if !declared.contains(n) && self.index.contains_key(n) {
                let held = scopes
                    .root_node(n)
                    .map(|id| declaration_defs(self.modules, &id))
                    .unwrap_or_default();
                let all_match = self.modules.iter().enumerate().all(|(mi, m)| {
                    m.defs
                        .iter()
                        .enumerate()
                        .all(|(di, d)| d.name != n || held.contains(&(mi, di)))
                });
                if !all_match {
                    return Err(unsupported(format!(
                        "the cfg's entry for {n}, which does not match every loaded declaration of {n}"
                    )));
                }
            }
        }
        for c in &cfg.constants {
            match c {
                Constant::Value {
                    name,
                    module: None,
                    value,
                } => {
                    let v = self.cfg_value(value)?;
                    self.consts.insert(name.name.clone(), v);
                }
                // TLC gives the value to module M's definition X, which every INSTANCE copy of
                // it reads too, whatever the copy substitutes. However, TLC's `processModuleOverrides`
                // runs after `modConstants` and overwrites Java-overridden operators with their
                // Java methods, so skip `self.consts` for Java-overridden targets.
                // a scoped replacement of the same body wins, as TLC installs it after every
                // scoped value
                Constant::Value {
                    name,
                    module: Some(m),
                    ..
                } if self
                    .superseded_values
                    .contains(&(m.name.clone(), name.name.clone())) => {}
                Constant::Value {
                    name,
                    module: Some(m),
                    value,
                } if !declared.contains(name.name.as_str()) => {
                    let targets = self.scoped_defs(&m.name, &name.name);
                    // TLC still gives each definition reading X the level of X's own body, as
                    // it does not for an unscoped value, which the interpreter tells apart
                    // only for a body of constant level, where the two agree
                    if targets.iter().any(|t| {
                        let id = (self.index[t]).index();
                        let (om, on) = &self.origins[id];
                        !((STANDARD.contains(&om.as_str()) || self.standard.library.contains(om))
                            && warpspec_sema::overrides::installed(
                                om,
                                on,
                                self.defs[id].params.len(),
                            ))
                            && self.above_constant(&self.defs[id].body)
                    }) {
                        return Err(unsupported(format!(
                            "the cfg entry for {name}, scoped to the module {m}, whose definition is above constant level, which TLC still checks it at"
                        )));
                    }
                    if targets.is_empty() {
                        return Err(unsupported(format!(
                            "the cfg entry for {name}, scoped to the module {m}, which defines no {name} of no arguments that the interpreter loads alone"
                        )));
                    }
                    let v = self.cfg_value(value)?;
                    for t in targets {
                        let id = (self.index[&t]).index();
                        let (om, on) = &self.origins[id];
                        if !((STANDARD.contains(&om.as_str())
                            || self.standard.library.contains(om))
                            && warpspec_sema::overrides::installed(
                                om,
                                on,
                                self.defs[id].params.len(),
                            ))
                        {
                            self.consts.insert(t, v.clone());
                        }
                    }
                }
                Constant::Replace {
                    name,
                    module: None,
                    by,
                } => {
                    let declared = self.modules.iter().any(|m| m.constants.contains(&by.name));
                    if !self.index.contains_key(&by.name)
                        && !is_standard_op(&by.name)
                        && !declared
                        && literal(&by.name).is_none()
                    {
                        // the binding plan found it, a standard module's operator such as `+` or a
                        // Java method, which the interpreter does not replace by
                        return Err(unsupported(format!(
                            "the cfg replaces {name} by {by}, which the interpreter does not bind"
                        )));
                    }
                    // the binding plan refused another arity where TLC does: what is left, a
                    // standard operator TLC holds as a Java method or a name the cfg gives a
                    // value, TLC holds without checking its arity, and the interpreter has no
                    // rule for applying it
                    if let (Some(a), Some(b)) = (self.arity(&name.name), self.arity(&by.name))
                        && a != b
                    {
                        return Err(unsupported(format!(
                            "the cfg replaces {name} by {by}, which takes another number of arguments and which TLC holds without checking that"
                        )));
                    }
                    self.replace.insert(name.name.clone(), by.name.clone());
                }
                // installed in the bodies it reaches before names were bound
                // (`apply_scoped_replacements`)
                Constant::Replace {
                    module: Some(_), ..
                } => {}
                _ => {
                    return Err(unsupported(format!(
                        "the cfg entry for {}, scoped to a module or at a point",
                        c.name()
                    )));
                }
            }
        }
        // a replacement outranks a value for the same constant, in either order; a constant
        // replaced by another constant takes that one's value
        let replaced: Vec<(String, String)> = self
            .replace
            .iter()
            .map(|(n, b)| (n.clone(), b.clone()))
            .collect();
        for (n, by) in replaced {
            self.consts.remove(&n);
            if let Some(v) = literal(&by) {
                self.replace.remove(&n);
                self.replaced_consts.insert(n.clone());
                self.consts.insert(n, v.map_err(value_err)?);
            } else if let Some(v) = self.consts.get(&by).cloned() {
                self.replace.remove(&n);
                self.replaced_consts.insert(n.clone());
                self.consts.insert(n, v);
            } else if !self.index.contains_key(&by) && !is_standard_op(&by) {
                return Err(unsupported(format!(
                    "the cfg replaces {n} by the constant {by}, which the interpreter holds no value of"
                )));
            }
        }
        // Any cfg `=` or `<-` value in `self.consts` that overrides a defined operator (present
        // in `self.index`) changes the value while TLC retains the original operator's SANY level.
        for k in self.consts.keys() {
            if self.index.contains_key(k) {
                self.replaced_consts.insert(k.clone());
            }
        }
        for m in self.modules {
            for k in &m.constants {
                if !self.consts.contains_key(k) && !self.replace.contains_key(k) {
                    return Err(config(format!(
                        "the constant {k}, which the cfg gives no value"
                    )));
                }
            }
        }
        // TLC ignores a value for a name the spec does not have (a cfg's model values often
        // come as `v = v`), but not a replacement of one
        for n in self.replace.keys() {
            let declared = self.modules.iter().any(|m| m.constants.contains(n));
            // TLC points a standard operator, `Seq` or `Nat`, at the replacement everywhere
            // the spec names it, as each use resolves through `replace` before the built-in
            // one. An operator symbol may also be one the interpreter reads by its syntax,
            // and one out of scope is TLC's own error, which tier 0 does not reproduce
            if !declared && !self.index.contains_key(n) && (is_symbol(n) || is_standard_op(n)) {
                if is_symbol(n) || !self.standard.ops.contains(n) {
                    return Err(unsupported(format!(
                        "the cfg replaces the standard operator {n}"
                    )));
                }
                continue;
            }
            if !declared && !self.index.contains_key(n) {
                return Err(unsupported(format!(
                    "the cfg replaces {n}, which the interpreter loads no declaration of"
                )));
            }
        }
        Ok(())
    }

    fn cfg_value(&self, v: &cfg::Value) -> L<Value> {
        Ok(match v {
            cfg::Value::Int(n) => Value::Int(i64::from(*n)),
            cfg::Value::Str(s) => Value::Str(self.interner.atom(s)),
            cfg::Value::Bool(b) => Value::Bool(*b),
            cfg::Value::Model(m) => Value::Model(self.interner.atom(m)),
            cfg::Value::Set(xs) => Value::set(
                xs.iter()
                    .map(|x| self.cfg_value(x))
                    .collect::<L<Vec<_>>>()?,
                Budget::OUTSIDE_EVAL,
                false,
            )
            .map_err(value_err)?,
            cfg::Value::Tuple(xs) => Value::seq(
                xs.iter()
                    .map(|x| self.cfg_value(x))
                    .collect::<L<Vec<_>>>()?,
                Budget::OUTSIDE_EVAL,
            )
            .map_err(value_err)?,
        })
    }

    /// How many arguments `n` takes as the spec defines or declares it, or as a standard
    /// operator, before any replacement
    fn arity(&self, n: &str) -> Option<usize> {
        if let Some(&id) = self.index.get(n) {
            return Some(self.defs[id.index()].params.len());
        }
        if let Some(m) = self
            .modules
            .iter()
            .find(|m| m.constants.iter().any(|c| c == n))
        {
            return Some(m.constant_arity.get(n).copied().unwrap_or(0));
        }
        BuiltinId::named(n).map(|(_, k)| k)
    }

    /// The names of module `m`'s definition `x` and of each INSTANCE copy of it, or none when
    /// one of them takes arguments or shares its name with another definition
    fn scoped_defs(&self, m: &str, x: &str) -> Vec<String> {
        let mut out: Vec<String> = Vec::new();
        for (n, &id) in &self.index {
            let (om, on) = &self.origins[id.index()];
            if om != m || on != x {
                continue;
            }
            if !self.defs[id.index()].params.is_empty()
                || self.hidden.contains(n)
                || self.ambiguous.contains_key(n)
            {
                return Vec::new();
            }
            out.push(n.clone());
        }
        out.sort();
        out
    }

    /// The definition the cfg names `n`, which is never another module's LOCAL one
    /// What the name `n` a cfg finalizer field gives stands for, as TLC's lookup finds it
    fn cfg_target(&self, n: &str) -> CfgTarget {
        if let Some((id, d)) = self.cfg_def(n) {
            return match d.params.is_empty() {
                true => CfgTarget::Definition(id),
                false => CfgTarget::Parameterized,
            };
        }
        let known = self.hidden.contains(n)
            || self.consts.contains_key(n)
            || self.ambiguous.contains_key(n)
            || self.replace.contains_key(n)
            || self.var_names.iter().any(|v| v == n);
        match known {
            true => CfgTarget::Unclassified,
            false => CfgTarget::Undefined,
        }
    }

    fn cfg_def(&self, n: &str) -> Option<(OpId, &Arc<Def>)> {
        if self.hidden.contains(n) {
            return None;
        }
        self.def_named(n)
    }

    /// Where the expression `a`, part of a definition's body, is written, as SANY's `toString`
    /// of it gives it, `line a, col b to line c, col d of module M`, which TLC names a
    /// PROPERTY's conjunct by
    fn locate(&self, a: &Ast) -> Option<String> {
        self.defs
            .iter()
            .zip(&self.origins)
            .find_map(|(d, (m, n))| lower::locate(self.parsed.get(m)?, n, &d.body, a))
    }

    /// Whether definition `id` was written in a standard or library module warpspec bundles,
    /// some of whose operators TLC computes in Java rather than by their definitions
    fn library_def(&self, id: OpId) -> bool {
        self.standard.library.contains(&self.origins[id.index()].0)
    }

    fn def_named(&self, n: &str) -> Option<(OpId, &Arc<Def>)> {
        if self.consts.contains_key(n) || self.ambiguous.contains_key(n) {
            return None;
        }
        let n = self.replace.get(n).map_or(n, String::as_str);
        let id = *self.index.get(n)?;
        Some((id, &self.defs[id.index()]))
    }

    /// Whether TLC bounds the level of `a` above constant (`getLevelBound`), through the
    /// definitions it names and every argument of its calls
    fn above_constant(&self, a: &Ast) -> bool {
        level::module_level(self, a, LevelSemantics::TlcBound) > Level::Constant
    }

    /// `a` with a name of a definition without parameters replaced by its body, until it is
    /// no such name
    fn unfold<'b>(&'b self, a: &'b Ast) -> &'b Ast {
        let mut a = a;
        for _ in 0..64 {
            match a {
                Ast::Ident(n) if !self.vars.contains_key(n) => match self.def_named(n) {
                    Some((_, d)) if d.params.is_empty() => a = &d.body,
                    _ => break,
                },
                _ => break,
            }
        }
        a
    }

    /// TLC's startup over `ops` (see [`StartupOrder`]), where `copies` are the cfg's substitutions
    /// for declared constants and `overrides` the replacement of each definition the cfg
    /// replaces, which TLC computes in that definition's place. TLC computes a module's substitutions in the order of SANY's
    /// table of names, which neither the spec nor the cfg sets, so two of a module's that
    /// print, set a register or make a string are refused, as their order shows. It computes
    /// one for a constant an extended module declares again for each module extending it, so
    /// one that shows when computed again there is refused too ([`op_repeat_shows`]): one
    /// that only reads files a spec that never changes one (`assumes` being its ASSUMEs)
    /// reads gives the same value each time, and tier 0 computes it once
    fn startup(
        &self,
        orig_index: &HashMap<String, OpId>,
        ops: &[OpDef],
        copies: &[Substitution],
        overrides: &HashMap<String, OpId>,
        assumes: &[(String, Expr)],
        seeded: bool,
    ) -> L<StartupOrder> {
        let effects = op_effects(ops);
        let repeat_shows = op_repeat_shows(ops, assumes, seeded);
        let makes_strings = op_makes_strings(ops);
        let shows = |id: OpId| effects[id.index()] || makes_strings[id.index()];
        // a definition that draws is computed in its place too, as the search refuses a draw
        let draws = ops_reaching(ops, |bi| {
            matches!(
                bi,
                BuiltinId::RandomElement
                    | BuiltinId::Java(
                        JavaNative::RandomSubset
                            | JavaNative::RandomSetOfSubsets
                            | JavaNative::RandomSubsetSet
                    )
            )
        });
        // TLC computes every step at startup, used or not, so one that reaches what the
        // interpreter does not evaluate, such as `W == CSVWrite(..)`, may write, read or raise
        // there what the interpreter cannot follow
        let unevaluated = op_unevaluated(ops);
        let refuse_unevaluated = |id: OpId| -> L<()> {
            if let Some(why) = &unevaluated[id.index()] {
                return Err(unsupported(format!(
                    "the definition {}, which TLC computes at startup, reaches {why}",
                    ops[id.index()].name
                )));
            }
            Ok(())
        };
        let mut startup = StartupOrder {
            steps: Vec::new(),
            keeps_at: vec![u32::MAX; ops.len()],
            eager: vec![false; ops.len()],
        };
        let mut at = 0u32;
        let root = self.modules.len().saturating_sub(1);
        for (mi, m) in self.modules.iter().enumerate() {
            // `_Possible` is TLC's built-in tracking module, loaded after startup when the cfg
            // names a `_POSSIBLE` predicate; its `LOCAL INSTANCE TLCExt` copies are never
            // startup-folded by TLC
            if m.name == POSSIBLE_MODULE {
                continue;
            }
            if seeded && m.independent_draws {
                return Err(unsupported(
                    "seeded RandomElement in a parameter-free INSTANCE needs TLC’s module-table startup order",
                ));
            }
            let subs: Vec<&Substitution> = copies
                .iter()
                .filter(|c| {
                    self.modules
                        .iter()
                        .position(|m| m.constants.contains(&c.constant))
                        == Some(mi)
                })
                .collect();
            if let [a, b, ..] = subs
                .iter()
                .filter(|c| shows(c.of))
                .collect::<Vec<_>>()
                .as_slice()
            {
                return Err(unsupported(format!(
                    "the cfg substitutes {} for the constant {} and {} for {}, which print, set TLC's registers or make strings, and which TLC computes in the order of SANY's table of names rather than the spec's or the cfg's",
                    a.by, a.constant, b.by, b.constant
                )));
            }
            for c in subs {
                if mi != root && repeat_shows[c.of.index()] {
                    return Err(unsupported(format!(
                        "the cfg substitutes {}, which prints, sets TLC's registers, writes a file or reads one the spec may change, for the constant {} of the extended module {}, which TLC computes again for each module extending it",
                        c.by, c.constant, m.name
                    )));
                }
                refuse_unevaluated(c.of)?;
                let keep = &mut startup.keeps_at[c.of.index()];
                *keep = (*keep).min(at);
                startup.steps.push(StartupStep {
                    at,
                    kind: StartupKind::Substitute {
                        constant: c.constant.clone(),
                        by: c.by.clone(),
                        op: c.of,
                        on_failure: if self.above_constant(&self.defs[c.of.index()].body) {
                            SubstituteFailure::StopsCfg
                        } else {
                            SubstituteFailure::Dropped
                        },
                    },
                });
                at += 1;
            }
            for d in m.startup_defs() {
                let Some(&id) = orig_index.get(&d.name) else {
                    continue;
                };
                let id = id.index();
                if !Arc::ptr_eq(d, &self.defs[id]) {
                    continue;
                }
                // a theorem's or assumption's statement is no operator definition, which alone
                // TLC computes
                if self.homes[id] != Some(mi) || !d.params.is_empty() || self.statement(id) {
                    continue;
                }
                // a value the cfg gives the definition is what TLC holds for it, and a
                // replacement is computed in its place
                let effective = match self.replace.get(&d.name) {
                    _ if self.consts.contains_key(&d.name) => None,
                    _ if overrides.contains_key(&d.name) => Some(overrides[&d.name]),
                    Some(by) => self
                        .index
                        .get(by)
                        .copied()
                        .filter(|&b| self.defs[b.index()].params.is_empty()),
                    None => Some(OpId::from_index(id)),
                };
                // TLC keeps a replacement's value on the replacing definition alone, so each
                // use of the replaced name computes that definition's written body anew,
                // printing again, where the interpreter keeps one value for both
                let replaced_by = match effective {
                    Some(e) if e.index() != id => Some(e),
                    _ if self.scoped_bodies.contains(&OpId::from_index(id)) => {
                        Some(OpId::from_index(id))
                    }
                    _ => None,
                };
                if let Some(e) = replaced_by.filter(|&e| shows(e)) {
                    return Err(unsupported(format!(
                        "the cfg replaces {} by a definition that prints, sets TLC's registers or makes strings ({}), which TLC computes anew at each use of {} while it keeps its first value",
                        d.name,
                        ops[e.index()].name,
                        d.name
                    )));
                }
                if let Some(e) = effective.filter(|&e| {
                    ops[e.index()].startup.keeps_value() || ops[e.index()].startup.keeps_domain()
                }) {
                    // the built-in modules' definitions are TLC's, whose Java the generator
                    // shares the interpreter's refusal of where a spec reaches it
                    if !self.standard.library.contains(&m.name) {
                        if ops[e.index()].startup.keeps_domain() {
                            if let ExprKind::FuncCons(binds, _) = &(ops[e.index()].body).kind {
                                for b in binds {
                                    if let Some(why) = expr_unevaluated(&b.set, &unevaluated) {
                                        return Err(unsupported(format!(
                                            "the definition {}, whose domain TLC computes at startup, reaches {why}",
                                            ops[e.index()].name
                                        )));
                                    }
                                }
                            }
                        } else {
                            refuse_unevaluated(e)?;
                        }
                    }
                    let keep = &mut startup.keeps_at[e.index()];
                    *keep = (*keep).min(at);
                    if shows(e) || draws[e.index()] {
                        startup.eager[e.index()] = true;
                        startup.steps.push(StartupStep {
                            at,
                            kind: StartupKind::Define(
                                e,
                                DefinitionSlot::of(OpId::from_index(id), e),
                            ),
                        });
                    }
                }
                at += 1;
            }
        }
        Ok(startup)
    }

    /// Whether definition `id` is a statement ([`Self::is_statement`]) of the module it is in.
    /// Startup skips every such definition, and the same test keeps it from holding a value
    /// (`OpDef::kept`), so a statement reaching `TLCSet` runs at each use as TLC's does
    fn statement(&self, id: usize) -> bool {
        self.homes[id].is_some_and(|mi| self.is_statement(&self.modules[mi], &self.defs[id]))
    }

    /// Whether `d` of module `m` is a named theorem's statement, `T!:`, the name `T` that
    /// reads it, a named assumption, or a subexpression selection (`T!1`, `A!1`, `Op!1`, ...)
    /// lowered from one, none of which is an operator definition TLC computes at startup
    fn is_statement(&self, m: &Module, d: &Def) -> bool {
        let is_thm = |name: &str| {
            m.defs
                .iter()
                .any(|t| t.name == format!("{name}{}", lower::THEOREM_STATEMENT))
        };
        let is_assume = |name: &str| m.assumes.iter().any(|a| a.name.as_deref() == Some(name));
        if d.name.ends_with(lower::THEOREM_STATEMENT)
            || is_assume(&d.name)
            || m.defs.iter().any(|t| {
                t.name == format!("{}{}", d.name, lower::THEOREM_STATEMENT) && t.body == d.body
            })
        {
            return true;
        }
        let mut rest = d.name.as_str();
        while let Some((prefix, _)) = rest.rsplit_once('!') {
            if is_thm(prefix) || is_assume(prefix) || m.defs.iter().any(|x| x.name == prefix) {
                return true;
            }
            rest = prefix;
        }
        false
    }

    /// SANY's level of the zero-argument definition `id` in the module it is in, the least
    /// its compiled body may have; 0 where SANY gives none, as for a copy a cfg substitution
    /// makes
    fn sany_level(&self, id: usize) -> u8 {
        let d = &self.defs[id];
        let Some(home) = self.homes[id].filter(|_| d.params.is_empty()) else {
            return 0;
        };
        let module = &self.modules[home].name;
        let name = match self.renamed.get(&d.name) {
            Some((_, x)) => x,
            None => &d.name,
        };
        self.sany_levels
            .get(&(module.clone(), name.clone()))
            .copied()
            .unwrap_or(0)
    }

    /// Pushes a copy of the definition `by` named `x`, which `x` names from now on in place
    /// of any cfg replacement, and returns its id
    fn push_copy(&mut self, x: &str, by: OpId) -> OpId {
        let id = OpId::from_index(self.defs.len());
        let of = &self.defs[by.index()];
        let d = Def {
            name: x.to_string(),
            params: of.params.clone(),
            op_arity: of.op_arity.clone(),
            body: of.body.clone(),
            in_recursive: of.in_recursive,
            instance: of.instance,
            origin: of.origin.clone(),
        };
        self.defs.push(Arc::new(d));
        let origin = self.origins[by.index()].clone();
        self.origins.push(origin);
        self.copied.push(false);
        self.homes.push(None);
        let scope = self.scopes[by.index()].clone();
        self.scopes.push(scope);
        self.index.insert(x.to_string(), id);
        self.replace.remove(x);
        self.replaced_defs.insert(id);
        id
    }

    /// The variables the instances' ENABLEDs prime apart, each with its slot past the state's
    /// variables, the scope of each definition and of each ENABLED, WF and SF in one, and the
    /// copies of the definitions such an ENABLED reaches that read one of them: a definition
    /// `h` reached where the variables `f` are primed apart is read as its copy under those of
    /// `f` its own scope holds, where it or a definition it reaches reads one. Each copy is
    /// listed with the definition it copies and the variables it reads apart, its id the
    /// definitions' count plus its place in the list
    fn fresh_scopes(&self) -> (FreshScopes, Vec<(OpId, Scope)>) {
        let first = self.var_names.len() as u32;
        let names: BTreeSet<&String> = self
            .scopes
            .iter()
            .filter_map(|s| match s {
                DefScope::Inside(vs) => Some(vs.iter()),
                _ => None,
            })
            .flatten()
            .collect();
        let slots: HashMap<String, u32> = names
            .into_iter()
            .enumerate()
            .map(|(k, n)| (n.clone(), first + k as u32))
            .collect();
        let mut at = HashMap::new();
        let mut roots: Vec<(&Ast, Scope)> = Vec::new();
        for (d, scope) in self.defs.iter().zip(&self.scopes) {
            if *scope != DefScope::Outside {
                stated_apart(&d.body, scope, &mut at, &mut roots);
            }
        }
        let mut reach = ApartReach {
            loader: self,
            pairs: Vec::new(),
            index: HashMap::new(),
            reads: Vec::new(),
            calls: Vec::new(),
            todo: Vec::new(),
        };
        for (a, f) in &roots {
            for c in lower::children(a) {
                reach.visit(c, f, None);
            }
        }
        while let Some(j) = reach.todo.pop() {
            let (h, f) = reach.pairs[j].clone();
            reach.visit(&self.defs[h.index()].body, &f, Some(j));
        }
        // a copy reads a variable apart where its body does or a copy it calls does
        let mut reads = reach.reads.clone();
        loop {
            let mut changed = false;
            for i in 0..reads.len() {
                if !reads[i] && reach.calls[i].iter().any(|&j| reads[j]) {
                    reads[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut specials = Vec::new();
        let mut special = HashMap::new();
        for (i, (h, f)) in reach.pairs.iter().enumerate() {
            let id = if reads[i] {
                specials.push((*h, f.clone()));
                OpId::from_index(self.defs.len() + specials.len() - 1)
            } else {
                *h
            };
            special.insert((*h, (**f).clone()), id);
        }
        let scopes = FreshScopes {
            slots,
            ops: self.scopes.clone(),
            at,
            special,
        };
        (scopes, specials)
    }

    /// The definition a name `n` means past the cfg's replacements, as the compiler resolves
    /// it, unless two loaded modules define it differently
    fn resolve_op(&self, n: &str) -> Option<OpId> {
        let mut n = n;
        for _ in 0..16 {
            if self.ambiguous.contains_key(n) {
                return None;
            }
            match self.replace.get(n) {
                Some(r) => n = r,
                None => break,
            }
        }
        self.index.get(n).copied()
    }

    fn finish(
        mut self,
        cfg: &Config,
        opts: &Options,
        mode: LoadMode,
        fresh: &HashSet<String>,
    ) -> L<Program> {
        // Snapshot the original un-overridden definition table before `push_copy` redirects
        // `self.index` for cfg substitutions, so Java-overridden operators that the interpreter
        // evaluates from their built-in TLA+ bodies never pick up cfg overrides on other operators
        let orig_index = self.index.clone();
        let orig_len = self.defs.len();
        // TLC computes a definition the cfg substitutes for a constant (`C <- D`) anew at each
        // use of the constant, keeping its value on `D` alone, so a use of `C` reads a value of
        // its own: `C` becomes a copy of `D` the interpreter does not keep. A definition the
        // cfg replaces (`F <- D`) is the same: TLC points `F` at `D`'s definition and keeps
        // the value on `D`, so each use of `F`, whatever `F`'s own level, computes `D`'s body
        let constant = |x: &str| {
            self.modules
                .iter()
                .any(|m| m.constants.iter().any(|c| c == x))
        };
        let bare = |n: &str| {
            self.index
                .get(n)
                .is_some_and(|&id| self.defs[id.index()].params.is_empty())
        };
        let mut substituted: Vec<(String, String)> = self
            .replace
            .iter()
            .filter(|(x, y)| {
                bare(y)
                    && (constant(x)
                        || (bare(x)
                            && !self.ambiguous.contains_key(x.as_str())
                            && !self.replace.contains_key(y.as_str())))
            })
            .map(|(x, y)| (x.clone(), y.clone()))
            .collect();
        substituted.sort();
        let mut copies: Vec<Substitution> = Vec::new();
        // each definition the cfg replaces by another, to the replacement startup computes in
        // its place
        let mut overrides: HashMap<String, OpId> = HashMap::new();
        let mut copy_ids: HashSet<OpId> = HashSet::new();
        for (x, y) in substituted {
            let by = self.index[y.as_str()];
            let declared = self.modules.iter().any(|m| m.constants.contains(&x));
            let id = self.push_copy(&x, by);
            copy_ids.insert(id);
            if declared {
                copies.push(Substitution {
                    constant: x,
                    by: y,
                    copy: id,
                    of: by,
                });
            } else {
                overrides.insert(x, by);
            }
        }
        // When any cfg operator override is active, clone any non-Java helper definitions
        // transitively referenced inside Java-overridden TLA+ bodies so Java-overridden bodies
        // evaluate against un-overridden built-in helpers while user calls still see cfg overrides
        let declared_consts: HashSet<&str> = self
            .modules
            .iter()
            .flat_map(|m| m.constants.iter().map(String::as_str))
            .collect();
        let has_op_override = !self.replace.is_empty()
            || !copy_ids.is_empty()
            || self
                .consts
                .keys()
                .any(|k| !declared_consts.contains(k.as_str()));
        let mut java_index = orig_index.clone();
        let mut java_clean_ids: HashSet<OpId> = HashSet::new();
        if has_op_override {
            let mut work: Vec<usize> = (0..orig_len)
                .filter(|&id| {
                    let (om, on) = &self.origins[id];
                    (STANDARD.contains(&om.as_str()) || self.standard.library.contains(om))
                        && warpspec_sema::overrides::bypasses_body(
                            om,
                            on,
                            self.defs[id].params.len(),
                        )
                })
                .collect();
            let mut visited: HashSet<usize> = work.iter().copied().collect();
            let mut helper_ids: Vec<usize> = Vec::new();
            while let Some(id) = work.pop() {
                let mut refs = HashSet::new();
                collect_ast_names(&self.defs[id].body, &mut refs);
                for r in refs {
                    if let Some(&tid) = orig_index.get(r) {
                        let tid = tid.index();
                        if tid < orig_len && visited.insert(tid) {
                            let (tom, ton) = &self.origins[tid];
                            if !((STANDARD.contains(&tom.as_str())
                                || self.standard.library.contains(tom))
                                && warpspec_sema::overrides::bypasses_body(
                                    tom,
                                    ton,
                                    self.defs[tid].params.len(),
                                ))
                            {
                                helper_ids.push(tid);
                            }
                            work.push(tid);
                        }
                    }
                }
            }
            helper_ids.sort_unstable();
            for hid in helper_ids {
                let clean_id = OpId::from_index(self.defs.len());
                let name = self.defs[hid].name.clone();
                self.defs.push(self.defs[hid].clone());
                self.origins.push(self.origins[hid].clone());
                self.copied.push(false);
                self.homes.push(None);
                self.scopes.push(self.scopes[hid].clone());
                if self.scoped_bodies.contains(&OpId::from_index(hid)) {
                    self.scoped_bodies.insert(clean_id);
                }
                java_index.insert(name, clean_id);
                java_clean_ids.insert(clean_id);
            }
        }
        let op_params: Vec<Vec<u32>> = self
            .defs
            .iter()
            .map(|d| d.op_arity.iter().map(|&a| a as u32).collect())
            .collect();
        // TLC binds a Java override by the module and name of the definition, wherever the
        // module's source comes from, and a cfg replacement `Op <- R` calls R, as TLC does.
        // Each is inlined where applied, as TLC calls the method there rather than keep a
        // value at startup, and a copy the cfg substitutes for a constant is not one
        let natives: HashMap<String, (BuiltinId, Vec<u32>)> = self
            .index
            .iter()
            .filter(|(name, _)| !self.replace.contains_key(*name))
            // a body a module-scoped replacement took over is no Java method
            .filter(|(_, id)| !self.scoped_bodies.contains(id))
            .filter_map(|(name, &id)| {
                let (om, on) = &self.origins[id.index()];
                // a definition a module sees alone keeps its Java under the name it took apart
                let base = warpspec_sema::resolve::unqualified(name);
                let written = self.renamed.get(base).map_or(base, |(_, x)| x.as_str());
                if written != on.as_str() || !self.standard.library.contains(om) {
                    return None;
                }
                let (op, n) = JavaNative::of(om, on)?;
                (n == op_params[id.index()].len()).then(|| {
                    (
                        name.clone(),
                        (BuiltinId::Java(op), op_params[id.index()].clone()),
                    )
                })
            })
            .collect();
        let java_natives: HashMap<String, (BuiltinId, Vec<u32>)> = java_index
            .iter()
            .filter(|(_, id)| !self.scoped_bodies.contains(id))
            .filter_map(|(name, &id)| {
                let (om, on) = &self.origins[id.index()];
                let base = warpspec_sema::resolve::unqualified(name);
                let written = self.renamed.get(base).map_or(base, |(_, x)| x.as_str());
                if written != on.as_str() || !self.standard.library.contains(om) {
                    return None;
                }
                let (op, n) = JavaNative::of(om, on)?;
                (n == op_params[id.index()].len()).then(|| {
                    (
                        name.clone(),
                        (BuiltinId::Java(op), op_params[id.index()].clone()),
                    )
                })
            })
            .collect();
        // Lowering a recursive function `f[i \in S] == ...` inlines `f`'s constructor into
        // `f!app` wherever `f` appears as a value (e.g., `Apply0(f)` or `DOMAIN f`). Restore
        // those self-value occurrences to `Ast::Ident(f)` so they go through `f`'s cached
        // startup domain rather than re-evaluating `S` on every recursive step.
        {
            fn replace_self_whole(a: &Ast, target: &Ast, name: &str) -> Ast {
                if a == target {
                    return Ast::Ident(name.to_string());
                }
                let binds =
                    |bs: &[lower::Bound]| bs.iter().any(|b| b.names.iter().any(|n| n == name));
                match a {
                    Ast::Let(defs, body) => {
                        if defs.iter().any(|d| d.name == name) {
                            return a.clone();
                        }
                        let new_defs = defs
                            .iter()
                            .map(|d| {
                                if d.params.iter().any(|p| p == name) {
                                    d.clone()
                                } else {
                                    Arc::new(Def {
                                        name: d.name.clone(),
                                        params: d.params.clone(),
                                        op_arity: d.op_arity.clone(),
                                        in_recursive: d.in_recursive,
                                        body: replace_self_whole(&d.body, target, name),
                                        instance: d.instance,
                                        origin: d.origin.clone(),
                                    })
                                }
                            })
                            .collect();
                        Ast::Let(new_defs, Box::new(replace_self_whole(body, target, name)))
                    }
                    Ast::Quant(k, bs, body) => {
                        let new_bs = bs
                            .iter()
                            .map(|b| lower::Bound {
                                names: b.names.clone(),
                                tuple: b.tuple,
                                set: replace_self_whole(&b.set, target, name),
                                shares_set: b.shares_set,
                            })
                            .collect();
                        let new_body = if binds(bs) {
                            (**body).clone()
                        } else {
                            replace_self_whole(body, target, name)
                        };
                        Ast::Quant(*k, new_bs, Box::new(new_body))
                    }
                    Ast::SetMap(body, bs) => {
                        let new_bs = bs
                            .iter()
                            .map(|b| lower::Bound {
                                names: b.names.clone(),
                                tuple: b.tuple,
                                set: replace_self_whole(&b.set, target, name),
                                shares_set: b.shares_set,
                            })
                            .collect();
                        let new_body = if binds(bs) {
                            (**body).clone()
                        } else {
                            replace_self_whole(body, target, name)
                        };
                        Ast::SetMap(Box::new(new_body), new_bs)
                    }
                    Ast::FuncCons(bs, body) => {
                        let new_bs = bs
                            .iter()
                            .map(|b| lower::Bound {
                                names: b.names.clone(),
                                tuple: b.tuple,
                                set: replace_self_whole(&b.set, target, name),
                                shares_set: b.shares_set,
                            })
                            .collect();
                        let new_body = if binds(bs) {
                            (**body).clone()
                        } else {
                            replace_self_whole(body, target, name)
                        };
                        Ast::FuncCons(new_bs, Box::new(new_body))
                    }
                    Ast::Choose(b, body) => {
                        let new_b = lower::Bound {
                            names: b.names.clone(),
                            tuple: b.tuple,
                            set: replace_self_whole(&b.set, target, name),
                            shares_set: b.shares_set,
                        };
                        let new_body = if b.names.iter().any(|n| n == name) {
                            (**body).clone()
                        } else {
                            replace_self_whole(body, target, name)
                        };
                        Ast::Choose(Box::new(new_b), Box::new(new_body))
                    }
                    Ast::SetFilter(b, body) => {
                        let new_b = lower::Bound {
                            names: b.names.clone(),
                            tuple: b.tuple,
                            set: replace_self_whole(&b.set, target, name),
                            shares_set: b.shares_set,
                        };
                        let new_body = if b.names.iter().any(|n| n == name) {
                            (**body).clone()
                        } else {
                            replace_self_whole(body, target, name)
                        };
                        Ast::SetFilter(Box::new(new_b), Box::new(new_body))
                    }
                    Ast::Lambda(ps, body) => {
                        if ps.iter().any(|p| p == name) {
                            a.clone()
                        } else {
                            Ast::Lambda(
                                ps.clone(),
                                Box::new(replace_self_whole(body, target, name)),
                            )
                        }
                    }
                    _ => lower::map_children(a, &mut |c| replace_self_whole(c, target, name)),
                }
            }
            let rewrites: Vec<(usize, Arc<Def>)> = (0..self.defs.len())
                .filter_map(|owner_id| {
                    let owner = &self.defs[owner_id];
                    if !owner.params.is_empty()
                        || !matches!(owner.body, Ast::FuncCons(..))
                        || copy_ids.contains(&OpId::from_index(owner_id))
                        || self.replace.contains_key(&owner.name)
                        || self.consts.contains_key(&owner.name)
                        || self.ambiguous.contains_key(&owner.name)
                    {
                        return None;
                    }
                    let &app_id =
                        self.index
                            .get(&format!("{}{}", owner.name, lower::FUNCTION_APP))?;
                    let app = &self.defs[app_id.index()];
                    if app.params.len() != 1 {
                        return None;
                    }
                    let new_body = replace_self_whole(&app.body, &owner.body, &owner.name);
                    (new_body != app.body).then(|| {
                        (
                            app_id.index(),
                            Arc::new(Def {
                                name: app.name.clone(),
                                params: app.params.clone(),
                                op_arity: app.op_arity.clone(),
                                in_recursive: app.in_recursive,
                                body: new_body,
                                instance: app.instance,
                                origin: app.origin.clone(),
                            }),
                        )
                    })
                })
                .collect();
            for (app_idx, new_def) in rewrites {
                self.defs[app_idx] = new_def;
            }
        }
        let (fresh_scopes, specials) = self.fresh_scopes();
        let mut fresh_names: Vec<(u32, String)> = fresh_scopes
            .slots
            .iter()
            .map(|(n, &k)| (k, n.clone()))
            .collect();
        fresh_names.sort();
        let fresh_names: Vec<String> = fresh_names.into_iter().map(|(_, n)| n).collect();
        // the cfg's values, one table every resolved `Const` indexes, in name order so the ids
        // do not depend on hashing
        let mut const_names: Vec<&String> = self.consts.keys().collect();
        const_names.sort();
        let const_ids: HashMap<String, ConstId> = const_names
            .iter()
            .enumerate()
            .map(|(i, n)| ((*n).clone(), ConstId::from_index(i)))
            .collect();
        let const_table: Vec<Value> = const_names
            .iter()
            .map(|n| self.consts[*n].clone())
            .collect();
        let const_names: Vec<String> = const_names.into_iter().cloned().collect();
        let java_consts: HashMap<String, ConstId> = const_ids
            .iter()
            .filter(|(k, _)| declared_consts.contains(k.as_str()))
            .map(|(k, &c)| (k.clone(), c))
            .collect();
        let var_ids: HashMap<String, VarId> = self
            .vars
            .iter()
            .map(|(n, &i)| (n.clone(), VarId::from_index(i as usize)))
            .collect();
        let empty_replace: HashMap<String, String> = HashMap::new();
        let empty_replaced_consts: HashSet<String> = HashSet::new();
        let empty_cfg_overrides: HashSet<(Option<String>, String)> = HashSet::new();
        let java_g = Globals {
            library: &self.standard.library,
            vars: &var_ids,
            consts: &java_consts,
            replace: &empty_replace,
            replaced_consts: &empty_replaced_consts,
            cfg_overrides: &empty_cfg_overrides,
            ops: &java_index,
            op_params: &op_params,
            ambiguous: &self.ambiguous,
            natives: &java_natives,
            skipped: &self.skipped,
            interner: &self.interner,
            names: &self.names,
            fresh: &fresh_scopes,
        };
        let g = Globals {
            library: &self.standard.library,
            vars: &var_ids,
            consts: &const_ids,
            replace: &self.replace,
            replaced_consts: &self.replaced_consts,
            cfg_overrides: &self.cfg_overrides,
            ops: &self.index,
            op_params: &op_params,
            ambiguous: &self.ambiguous,
            natives: &natives,
            skipped: &self.skipped,
            interner: &self.interner,
            names: &self.names,
            fresh: &fresh_scopes,
        };
        // each definition, then each copy an instance's ENABLED reads its variables apart in
        let compiled = (0..self.defs.len())
            .map(|id| (id, None))
            .chain(specials.iter().map(|(id, f)| (id.index(), Some(f.clone()))));
        let mut ops: Vec<OpDef> = compiled
            .map(|(id, apart): (usize, Option<Scope>)| {
                let (d, (om, on), params) = (&self.defs[id], &self.origins[id], &op_params[id]);
                let mut uses_cfg_replace = self.replaced_defs.contains(&OpId::from_index(id));
                let use_java_g = has_op_override
                    && (java_clean_ids.contains(&OpId::from_index(id))
                        || (id < orig_len
                            && !copy_ids.contains(&OpId::from_index(id))
                            && (STANDARD.contains(&om.as_str())
                                || self.standard.library.contains(om))
                            && warpspec_sema::overrides::bypasses_body(
                                om,
                                on,
                                self.defs[id].params.len(),
                            )));
                let globals = if use_java_g { &java_g } else { &g };
                let body = match warpspec_sema::resolve::java_def_body(
                    globals.library,
                    om,
                    on,
                    params,
                    true,
                ) {
                    Some(body) => body,
                    None => match apart {
                        Some(f) => {
                            let mut c = Resolver::primed_apart(globals, f);
                            let e = c.def(d);
                            if !use_java_g {
                                uses_cfg_replace |= c.used_replace();
                            }
                            e
                        }
                        None => {
                            let mut c = Resolver::new(globals);
                            let e = c.def(d);
                            if !use_java_g {
                                uses_cfg_replace |= c.used_replace();
                            }
                            e
                        }
                    },
                };
                let read_once = warpspec_sema::resolve::read_once(&body, params);
                let recursive = d.in_recursive;
                let library = self.library_def(OpId::from_index(id));
                OpDef {
                    name: d.name.clone(),
                    params: params.clone(),
                    literal_body: warpspec_sema::overrides::StartupLiteral::of(&d.body).is_some(),
                    read_once,
                    body,
                    constant: false,
                    startup: Default::default(),
                    least_level: 0,
                    uses_cfg_replace,
                    recursive,
                    library,
                    rec_fn: false,
                    rec_dom_owner: None,
                }
            })
            .collect();
        // the level of a body that reaches what the interpreter does not compile, such as an
        // INSTANCE it does not expand, is SANY's, by which TLC tells what it computes at
        // startup; any other body shows its level
        let unevaluated = op_unevaluated(&ops);
        for (i, op) in ops.iter_mut().enumerate() {
            if unevaluated[i].is_some() {
                op.least_level = self.sany_level(i);
            }
        }
        let levels = crate::level::op_levels(&ops, LevelSemantics::TlcBound);
        // TLC refuses an INVARIANT by SANY's level of its definition (`OpDefNode.getLevel` in
        // `SpecProcessor.processConfigInvariants`), which reads only what the body uses
        let sany_levels = crate::level::op_levels(&ops, LevelSemantics::SanyLexical);
        let volatile = op_volatile(&ops);
        let effectful = op_effectful(&ops);
        let makes_strings = op_makes_strings(&ops);
        let read_vars = op_read_vars(&ops);
        let total_vars = self.var_names.len();
        let mut cache_plan: Vec<CachePlan> = vec![CachePlan::default(); ops.len()];
        let mut rec_dom_owners: Vec<Option<OpId>> = vec![None; ops.len()];
        let rec_fns: Vec<bool> = ops
            .iter()
            .enumerate()
            .map(|(i, op)| {
                if matches!(op.body.kind, ExprKind::FuncCons(..))
                    && let Some(&app_id) =
                        self.index
                            .get(&format!("{}{}", op.name, lower::FUNCTION_APP))
                    && (expr_calls_op(&ops[app_id.index()].body, app_id)
                        || expr_calls_op(&ops[app_id.index()].body, OpId::from_index(i)))
                {
                    if i < self.defs.len() && !copy_ids.contains(&(OpId::from_index(i))) {
                        rec_dom_owners[app_id.index()] = Some(OpId::from_index(i));
                    }
                    true
                } else {
                    false
                }
            })
            .collect();
        for (i, ((op, &l), &v)) in ops.iter_mut().zip(&levels).zip(&volatile).enumerate() {
            op.rec_fn = rec_fns[i];
            op.rec_dom_owner = rec_dom_owners[i];
            op.constant = l == Level::Constant;
            // a copy reading variables apart is never computed at startup, as TLC computes
            // the definition it copies; a recursive function definition (`OPCODE_rfs`) builds
            // a lazy `FcnLambdaValue` at startup in TLC, evaluating its domain once without
            // eagerly computing its entries
            let keepable = op.params.is_empty()
                && !v
                && i < self.defs.len()
                && !self.statement(i)
                && !copy_ids.contains(&OpId::from_index(i))
                && !java_clean_ids.contains(&OpId::from_index(i))
                && (self.copied[i] || !fresh.contains(&self.origins[i].0));
            op.startup = warpspec_sema::evaluation::Startup::of(l, keepable, op.rec_fn);
            // a substitution by a variable, or by a constant, costs less to read than to keep
            cache_plan[i].subst = !op.constant
                && op.params.is_empty()
                && i < self.defs.len()
                && !effectful[i]
                && !matches!(
                    op.body.kind,
                    ExprKind::Var(_)
                        | ExprKind::Primed(_)
                        | ExprKind::Fresh(_)
                        | ExprKind::Lit(_)
                        | ExprKind::Const(_)
                )
                && self.substitutions.contains(&op.name);
            // A pure state-level 0-arg set-building operator that depends only on a proper
            // subset of state variables (e.g. `totalOpOrder` depending only on `opQ`) can
            // safely memoize its last value by those variables' identities.
            if !cache_plan[i].subst
                && !op.constant
                && !op.rec_fn
                && op.params.is_empty()
                && i < self.defs.len()
                && !effectful[i]
                && !makes_strings[i]
                && l == Level::State
                && !read_vars[i].is_empty()
                && read_vars[i].len() < total_vars
                && matches!(
                    op.body.kind,
                    ExprKind::SetFilter(..)
                        | ExprKind::SetMap(..)
                        | ExprKind::FuncCons(..)
                        | ExprKind::Quant(..)
                )
            {
                cache_plan[i].state_memo = Some(read_vars[i].iter().copied().collect());
            }
        }
        for op in &mut ops {
            refuse_effectful_let_inst_subs(&mut op.body, &effectful);
        }
        let top = |a: &Ast| {
            let mut e = Resolver::new(&g).top(a);
            refuse_effectful_let_inst_subs(&mut e, &effectful);
            e
        };
        let level = |e: &Expr| crate::level::bound(&ops, e, &None);

        if cfg.specification.is_some() && (cfg.init.is_some() || cfg.next.is_some()) {
            return Err(config(
                "the cfg names SPECIFICATION and INIT or NEXT, where TLC takes one or the other",
            ));
        }
        if cfg.periodic.is_some() {
            return Err(unsupported("the cfg's _PERIODIC"));
        }
        let named = |what: &str, n: &cfg::Name| -> L<OpId> {
            match self.cfg_def(n.as_str()) {
                Some((id, d)) if d.params.is_empty() => Ok(id),
                None if self.proof => Err(unsupported(format!(
                    "the {what} {n} named in the cfg, which a standard module the interpreter skips may define"
                ))),
                _ => Err(config(format!(
                    "the {what} {n} named in the cfg is not defined in the spec"
                ))),
            }
        };
        let mut spec_checks = Vec::new();
        let mut init_sources = Vec::new();
        let mut fairness = Vec::new();
        let mut spec_init_names: Option<Vec<String>> = None;
        let mut spec_next_name: Option<String> = None;
        let mut spec_action = None;
        let (init, next) = match (&cfg.specification, &cfg.init, &cfg.next) {
            (Some(s), _, _) => {
                let (_, d) = self
                    .cfg_def(s.as_str())
                    .filter(|(_, d)| d.params.is_empty())
                    // TLC checks the cfg's other entries, such as an invariant's level,
                    // before it looks the specification up, in an order the interpreter does
                    // not follow
                    .ok_or_else(|| {
                        unsupported(format!(
                            "the SPECIFICATION {s} named in the cfg, which the spec does not define"
                        ))
                    })?;
                let (items, next, fair, spec_err) = self.spec_parts(&d.body)?;
                fairness = fair.into_iter().map(top).collect();
                let mut inits = Vec::new();
                let mut sources = Vec::new();
                for item in items {
                    match item {
                        SpecItem::Conjunct(a) => {
                            let c = self.spec_conjunct(a, &ops)?;
                            spec_checks.extend(c.checks);
                            if c.state {
                                sources.push(c.source.or_else(|| self.init_source(a)));
                                inits.push(a);
                            }
                        }
                        SpecItem::BoxSub(sub) => {
                            if self.subscript_cycles(sub)? {
                                spec_checks.push(SpecConstant::SubscriptCycle);
                            }
                        }
                    }
                }
                init_sources = sources
                    .into_iter()
                    .collect::<Option<Vec<_>>>()
                    .unwrap_or_default();
                spec_init_names = inits
                    .iter()
                    .map(|a| match a {
                        Ast::Ident(n) => Some(n.clone()),
                        _ => None,
                    })
                    .collect();
                spec_next_name = match next {
                    Some(Ast::Ident(n)) => Some(n.clone()),
                    _ => None,
                };
                if let Some(loc) = spec_err {
                    spec_checks.push(SpecConstant::CannotHandleFormula {
                        spec: s.name.clone(),
                        loc,
                    });
                }
                // TLC reports a missing initial predicate once it has checked the constant
                // conjuncts, so the check does
                // each conjunct compiled where it is written, which decides what an ENABLED in
                // it primes apart
                let init = match inits.len() {
                    0 => None,
                    1 => Some(top(inits[0])),
                    _ => Some(Expr::new(ExprKind::And(
                        inits.into_iter().map(top).collect(),
                    ))),
                };
                spec_action = next.cloned();
                let next_expr = match next {
                    Some(n) => top(n),
                    None => Expr::bool(false),
                };
                (init, next_expr)
            }
            (None, Some(i), Some(n)) => {
                let (init, next) = (named("INIT", i)?, named("NEXT", n)?);
                if let Some((_, d)) = self.def_named(i.as_str()) {
                    init_sources.extend(self.init_source(&d.body));
                }
                spec_init_names = Some(vec![i.name.clone()]);
                spec_next_name = Some(n.name.clone());
                // TLC refuses a constant INIT or NEXT, by SANY's level, which the compiled tree
                // cannot give where it holds a refusal; without variables both always are
                let constant = |n: &cfg::Name| !self.above_constant(&Ast::Ident(n.name.clone()));
                if constant(i) {
                    return Err(config(format!(
                        "The initial predicate {i} cannot be a constant."
                    )));
                }
                if constant(n) {
                    return Err(config(format!(
                        "The next state action {n} cannot be a constant."
                    )));
                }
                (
                    Some(Expr::new(ExprKind::Call(init, Vec::new()))),
                    Expr::new(ExprKind::Call(next, Vec::new())),
                )
            }
            (None, None, None) if self.var_names.is_empty() => {
                let listed = [
                    ("INVARIANT", !cfg.invariants.is_empty()),
                    ("PROPERTY", !cfg.properties.is_empty()),
                    ("CONSTRAINT", !cfg.constraints.is_empty()),
                    ("ACTION_CONSTRAINT", !cfg.action_constraints.is_empty()),
                    ("SYMMETRY", cfg.symmetry.is_some()),
                ];
                if let Some((what, _)) = listed.iter().find(|(_, set)| *set) {
                    return Err(config(format!(
                        "the cfg names {what} but neither SPECIFICATION nor INIT and NEXT"
                    )));
                }
                // with no variables and no behavior, TLC checks the ASSUMEs and finds no state
                (Some(Expr::bool(false)), Expr::bool(false))
            }
            _ => {
                return Err(config(
                    "the cfg names neither SPECIFICATION nor INIT and NEXT",
                ));
            }
        };
        // TLC finds no state for a spec with no variables, whatever its Init; one that might
        // print or set a register computing Init is left to the compiled tier. With no Init
        // TLC passes where the cfg lists no INVARIANT or PROPERTY and otherwise reads each by
        // its level, which the interpreter leaves to the compiled tier
        let fingerprint_source = spec_init_names.as_deref().and_then(|names| {
            let [name] = names else { return None };
            let (_, def) = self.def_named(name)?;
            let Ast::Bin("=", _, rhs) = &def.body else {
                return None;
            };
            match &**rhs {
                Ast::Ident(_) => Some(FingerprintSource::Constant),
                _ => self.locate(rhs).map(FingerprintSource::Expression),
            }
        });
        let cfg_has_init = cfg.specification.is_some() || cfg.init.is_some();
        let (init, next) = if self.var_names.is_empty() {
            if cfg_has_init
                && init.as_ref().is_some_and(|e| {
                    let fx = op_effects(&ops);
                    has_effects(e) || expr_reaches(e, &fx, is_effect_bi)
                })
            {
                return Err(unsupported(
                    "an Init with effects on a spec with no variables",
                ));
            }
            if init.is_none() && !(cfg.invariants.is_empty() && cfg.properties.is_empty()) {
                return Err(unsupported(
                    "an INVARIANT or PROPERTY of a SPECIFICATION with no initial predicate and \
                     no variables",
                ));
            }
            (Some(Expr::bool(false)), Expr::bool(false))
        } else {
            (init, next)
        };

        let mut invariants = Vec::new();
        // TLC checks no level of a CONSTRAINT or VIEW before it evaluates one, so its bound
        // refuses what might read a prime
        let state_level = |what: &str, n: &cfg::Name, levels: &[Level]| -> L<Expr> {
            let id = named(what, n)?;
            if levels[id.index()] > Level::State {
                return Err(unsupported(format!(
                    "the {what} {n}, which is not a state predicate"
                )));
            }
            Ok(Expr::new(ExprKind::Call(id, Vec::new())))
        };
        // a declared constant or a definition the cfg gives a value may name an INVARIANT or
        // PROPERTY: the value outranks the definition, and TLC checks nothing for TRUE and
        // stops on any other value as it reads the cfg
        let valued = |what: &str, n: &cfg::Name| -> L<bool> {
            let named = self.modules.iter().any(|m| m.constants.contains(&n.name))
                || (self.index.contains_key(&n.name) && !self.hidden.contains(&n.name));
            match self.consts.get(&n.name) {
                Some(Value::Bool(true)) if named => Ok(true),
                Some(v) if named => {
                    let mut shown = String::new();
                    v.write_tla(&mut shown);
                    Err(config(format!("The {what} of {n} is equal to {shown}")))
                }
                _ => Ok(false),
            }
        };
        // TLC computes a constant definition at startup and checks the value it got as it
        // reads the cfg; one whose computation fails stays a predicate checked per state, as
        // does a constant the cfg replaces by a definition. A body that is a bare numeral or
        // string is no operator application to SANY, so TLC never computes it at startup and
        // evaluates it on each state instead (TLC 2026.11.28: `Inv == 1` exits 75 on the first
        // state, and `Inv == 1 + 1` exits 151); `FALSE` is an application, so TLC computes it
        let literal = |id: OpId| {
            matches!(
                ops[id.index()].body.kind,
                ExprKind::Lit(Literal::Int(_) | Literal::Str(_))
            )
        };
        let startup_check = |kind: CheckKind, n: &cfg::Name, id: OpId| {
            let at_startup = ops[id.index()].startup.keeps_value() && !literal(id);
            (at_startup && !self.replace.contains_key(&n.name)).then(|| ConstantCheck {
                kind,
                name: n.name.clone(),
                target: ConstantTarget::Op(id),
            })
        };
        let mut constant_checks = Vec::new();
        for n in &cfg.invariants {
            if valued("invariant", n)? {
                continue;
            }
            let e = state_level("INVARIANT", n, &sany_levels)?;
            if let ExprKind::Call(id, _) = e.kind {
                constant_checks.extend(startup_check(CheckKind::Invariant, n, id));
            }
            invariants.push((n.name.clone(), e));
        }
        // a declared constant or a definition the cfg gives a value may name a PROPERTY,
        // CONSTRAINT or ACTION_CONSTRAINT too; its refusal is deferred to `processConfig`
        // order: a PROPERTY's after the SPECIFICATION's constant conjuncts, a CONSTRAINT's
        // after the initial-predicate check, all before the ASSUMEs
        let valued_check = |kind: CheckKind, n: &cfg::Name| -> Option<Option<ConstantCheck>> {
            let is_named = self.modules.iter().any(|m| m.constants.contains(&n.name))
                || (self.index.contains_key(&n.name) && !self.hidden.contains(&n.name));
            match self.consts.get(&n.name) {
                Some(Value::Bool(true)) if is_named => Some(None),
                Some(v) if is_named => {
                    let mut shown = String::new();
                    v.write_tla(&mut shown);
                    Some(Some(ConstantCheck {
                        kind,
                        name: n.name.clone(),
                        target: ConstantTarget::Valued(shown),
                    }))
                }
                _ => None,
            }
        };
        let mut notes = Vec::new();
        let mut unchecked = Vec::new();
        let mut prop_parts = Vec::new();
        let mut opaque_asts: Vec<(&Ast, usize)> = Vec::new();
        for n in &cfg.properties {
            if let Some(check) = valued_check(CheckKind::Property, n) {
                constant_checks.extend(check);
                continue;
            }
            // TLC finds a PROPERTY undefined only once it has read the SPECIFICATION
            let Some((id, d)) = self
                .cfg_def(n.as_str())
                .filter(|(_, d)| d.params.is_empty())
            else {
                if self.proof {
                    return Err(unsupported(format!(
                        "the PROPERTY {n} named in the cfg, which a standard module the interpreter skips may define"
                    )));
                }
                constant_checks.push(ConstantCheck {
                    kind: CheckKind::Property,
                    name: n.name.clone(),
                    target: ConstantTarget::Undefined,
                });
                continue;
            };
            constant_checks.extend(startup_check(CheckKind::Property, n, id));
            let liveness = || {
                unsupported(format!(
                    "the PROPERTY {n}, which conjoins more than []P, [][A]_v and state predicates"
                ))
            };
            let mut parts = Vec::new();
            self.safety_parts(n.as_str(), &d.body, true, &mut parts, 0)?;
            // TLC computes a constant conjunct of a PROPERTY as it builds the tableau, drops
            // it where TRUE and refuses the spec where it is anything else, rather than check
            // it on the initial states
            if parts.len() > 1
                && parts
                    .iter()
                    .any(|p| matches!(p, Part::Init(_, a) if level(&top(a)) == Level::Constant))
            {
                return Err(unsupported(format!(
                    "the PROPERTY {n}, which conjoins a constant TLC computes building its tableau"
                )));
            }
            let has_opaque = parts.iter().any(|p| matches!(p, Part::Opaque { .. }));
            if opts.skip_liveness && !has_opaque {
                // only []P stays checked, as an invariant; initial, action and temporal
                // conjuncts are left to a check with liveness on, as the compiled tier does
                if parts.iter().any(|p| !matches!(p, Part::Always(..))) {
                    unchecked.push(n.name.clone());
                }
                parts.retain(|p| matches!(p, Part::Always(..)));
                if parts.is_empty() {
                    continue;
                }
            }
            let (mut n_always, mut n_inits, mut n_actions, mut n_temporal) = (0, 0, 0, 0);
            for part in parts {
                match part {
                    Part::Always(name, p) => {
                        let e = top(p);
                        if level(&e) > Level::State {
                            return Err(liveness());
                        }
                        prop_parts.push(PropPart::Always { name, expr: e });
                        n_always += 1;
                    }
                    Part::Init(name, p) => {
                        let e = top(p);
                        if level(&e) > Level::State {
                            return Err(liveness());
                        }
                        prop_parts.push(PropPart::Init {
                            property: n.name.clone(),
                            name,
                            expr: e,
                        });
                        n_inits += 1;
                    }
                    Part::Action(name, a) => {
                        let e = top(a);
                        if level(&e) > Level::Action {
                            return Err(liveness());
                        }
                        prop_parts.push(PropPart::Action { name, expr: e });
                        n_actions += 1;
                    }
                    Part::Live(a) => {
                        prop_parts.push(PropPart::Live {
                            property: n.name.clone(),
                            expr: top(a),
                        });
                        n_temporal += 1;
                    }
                    Part::Opaque { name, whole, ast } => {
                        let expr = Box::new(top(ast));
                        opaque_asts.push((ast, prop_parts.len()));
                        prop_parts.push(PropPart::Opaque {
                            property: n.name.clone(),
                            name,
                            whole,
                            expr,
                        });
                        n_temporal += 1;
                    }
                }
            }
            if !has_opaque {
                let mut how = Vec::new();
                if n_always > 0 {
                    how.push("[]P checked as an invariant");
                }
                if n_inits > 0 {
                    how.push("state predicate checked on the initial states");
                }
                if n_actions > 0 {
                    how.push("[][A]_v checked on every step");
                }
                if n_temporal > 0 {
                    how.push("temporal formula checked over the state graph");
                }
                notes.push(format!("PROPERTY {n}: {}", how.join(", ")));
            }
        }
        if !unchecked.is_empty() {
            notes.push(format!(
                "SAFETY ONLY: PROPERTY {} not checked (--skip-liveness)",
                unchecked.join(", ")
            ));
        }
        let mut constraints = Vec::new();
        for n in &cfg.constraints {
            if let Some(check) = valued_check(CheckKind::Constraint, n) {
                constant_checks.extend(check);
                continue;
            }
            let e = state_level("CONSTRAINT", n, &levels)?;
            if let ExprKind::Call(id, _) = e.kind {
                constant_checks.extend(startup_check(CheckKind::Constraint, n, id));
            }
            constraints.push(e);
        }
        let mut action_constraints = Vec::new();
        for n in &cfg.action_constraints {
            if let Some(check) = valued_check(CheckKind::ActionConstraint, n) {
                constant_checks.extend(check);
                continue;
            }
            let id = named("ACTION_CONSTRAINT", n)?;
            if levels[id.index()] > Level::Action {
                return Err(unsupported(format!("the ACTION_CONSTRAINT {n}")));
            }
            constant_checks.extend(startup_check(CheckKind::ActionConstraint, n, id));
            action_constraints.push(Expr::new(ExprKind::Call(id, Vec::new())));
        }
        let user_constraints = constraints.len();
        let user_action_constraints = action_constraints.len();
        let possible_checks =
            self.possible(cfg, &levels, &mut constraints, &mut action_constraints)?;
        let view = cfg
            .view
            .as_ref()
            .map(|n| state_level("VIEW", n, &levels))
            .transpose()?;
        let (view_reads_var, view_uses_ctx, view_state_level) = match &view {
            Some(v) => {
                let mut reads = vec![false; self.var_names.len()];
                let mut ctx = false;
                let mut state_level = false;
                let mut seen_ops = vec![false; ops.len()];
                fn walk_view(
                    e: &Expr,
                    ops: &[OpDef],
                    seen_ops: &mut [bool],
                    reads: &mut [bool],
                    ctx: &mut bool,
                    state_level: &mut bool,
                ) {
                    match &e.kind {
                        ExprKind::Var(i) | ExprKind::Primed(i) => {
                            if let Some(slot) = reads.get_mut(i.index()) {
                                *slot = true;
                            }
                        }
                        ExprKind::Prime(_) | ExprKind::Unchanged(_) | ExprKind::Enabled(_) => {
                            reads.fill(true);
                            *ctx = true;
                        }
                        ExprKind::Call(id, _) | ExprKind::OpRef(id) => {
                            let idx = id.index();
                            if !seen_ops[idx] {
                                seen_ops[idx] = true;
                                walk_view(&ops[idx].body, ops, seen_ops, reads, ctx, state_level);
                            }
                        }
                        ExprKind::Builtin(bi, _) => match bi {
                            BuiltinId::TlcGet | BuiltinId::TlcSet => {
                                *ctx = true;
                                *state_level = true;
                            }
                            BuiltinId::Print
                            | BuiltinId::PrintT
                            | BuiltinId::RandomElement
                            | BuiltinId::JavaTime
                            | BuiltinId::DotDiGraph => *ctx = true,
                            BuiltinId::Java(JavaNative::Trace) => {
                                *ctx = true;
                                *state_level = true;
                            }
                            BuiltinId::Java(j)
                                if matches!(j, JavaNative::TlcFp) || !j.id().pure() =>
                            {
                                *ctx = true;
                            }
                            _ => {}
                        },
                        _ => {}
                    }
                    e.each_child(&mut |c| walk_view(c, ops, seen_ops, reads, ctx, state_level));
                }
                walk_view(
                    v,
                    &ops,
                    &mut seen_ops,
                    &mut reads,
                    &mut ctx,
                    &mut state_level,
                );
                (reads, ctx, state_level)
            }
            None => (Vec::new(), false, false),
        };
        // TLC computes a constant VIEW at startup and refuses it where it normalizes, and
        // keeps it as an expression where it does not, which the interpreter does not follow;
        // a bare numeral or string it never computes, so that VIEW is the same on every state;
        // TLCGet, TLCSet, TLCGetAndSet, and TLCExt!Trace are not constant views in TLC,
        // whereas constant-level builtins like PrintT still are.
        if let (Some(n), Some(e)) = (&cfg.view, &view)
            && level(e) == Level::Constant
            && !view_state_level
            && !matches!(&e.kind, ExprKind::Call(id, _) if literal(*id))
        {
            return Err(unsupported(format!("the VIEW {n}, a constant")));
        }
        let symmetry = cfg
            .symmetry
            .as_ref()
            .map(|n| {
                let id = named("SYMMETRY", n)?;
                if levels[id.index()] > Level::Constant {
                    return Err(unsupported(format!(
                        "the SYMMETRY {n}, which is not constant"
                    )));
                }
                Ok(Expr::new(ExprKind::Call(id, Vec::new())))
            })
            .transpose()?;
        // TLC validates `_RL_REWARD` as a 0-arity operator at startup (`SpecProcessor.processRLReward`)
        // and evaluates it only in its RL simulation worker
        if let Some(n) = &cfg.rl_reward {
            let _ = named("rlreward", n)?;
        }
        // TLC does not reject an undefined or constant ALIAS when reading the cfg: if no
        // counterexample trace is printed the check passes, and when a trace is printed TLC
        // reports the alias error in `_ALIASEvalError` on each state (handled by the ALIAS pass).
        let cfg_op = |n: &cfg::Name| CfgOp {
            name: n.as_str().to_string(),
            target: self.cfg_target(n.as_str()),
        };
        let alias = cfg.alias.as_ref().map(cfg_op);
        let postconditions: Vec<CfgOp> = cfg.postconditions.iter().map(cfg_op).collect();
        let postcondition_locations = postconditions
            .iter()
            .map(|c| {
                let (m, n) = self.origins.get(c.op()?.index())?;
                lower::body_location(self.parsed.get(m)?, n)
            })
            .collect();
        // the definitions TLC's finalizers evaluate, which reach whatever they call
        let finalizer_roots: Vec<OpId> = alias
            .iter()
            .chain(&postconditions)
            .filter_map(CfgOp::op)
            .chain(possible_checks.as_ref().map(|p| p.check))
            .collect();
        if init.as_ref().is_some_and(|i| level(i) > Level::State) {
            return Err(unsupported(
                "an initial predicate that is not a state predicate",
            ));
        }
        // TLC does not reject a temporal-level NEXT at config load time (`SpecProcessor.processConfigInitAndNext`):
        // if Init yields no states or Next short-circuits before evaluating a temporal operator, TLC succeeds;
        // otherwise reaching `ExprKind::Temporal` at runtime raises `EC.TLC_ENCOUNTERED_FORMULA_IN_PREDICATE` (exit 75).

        let mut assumes = Vec::new();
        for m in self.modules {
            // TLC's `Tool.checkAssumptions()` skips `AXIOM` statements (`!isAxiom[i]`).
            for a in m.assumes.iter().filter(|a| !a.is_axiom) {
                assumes.push((format!("{} of module {}", a.range, m.name), top(&a.expr)));
            }
        }
        // TLC computes a definition the cfg substitutes for a constant before its checker
        // exists, refusing the cfg where it reads the state or a register, or fails, whether
        // the spec uses the constant or not; the interpreter computes the constant ones and
        // leaves the rest to the compiled pipeline, which follows TLC there
        for c in &copies {
            if levels[c.copy.index()] > Level::Constant || volatile[c.copy.index()] {
                return Err(unsupported(format!(
                    "the cfg substitutes {}, which reads the state or TLC's registers, for the constant {}, which TLC computes before its checker exists",
                    c.by, c.constant
                )));
            }
        }
        let startup = self.startup(
            &orig_index,
            &ops,
            &copies,
            &overrides,
            &assumes,
            opts.seed.is_some(),
        )?;
        // TLC keeps the value of a definition reaching an effect only from the step of startup
        // that computes it, so one startup never computes is computed at each use instead of
        // holding the value its first use after startup gives
        let effects = op_effects(&ops);
        for (id, op) in ops.iter_mut().enumerate() {
            if op.startup.keeps_value() && effects[id] && !startup.eager[id] {
                op.startup = warpspec_sema::evaluation::Startup::PerUse;
            }
        }
        // TLC computes a cfg substitution's definition once for it, then each definition
        // of each module in its own order, so a write happens once more, or in another
        // order, than the root module's order tier 0 follows
        let writes = ops_reaching(
            &ops,
            |bi| matches!(bi, BuiltinId::Java(j) if j.id().changes_files()),
        );
        if let Some(root) = self.modules.last() {
            for step in &startup.steps {
                let id = match &step.kind {
                    StartupKind::Define(id, _) | StartupKind::Substitute { op: id, .. } => *id,
                };
                let (om, on) = &self.origins[id.index()];
                if writes[id.index()] && *om != root.name {
                    return Err(unsupported(format!(
                        "{om}!{on}, a definition of another module than the root that writes a file at startup, which TLC computes in an order the interpreter does not reproduce"
                    )));
                }
            }
        }
        for (name, by) in &self.replace {
            if self.index.get(by).is_some_and(|&id| writes[id.index()]) {
                return Err(unsupported(format!(
                    "the cfg's {name} <- {by}, where {by} writes a file, which TLC does once for the substitution and again for the definition"
                )));
            }
        }
        if let Some(n) = &cfg.symmetry
            && self
                .index
                .get(&n.name)
                .is_some_and(|&id| writes[id.index()])
        {
            return Err(unsupported(format!(
                "the SYMMETRY {}, which writes a file, and which TLC computes again for the symmetry after startup",
                n.name
            )));
        }
        let mut model_values = HashSet::new();
        let mut model_order = Vec::new();
        for c in &cfg.constants {
            match c {
                Constant::Value { value, .. } => {
                    model_names(value, &mut model_values, &mut model_order);
                }
                Constant::Point { args, value, .. } => {
                    args.iter()
                        .for_each(|a| model_names(a, &mut model_values, &mut model_order));
                    model_names(value, &mut model_values, &mut model_order);
                }
                Constant::Replace { .. } => {}
            }
        }

        // every string the program states is named by now, and interned in the order TLC's
        // parser met it
        let names = self.names.recorded();
        let atoms: Vec<Atom> = names.texts().map(|t| self.interner.atom(t)).collect();
        let record_order = {
            let mut all: Vec<&Expr> = ops
                .iter()
                .zip(&self.origins)
                .filter(|(_, (om, on))| !MERGED_LITERALS.contains(&(om.as_str(), on.as_str())))
                .map(|(op, _)| &op.body)
                .collect();
            all.extend(init.iter().chain([&next]));
            for list in [&invariants, &assumes] {
                all.extend(list.iter().map(|(_, e)| e));
            }
            all.extend(prop_parts.iter().map(PropPart::expr));
            all.extend(constraints.iter().chain(&action_constraints));
            all.extend(view.iter().chain(&symmetry));
            record_order(&all, &self.interner, &atoms, &const_table)
        };
        let conjuncts = crate::early::conjuncts(&ops, &constraints);
        // each appended `_Track` call is a single unsplit conjunct
        let user_conjuncts = conjuncts.len() - (constraints.len() - user_constraints);
        let spec_info = SpecInfo {
            inits: spec_init_names.and_then(|ns| {
                ns.iter()
                    .map(|n| self.def_spec_entry(n))
                    .collect::<Option<Vec<_>>>()
            }),
            actions: spec_next_name.and_then(|n| {
                let eff = self.replace.get(&n).map_or(n.as_str(), String::as_str);
                let &id = self.index.get(eff)?;
                let body = &self.defs[id.index()].body;
                // Only report a single unsplit action for built-in forms where `Tool.getActions`
                // emits one `Action(this, next, con, opDefNode)` without unwrapping (`Label`,
                // `Let`, `SubstIn`, user-defined op calls) or splitting (`\/`, `\E`).
                let unsplit = matches!(
                    body,
                    Ast::And(_)
                        | Ast::Unchanged(_)
                        | Ast::Not(_)
                        | Ast::If(..)
                        | Ast::Case(..)
                        | Ast::Quant(true, ..)
                        | Ast::BoxAction(..)
                        | Ast::Bool(_)
                        | Ast::Bin(
                            "=" | "#" | "\\in" | "\\notin" | "\\subseteq" | "=>" | "<=>" | "\\cdot",
                            _,
                            _
                        )
                );
                if !unsplit {
                    return None;
                }
                self.def_spec_entry(eff).map(|e| vec![e])
            }),
            temporals: fairness.is_empty().then_some(Vec::new()),
            // Non-empty invariants/constraints may be dropped by TLC when constant-TRUE, and
            // constraint records use the full OpDefNode location rather than the body range,
            // so refuse non-empty queries rather than diverge from TLC.
            invariants: (cfg.invariants.is_empty()
                && !prop_parts
                    .iter()
                    .any(|p| matches!(p, PropPart::Always { .. } | PropPart::Opaque { .. })))
            .then_some(Vec::new()),
            impliedinits: (!prop_parts
                .iter()
                .any(|p| matches!(p, PropPart::Init { .. } | PropPart::Opaque { .. })))
            .then_some(Vec::new()),
            impliedactions: (!prop_parts
                .iter()
                .any(|p| matches!(p, PropPart::Action { .. } | PropPart::Opaque { .. })))
            .then_some(Vec::new()),
            impliedtemporals: (!prop_parts
                .iter()
                .any(|p| matches!(p, PropPart::Live { .. } | PropPart::Opaque { .. })))
            .then_some(Vec::new()),
            variables: self.var_names.is_empty().then_some(Vec::new()),
            actionconstraints: action_constraints.is_empty().then_some(Vec::new()),
            constraints: constraints.is_empty().then_some(Vec::new()),
        };

        let mut prop_locs = HashMap::new();
        let mut prop_call_names = HashMap::new();
        if !opaque_asts.is_empty() {
            for (d, op) in self.defs.iter().zip(&ops) {
                self.record_prop_meta(&d.body, &op.body, &mut prop_locs, &mut prop_call_names);
            }
            for (ast, idx) in opaque_asts {
                if let PropPart::Opaque { expr, .. } = &prop_parts[idx] {
                    self.record_prop_meta(ast, expr, &mut prop_locs, &mut prop_call_names);
                }
            }
        }

        let action_source = crate::action::split::Source {
            defs: self.defs,
            spec: spec_action,
            declared: self
                .modules
                .iter()
                .flat_map(|m| m.constants.iter().cloned())
                .collect(),
            substituted: self.substituted_copies,
            origins: self
                .modules
                .iter()
                .flat_map(|m| {
                    m.origins
                        .iter()
                        .map(|(n, (_, original))| (n.clone(), original.clone()))
                })
                .collect(),
            replacements: cfg
                .constants
                .iter()
                .filter_map(|c| match c {
                    Constant::Replace { name, by, .. } => {
                        Some((name.name.clone(), by.name.clone()))
                    }
                    _ => None,
                })
                .collect(),
        };
        let Loader {
            interner,
            var_names,
            ..
        } = self;
        // the compiled tier's liveness pass checks initial-state and [][A]_v PROPERTIES on its
        // own graph and takes no --slots, so a bound on the plain table does not stop those runs
        let runtime = ops.iter().any(|op| calls_runtime(&op.body))
            || init.iter().chain([&next]).any(calls_runtime)
            || invariants.iter().any(|(_, e)| calls_runtime(e))
            || prop_parts
                .iter()
                .filter(|p| matches!(p, PropPart::Always { .. } | PropPart::Opaque { .. }))
                .any(|p| calls_runtime(p.expr()))
            || constraints
                .iter()
                .chain(&action_constraints)
                .any(calls_runtime);
        // the check runs the cfg's ALIAS, `_POSSIBLE` checks and POSTCONDITIONs itself, in
        // TLC's order, where its caller leaves them to it and its search stops at its first
        // failure; a name that defines nothing is still TLC's to look up, as it uses it
        let named = alias.is_some() || !postconditions.is_empty() || possible_checks.is_some();
        let finalizes = named
            && match mode {
                LoadMode::Finalized if opts.continue_search => {
                    return Err(unsupported(
                        "an ALIAS or POSTCONDITION after a search that continues past its failures",
                    ));
                }
                LoadMode::Finalized => true,
                LoadMode::Bfs => {
                    !opts.continue_search && opts.finalizers == FinalizerOwner::Interpreter
                }
                LoadMode::Simulate { .. } | LoadMode::Conform => false,
            };
        let observe_counterexample = {
            let visible = |bi: &BuiltinId| {
                matches!(bi, BuiltinId::Print | BuiltinId::PrintT)
                    || matches!(bi, BuiltinId::Java(j) if !j.id().pure())
            };
            let hit = ops_reaching(&ops, visible);
            let observed = |e: &Expr| expr_reaches(e, &hit, visible);
            let walk = init.iter().chain([&next]).chain(&view).any(observed);
            // the worker evaluates the ALIAS on its counterexample even with no POSTCONDITION
            let finalizer = finalizes || (mode != LoadMode::Finalized && opts.counterexample);
            warpspec_abi::trace_recovery::WorkerObservers::from_sources(finalizer, walk)
        };
        let live_runtime = {
            let leaf = |bi: &BuiltinId| {
                matches!(
                    bi,
                    BuiltinId::TlcGet
                        | BuiltinId::TlcSet
                        | BuiltinId::RandomElement
                        | BuiltinId::Print
                        | BuiltinId::PrintT
                        | BuiltinId::JavaTime
                ) || matches!(bi, BuiltinId::Java(j) if !j.id().pure())
            };
            let hit = ops_reaching(&ops, leaf);
            init.iter()
                .chain([&next])
                .chain(&view)
                .chain(&fairness)
                .chain(
                    prop_parts
                        .iter()
                        .filter(|p| matches!(p, PropPart::Live { .. } | PropPart::Opaque { .. }))
                        .map(PropPart::expr),
                )
                .any(|e| expr_reaches(e, &hit, leaf))
        };
        let uses_trace = {
            let leaf = |bi: &BuiltinId| matches!(bi, BuiltinId::Java(JavaNative::Trace));
            let hit = ops_reaching(&ops, leaf);
            init.iter()
                .chain([&next])
                .chain(invariants.iter().map(|(_, e)| e))
                .chain(prop_parts.iter().map(PropPart::expr))
                .chain(&constraints)
                .chain(&action_constraints)
                .chain(&view)
                .chain(&fairness)
                .any(|e| expr_reaches(e, &hit, leaf))
        };
        let uses_pick_successor = {
            let leaf = |bi: &BuiltinId| matches!(bi, BuiltinId::Java(JavaNative::PickSuccessor));
            let hit = ops_reaching(&ops, leaf);
            init.iter()
                .chain([&next])
                .chain(invariants.iter().map(|(_, e)| e))
                .chain(prop_parts.iter().map(PropPart::expr))
                .chain(&constraints)
                .chain(&action_constraints)
                .chain(&view)
                .chain(&fairness)
                .any(|e| expr_reaches(e, &hit, leaf))
                // the ALIAS and POSTCONDITIONs read the fingerprint set the search left
                || finalizer_roots.iter().any(|op| hit[op.index()])
        };
        let uses_random_search = {
            let leaf = |bi: &BuiltinId| {
                matches!(
                    bi,
                    BuiltinId::Java(
                        JavaNative::RandomSubset
                            | JavaNative::RandomSetOfSubsets
                            | JavaNative::RandomSubsetSet
                    )
                )
            };
            let hit = ops_reaching(&ops, leaf);
            expr_reaches(&next, &hit, leaf)
        };
        let on_full = match runtime || view.is_some() || symmetry.is_some() {
            true => OnFull::Stop,
            false => OnFull::EndOfLevel,
        };
        let slots = opts.slots.map(|max| SlotBound { max, on_full });
        let interned_at_load = interner.ranked();
        let frozen = FrozenProgram {
            cache_plan,
            action_source,
            record_order,
            fp: opts.fp,
            seed: opts.seed,
            simulation_seed: match mode {
                LoadMode::Simulate { seed } => seed,
                LoadMode::Bfs | LoadMode::Finalized | LoadMode::Conform => None,
            },
            workers: opts.workers,
            model_values,
            model_order,
            uses_trace,
            uses_random_search,
            spec_info,
            view_reads_var,
            view_uses_ctx,
            uses_pick_successor,
            interned_at_load,
            hir: ResolvedProgram {
                vars: var_names,
                fresh: fresh_names,
                ops: Ops::new(ops),
                consts: const_names,
                names,
            },
            plan: CheckPlan {
                init,
                next,
                invariants,
                constraints,
                action_constraints,
                view,
                symmetry,
                fairness,
                assumes,
                startup,
                alias,
                postconditions,
            },
            init_sources,
            fingerprint_source,
            spec_checks,
            constant_checks,
            prop_parts,
            prop_locs,
            postcondition_locations,
            possible_checks,
            prop_call_names,
            skip_liveness: opts.skip_liveness,
            conjuncts,
            user_conjuncts,
            user_action_constraints,
            possible: !cfg.possible.is_empty(),
            replay_trace: cfg.alias.is_some()
                || !cfg.postconditions.is_empty()
                || !cfg.possible.is_empty(),
            live_runtime,
            symmetry_liveness: opts.symmetry_liveness,
            check_deadlock: cfg.check_deadlock() && !opts.no_deadlock,
            slots,
            after_assigned: opts.after_assigned,
            max_set_size: opts.max_set_size,
            observe_counterexample,
            finalizes,
            coverage: opts.coverage,
            dump: opts.dump.clone(),
            continue_search: opts.continue_search,
            simulate_mode: opts.simulate_mode,
            jvm: opts.jvm.clone(),
            notes,
        };
        let caches = frozen.cache_plan.iter().map(OpCache::of).collect();
        Ok(Program {
            frozen: Arc::new(frozen),
            interner,
            atoms,
            caches,
            consts: const_table,
        })
    }

    fn init_source(&self, a: &Ast) -> Option<InitSource> {
        self.init_node(a, true)
    }

    fn init_node(&self, a: &Ast, resolve: bool) -> Option<InitSource> {
        let text = match a {
            Ast::Num(n) => n.to_string(),
            _ => self.locate(a)?,
        };
        let target = match a {
            Ast::Ident(n) if resolve => &self.def_named(n)?.1.body,
            _ => a,
        };
        let position = |target: &Ast| {
            let (module, r) = self
                .defs
                .iter()
                .zip(&self.origins)
                .find_map(|(d, (m, n))| {
                    let path = lower::ast_path(&d.body, target)?;
                    Some((m, lower::expr_range(self.parsed.get(m)?, n, &path)?))
                })?;
            let stack = format!(
                "Line {}, column {} to line {}, column {} in {module}",
                r.begin_line, r.begin_col, r.end_line, r.end_col
            );
            Some(stack)
        };
        let parts = match target {
            Ast::And(xs) | Ast::Or(xs) => xs.iter().map(|x| self.init_node(x, false)).collect(),
            Ast::Quant(_, _, body) => vec![self.init_node(body, false)],
            _ => Vec::new(),
        };
        Some(InitSource {
            text,
            position: position(target)?,
            parts,
            literal: matches!(a, Ast::Num(_) | Ast::Str(_)),
        })
    }

    /// Source location metadata for operator definition `name` in `TLCGet("spec")`.
    fn def_spec_entry(&self, name: &str) -> Option<SpecEntry> {
        let eff = self.replace.get(name).map_or(name, String::as_str);
        if eff.contains('!') {
            return None;
        }
        let &id = self.index.get(eff)?;
        let home = self.homes[id.index()]?;
        let m = &self.modules[home];
        if m.origins.contains_key(eff) {
            return None;
        }
        let range = m.body_ranges.get(eff)?;
        Some(SpecEntry {
            name: eff.to_string(),
            loc: SpecLoc {
                module: m.name.clone(),
                begin_line: range.begin_line,
                begin_col: range.begin_col,
                end_line: range.end_line,
                end_col: range.end_col,
            },
        })
    }

    /// The cfg's `_POSSIBLE` predicates as TLC's `SpecProcessor.processConfigPossible` adds
    /// them: each P, an operator without parameters below temporal level, becomes
    /// `_Track(P, "P")` of TLC's `_Possible` module, which counts where P held in the named
    /// register `"s:_possible"`, appended to the CONSTRAINTs when P is at most a state
    /// predicate and to the ACTION_CONSTRAINTs otherwise, so it is evaluated where those are,
    /// and `_CheckName("P")` is checked once the search ended
    fn possible(
        &self,
        cfg: &Config,
        levels: &[Level],
        constraints: &mut Vec<Expr>,
        action_constraints: &mut Vec<Expr>,
    ) -> L<Option<PossibleChecks>> {
        if cfg.possible.is_empty() {
            return Ok(None);
        }
        // the loader loads `_Possible` beside the root module whenever the cfg names a
        // predicate, so its exported operators must belong to `_Possible` alone; otherwise
        // TLC's generated module extending both fails semantic analysis
        for name in POSSIBLE_EXPORTS {
            match self.def_named(name) {
                Some((id, _)) if self.origins[id.index()].0 == POSSIBLE_MODULE => {}
                _ => {
                    return Err(unsupported(format!(
                        "the cfg's _POSSIBLE beside a definition of {name} in the spec"
                    )));
                }
            }
        }
        let track = self
            .def_named(POSSIBLE_TRACK)
            .expect("checked in POSSIBLE_EXPORTS")
            .0;
        let check = self
            .def_named(POSSIBLE_CHECK)
            .expect("checked in POSSIBLE_EXPORTS")
            .0;
        let mut preds = Vec::with_capacity(cfg.possible.len());
        let root_locals: HashSet<&str> = self
            .modules
            .iter()
            .rev()
            .find(|m| m.name != POSSIBLE_MODULE)
            .and_then(|m| self.parsed.get(&m.name))
            .map(|m| {
                m.units
                    .iter()
                    .filter_map(|u| match u {
                        warpspec_syntax::ast::Unit::Def(d) if d.local => Some(&*d.name.name),
                        _ => None,
                    })
                    .collect()
            })
            .unwrap_or_default();
        for (i, n) in cfg.possible.iter().enumerate() {
            if cfg.possible[..i].iter().any(|p| p.name == n.name) {
                return Err(Stop::Spec(format!(
                    "{}: _POSSIBLE names {n} twice",
                    warpspec_syntax::cfg::POSSIBLE_ANALYSIS_FAILED
                )));
            }
            if root_locals.contains(n.as_str()) {
                return Err(Stop::Spec(format!(
                    "{}: _POSSIBLE names {n}, which the root module defines LOCAL",
                    warpspec_syntax::cfg::POSSIBLE_ANALYSIS_FAILED
                )));
            }
            // TLC replaces a constant, and a definition it computes at startup, by its value,
            // which it then refuses; a definition whose computation fails stays one
            if self.consts.contains_key(&n.name) {
                return Err(config(format!("The possible {n} cannot be a constant.")));
            }
            let Some((id, d)) = self.cfg_def(n.as_str()) else {
                if self.modules.iter().any(|m| m.constants.contains(&n.name)) {
                    return Err(config(format!("The possible {n} cannot be a constant.")));
                }
                if self.proof {
                    return Err(unsupported(format!(
                        "the _POSSIBLE {n} named in the cfg, which a standard module the interpreter skips may define"
                    )));
                }
                return Err(config(format!(
                    "The possible {n} specified in the configuration file\nis not defined in the specification."
                )));
            };
            if !d.params.is_empty() {
                return Err(config(format!(
                    "TLC requires possible not to take any argument, but one was given: {n}"
                )));
            }
            let pred = Expr::new(ExprKind::Call(id, Vec::new()));
            let literal = self.names.name(&self.interner, &n.name);
            let name = || Expr::new(ExprKind::Lit(Literal::Str(literal)));
            let tracked = Expr::new(ExprKind::Call(track, vec![pred, name()]));
            match levels[id.index()] {
                Level::Constant => {
                    return Err(unsupported(format!(
                        "the _POSSIBLE {n}, a constant TLC refuses once it computed it at startup, or tracks on each state when that fails"
                    )));
                }
                Level::State => constraints.push(tracked),
                Level::Action => action_constraints.push(tracked),
                Level::Temporal => {
                    return Err(config(format!(
                        "The possible of {n} is equal to a temporal formula; only state- and action-level predicates are supported"
                    )));
                }
            }
            let at = self
                .origins
                .get(id.index())
                .and_then(|(m, d)| lower::body_location(self.parsed.get(m)?, d));
            preds.push(PossibleCheck {
                name: n.as_str().to_string(),
                literal: name(),
                at,
            });
        }
        Ok(Some(PossibleChecks { check, preds }))
    }

    /// The ordered items (initial predicates and `[][Next]_v`), the next-state action, and the
    /// fairness conjuncts of a SPECIFICATION `Init /\ [][Next]_v /\ fairness`, through
    /// definitions without parameters
    fn spec_parts<'b>(&'b self, body: &'b Ast) -> L<SpecParts<'b>> {
        let mut parts = (Vec::new(), None, Vec::new());
        let mut spec_err = None;
        self.walk_spec(body, &mut parts, &mut spec_err, 0)?;
        let (items, next, fair) = parts;
        if spec_err.is_none() && next.is_none() {
            return Err(unsupported("a SPECIFICATION with no [][Next]_vars"));
        }
        Ok((items, next, fair, spec_err))
    }

    fn walk_spec<'b>(
        &'b self,
        a: &'b Ast,
        parts: &mut (Vec<SpecItem<'b>>, Option<&'b Ast>, Vec<&'b Ast>),
        spec_err: &mut Option<String>,
        depth: u32,
    ) -> L<()> {
        if depth > MAX_SPLIT_DEPTH {
            return Err(cyclic("SPECIFICATION"));
        }
        let (items, next, fair) = parts;
        match a {
            Ast::And(xs) => {
                for x in xs {
                    self.walk_spec(x, parts, spec_err, depth + 1)?;
                    if spec_err.is_some() {
                        break;
                    }
                }
                Ok(())
            }
            Ast::Temporal("[]", xs) if xs.len() == 1 => {
                match liveness::spec_box(&xs[0], |x| self.spec_level(x, &None)) {
                    SpecBox::Next(step) => {
                        if next.is_some() {
                            return Err(unsupported(
                                "a SPECIFICATION with two [][Next]_vars parts",
                            ));
                        }
                        *next = Some(step.action);
                        items.push(SpecItem::BoxSub(step.subscript));
                    }
                    // defer the error until preceding constant conjuncts have run
                    SpecBox::Invalid(inner) => {
                        *spec_err = Some(
                            self.locate(inner)
                                .unwrap_or_else(|| "[]P in SPECIFICATION".into()),
                        );
                    }
                    SpecBox::Assumption => fair.push(a),
                }
                Ok(())
            }
            // ENABLED makes a state predicate, which TLC conjoins into Init
            // (`SpecProcessor.processConfigSpec` falls through to `getLevelBound <= 1`)
            Ast::Temporal("ENABLED", _) => {
                items.push(SpecItem::Conjunct(a));
                Ok(())
            }
            Ast::Temporal(op, _)
                if liveness::fairness(a).is_some() || matches!(*op, "<>" | "~>") =>
            {
                fair.push(a);
                Ok(())
            }
            Ast::Temporal(op, _) => Err(unsupported(format!(
                "the temporal operator {op} in SPECIFICATION"
            ))),
            Ast::Ident(n) if self.spec_def(n).is_some_and(|d| self.has_temporal(&d.body)) => {
                let d = self.spec_def(n).expect("checked just above");
                self.walk_spec(&d.body, parts, spec_err, depth + 1)
            }
            _ if self.has_temporal(a) => {
                fair.push(a);
                Ok(())
            }
            _ => {
                items.push(SpecItem::Conjunct(a));
                Ok(())
            }
        }
    }

    /// Checks whether TLC's `SpecProcessor.SubscriptCollector` enters a confirmed cycle walking
    /// the subscript `sub` of `[][Next]_sub`, where TLC unconditionally throws
    /// `StackOverflowError` (exit 255). Structural nesting (tuples, labels, LET wrappers) does
    /// not count toward the call depth bound; higher-order operator arguments are included in
    /// the active call key so finite higher-order reductions like `F(Wrap, x) -> F(Id, x)`
    /// terminate, and reaching the call depth or step limit without confirming a cycle returns a
    /// refusal rather than a false exit 255.
    fn subscript_cycles(&self, sub: &Ast) -> L<bool> {
        const MAX_SUBSCRIPT_STEPS: u32 = 4096;

        #[derive(Clone, Copy, PartialEq, Eq)]
        enum SubTarget {
            Op(OpId),
            Let(*const Def),
        }
        #[derive(Clone, PartialEq, Eq)]
        struct SubActive {
            target: SubTarget,
            /// Resolved operator targets for higher-order parameters in scope (both the callee's
            /// own `op_arity[i] > 0` arguments and any enclosing operator parameters for a `LET`)
            op_args: Vec<Option<SubTarget>>,
        }
        enum SubFrame<'b> {
            Param {
                name: &'b str,
                arg: &'b Ast,
                arg_scope: SubScope<'b>,
                caller_active: Rc<[SubActive]>,
                /// `Some(target)` when this parameter has operator arity `> 0`
                op_target: Option<Option<SubTarget>>,
                up: SubScope<'b>,
            },
            Let(&'b [Arc<Def>], SubScope<'b>),
        }
        type SubScope<'b> = Option<Rc<SubFrame<'b>>>;

        enum Found<'a, 'b> {
            Param(&'b Ast, &'a SubScope<'b>, &'a Rc<[SubActive]>),
            Let(&'b Arc<Def>, SubScope<'b>),
        }

        fn lookup<'a, 'b>(mut s: &'a SubScope<'b>, name: &str) -> Option<Found<'a, 'b>> {
            while let Some(node) = s {
                match &**node {
                    SubFrame::Param {
                        name: p,
                        arg,
                        arg_scope,
                        caller_active,
                        up,
                        ..
                    } => {
                        if *p == name {
                            return Some(Found::Param(arg, arg_scope, caller_active));
                        }
                        s = up;
                    }
                    SubFrame::Let(defs, up) => {
                        if let Some(d) = defs.iter().rev().find(|d| d.name == name) {
                            return Some(Found::Let(d, Some(node.clone())));
                        }
                        s = up;
                    }
                }
            }
            None
        }

        /// Collects all enclosing higher-order operator parameter bindings from `scope`
        fn scope_op_args(mut scope: &SubScope<'_>, out: &mut Vec<Option<SubTarget>>) {
            while let Some(node) = scope {
                match &**node {
                    SubFrame::Param { op_target, up, .. } => {
                        if let Some(t) = op_target {
                            out.push(*t);
                        }
                        scope = up;
                    }
                    SubFrame::Let(_, up) => scope = up,
                }
            }
        }

        fn extend_active(active: &[SubActive], item: SubActive) -> Rc<[SubActive]> {
            let mut next = Vec::with_capacity(active.len() + 1);
            next.extend_from_slice(active);
            next.push(item);
            Rc::from(next)
        }

        /// Resolves an operator name `n` in `scope`, chasing operator-parameter bindings
        fn resolve_op<'b>(
            loader: &'b Loader<'_>,
            mut name: &'b str,
            mut scope: SubScope<'b>,
            steps: &mut u32,
        ) -> L<Option<(&'b Arc<Def>, SubScope<'b>, SubTarget)>> {
            loop {
                *steps += 1;
                if *steps > MAX_SUBSCRIPT_STEPS {
                    return Err(cyclic("SPECIFICATION"));
                }
                match lookup(&scope, name) {
                    Some(Found::Let(d, s)) => {
                        return Ok(Some((d, s, SubTarget::Let(Arc::as_ptr(d)))));
                    }
                    Some(Found::Param(arg, arg_scope, _)) => match arg {
                        Ast::Ident(next_name) => {
                            name = next_name.as_str();
                            scope = arg_scope.clone();
                        }
                        _ => {
                            return Err(unsupported(
                                "a higher-order operator argument in the SPECIFICATION subscript",
                            ));
                        }
                    },
                    None => {
                        return Ok(loader
                            .def_named(name)
                            .map(|(id, d)| (d, None, SubTarget::Op(id))));
                    }
                }
            }
        }

        /// Resolves a higher-order operator argument expression in `scope`
        fn resolve_op_arg<'b>(
            loader: &'b Loader<'_>,
            arg: &'b Ast,
            scope: &SubScope<'b>,
            steps: &mut u32,
        ) -> L<Option<SubTarget>> {
            match arg {
                Ast::Ident(name) => Ok(
                    resolve_op(loader, name, scope.clone(), steps)?.map(|(_, _, target)| target)
                ),
                _ => Err(unsupported(
                    "a higher-order operator argument in the SPECIFICATION subscript",
                )),
            }
        }

        fn walk<'b>(
            loader: &'b Loader<'_>,
            a: &'b Ast,
            scope: &SubScope<'b>,
            active: &Rc<[SubActive]>,
            call_depth: u32,
            steps: &mut u32,
        ) -> L<bool> {
            *steps += 1;
            if call_depth > MAX_SPLIT_DEPTH || *steps > MAX_SUBSCRIPT_STEPS {
                return Err(cyclic("SPECIFICATION"));
            }
            match a {
                Ast::Tuple(xs) => {
                    for x in xs {
                        if walk(loader, x, scope, active, call_depth, steps)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                Ast::Label(body) => walk(loader, body, scope, active, call_depth, steps),
                Ast::Let(defs, body) => {
                    let inner = Some(Rc::new(SubFrame::Let(defs, scope.clone())));
                    walk(loader, body, &inner, active, call_depth, steps)
                }
                Ast::Ident(n) => {
                    if let Some(bound) = lookup(scope, n) {
                        return match bound {
                            Found::Param(arg, s, caller_active) => {
                                walk(loader, arg, s, caller_active, call_depth, steps)
                            }
                            Found::Let(d, s) if d.params.is_empty() => {
                                let mut op_args = Vec::new();
                                scope_op_args(&s, &mut op_args);
                                let key = SubActive {
                                    target: SubTarget::Let(Arc::as_ptr(d)),
                                    op_args,
                                };
                                if active.contains(&key) {
                                    return Ok(true);
                                }
                                let next_active = extend_active(active, key);
                                walk(loader, &d.body, &s, &next_active, call_depth + 1, steps)
                            }
                            Found::Let(..) => Ok(false),
                        };
                    }
                    if loader.vars.contains_key(n) {
                        return Ok(false);
                    }
                    let Some((id, d)) = loader.def_named(n) else {
                        return Ok(false);
                    };
                    if !d.params.is_empty() {
                        return Ok(false);
                    }
                    let key = SubActive {
                        target: SubTarget::Op(id),
                        op_args: Vec::new(),
                    };
                    if active.contains(&key) {
                        return Ok(true);
                    }
                    let next_active = extend_active(active, key);
                    walk(loader, &d.body, &None, &next_active, call_depth + 1, steps)
                }
                Ast::Apply(n, args) => {
                    let Some((d, s, target)) = resolve_op(loader, n, scope.clone(), steps)? else {
                        return Ok(false);
                    };
                    if d.params.len() != args.len() {
                        return Ok(false);
                    }
                    let mut op_args = Vec::new();
                    if matches!(target, SubTarget::Let(_)) {
                        scope_op_args(&s, &mut op_args);
                    }
                    let mut bound_op_targets: Vec<Option<Option<SubTarget>>> =
                        Vec::with_capacity(args.len());
                    for (arg, arity) in args
                        .iter()
                        .zip(d.op_arity.iter().copied().chain(std::iter::repeat(0usize)))
                    {
                        if arity > 0 {
                            let resolved = resolve_op_arg(loader, arg, scope, steps)?;
                            op_args.push(resolved);
                            bound_op_targets.push(Some(resolved));
                        } else {
                            bound_op_targets.push(None);
                        }
                    }
                    let key = SubActive { target, op_args };
                    if active.contains(&key) {
                        return Ok(true);
                    }
                    let next_active = extend_active(active, key);
                    let inner = d.params.iter().zip(args).zip(bound_op_targets).fold(
                        s,
                        |up, ((p, arg), op_target)| {
                            Some(Rc::new(SubFrame::Param {
                                name: p.as_str(),
                                arg,
                                arg_scope: scope.clone(),
                                caller_active: active.clone(),
                                op_target,
                                up,
                            }))
                        },
                    );
                    walk(loader, &d.body, &inner, &next_active, call_depth + 1, steps)
                }
                _ => Ok(false),
            }
        }
        let empty: Rc<[SubActive]> = Rc::from([]);
        let mut steps = 0u32;
        walk(self, sub, &None, &empty, 0, &mut steps)
    }

    /// The conjunct `a` of a SPECIFICATION as `SpecProcessor.processConfigSpec` reads it: it
    /// sees through LET and the application of a defined operator to the parts of a
    /// conjunction, drops `TRUE` and a cfg value TRUE, checks `FALSE` and a constant
    /// definition at startup, and makes any other part of state level an initial predicate;
    /// another constant TLC words its own way, and a part above state level is liveness or an
    /// error, so both are refused
    fn spec_conjunct(&self, a: &Ast, ops: &[OpDef]) -> L<SpecConjunct> {
        let mut out = SpecConjunct::default();
        self.spec_unfold(a, &None, ops, &mut out, 0)?;
        Ok(out)
    }

    fn spec_unfold<'b>(
        &'b self,
        a: &'b Ast,
        scope: &SpecScope<'b>,
        ops: &[OpDef],
        out: &mut SpecConjunct,
        depth: u32,
    ) -> L<()> {
        if depth > MAX_SPLIT_DEPTH {
            return Err(cyclic("SPECIFICATION"));
        }
        let leaf = |out: &mut SpecConjunct| -> L<()> {
            if self.spec_level(a, scope) > Level::State {
                return Err(unsupported(
                    "a conjunct of the SPECIFICATION above state level that is not [][Next]_vars \
                     or fairness",
                ));
            }
            out.state = true;
            out.source = self.init_source(a);
            Ok(())
        };
        match a {
            Ast::Bool(true) => Ok(()),
            Ast::Bool(false) => {
                out.checks.push(SpecConstant::False("FALSE".into()));
                Ok(())
            }
            Ast::And(xs) => xs
                .iter()
                .try_for_each(|x| self.spec_unfold(x, scope, ops, out, depth + 1)),
            Ast::Let(defs, body) => {
                let inner = spec_let(scope, defs);
                self.spec_unfold(body, &inner, ops, out, depth + 1)
            }
            Ast::Ident(n) => match spec_lookup(scope, n) {
                Some(SpecBound::Param(_, arg, s)) => {
                    self.spec_unfold(arg, &s.clone(), ops, out, depth + 1)
                }
                // TLC makes a definition of state level an initial predicate and sees
                // through any other, except one whose body is a literal TLC gave a value
                // at startup, which its lookup of the name returns in place of the
                // definition
                Some(SpecBound::Let(d, s)) if d.params.is_empty() => {
                    if let Some(v) = self.startup_literal(&d.body) {
                        out.checks
                            .push(SpecConstant::Equals(n.clone(), v.to_string()));
                        Ok(())
                    } else if self.spec_level(&d.body, s) == Level::State {
                        out.state = true;
                        Ok(())
                    } else {
                        self.spec_unfold(&d.body, &s.clone(), ops, out, depth + 1)
                    }
                }
                Some(SpecBound::Let(..)) => Err(unsupported(format!(
                    "the operator {n} named without arguments in the SPECIFICATION"
                ))),
                None => self.spec_name(n, ops, out),
            },
            Ast::Apply(n, args) => {
                let (d, s) = match spec_lookup(scope, n) {
                    Some(SpecBound::Let(d, s)) => (*d, s.clone()),
                    Some(SpecBound::Param(..)) => return leaf(out),
                    // TLC leaves a RECURSIVE operator and an operator of the standard modules
                    // whole, so they are a state predicate or nothing TLC can check
                    None => match self.def_named(n) {
                        Some((_, d)) if !is_standard_op(n) && !n.contains('!') => (d, None),
                        _ => return leaf(out),
                    },
                };
                if d.in_recursive
                    || d.params.len() != args.len()
                    || d.op_arity.iter().any(|&k| k > 0)
                {
                    return leaf(out);
                }
                let inner = d.params.iter().zip(args).fold(s, |up, (p, arg)| {
                    spec_bind(up, SpecBound::Param(p.as_str(), arg, scope.clone()))
                });
                self.spec_unfold(&d.body, &inner, ops, out, depth + 1)
            }
            _ => leaf(out),
        }
    }

    /// A name `n` outside any LET or parameter in a conjunct of the SPECIFICATION: a constant
    /// TLC checks at startup, or a state predicate
    fn spec_name(&self, n: &str, ops: &[OpDef], out: &mut SpecConjunct) -> L<()> {
        let refuse = || {
            Err(unsupported(format!(
                "the SPECIFICATION's conjunct {n}, a constant TLC does not read as TRUE or FALSE"
            )))
        };
        if self.vars.contains_key(n) {
            out.state = true;
            return Ok(());
        }
        if let Some(v) = self.consts.get(n) {
            return match v {
                Value::Bool(true) => Ok(()),
                Value::Bool(false) => {
                    out.checks.push(SpecConstant::False(n.to_string()));
                    Ok(())
                }
                v => {
                    out.checks
                        .push(SpecConstant::Equals(n.to_string(), v.to_string()));
                    Ok(())
                }
            };
        }
        let ident = Ast::Ident(n.to_string());
        match self.def_named(n) {
            Some(_) if self.spec_level(&ident, &None) > Level::State => Err(unsupported(format!(
                "the SPECIFICATION's conjunct {n}, which is above state level"
            ))),
            Some((id, d)) if d.params.is_empty() && !self.above_constant(&ident) => {
                if ops[id.index()].startup.keeps_value() && !self.replace.contains_key(n) {
                    out.checks.push(SpecConstant::Def(n.to_string(), id));
                    Ok(())
                } else {
                    refuse()
                }
            }
            _ => {
                out.state = true;
                Ok(())
            }
        }
    }

    /// The value TLC's startup (`SpecProcessor.processConstants`) gives `a` itself, which
    /// its lookup of a definition whose body is `a` returns: a numeral's or a string's. A
    /// numeral past TLC's integers stops TLC at startup, as the loader does anywhere
    fn startup_literal(&self, a: &Ast) -> Option<Value> {
        use warpspec_sema::overrides::StartupLiteral;
        Some(match StartupLiteral::of(a)? {
            StartupLiteral::Number(n) => Value::Int(i64::from(n)),
            StartupLiteral::Text(s) => Value::Str(self.interner.atom(s)),
        })
    }

    /// SANY's level of `a` read in `scope`, a parameter at its argument's, which
    /// `SpecProcessor.processConfigSpec` sorts a SPECIFICATION's conjuncts by
    fn spec_level<'b>(&'b self, a: &'b Ast, scope: &SpecScope<'b>) -> Level {
        level::ast_level(
            SpecLevels(self),
            a,
            &LexScope::new(scope.clone()),
            LevelSemantics::SanyLexical,
        )
    }

    fn spec_def(&self, n: &str) -> Option<&Arc<Def>> {
        self.def_named(n)
            .map(|(_, d)| d)
            .filter(|d| d.params.is_empty())
    }

    /// Whether SANY levels `a` temporal (`Specs.getLevel`), as
    /// `SpecProcessor.processConfigSpec` sorts a SPECIFICATION's conjuncts
    fn has_temporal(&self, a: &Ast) -> bool {
        self.spec_level(a, &None) == Level::Temporal
    }

    /// The conjuncts of `a`, through definitions without parameters, as TLC checks them: `[]P`
    /// and state predicates P, free of temporal operators and primes, `[][A]_v`, [`Part::Live`]
    /// for each other temporal conjunct, which only a liveness check decides, and
    /// [`Part::Opaque`] for a form the split does not see through; `whole` when no conjunction
    /// holds `a`, and `name` the name TLC reached `a` under ([`Part`])
    fn safety_parts<'b>(
        &'b self,
        name: &str,
        a: &'b Ast,
        whole: bool,
        out: &mut Vec<Part<'b>>,
        depth: u32,
    ) -> L<()> {
        if depth > MAX_SPLIT_DEPTH {
            return Err(cyclic("PROPERTY"));
        }
        match a {
            // TLC names each conjunct by where it is written (SpecProcessor.processConfigProps)
            Ast::And(xs) => {
                for x in xs {
                    let by = self.locate(x).ok_or_else(|| {
                        unsupported(
                            "a PROPERTY conjunct with no source location, which TLC names a \
                             violation of it by",
                        )
                    })?;
                    self.safety_parts(&by, x, false, out, depth + 1)?;
                }
            }
            // keep the call so the runtime split enters its substitution context
            Ast::Ident(n) if self.substituted_copies.contains(n) => out.push(Part::Opaque {
                name: name.to_string(),
                whole,
                ast: a,
            }),
            Ast::Ident(_) if !std::ptr::eq(self.unfold(a), a) => {
                let (inner, x) = self.unfold_named(a);
                self.safety_parts(inner.unwrap_or(name), x, whole, out, depth + 1)?
            }
            // TLC splits a conjunction an applied operator holds into conjuncts, through its
            // arguments, and stops on one it holds as FALSE ("The spec is trivially false"),
            // which checking the application as one predicate would not
            Ast::Apply(..) if self.applies_a_conjunction(a, 0) => out.push(Part::Opaque {
                name: name.to_string(),
                whole,
                ast: a,
            }),
            _ => {
                let opaque = || Part::Opaque {
                    name: name.to_string(),
                    whole,
                    ast: a,
                };
                let part = liveness::property(a, |x| {
                    level::module_level(self, x, LevelSemantics::TlcBound)
                });
                out.push(match part {
                    Property::Invariant(p) => {
                        Part::Always(liveness::always_name(name, p).to_string(), p)
                    }
                    Property::Step(step) => Part::Action(name.to_string(), step.expr),
                    Property::Initial(Ast::Label(inner)) => Part::Init(name.to_string(), inner),
                    Property::Initial(p) => self
                        .init_name(name, p, &None, 0)
                        .map_or_else(opaque, |by| Part::Init(by, p)),
                    Property::Temporal(Ast::Label(inner)) => Part::Live(inner),
                    Property::Temporal(p @ Ast::Temporal(..)) => Part::Live(p),
                    // calls, LETs and bounded universals still need their scoped expansion
                    Property::Temporal(_) | Property::BareAction => opaque(),
                });
            }
        }
        Ok(())
    }

    /// Records source locations of heap-allocated `And` conjuncts and `\A` bodies, plus the
    /// source names of `CallLocal` / `Local` sites (formal operator parameter names), so
    /// runtime `processConfigProps` reports TLC's exact names on violation
    fn record_prop_meta(
        &self,
        a: &Ast,
        e: &Expr,
        locs: &mut HashMap<ExprId, String>,
        call_names: &mut HashMap<ExprId, String>,
    ) {
        match (a, &e.kind) {
            (Ast::And(xs), ExprKind::And(exs)) => {
                for (x, ex) in xs.iter().zip(exs) {
                    if let Some(loc) = self.locate(x) {
                        locs.insert(ex.id(), loc);
                    }
                    self.record_prop_meta(x, ex, locs, call_names);
                }
            }
            (Ast::Quant(true, _, body), ExprKind::Quant(true, _, e_body)) => {
                if let Some(loc) = self.locate(body) {
                    locs.insert(e_body.id(), loc);
                }
                self.record_prop_meta(body, e_body, locs, call_names);
            }
            (Ast::Let(defs, body), ExprKind::Let(e_let, e_body)) => {
                for (d, ed) in defs.iter().zip(&e_let.defs) {
                    self.record_prop_meta(&d.body, &ed.body, locs, call_names);
                }
                self.record_prop_meta(body, e_body, locs, call_names);
            }
            (Ast::Label(inner), ExprKind::Label(e_inner)) => {
                self.record_prop_meta(inner, e_inner, locs, call_names);
            }
            (Ast::Apply(n, args), ExprKind::CallLocal(_, e_args)) => {
                call_names.insert(e.id(), n.clone());
                for (arg, e_arg) in args.iter().zip(e_args) {
                    self.record_prop_meta(arg, e_arg, locs, call_names);
                }
            }
            (Ast::Ident(n), _) => {
                call_names.insert(e.id(), n.clone());
            }
            (Ast::Apply(_, args), ExprKind::Call(_, e_args)) => {
                for (arg, e_arg) in args.iter().zip(e_args) {
                    self.record_prop_meta(arg, e_arg, locs, call_names);
                }
            }
            (Ast::Lambda(_, body), ExprKind::Lambda(lam)) => {
                self.record_prop_meta(body, &lam.body, locs, call_names);
            }
            (Ast::Temporal(_, xs), ExprKind::Temporal(_, exs)) => {
                for (x, ex) in xs.iter().zip(exs) {
                    self.record_prop_meta(x, ex, locs, call_names);
                }
            }
            _ => {}
        }
    }

    /// The name TLC reports the state predicate `a` by, a PROPERTY conjunct it reached under
    /// `name` in `scope`: TLC unfolds a definition, a LET's too, or an application of an
    /// operator that is not RECURSIVE, naming what it unfolds to by that operator, and an
    /// argument reached through a parameter under the name it had
    /// (`SpecProcessor.processConfigProps`). None where TLC splits `a` into checks of their
    /// own, such as the instances of a `\A` over a domain it computes at startup, which it
    /// refuses where there are none, or where the interpreter does not follow how TLC unfolds it
    fn init_name<'b>(
        &'b self,
        name: &str,
        a: &'b Ast,
        scope: &SpecScope<'b>,
        depth: u32,
    ) -> Option<String> {
        if depth > MAX_SPLIT_DEPTH {
            return None;
        }
        match a {
            Ast::And(_) | Ast::Quant(true, ..) => None,
            Ast::Let(defs, body) => self.init_name(name, body, &spec_let(scope, defs), depth + 1),
            Ast::Ident(n) => match spec_lookup(scope, n) {
                Some(SpecBound::Param(_, arg, up)) => self.init_name(name, arg, up, depth + 1),
                Some(SpecBound::Let(d, up)) if d.params.is_empty() => {
                    self.init_name(n, &d.body, up, depth + 1)
                }
                Some(SpecBound::Let(..)) => None,
                None if self.vars.contains_key(n) || self.consts.contains_key(n) => {
                    Some(name.to_string())
                }
                None => match self.def_named(n) {
                    Some((id, d)) if d.params.is_empty() && !self.library_def(id) => {
                        self.init_name(n, &d.body, &None, depth + 1)
                    }
                    _ => None,
                },
            },
            Ast::Apply(n, args) => {
                let (d, up) = match spec_lookup(scope, n) {
                    Some(SpecBound::Let(d, up)) => (*d, up.clone()),
                    Some(SpecBound::Param(..)) => return None,
                    // TLC computes a standard module's operators, and a library module's it has
                    // Java for, in Java; the interpreter leaves a library operator to the
                    // compiled tiers, which tell them apart
                    None => match self.def_named(n) {
                        Some((id, d))
                            if !is_standard_op(n) && !n.contains('!') && !self.library_def(id) =>
                        {
                            (d, None)
                        }
                        // an operator of a standard module that TLC computes in Java, whose
                        // value it looks up rather than a definition to unfold, so the
                        // application is the predicate, named as reached
                        None if is_standard_op(n) => return Some(name.to_string()),
                        _ => return None,
                    },
                };
                if d.params.len() != args.len() || d.op_arity.iter().any(|&k| k > 0) {
                    return None;
                }
                // TLC leaves a RECURSIVE operator whole (`OpDefNode.getInRecursive`)
                if d.in_recursive {
                    return Some(name.to_string());
                }
                let inner = d.params.iter().zip(args).fold(up, |up, (p, arg)| {
                    spec_bind(up, SpecBound::Param(p.as_str(), arg, scope.clone()))
                });
                self.init_name(n, &d.body, &inner, depth + 1)
            }
            _ => Some(name.to_string()),
        }
    }

    /// Whether the application `a` stands for a conjunction or a LET TLC may split: its
    /// operator's body is one, or is a parameter whose argument is one, through the
    /// definitions and applications it names
    fn applies_a_conjunction(&self, a: &Ast, depth: u32) -> bool {
        if depth > MAX_SPLIT_DEPTH {
            return true;
        }
        match a {
            Ast::And(_) | Ast::Let(..) => true,
            Ast::Ident(n) if !self.vars.contains_key(n) => match self.def_named(n) {
                Some((_, d)) if d.params.is_empty() => {
                    self.applies_a_conjunction(&d.body, depth + 1)
                }
                _ => false,
            },
            Ast::Apply(n, args) => match self.def_named(n) {
                Some((_, d)) if !d.in_recursive => match &d.body {
                    Ast::Ident(p) => match d.params.iter().position(|q| q == p) {
                        Some(i) => args
                            .get(i)
                            .is_some_and(|x| self.applies_a_conjunction(x, depth + 1)),
                        None => self.applies_a_conjunction(&d.body, depth + 1),
                    },
                    body => self.applies_a_conjunction(body, depth + 1),
                },
                _ => false,
            },
            _ => false,
        }
    }

    /// [`Self::unfold`], with the name of the last definition it unfolded, none where it
    /// unfolded none
    fn unfold_named<'b>(&'b self, a: &'b Ast) -> (Option<&'b str>, &'b Ast) {
        let (mut name, mut a) = (None, a);
        for _ in 0..64 {
            match a {
                Ast::Ident(n) if !self.vars.contains_key(n) => match self.def_named(n) {
                    Some((_, d)) if d.params.is_empty() => (name, a) = (Some(n.as_str()), &d.body),
                    _ => break,
                },
                _ => break,
            }
        }
        (name, a)
    }
}

impl<'b> ModuleNames<'b> for &'b Loader<'_> {
    fn global(&self, n: &str) -> Global<'b> {
        if self.vars.contains_key(n) {
            return Global::Variable;
        }
        match self.def_named(n) {
            Some((id, d)) => {
                let (m, on) = &self.origins[id.index()];
                if self.standard.library.contains(m)
                    && let Some(op) = JavaOp::in_module(m, on)
                {
                    Global::Java(op)
                } else {
                    Global::Def(d)
                }
            }
            None if self.consts.contains_key(n) => Global::Constant,
            // a built-in operator, its arguments counted
            None => JavaOp::named(n).map_or(Global::Opaque(Level::Constant), Global::Java),
        }
    }
}

/// The loader's names in a SPECIFICATION conjunct, beneath the parameters and LET definitions
/// around it ([`SpecScope`])
#[derive(Clone, Copy)]
struct SpecLevels<'l, 'a>(&'l Loader<'a>);

impl<'b> AstLevelContext<'b> for SpecLevels<'b, '_> {
    type Env = LexScope<'b, SpecScope<'b>>;

    fn resolve(
        &self,
        n: &'b str,
        args: &'b [Ast],
        env: &Self::Env,
        sem: LevelSemantics,
    ) -> Resolved<'b, Self::Env> {
        if let Some(r) = env.resolve_local(n, args, sem) {
            return r;
        }
        match spec_lookup(&env.outer, n) {
            Some(SpecBound::Param(_, arg, s)) => {
                Resolved::bound(arg, LexScope::new(s.clone()), args)
            }
            // a LET operator's body closes over its scope, so its level is not kept
            Some(SpecBound::Let(d, s)) => Resolved::Unfold {
                key: &d.body as *const Ast as usize,
                body: &d.body,
                env: LexScope::new(s.clone()).call(&d.params, args, env, sem),
                memo: false,
                by_args: level::reads_by_args(sem, d.op_arity.iter().copied(), args.len()),
            },
            None => self.0.global(n).resolve(args, env, None, sem),
        }
    }

    fn bind_let(&self, env: &Self::Env, defs: &'b [Arc<Def>]) -> Self::Env {
        env.bind_let(defs)
    }
}

/// Records the scope of each ENABLED, WF and SF in `a`, a body stated in `scope`, by its
/// address, and lists those inside an instance with the variables they prime apart
fn stated_apart<'b>(
    a: &'b Ast,
    scope: &DefScope,
    at: &mut HashMap<AstSite, DefScope>,
    roots: &mut Vec<(&'b Ast, Scope)>,
) {
    if FreshScopes::primes_apart(a) {
        at.insert(AstSite::of(a), scope.clone());
        if let DefScope::Inside(f) = scope {
            roots.push((a, f.clone()));
        }
    }
    for c in lower::children(a) {
        stated_apart(c, scope, at, roots);
    }
}

/// The definitions an ENABLED that primes variables apart reaches, each with the variables of
/// its own scope it primes apart, which the compiler reads as a copy of the definition
struct ApartReach<'l, 'a> {
    loader: &'l Loader<'a>,
    /// Each definition reached, with those variables
    pairs: Vec<(OpId, Scope)>,
    index: HashMap<(OpId, BTreeSet<String>), usize>,
    /// Whether each one's body names one of its variables
    reads: Vec<bool>,
    /// The ones each one's body reaches
    calls: Vec<Vec<usize>>,
    /// The ones whose bodies are still to walk
    todo: Vec<usize>,
}

impl ApartReach<'_, '_> {
    /// Walks `a`, where the variables `f` are primed apart, in the body of the definition
    /// `from` lists, or in the ENABLED itself where `from` is none. A nested ENABLED, which
    /// the compiler refuses, is not walked
    fn visit(&mut self, a: &Ast, f: &Scope, from: Option<usize>) {
        if FreshScopes::primes_apart(a) {
            return;
        }
        if let Ast::Ident(n) | Ast::Apply(n, _) = a {
            if f.contains(n) {
                if let Some(i) = from {
                    self.reads[i] = true;
                }
            } else if let Some(h) = self.loader.resolve_op(n)
                && let Some(both) = self.loader.scopes[h.index()].narrowed(f)
            {
                let j = match self.index.get(&(h, both.clone())) {
                    Some(&j) => j,
                    None => {
                        let j = self.pairs.len();
                        self.pairs.push((h, Rc::new(both.clone())));
                        self.index.insert((h, both), j);
                        self.reads.push(false);
                        self.calls.push(Vec::new());
                        self.todo.push(j);
                        j
                    }
                };
                if let Some(i) = from {
                    self.calls[i].push(j);
                }
            }
        }
        for c in lower::children(a) {
            self.visit(c, f, from);
        }
    }
}

/// The value of a built-in constant a cfg may name as a replacement (`C <- FALSE`)
fn literal(n: &str) -> Option<R<Value>> {
    match n {
        "TRUE" => Some(Ok(Value::Bool(true))),
        "FALSE" => Some(Ok(Value::Bool(false))),
        "BOOLEAN" => Some(Ok(Value::set_sorted(Items::small(vec![
            Value::Bool(false),
            Value::Bool(true),
        ])))),
        _ => None,
    }
}

/// Whether `a` names `n` anywhere, applied or not
fn mentions(a: &Ast, n: &str) -> bool {
    match a {
        Ast::Ident(x) | Ast::Apply(x, _) if x == n => true,
        _ => lower::children(a).into_iter().any(|c| mentions(c, n)),
    }
}

/// Collects every identifier and applied operator name referenced inside `a`
fn collect_ast_names<'a>(a: &'a Ast, out: &mut HashSet<&'a str>) {
    match a {
        Ast::Ident(x) | Ast::Apply(x, _) => {
            out.insert(x);
        }
        _ => {}
    }
    for c in lower::children(a) {
        collect_ast_names(c, out);
    }
}

/// Whether `n` is an operator symbol, such as `+` or `\ominus`, rather than an identifier
fn is_symbol(n: &str) -> bool {
    n.starts_with('\\') || !n.chars().all(|c| c.is_alphanumeric() || c == '_')
}

/// Whether `n` is an operator of the standard modules a cfg may name as a replacement
fn is_standard_op(n: &str) -> bool {
    BuiltinId::named(n).is_some()
}

/// Whether `e` itself, apart from the operators it calls, may print, set TLC's registers,
/// read or write a file, start a process or make a model value, not counting
/// what the operators it calls do ([`op_effects`])
fn has_effects(e: &Expr) -> bool {
    if is_effect(e) {
        return true;
    }
    let mut any = false;
    e.each_child(&mut |c| any |= has_effects(c));
    any
}

/// Whether `bi` is an operator with an effect [`op_effects`] looks for
fn is_effect_bi(bi: &BuiltinId) -> bool {
    bi.effect_source().is_some_and(|id| id.startup_eager())
}

/// Which operators may print, set TLC's registers, read or write a file, start a process or
/// make a model value when evaluated, directly or through an operator they call or pass on,
/// so a constant definition that prints through a helper is evaluated at startup as one that
/// prints directly
fn op_effects(ops: &[OpDef]) -> Vec<bool> {
    ops_reaching(ops, is_effect_bi)
}

/// Whether computing each operator once more may show, as TLC computes a cfg substitution
/// for each module extending the one declaring its constant: it reaches an effect
/// [`op_effects`] finds other than an environment read or a file read unless
/// the spec may write a file or start a process. TLC evaluates nothing but what its
/// definitions without parameters and the `assumes` reach, and the definitions the cfg names
/// are among them
fn op_repeat_shows(ops: &[OpDef], assumes: &[(String, Expr)], seeded: bool) -> Vec<bool> {
    let changes = ops_reaching(
        ops,
        |bi| matches!(bi, BuiltinId::Java(j) if j.id().changes_files()),
    );
    let changes_files = ops
        .iter()
        .zip(&changes)
        .any(|(op, &c)| c && op.params.is_empty())
        || assumes.iter().any(|(_, e)| {
            expr_reaches(
                e,
                &changes,
                |bi| matches!(bi, BuiltinId::Java(j) if j.id().changes_files()),
            )
        });
    let mut shows = ops_reaching(ops, |bi| match bi {
        // without -seed, TLC seeds RandomElement at random per run, so discarding an extra
        // draw for an extending module is unobservable unless it also makes strings whose
        // interning order would shift; under -seed an extra draw would shift later draws
        BuiltinId::RandomElement => seeded,
        _ => bi
            .effect_source()
            .is_some_and(|id| id.shows_when_repeated(changes_files)),
    });
    if !seeded {
        let draws = ops_reaching(ops, |bi| matches!(bi, BuiltinId::RandomElement));
        let strings = op_makes_strings(ops);
        for ((s, &d), &st) in shows.iter_mut().zip(&draws).zip(&strings) {
            *s |= d && st;
        }
    }
    shows
}

/// Whether `e` is an operator with an effect [`has_effects`] looks for
fn is_effect(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Builtin(bi, _) if is_effect_bi(bi))
}

/// The model values a cfg value names, recording first-seen order for TLC's model indices
fn model_names(v: &cfg::Value, out: &mut HashSet<String>, order: &mut Vec<String>) {
    match v {
        cfg::Value::Model(m) => {
            if out.insert(m.clone()) {
                order.push(m.clone());
            }
        }
        cfg::Value::Set(xs) | cfg::Value::Tuple(xs) => {
            xs.iter().for_each(|x| model_names(x, out, order));
        }
        cfg::Value::Int(_) | cfg::Value::Bool(_) | cfg::Value::Str(_) => {}
    }
}

/// Whether TLC holds every record of a spec with its fields in its order of their names,
/// the only order tier 0 holds. TLC keeps a record as it was built until something
/// normalizes it (Print, equality, a set of records, a state), and ToString, the JSON
/// writers, CSVWrite and SVGElemToString print it as it is
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RecordOrder {
    Interned,
    /// A record literal or a Java operator may build one in another order, as named
    MayDiffer(String),
}

/// TLC's module of the `_POSSIBLE` operators, which it loads beside the root module when the
/// cfg names a predicate
const POSSIBLE_MODULE: &str = "_Possible";

/// The operator of [`POSSIBLE_MODULE`] that counts where a predicate held
const POSSIBLE_TRACK: &str = "_Track";

/// The operator of [`POSSIBLE_MODULE`] that checks a predicate held somewhere
const POSSIBLE_CHECK: &str = "_CheckName";

/// The cfg's `_POSSIBLE` predicates as TLC checks them once its search ended
#[derive(Debug)]
pub(crate) struct PossibleChecks {
    /// `_Possible!_CheckName`
    pub(crate) check: OpId,
    /// Each predicate, in the cfg's order
    pub(crate) preds: Vec<PossibleCheck>,
}

/// One `_POSSIBLE` predicate
#[derive(Debug)]
pub(crate) struct PossibleCheck {
    /// Its name as the cfg gives it
    pub(crate) name: String,
    /// The string literal of its name that `_Track` and `_CheckName` read
    pub(crate) literal: Expr,
    /// Where its definition is written, as TLC names it in its error
    pub(crate) at: Option<String>,
}

/// Non-LOCAL operators exported by [`POSSIBLE_MODULE`], which clash in TLC's synthetic module
/// extending both the root module and `_Possible`
const POSSIBLE_EXPORTS: [&str; 4] = [POSSIBLE_TRACK, "_Counts", POSSIBLE_CHECK, "_PrintCounts"];

/// Bundled definitions whose records reach no caller as they were built: SVG's shapes pass
/// their literals and `@@` chains to its Merge, which builds a function TLC holds normalized
const MERGED_LITERALS: &[(&str, &str)] = &[
    ("SVG", "Line"),
    ("SVG", "Circle"),
    ("SVG", "Rect"),
    ("SVG", "Text"),
    ("SVG", "Image"),
    ("SVG", "SVGDoc"),
];

/// The [`RecordOrder`] of a spec whose expressions are `all`
fn record_order(
    all: &[&Expr],
    interner: &Interner,
    atoms: &[Atom],
    consts: &[Value],
) -> RecordOrder {
    // `seen_whole` is false for a record literal its parent only compares, reads a field
    // of, or gives a Java operator that normalizes it first, so its order never shows
    fn find(
        e: &Expr,
        atoms: &[Atom],
        consts: &[Value],
        seen_whole: bool,
        xy_reversed: bool,
        den_num_reversed: bool,
    ) -> Option<String> {
        let ascending = |xs: &[Expr]| {
            let stated: Option<Vec<&Atom>> = xs
                .iter()
                .map(|x| match &x.kind {
                    ExprKind::Lit(Literal::Str(a)) => Some(&atoms[a.index()]),
                    ExprKind::Const(c) => match &consts[c.index()] {
                        Value::Str(a) => Some(a),
                        _ => None,
                    },
                    _ => None,
                })
                .collect();
            stated.is_some_and(|a| a.windows(2).all(|w| w[0] < w[1]))
        };
        match &e.kind {
            ExprKind::Record(fs)
                if seen_whole
                    && fs
                        .windows(2)
                        .any(|w| atoms[w[0].0.index()] >= atoms[w[1].0.index()]) =>
            {
                let names: Vec<&str> = fs.iter().map(|(a, _)| atoms[a.index()].as_str()).collect();
                return Some(format!(
                    "the record [{} |-> ...] written out of that order",
                    names.join(" |-> ..., ")
                ));
            }
            // TLC's f @@ g lists f's fields, then g's others
            ExprKind::Builtin(BuiltinId::AtAt, _) if seen_whole => {
                return Some("@@, whose record TLC lists with the left side's fields first".into());
            }
            // the Java builds these records in its own order of their fields: CSVRead's
            // in the order of the columns it is given
            ExprKind::Builtin(BuiltinId::Java(JavaNative::CsvRead), args) if matches!(args.first(), Some(Expr { kind: ExprKind::Tuple(cols), .. }) if ascending(cols)) =>
                {}
            ExprKind::Builtin(
                BuiltinId::Java(
                    j @ (JavaNative::CsvRead
                    | JavaNative::JsonDeserialize
                    | JavaNative::NdJsonDeserialize),
                ),
                _,
            ) => {
                return Some(format!(
                    "{}, whose records keep the order the Java reads",
                    j.name()
                ));
            }
            ExprKind::Builtin(BuiltinId::Java(JavaNative::DyadicReduce), _) if den_num_reversed => {
                return Some(
                    "DyadicRationals!Reduce, whose records the Java builds as [den, num]".into(),
                );
            }
            ExprKind::Builtin(
                BuiltinId::Java(j @ (JavaNative::PointOnLine | JavaNative::NodeOfRingNetwork)),
                _,
            ) if xy_reversed => {
                return Some(format!(
                    "{}, whose records the Java builds as [x, y]",
                    j.name()
                ));
            }
            _ => {}
        }
        let consumes = matches!(
            &e.kind,
            ExprKind::Eq(..)
                | ExprKind::Neq(..)
                | ExprKind::In(..)
                | ExprKind::NotIn(..)
                | ExprKind::Field(..)
                // TLC reads the domains of these normalized
                | ExprKind::Builtin(BuiltinId::AtAt | BuiltinId::Domain, _)
                | ExprKind::Builtin(
                    BuiltinId::Java(
                        JavaNative::ChiSquare | JavaNative::CsvWriteRecord | JavaNative::ToCbor | JavaNative::CborSerialize
                    ),
                    _
                )
        );
        let mut found = None;
        e.each_child(&mut |c| {
            if found.is_none() {
                found = find(c, atoms, consts, !consumes, xy_reversed, den_num_reversed);
            }
        });
        found
    }
    let xy_reversed = matches!(
        (interner.get("x"), interner.get("y")),
        (Some(x), Some(y)) if x > y
    );
    let den_num_reversed = matches!(
        (interner.get("den"), interner.get("num")),
        (Some(d), Some(n)) if d > n
    );
    all.iter()
        .find_map(|e| find(e, atoms, consts, true, xy_reversed, den_num_reversed))
        .map_or(RecordOrder::Interned, RecordOrder::MayDiffer)
}

/// Why `e` reaches a part the interpreter does not evaluate (`ExprKind::Unsupported`), directly
/// or through an operator already marked in `hit`
fn expr_unevaluated(e: &Expr, hit: &[Option<std::sync::Arc<str>>]) -> Option<std::sync::Arc<str>> {
    match &e.kind {
        ExprKind::Unsupported(why) => Some(why.clone()),
        ExprKind::Call(id, _) | ExprKind::OpRef(id) if hit[id.index()].is_some() => {
            hit[id.index()].clone()
        }
        _ => {
            let mut why = None;
            e.each_child(&mut |c| {
                if why.is_none() {
                    why = expr_unevaluated(c, hit);
                }
            });
            why
        }
    }
}

/// Why each operator reaches a part the interpreter does not evaluate (`ExprKind::Unsupported`),
/// directly or through an operator it calls or passes on, or none where it reaches none
fn op_unevaluated(ops: &[OpDef]) -> Vec<Option<std::sync::Arc<str>>> {
    let mut hit: Vec<Option<std::sync::Arc<str>>> = vec![None; ops.len()];
    loop {
        let mut changed = false;
        for (i, op) in ops.iter().enumerate() {
            if hit[i].is_none() {
                hit[i] = expr_unevaluated(&op.body, &hit);
                changed |= hit[i].is_some();
            }
        }
        if !changed {
            return hit;
        }
    }
}

/// Operators evaluated at each use even when their arguments are constant
fn op_volatile(ops: &[OpDef]) -> Vec<bool> {
    ops_reaching(ops, |bi| bi.effect_source().is_some_and(|id| id.per_use()))
}

fn direct_effect(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Enabled(_)
        | ExprKind::Temporal(..)
        | ExprKind::Unsupported(_)
        | ExprKind::CallLocal(..) => true,
        ExprKind::Builtin(bi, _) => bi.impure(),
        _ => false,
    }
}

/// Includes effects reached through operators when TLC prints a rejected function
pub(crate) fn diagnostic_has_effects(e: &Expr, ops: &[OpDef]) -> bool {
    reaches_effect(e, &op_effectful(ops))
}

fn reaches_effect(e: &Expr, effectful: &[bool]) -> bool {
    if direct_effect(e) {
        return true;
    }
    if let ExprKind::Call(id, _) | ExprKind::OpRef(id) = &e.kind
        && effectful.get(id.index()).copied().unwrap_or(false)
    {
        return true;
    }
    let mut hit = false;
    e.each_child(&mut |c| {
        if !hit && reaches_effect(c, effectful) {
            hit = true;
        }
    });
    hit
}

/// Only nullary substitutions share a LET cache. Refuse a cached substitution that
/// can reach an effect, register read, or local operator call with [`ExprKind::Unsupported`]:
/// TLC builds a separate `SubstInNode` per instantiated definition rather than sharing one
/// `LET` cache across `I!D` and `I!E`, so sharing an effectful substitution would diverge
fn refuse_effectful_let_inst_subs(e: &mut Expr, effectful: &[bool]) {
    if let ExprKind::Let(g, _) = &mut e.kind {
        for d in &mut g.defs {
            if d.instance == lower::InstanceRole::Substitution
                && d.params.is_empty()
                && reaches_effect(&d.body, effectful)
            {
                d.body = Expr::unsupported("an effectful WITH substitution in a LET INSTANCE");
            }
        }
    }
    e.each_child_mut(&mut |c| refuse_effectful_let_inst_subs(c, effectful));
}

/// Which operators may do or read something beyond the states they are evaluated in, or
/// evaluate an ENABLED or a temporal formula, whose value depends on more than the
/// variables those states assign: an effect (`Print`, `TLCSet`, a Java operator that is not
/// pure), `TLCGet`, `RandomElement` or `JavaTime`, directly or through an operator they
/// call or pass on
fn op_effectful(ops: &[OpDef]) -> Vec<bool> {
    ops_reaching_expr(ops, |e| match &e.kind {
        ExprKind::Enabled(_) | ExprKind::Temporal(..) | ExprKind::Unsupported(_) => true,
        ExprKind::Builtin(bi, _) => bi.impure(),
        _ => false,
    })
}

/// Which state variables each operator reads (transitively through calls).
fn op_read_vars(ops: &[OpDef]) -> Vec<BTreeSet<VarId>> {
    fn direct(e: &Expr, vars: &mut BTreeSet<VarId>, calls: &mut Vec<OpId>) {
        match &e.kind {
            ExprKind::Var(v) | ExprKind::Primed(v) => {
                vars.insert(*v);
            }
            ExprKind::Call(id, args) => {
                calls.push(*id);
                for a in args {
                    direct(a, vars, calls);
                }
            }
            ExprKind::OpRef(id) => calls.push(*id),
            _ => e.each_child(&mut |c| direct(c, vars, calls)),
        }
    }
    let mut vars: Vec<BTreeSet<VarId>> = vec![BTreeSet::new(); ops.len()];
    let mut calls: Vec<Vec<OpId>> = vec![Vec::new(); ops.len()];
    for (i, op) in ops.iter().enumerate() {
        direct(&op.body, &mut vars[i], &mut calls[i]);
    }
    loop {
        let mut changed = false;
        for i in 0..ops.len() {
            let mut add = Vec::new();
            for &callee in &calls[i] {
                for &v in &vars[callee.index()] {
                    if !vars[i].contains(&v) {
                        add.push(v);
                    }
                }
            }
            if !add.is_empty() {
                changed = true;
                vars[i].extend(add);
            }
        }
        if !changed {
            return vars;
        }
    }
}

/// Which operators may make a string when evaluated (`\o`, `Tail`, `SubSeq`, `ToString`),
/// which TLC interns, ranking it, as it makes it: TLC makes the strings of a constant
/// definition as it computes every one at startup, in their order, so a definition that
/// makes one is evaluated at startup too
fn op_makes_strings(ops: &[OpDef]) -> Vec<bool> {
    // a Java operator may build a string or a model value from what it reads or computes
    ops_reaching(ops, |bi| {
        matches!(
            bi,
            BuiltinId::Concat
                | BuiltinId::Tail
                | BuiltinId::SubSeq
                | BuiltinId::ToString
                | BuiltinId::Java(_)
        )
    })
}

/// Which operators reach a builtin `leaf` picks when evaluated, directly or through an
/// operator they call or pass on
fn ops_reaching(ops: &[OpDef], leaf: impl Fn(&BuiltinId) -> bool + Copy) -> Vec<bool> {
    ops_reaching_expr(
        ops,
        |e| matches!(&e.kind, ExprKind::Builtin(bi, _) if leaf(bi)),
    )
}

/// Which operators reach an expression `leaf` picks when evaluated, directly or through an
/// operator they call or pass on
fn ops_reaching_expr(ops: &[OpDef], leaf: impl Fn(&Expr) -> bool + Copy) -> Vec<bool> {
    fn reaches(e: &Expr, hit: &[bool], leaf: impl Fn(&Expr) -> bool + Copy) -> bool {
        if leaf(e) {
            return true;
        }
        match &e.kind {
            ExprKind::Call(id, _) | ExprKind::OpRef(id) if hit[id.index()] => true,
            _ => {
                let mut any = false;
                e.each_child(&mut |c| any = any || reaches(c, hit, leaf));
                any
            }
        }
    }
    let mut hit = vec![false; ops.len()];
    loop {
        let mut changed = false;
        for (i, op) in ops.iter().enumerate() {
            if !hit[i] && reaches(&op.body, &hit, leaf) {
                hit[i] = true;
                changed = true;
            }
        }
        if !changed {
            return hit;
        }
    }
}

/// Whether `e` reaches a builtin `leaf` picks, or an operator `hit` marks
fn expr_reaches(e: &Expr, hit: &[bool], leaf: impl Fn(&BuiltinId) -> bool + Copy) -> bool {
    match &e.kind {
        ExprKind::Builtin(bi, _) if leaf(bi) => true,
        ExprKind::Call(id, _) | ExprKind::OpRef(id) if hit[id.index()] => true,
        _ => {
            let mut any = false;
            e.each_child(&mut |c| any = any || expr_reaches(c, hit, leaf));
            any
        }
    }
}

impl Program {
    /// The name the instantiated module gives the variable an ENABLED primes apart in `slot`
    pub(crate) fn fresh_name(&self, slot: u32) -> &str {
        let n = &self.hir.fresh[slot as usize - self.hir.vars.len()];
        // `I!__sub_x` names the substitution of x
        match n.rsplit_once("__sub_") {
            Some((_, x)) => x,
            None => warpspec_sema::resolve::unqualified(n),
        }
    }

    /// What the machine keeps of operator `id` between evaluations
    pub(crate) fn cache(&self, id: OpId) -> &crate::eval::OpCache {
        &self.caches[id.index()]
    }

    /// The value the cfg gives the constant `c`
    pub(crate) fn constant(&self, c: ConstId) -> &Value {
        &self.consts[c.index()]
    }

    /// The value a literal or a cfg constant stands for, none for any other node
    /// The atom of `name`, a string the program states
    pub(crate) fn atom(&self, name: Name) -> &Atom {
        &self.atoms[name.index()]
    }

    /// The value of a literal the program states
    pub(crate) fn literal(&self, l: &Literal) -> Value {
        match l {
            Literal::Int(n) => Value::Int(*n),
            Literal::Str(s) => Value::Str(self.atom(*s).clone()),
            Literal::Bool(b) => Value::Bool(*b),
        }
    }

    pub(crate) fn literal_value(&self, e: &Expr) -> Option<Value> {
        match &e.kind {
            ExprKind::Lit(l) => Some(self.literal(l)),
            ExprKind::Const(c) => Some(self.constant(*c).clone()),
            _ => None,
        }
    }

    /// Whether TLC bounds the level of `e` in the frames `env` at constant
    /// (`getLevelBound`): TLC splits an action over a domain it can evaluate before any state,
    /// and names an operator call's action by the call only when the arguments are such
    pub(crate) fn is_constant<'p>(&'p self, e: &'p Expr, env: &Env<'p>) -> bool {
        crate::level::bound(self.hir.ops.defs(), e, env) == Level::Constant
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn load_case(
        tag: &str,
        files: &[(&str, &str)],
        main: &str,
        cfg: &str,
    ) -> Result<Program, Stop> {
        let dir =
            std::env::temp_dir().join(format!("warpspec-interp-load-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create tempdir");
        for (name, body) in files {
            std::fs::write(dir.join(format!("{name}.tla")), body).expect("write tla");
        }
        let spec = dir.join(format!("{main}.tla"));
        let cfg_path = dir.join(format!("{main}.cfg"));
        std::fs::write(&cfg_path, cfg).expect("write cfg");
        let res = load(
            &spec,
            &cfg_path,
            &Options {
                ..Options::default()
            },
            LoadMode::Bfs,
        );
        let _ = std::fs::remove_dir_all(&dir);
        res
    }

    #[test]
    fn extended_constant_sub_with_unseeded_random_and_to_string_is_refused() {
        let base =
            "---- MODULE Base ----\nEXTENDS Naturals, TLC\nCONSTANT S\nTest == S = S\n====\n";
        let main = "---- MODULE M ----\nEXTENDS Base\nDraw == ToString(RandomElement(1..4))\nASSUME Test\n====\n";
        let err = match load_case(
            "random_to_string",
            &[("Base", base), ("M", main)],
            "M",
            "CONSTANT S <- Draw\n",
        ) {
            Err(e) => e,
            Ok(_) => panic!("expected refusal when random draw creates strings across modules"),
        };
        assert!(
            matches!(err, Stop::Unsupported(ref m) if m.contains("for the constant S of the extended module Base")),
            "{err:?}"
        );
    }

    #[test]
    fn theorem_and_assume_selections_and_other_module_theorems_are_scoped_cleanly() {
        let base =
            "---- MODULE Base ----\nEXTENDS Naturals, TLC\nTHEOREM Foo == PrintT(\"foo\")\n====\n";
        let main = "---- MODULE M ----\nEXTENDS Naturals, TLC\nB == INSTANCE Base\nVARIABLE x\nTHEOREM T == PrintT(\"t1\") /\\ PrintT(\"t2\")\nASSUME A == PrintT(\"a1\") /\\ PrintT(\"a2\")\nFoo == PrintT(\"foo\")\nDef == PrintT(\"d1\") /\\ PrintT(\"d2\")\nInit == x = 0 /\\ (IF x = 1 THEN T!1 /\\ A!1 /\\ Def!1 ELSE TRUE)\nNext == x' = x\n====\n";
        let prog = load_case(
            "theorem_scope",
            &[("Base", base), ("M", main)],
            "M",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("loads");
        let defined_at_startup: Vec<&str> = prog
            .plan
            .startup
            .steps
            .iter()
            .filter_map(|s| match s.kind {
                StartupKind::Define(id, _) => Some(prog.hir.ops[id].name.as_str()),
                StartupKind::Substitute { .. } => None,
            })
            .collect();
        assert!(
            defined_at_startup.contains(&"Foo"),
            "{defined_at_startup:?}"
        );
        assert!(
            defined_at_startup.contains(&"Def"),
            "{defined_at_startup:?}"
        );
        for skipped in ["T", "T!:", "T!1", "A", "A!1", "Def!1", "B!Foo", "B!Foo!:"] {
            assert!(
                !defined_at_startup.contains(&skipped),
                "{skipped} must not run at startup: {defined_at_startup:?}"
            );
        }
    }

    #[test]
    fn unscoped_cfg_overrides_follow_tlc_instance_declaration_scoping() {
        type InstCase = (
            &'static str,
            &'static [(&'static str, &'static str)],
            &'static str,
            &'static str,
        );
        let cases: &[InstCase] = &[
            (
                "named_separate",
                &[
                    ("Inner", "---- MODULE Inner ----\nVal == 1\n====\n"),
                    (
                        "NamedSeparate",
                        "---- MODULE NamedSeparate ----\nVARIABLE x\nVal == 2\nI == INSTANCE Inner\nInit == x = <<Val, I!Val>>\nNext == UNCHANGED x\nInv == x = <<99, 1>>\n====\n",
                    ),
                ],
                "NamedSeparate",
                "CONSTANT Val = 99\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            ),
            (
                "named_shared_base",
                &[
                    ("Base", "---- MODULE Base ----\nVal == 1\n====\n"),
                    (
                        "Other",
                        "---- MODULE Other ----\nEXTENDS Base\nRead == Val\n====\n",
                    ),
                    (
                        "NamedSharedBase",
                        "---- MODULE NamedSharedBase ----\nEXTENDS Base\nVARIABLE x\nI == INSTANCE Other\nInit == x = <<Val, I!Val, I!Read>>\nNext == UNCHANGED x\nInv == x = <<99, 1, 99>>\n====\n",
                    ),
                ],
                "NamedSharedBase",
                "CONSTANT Val = 99\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            ),
            (
                "named_replace",
                &[
                    (
                        "Inner",
                        "---- MODULE Inner ----\nVARIABLE x\nInit == x = 1\n====\n",
                    ),
                    (
                        "NamedReplace",
                        "---- MODULE NamedReplace ----\nVARIABLE x\nInit == x = 2\nMCInit == x = 3\nI == INSTANCE Inner\nNext == UNCHANGED x\nInv == x = 3 /\\ ~I!Init\n====\n",
                    ),
                ],
                "NamedReplace",
                "CONSTANT Init <- MCInit\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            ),
        ];
        for (tag, files, main, cfg) in cases {
            let dir = std::env::temp_dir()
                .join(format!("warpspec-interp-inst-{tag}-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).expect("create tempdir");
            for (name, body) in *files {
                std::fs::write(dir.join(format!("{name}.tla")), body).expect("write tla");
            }
            let spec = dir.join(format!("{main}.tla"));
            let cfg_path = dir.join(format!("{main}.cfg"));
            std::fs::write(&cfg_path, cfg).expect("write cfg");
            let res = crate::check(
                &spec,
                &cfg_path,
                &Options::default(),
                crate::Limits::default(),
            );
            let _ = std::fs::remove_dir_all(&dir);
            let run = res.unwrap_or_else(|e| panic!("{tag}: {e:?}"));
            assert_eq!(
                run.verdict,
                crate::Verdict::Passed,
                "{tag}: {:?}",
                run.verdict
            );
            assert_eq!(
                (run.stats.distinct, run.stats.generated, run.stats.depth),
                (1, 2, 1),
                "{tag}"
            );
        }
    }

    #[test]
    fn unused_unbounded_choose_in_startup_is_ignored_like_tlc_and_evaluated_one_raises() {
        let dir =
            std::env::temp_dir().join(format!("warpspec-interp-unbounded-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create tempdir");
        std::fs::write(
            dir.join("Inner.tla"),
            "---- MODULE Inner ----\nCONSTANT V\nNone == CHOOSE v : v \\notin V\n====\n",
        )
        .expect("write Inner");
        std::fs::write(
            dir.join("Unused.tla"),
            "---- MODULE Unused ----\nCONSTANT V\nVARIABLE x\nP == INSTANCE Inner\nNone == CHOOSE v : v \\notin V\nInit == x = 0\nNext == UNCHANGED x\n====\n",
        )
        .expect("write Unused");
        std::fs::write(
            dir.join("Unused.cfg"),
            "CONSTANT V = {1}\nCONSTANT None = None\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("write Unused cfg");
        let run = crate::check(
            &dir.join("Unused.tla"),
            &dir.join("Unused.cfg"),
            &Options::default(),
            crate::Limits::default(),
        )
        .expect("unused P!None must not refuse startup");
        assert_eq!(run.verdict, crate::Verdict::Passed);
        assert_eq!(
            (run.stats.distinct, run.stats.generated, run.stats.depth),
            (1, 2, 1)
        );

        std::fs::write(
            dir.join("Used.tla"),
            "---- MODULE Used ----\nEXTENDS TLC\nVARIABLE x\nBad == CHOOSE v : PrintT(\"nope\") /\\ v # 1\nInit == x = Bad\nNext == UNCHANGED x\n====\n",
        )
        .expect("write Used");
        std::fs::write(
            dir.join("Used.cfg"),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("write Used cfg");
        let run = crate::check(
            &dir.join("Used.tla"),
            &dir.join("Used.cfg"),
            &Options::default(),
            crate::Limits::default(),
        )
        .expect("evaluated unbounded CHOOSE returns TLC eval verdict");
        assert!(
            matches!(run.verdict, crate::Verdict::InitError { .. }),
            "expected InitError, got {:?}",
            run.verdict
        );
        assert!(
            run.prints.is_empty(),
            "body must not evaluate: {:?}",
            run.prints
        );
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn constant_view_check_matches_tlc_state_level_builtins() {
        let print_t = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == x \\in {0, 1}\nNext == x' = x\nV == PrintT(1)\n====\n";
        let err = match load_case(
            "const_view_printt",
            &[("M", print_t)],
            "M",
            "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n",
        ) {
            Err(e) => e,
            Ok(_) => panic!("PrintT(1) is a constant VIEW in TLC and must be refused"),
        };
        assert!(
            matches!(err, Stop::Unsupported(ref m) if m.contains("a constant")),
            "{err:?}"
        );

        let tlc_get = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == x \\in {0, 1}\nNext == x' = x\nV == TLCGet(\"level\")\n====\n";
        load_case(
            "state_view_tlcget",
            &[("M", tlc_get)],
            "M",
            "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("TLCGet VIEW is accepted by TLC");
    }

    #[test]
    fn non_bfs_modes_refuse_possible() {
        let dir = std::env::temp_dir().join(format!(
            "warpspec_interp_non_bfs_possible_{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp dir");
        let spec = dir.join("M.tla");
        let cfg = dir.join("M.cfg");
        std::fs::write(
            &spec,
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nNever == x = 1\n====\n",
        )
        .expect("write spec");
        std::fs::write(&cfg, "INIT Init\nNEXT Next\n_POSSIBLE Never\n").expect("write cfg");

        let conform_err = crate::conform(
            &spec,
            &cfg,
            &crate::ConformOptions {
                log_text: "{\"x\": 0}\n".into(),
                hidden: 0,
                stutter: false,
                invariants: true,
                max_frontier: 16,
                nearest: 0,
                behavior: false,
            },
            crate::RunConfig::recorded(Options::default(), crate::Limits::default()),
        )
        .expect_err("conform must refuse _POSSIBLE");
        assert!(
            matches!(
                conform_err,
                crate::ConformStop::Stop(Stop::Unsupported(ref m)) if m.contains("_POSSIBLE")
            ),
            "{conform_err:?}"
        );

        let sim_err = crate::simulate(
            &spec,
            &cfg,
            &crate::SimOptions {
                traces: 1,
                depth: 2,
                seed: 1,
                startup_seed: 1,
                replay: None,
                refuse_draws: false,
                file: None,
                workers: 1,
                per_worker: None,
            },
            crate::RunConfig::recorded(Options::default(), crate::Limits::default()),
        )
        .expect_err("simulate must refuse _POSSIBLE");
        assert!(
            matches!(sim_err, Stop::Unsupported(ref m) if m.contains("_POSSIBLE")),
            "{sim_err:?}"
        );

        let cont_opts = Options {
            continue_search: true,
            ..Options::default()
        };
        let cont_err = crate::check(&spec, &cfg, &cont_opts, crate::Limits::default())
            .expect_err("--continue must refuse _POSSIBLE");
        assert!(
            matches!(cont_err, Stop::Unsupported(ref m) if m.contains("_POSSIBLE")),
            "{cont_err:?}"
        );

        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// Who runs the cfg's ALIAS and POSTCONDITIONs once a breadth-first check ends
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FinalizerOwner {
    /// The check, on its own machine, in TLC's order ([`crate::finalize`])
    #[default]
    Interpreter,
    /// The caller, which orders them after finalizers of its own (`_POSSIBLE`, `-dumpTrace`)
    Caller,
}
