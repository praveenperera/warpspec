//! The loaded program and its shared frozen half, plus metadata types the checker and
//! finalizers read

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::sync::{Arc, OnceLock};

use warpspec_sema::hir::{ConstId, Expr, ExprId, ExprKind, Literal, Name, OpId};
use warpspec_sema::plan::{CheckPlan, ResolvedProgram};
use warpspec_sema::projection::ViewProjection;
use warpspec_sema::whole::WholeReads;
use warpspec_tlc_value::order::SharedNames;

use super::options::AfterAssigned;
use super::possible::{PossibleChecks, ProgramCheck};
use super::{locations, sites, view};
use crate::constraints::WrittenConstraints;
use crate::error::R;
use crate::eval::{CachePlan, OpCache};
use crate::value::{Atom, Interner, Value};

/// Source location reported by `TLCGet("spec")` entries (`[beginLine, beginColumn, endLine,
/// endColumn, module]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecLoc {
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
    pub parts: Vec<Option<InitSource>>,
    pub node: InitNode,
}

/// How TLC enumerates the initial states of an expression, which words its error where the
/// expression is no Boolean (`Tool.getInitStates`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum InitNode {
    /// A number or string, which is no application at all
    Literal,
    /// A function or sequence applied to its argument
    Applied,
    /// An operator TLC evaluates itself, such as the selection of a record's field
    BuiltIn,
    /// A name or the application of an operator TLC looks up
    LookedUp,
}

impl InitNode {
    pub(super) fn of(a: &warpspec_syntax::lower::Ast) -> Self {
        use warpspec_syntax::lower::Ast;
        match a {
            Ast::Num(_) | Ast::Str(_) => Self::Literal,
            Ast::App(..) => Self::Applied,
            Ast::Bool(_) | Ast::Ident(_) | Ast::Apply(..) | Ast::Intrinsic(..) | Ast::Neg(_) => {
                Self::LookedUp
            }
            Ast::Bin(
                "=" | "#" | "\\in" | "\\notin" | "\\subseteq" | "=>" | "<=>" | "\\cup" | "\\cap"
                | "\\",
                ..,
            ) => Self::BuiltIn,
            Ast::Bin(..) => Self::LookedUp,
            _ => Self::BuiltIn,
        }
    }
}

/// One action/predicate/variable entry inside `TLCGet("spec")`.
#[derive(Clone, Debug)]
pub(crate) struct SpecEntry {
    pub(crate) name: String,
    pub(crate) loc: SpecLoc,
}

impl SpecEntry {
    /// An initial predicate the SPECIFICATION writes in place, as TLC captions it
    /// (`TLCStateInfo.toInfo`)
    pub(super) fn unnamed_init(loc: &SpecLoc) -> Self {
        Self {
            name: "Initial predicate".into(),
            loc: loc.clone(),
        }
    }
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

/// Exact filesystem dependencies inspected while loading a spec, recorded by the loader
/// itself so caches verify the same files and absent-shadow candidates without duplicating
/// module resolution
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SourceDeps {
    /// Exact bytes read for the root spec file
    pub root_bytes: Vec<u8>,
    /// Exact bytes read for the cfg file
    pub cfg_bytes: Vec<u8>,
    /// Non-root on-disk files read during loading and shadow checks, with their exact bytes
    pub files: Vec<(PathBuf, Vec<u8>)>,
    /// Candidate `.tla` and `.class` paths probed and observed absent during loading
    pub absent_paths: Vec<PathBuf>,
}

/// A spec and its cfg, ready to check, as one machine reads it: the [`FrozenProgram`] every
/// machine of the run shares, and what this machine alone holds of it, its interner, the atoms
/// of the program's strings in that interner, the cfg constants' values and its caches
pub struct Program {
    pub(crate) modules: Vec<PathBuf>,
    pub(crate) source_deps: Arc<SourceDeps>,
    pub(super) frozen: Arc<FrozenProgram>,
    pub(crate) interner: Interner,
    /// The field names of every result record IOUtils gives, which its class holds in one array
    pub(crate) exec_names: SharedNames,
    /// The atom of each string the program states, by [`Name`], in this program's interner
    pub(super) atoms: Vec<Atom>,
    /// What the machine keeps of each operator between evaluations, by its id's index
    pub(crate) caches: Vec<crate::eval::OpCache>,
    /// The values the cfg gives constants, by [`ConstId`]
    pub(crate) consts: Vec<Value>,
}

impl FrozenProgram {
    /// Whether some expression may read the whole recursive function `id` startup keeps, after
    /// which TLC holds it built
    pub(crate) fn may_read_whole(&self, id: OpId) -> bool {
        let ops = &self.hir.ops;
        let kept = |op: OpId| ops[op].startup.keeps_domain().then_some(op);
        self.whole_reads
            .get_or_init(|| WholeReads::of(ops, &self.plan, kept))
            .contains(id)
    }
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
        let consts = store.cfg_constants(&ranked, &interner, frozen.integers)?;
        let atoms = frozen.hir.names.texts().map(|t| interner.atom(t)).collect();
        let caches = frozen.cache_plan.iter().map(OpCache::of).collect();
        Ok(Program {
            modules: Vec::new(),
            source_deps: Arc::default(),
            frozen,
            interner,
            exec_names: SharedNames::default(),
            atoms,
            caches,
            consts,
        })
    }

    /// Refuses once an evaluation read what TLC's Java decides by accident: the order of names
    /// whose relative order is not known, or a value under a name the Java sorted away from it
    #[inline]
    pub(crate) fn check_order(&self) -> Result<(), String> {
        self.interner.check_order()?;
        self.exec_names.check().map_err(String::from)
    }

    /// What this program shares with every machine of the run
    pub(crate) fn frozen(&self) -> &Arc<FrozenProgram> {
        &self.frozen
    }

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

    /// Whether `id`, which TLC computes at startup, reads a state (`OpDef::startup_reads_state`)
    pub(crate) fn reads_state(&self, id: OpId) -> bool {
        self.hir.ops[id].startup_reads_state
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
    pub(crate) module_name: String,
    pub(crate) integers: crate::IntegerPolicy,
    /// The spec's names bound once: variables, operators and the cfg's constants
    pub(crate) hir: ResolvedProgram,
    /// The state variables in the order TLC's state holds them
    pub(crate) state_order: Vec<usize>,
    /// The cfg's parts the check evaluates, and TLC's startup order
    pub(crate) plan: CheckPlan,
    /// Which values a machine keeps of each operator, by its id's index
    pub(crate) cache_plan: Vec<CachePlan>,
    /// The recursive functions startup keeps that some expression may read whole, found at the
    /// first key whose answer depends on it
    pub(crate) whole_reads: OnceLock<WholeReads>,
    /// Whether some definition reaches a `TLCEval` that TLC computes apart from the state it
    /// is written for ([`crate::tlc_eval`]), so what TLC's `Context` binds is worth tracking
    pub(crate) detached_evals: bool,
    pub(crate) init_sources: Vec<InitSource>,
    /// The last conjunct of Init, whose action TLC's simulator attaches to each initial state
    pub(crate) last_init: Option<SpecEntry>,
    pub(crate) locations: locations::Locations,
    /// The operator parameter each application names, as TLC names an undefined operator
    pub(crate) applied_parameters: HashMap<ExprId, Arc<str>>,
    /// The operators TLC computes in Java, by a method that casts each argument to a value
    pub(crate) java_operators: HashSet<OpId>,
    pub(crate) has_specification: bool,
    /// The SPECIFICATION's conjuncts that name a constant, in order, which TLC evaluates as it
    /// reads the spec
    pub(crate) spec_checks: Vec<SpecConstant>,
    /// The condition on which TLC finds the SPECIFICATION's next-state actions as `plan.next`
    /// splits them ([`super::action_split::ActionSplit::reached`]), where startup decides it
    pub(crate) spec_split: Option<Expr>,
    pub(crate) action_source: crate::action::split::Source,
    /// The cfg's PROPERTY parts, in cfg order, resolved into invariants, initial predicates,
    /// action properties, and temporal formulas once startup has run
    pub(crate) prop_parts: Vec<PropPart>,
    /// Source locations of heap-allocated `And` conjuncts and `\A` bodies reachable from
    /// `PropPart::Opaque`, keyed by the node's [`ExprId`]
    pub(crate) prop_locs: HashMap<ExprId, String>,
    /// Bodies of named predicates, as SANY identifies a non-Boolean result
    pub(crate) check_locations: HashMap<ExprId, String>,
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
    /// Whether a finished breadth-first search looks for cycles ([`super::Options::cycle_search`])
    pub(crate) cycle_search: warpspec_abi::check_order::CycleSearch,
    /// The constraints as lowered, which only the set startup keeps may read
    pub(crate) written_constraints: WrittenConstraints,
    /// Whether the cfg names `_POSSIBLE` predicates, whose `_Track` the constraints end with
    pub(crate) possible: bool,
    /// Whether the generator can read the printed states back as values
    pub(crate) replay_trace: bool,
    /// What each operator may do beyond computing a value, which every decision that depends
    /// on it reads
    pub(crate) uses: crate::uses::Analysis,
    /// TLC's `-fp` ([`super::Options::fp`])
    pub(crate) fp: Option<u8>,
    /// TLC's `-seed` ([`super::Options::seed`])
    pub(crate) seed: Option<u64>,
    /// The simulator also knows the seed when the user supplied none
    pub(crate) simulation_seed: Option<u64>,
    /// Threads the search may use ([`super::Options::workers`])
    pub(crate) workers: u32,
    /// Workers TLC is taken to run the check on ([`super::Options::tlc_workers`])
    pub(crate) tlc_workers: u32,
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
    pub(crate) view_projection: ViewProjection,
    /// How `-view` prints the states of a counterexample, where the cfg names a VIEW
    pub(crate) view_trace: Option<view::ViewTrace>,
    /// Whether any `ACTION_CONSTRAINT` reaches `TLCExt!PickSuccessor`
    pub(crate) uses_pick_successor: bool,
    /// How many strings and names were interned when the spec loaded, before evaluation
    /// made any
    pub(crate) interned_at_load: usize,
    pub(crate) check_deadlock: bool,
    /// The distinct states past which the search starts no further level (`--slots`)
    pub(crate) slots: Option<u64>,
    /// What Next does with its conjuncts once every variable is assigned
    pub(crate) after_assigned: AfterAssigned,
    /// TLC's `-maxSetSize` bound on constructed enumerated sets (default 1,000,000)
    pub(crate) max_set_size: u64,
    pub(crate) observe_counterexample: warpspec_abi::trace_recovery::WorkerObservers,
    /// Whether the check runs the cfg's ALIAS and POSTCONDITIONs itself ([`super::FinalizerOwner`])
    pub(crate) finalizes: bool,
    /// Collect per-action coverage counts (`--coverage`)
    pub(crate) coverage: bool,
    /// Write explored states / state graph (`--dump-dot`, `--dump-states`)
    pub(crate) dump: Option<crate::diag::DumpOption>,
    /// The checks the command line adds, which TLC makes before the cfg's
    pub(crate) command_checks: Vec<ProgramCheck>,
    /// Where the spec writes its actions, kept for a run whose coverage or trace dumps name
    /// them
    pub(crate) sites: Option<sites::Sites>,
    /// Continue searching past invariant/deadlock violations (`--continue`)
    pub(crate) continue_search: Option<warpspec_abi::check_order::ContinueExitPolicy>,
    /// How the check walks random behaviors, none where it searches
    pub(crate) walk: Option<crate::WalkKind>,
    /// The bound is set before ASSUMEs because DFID exposes different TLCGet counters
    pub(crate) dfid: Option<std::num::NonZeroU32>,
    /// Java system properties (`-Dname=value`) and profile (`Native` vs `Java`), controlling
    /// `TLCGet("-D...")` and action composition (`\cdot`)
    pub(crate) jvm: warpspec_sema::JvmProperties,
    /// Whether TLC generates trace-exploration specs (`SpecTE`, which normalizes reported
    /// non-empty `CounterExample` records and interns `"state"` before `"action"`; `false`
    /// under `-noGenerateSpecTE` / `-noTE` / `-tool` / `-continue` and `*_TTrace*` specs)
    pub(crate) generate_spec_te: bool,
    /// Whether caught messages are framed inside ALIAS values
    pub(crate) tool_messages: bool,
    /// Why each PROPERTY is checked as it is, as the generator words it
    pub(crate) notes: Vec<String>,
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
    /// A declaration TLC's lookup finds in place of a definition, a state variable's, by the
    /// name the spec gives it, with where it is declared
    Declaration(String, String),
    /// `[]P` in SPECIFICATION where `P` is a SANY `OpApplNode` at constant or state level
    /// (`SpecProcessor.processConfigSpec`, `EC.TLC_LIVE_CANNOT_HANDLE_FORMULA`, exit 255)
    CannotHandleFormula { spec: String, loc: String },
    /// An action-level conjunct other than `[][Next]_vars`, by its location
    ActionConjunct(String),
    /// The subscript of `[][Next]_vars` forms a cycle in TLC's `SpecProcessor.SubscriptCollector`,
    /// where TLC unconditionally throws `StackOverflowError` (exit 255) before checking states
    SubscriptCycle,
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

/// Which interpreter runner is loading the spec, which governs whether `_POSSIBLE` is admitted
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LoadMode {
    /// Breadth-first search (`check::run`), which tracks `_POSSIBLE` predicates during search
    /// and reports per-worker register snapshots (except under `--continue` or `--simulate`).
    /// Its caller finalizes it, and says whether a finalizer reads the counterexample
    /// ([`super::Options::counterexample`])
    Bfs,
    /// Breadth-first search whose finalizers are the cfg's own, run in the interpreter
    /// ([`crate::run`]): a POSTCONDITION reads the counterexample
    Finalized,
    /// Random-walk simulation (`simulate::run`), which does not check `_POSSIBLE` witnesses,
    /// whose draws start from `seed` where the simulator knows it
    Simulate { seed: Option<u64> },
    /// Trace conformance (`conform::run`), which does not check `_POSSIBLE` witnesses
    Conform,
}
