//! Loading a spec and its cfg into a [`Program`]: SANY's checks, each loaded module lowered,
//! its INSTANCEs expanded, every definition in one namespace and compiled, and the cfg's
//! constants, behavior and checks bound
//!
//! Anything the interpreter does not evaluate as TLC does is refused with
//! [`Fault::Unsupported`] rather than guessed: a spec SANY rejects, a cfg it cannot read or
//! that names what the spec does not define, a parameterized or unexpandable INSTANCE that is
//! used, two definitions of one name that mean different things, unresolved copied names,
//! and the operators TLC computes in Java. A PROPERTY's temporal conjuncts and the
//! SPECIFICATION's fairness are kept as written for the liveness pass (`live.rs`), which
//! refuses what it does not check as TLC does

use std::cell::{Cell, RefCell};
use std::collections::{BTreeSet, HashMap, HashSet};
use std::ops::Range;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;

use warpspec_sema::MAX_SPLIT_DEPTH;
use warpspec_sema::binding::{
    Binding, BodySource, DeclKind, DeclSource, InitialBindings, LookupSite, Meaning, Resolution,
    Source, TableId, WrittenOpId,
};
use warpspec_sema::cfg::cfg_names;
use warpspec_sema::evaluation::DefinitionSlot;
use warpspec_sema::level::{
    self, AstLevelContext, Global, JavaOp, Level, LevelSemantics, LexScope, ModuleNames, Resolved,
};
use warpspec_sema::liveness::{self, Property, SpecBox};
use warpspec_sema::overrides::JavaOverride;
use warpspec_sema::resolve::{Occurrence, ReferenceError, References, Target};
use warpspec_sema::scopes::{Scopes, Unkept, local_names, sany_levels};
use warpspec_sema::shadow::{
    JAVA_STANDARD, Loaded, PROOF_OR_REALS as PROOF, STANDARD, modified_java_bundled_in,
    source_only_copy,
};
use warpspec_sema::{LoadedModules, PlanError, PlanRefusal, SpecProcessor};
use warpspec_syntax::cfg::{self, Config, Constant};
use warpspec_syntax::lower::{self, Ast, Def, Module, QualifiedName};
use warpspec_syntax::resolved::DeclKey;
use warpspec_syntax::{Library, SearchDir, check_file};

use crate::bundled;
use crate::check::Stop;
use crate::constraints::WrittenConstraints;
use crate::error::{Fault, R};
use crate::eval::{CachePlan, MemoShape, OpCache};
use crate::value::{Atom, Budget, Interner, Value};
use warpspec_sema::hir::{
    BuiltinId, ConstId, Expr, ExprId, ExprKind, JavaNative, Literal, Name, NameTable, OpDef, OpId,
    Ops, VarId,
};
use warpspec_sema::plan::{
    BehaviorSelection, CfgOp, CfgTarget, CheckPlan, ConfigReference, ConfigSteps,
    ConstantSubstitution, DefinitionSite, Destination, GeneratedModule, ModuleWalk,
    ResolvedProgram, StartupError, StartupPlan, StartupStep, SubstituteFailure, WrittenReads,
};
use warpspec_sema::projection::ViewProjection;
use warpspec_sema::resolve::{AppliedParameters, DefScope, FreshScopes, Globals, Resolver, Scope};

mod bindings;
mod locals;
mod locations;
pub(crate) mod sites;
pub(crate) mod view;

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
    pub(crate) modules: Vec<PathBuf>,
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
        let consts = store.cfg_constants(&ranked, &interner, frozen.integers)?;
        let atoms = frozen.hir.names.texts().map(|t| interner.atom(t)).collect();
        let caches = frozen.cache_plan.iter().map(OpCache::of).collect();
        Ok(Program {
            modules: Vec::new(),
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
    pub(crate) module_name: String,
    pub(crate) integers: crate::IntegerPolicy,
    /// The spec's names bound once: variables, operators and the cfg's constants
    pub(crate) hir: ResolvedProgram,
    /// The cfg's parts the check evaluates, and TLC's startup order
    pub(crate) plan: CheckPlan,
    /// Which values a machine keeps of each operator, by its id's index
    pub(crate) cache_plan: Vec<CachePlan>,
    pub(crate) init_sources: Vec<InitSource>,
    pub(crate) locations: locations::Locations,
    /// The operator parameter each application names, as TLC names an undefined operator
    pub(crate) applied_parameters: HashMap<ExprId, Arc<str>>,
    /// The operators TLC computes in Java, by a method that casts each argument to a value
    pub(crate) java_operators: HashSet<OpId>,
    pub(crate) has_specification: bool,
    pub(crate) fingerprint_source: Option<FingerprintSource>,
    /// The SPECIFICATION's conjuncts that name a constant, in order, which TLC evaluates as it
    /// reads the spec
    pub(crate) spec_checks: Vec<SpecConstant>,
    /// The condition on which TLC finds the SPECIFICATION's next-state actions as `plan.next`
    /// splits them ([`ActionSplit::reached`]), where startup decides it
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
    /// The constraints as lowered, which only the set startup keeps may read
    pub(crate) written_constraints: WrittenConstraints,
    /// Whether the cfg names `_POSSIBLE` predicates, whose `_Track` the constraints end with
    pub(crate) possible: bool,
    /// Whether the generator can read the printed states back as values
    pub(crate) replay_trace: bool,
    /// What each operator may do beyond computing a value, which every decision that depends
    /// on it reads
    pub(crate) uses: crate::uses::Analysis,
    /// TLC's `-fp` ([`Options::fp`])
    pub(crate) fp: Option<u8>,
    /// TLC's `-seed` ([`Options::seed`])
    pub(crate) seed: Option<u64>,
    /// The simulator also knows the seed when the user supplied none
    pub(crate) simulation_seed: Option<u64>,
    /// Threads the search may use ([`Options::workers`])
    pub(crate) workers: u32,
    /// Workers TLC is taken to run the check on ([`Options::tlc_workers`])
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
    /// The checks the command line adds, which TLC makes before the cfg's
    pub(crate) command_checks: Vec<ProgramCheck>,
    /// Where the spec writes its actions, kept for a run whose coverage or trace dumps name
    /// them
    pub(crate) sites: Option<sites::Sites>,
    /// Continue searching past invariant/deadlock violations (`--continue`)
    pub(crate) continue_search: Option<warpspec_abi::check_order::ContinueExitPolicy>,
    /// True when running under `--simulate`, so `TLCGet("config").mode` returns `"simulate"`
    pub(crate) simulate_mode: bool,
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

impl SpecPart<'_> {
    /// The definition of the module the part names, if it is a name no LET or parameter binds
    fn global_name(&self) -> Option<String> {
        match self.ast {
            Ast::Ident(n) if spec_lookup(&self.scope, n).is_none() => Some(n.to_string()),
            _ => None,
        }
    }
}

/// The parameters and LET definitions around a part of a SPECIFICATION, innermost first;
/// TLA+ forbids shadowing, so a name is bound once
type SpecScope<'b> = Option<Rc<SpecFrame<'b>>>;

struct SpecFrame<'b> {
    binding: SpecBinding<'b>,
    up: SpecScope<'b>,
}

/// What one frame of a [`SpecScope`] binds
enum SpecBinding<'b> {
    /// A parameter of an applied operator, to the argument in the caller's scope
    Param(&'b str, &'b Ast, SpecScope<'b>),
    /// An operator parameter, to the name of an operator or a LAMBDA in the caller's scope
    Operator(&'b str, &'b Ast, SpecScope<'b>),
    /// The definitions of a LET, each read in the scope this frame heads
    Let(&'b [Arc<Def>]),
}

/// What a name in a [`SpecScope`] stands for, with the scope to read that in
enum SpecBound<'s, 'b> {
    /// The argument of a parameter, which the frame binds
    Param(&'s SpecFrame<'b>, &'b Ast, &'s SpecScope<'b>),
    /// The name of an operator or the LAMBDA the frame binds an operator parameter to
    Operator(&'s SpecFrame<'b>, &'b Ast, &'s SpecScope<'b>),
    /// A LET definition
    Let(&'b Arc<Def>, &'s SpecScope<'b>),
}

fn spec_lookup<'s, 'b>(mut scope: &'s SpecScope<'b>, n: &str) -> Option<SpecBound<'s, 'b>> {
    while let Some(f) = scope {
        match &f.binding {
            SpecBinding::Param(p, arg, s) if *p == n => return Some(SpecBound::Param(f, arg, s)),
            SpecBinding::Operator(p, arg, s) if *p == n => {
                return Some(SpecBound::Operator(f, arg, s));
            }
            SpecBinding::Let(defs) => {
                if let Some(d) = defs.iter().rev().find(|d| d.name == n) {
                    return Some(SpecBound::Let(d, scope));
                }
            }
            SpecBinding::Param(..) | SpecBinding::Operator(..) => {}
        }
        scope = &f.up;
    }
    None
}

/// What an instance substitutes for an operator constant, read as TLC reads it where the
/// constant is passed on as an operator
///
/// An expansion turns `WITH F <- G` into the helper `I!__sub_F(a, b) == G(a, b)`, and a
/// parameterized instance passes an operator on as `LAMBDA a, b : I!G(p, a, b)`. TLC has
/// neither: `Tool.lookup` follows the substitution to what `G` itself names, which for a
/// definition whose body is a numeral or a string is the literal attached to that body, and no
/// Java method takes a literal for an operator. Each such argument is therefore the operator
/// at the end of its helpers. A LAMBDA the source writes keeps its own body, as TLC keeps it
///
/// That operator can be a parameter of a definition around the instance, `T(Op(_, _)) == LET I
/// == INSTANCE M WITH F <- Op IN ...`, where M may bind an `Op` of its own around the argument.
/// TLC tells the two apart by their nodes. Here the names must, so the outer one is renamed
///
/// A library module's definitions take no instance parameters either, so a parameterized
/// instance in a LET calls each with the arguments its module writes, and so reaches the Java
/// method TLC computes it with
struct PassedOperators<'l, 'a> {
    loader: &'l Loader<'a>,
    /// The names bound around the expression being read, outermost first
    scope: Vec<(String, ScopedName)>,
    /// The call that gives fewer arguments than its instance has parameters, which no checked
    /// spec holds
    malformed: Option<String>,
}

#[derive(Clone)]
enum ScopedName {
    /// A LET definition, with the length of the scope its body reads
    Def(Arc<Def>, usize),
    /// An operator parameter, with the name its definition now gives it
    Operator(String),
    /// A bound variable or a value parameter
    Value,
}

/// What the helpers around an operator argument end in
#[derive(Clone)]
enum PassedOperator {
    /// A definition of these parameters whose body is this literal
    Literal(Vec<String>, Ast),
    /// The operator parameter bound at this position of the scope
    Parameter(usize),
    /// Any other operator, which its helpers apply as TLC does
    Applied,
}

impl PassedOperators<'_, '_> {
    /// Rewrites the operator arguments of every loaded definition
    fn rewrite(loader: &mut Loader<'_>) -> L<()> {
        let mut rewritten = Vec::new();
        for (id, d) in loader.defs.iter().enumerate() {
            let mut params = Vec::new();
            let bind = |reader: &mut PassedOperators<'_, '_>| params = reader.bind_params(d);
            if let Some(body) = Self::expression(loader, &d.name, &d.body, bind)? {
                rewritten.push((id, params, body));
            }
        }
        for (id, params, body) in rewritten {
            let d = &loader.defs[id];
            let read = Arc::new(Def {
                name: d.name.clone(),
                params,
                op_arity: d.op_arity.clone(),
                body,
                in_recursive: d.in_recursive,
                origin: d.origin.clone(),
                instance: d.instance,
            });
            let loaded = std::mem::replace(&mut loader.defs[id], read);
            loader.rewritten.insert(OpId::from_index(id), loaded);
        }
        Ok(())
    }

    /// `a`, which `at` holds, with its operator arguments rewritten inside the names `bind`
    /// binds, or None where it passes none on
    fn expression(
        loader: &Loader<'_>,
        at: &str,
        a: &Ast,
        bind: impl FnOnce(&mut PassedOperators<'_, '_>),
    ) -> L<Option<Ast>> {
        if !Self::passes_helper(a) {
            return Ok(None);
        }
        let mut reader = PassedOperators {
            loader,
            scope: Vec::new(),
            malformed: None,
        };
        bind(&mut reader);
        let read = reader.read(a);
        match reader.malformed {
            Some(why) => Err(Stop::Fault(format!("{at}: {why}"))),
            None => Ok((read != *a).then_some(read)),
        }
    }

    /// Whether `a` holds a name or a LAMBDA only an expansion makes for an operator argument,
    /// or a LET definition that takes an instance's parameters
    fn passes_helper(a: &Ast) -> bool {
        match a {
            Ast::Ident(n) => n.contains("!__sub_"),
            Ast::Lambda(ps, body) if Self::threaded(ps, body).is_some() => true,
            Ast::Let(defs, _)
                if defs
                    .iter()
                    .any(|d| lower::pinst::written_arity(d) < d.params.len()) =>
            {
                true
            }
            _ => lower::children(a).into_iter().any(Self::passes_helper),
        }
    }

    /// The definition and the instance's own arguments in the LAMBDA a parameterized instance
    /// makes to pass a definition of its module on
    fn threaded<'a>(ps: &[String], body: &'a Ast) -> Option<(&'a lower::Name, &'a [Ast])> {
        let Ast::Apply(n, args) = body else {
            return None;
        };
        let own = |p: &String| {
            p.strip_prefix(n.as_str())
                .is_some_and(|p| p.starts_with("!/"))
        };
        let instance = args.len().checked_sub(ps.len())?;
        ps.iter().all(own).then(|| (n, &args[..instance]))
    }

    /// Whether `a` binds `name` anywhere within it
    fn binds(a: &Ast, name: &str) -> bool {
        let named = |n: &String| n == name;
        let bound = match a {
            Ast::Let(defs, _) => defs
                .iter()
                .any(|d| named(&d.name) || d.params.iter().any(named)),
            Ast::Lambda(ps, _) => ps.iter().any(named),
            Ast::Quant(_, bs, _) | Ast::SetMap(_, bs) | Ast::FuncCons(bs, _) => {
                bs.iter().flat_map(|b| &b.names).any(named)
            }
            Ast::Choose(b, _) | Ast::SetFilter(b, _) => b.names.iter().any(named),
            _ => false,
        };
        bound || lower::children(a).into_iter().any(|c| Self::binds(c, name))
    }

    /// Binds the parameters of `d` around its body, and gives the names it now has for them:
    /// an operator parameter that the body binds again takes one nothing around or in it binds.
    /// The source cannot write such a body, so an expansion brought the second binding in
    fn bind_params(&mut self, d: &Def) -> Vec<String> {
        let mut params = Vec::with_capacity(d.params.len());
        for (p, &arity) in d.params.iter().zip(&d.op_arity) {
            let name = if arity > 0 && Self::binds(&d.body, p) {
                let original = lower::strip_hygiene_suffix(p);
                let taken = |n: &String| {
                    d.params.contains(n)
                        || self.scope.iter().any(|(bound, s)| {
                            bound == n || matches!(s, ScopedName::Operator(now) if now == n)
                        })
                        || Self::binds(&d.body, n)
                };
                (0..)
                    .map(|i| format!("{original}${i}"))
                    .find(|n| !taken(n))
                    .expect("a body binds finitely many names")
            } else {
                p.clone()
            };
            let bound = match arity {
                0 => ScopedName::Value,
                _ => ScopedName::Operator(name.clone()),
            };
            self.scope.push((p.clone(), bound));
            params.push(name);
        }
        params
    }

    /// The name an operator parameter now has where `a` reads it as `name`
    fn renamed(&self, name: &lower::Name) -> lower::Name {
        match self.lexical(name, self.scope.len()) {
            Some((_, ScopedName::Operator(now))) if *now != **name => {
                lower::Name::new(now.as_str())
            }
            _ => name.clone(),
        }
    }

    fn bind_values<'n>(&mut self, names: impl IntoIterator<Item = &'n String>) {
        let names = names.into_iter().map(|n| (n.clone(), ScopedName::Value));
        self.scope.extend(names);
    }

    /// The position and binding of `name` in the first `visible` names of the scope
    fn lexical(&self, name: &str, visible: usize) -> Option<(usize, &ScopedName)> {
        let at = self.scope[..visible].iter().rposition(|(n, _)| n == name)?;
        Some((at, &self.scope[at].1))
    }

    /// The definition `name` reads where `visible` names are bound around it, with how many
    /// are bound around its body, unless the cfg or a Java method stands in its place
    fn definition(&self, name: &str, visible: usize) -> Option<(&Arc<Def>, usize)> {
        match self.lexical(name, visible) {
            Some((_, ScopedName::Def(d, around))) => return Some((d, *around)),
            Some((_, ScopedName::Operator(_) | ScopedName::Value)) => return None,
            None => {}
        }
        let loader = self.loader;
        let &id = loader.index.get(name)?;
        let (module, original) = &loader.origins[id.index()];
        let d = &loader.defs[id.index()];
        let replaced = loader.ambiguous.contains_key(name)
            || loader.cfg_rebinds(id)
            || warpspec_sema::overrides::installed(module, original, d.params.len());
        (!replaced).then_some((d, 0))
    }

    /// The operator `name` passes on where `visible` names are bound around it, when a
    /// parameterized instance passes it `args` first
    fn passed(
        &self,
        name: &lower::Name,
        args: &[PassedOperator],
        visible: usize,
    ) -> PassedOperator {
        self.follow(name, args, visible, &mut Vec::new())
    }

    /// [`Self::passed`] for a name the helpers in `path` lead to. Helpers that lead back to one
    /// of themselves name no operator
    fn follow<'s>(
        &'s self,
        name: &lower::Name,
        args: &[PassedOperator],
        visible: usize,
        path: &mut Vec<&'s Arc<Def>>,
    ) -> PassedOperator {
        if let Some((at, ScopedName::Operator(_))) = self.lexical(name, visible) {
            return PassedOperator::Parameter(at);
        }
        let Some((d, around)) = self.definition(name, visible) else {
            return PassedOperator::Applied;
        };
        if !d.params.is_empty() && warpspec_sema::overrides::StartupLiteral::of(&d.body).is_some() {
            return PassedOperator::Literal(d.params.clone(), d.body.clone());
        }
        let Some((next, all)) = Self::substituted(d) else {
            return PassedOperator::Applied;
        };
        if path.iter().any(|led| Arc::ptr_eq(led, d)) {
            return PassedOperator::Applied;
        }
        let own = |n: &str| d.params.iter().position(|p| p == n);
        let argument = |i: usize| args.get(i).cloned().unwrap_or(PassedOperator::Applied);
        if let Some(i) = own(next) {
            return argument(i);
        }
        path.push(d);
        let args: Vec<_> = all
            .iter()
            .map(|a| match a {
                Ast::Ident(n) => match own(n) {
                    Some(i) => argument(i),
                    None => self.follow(n, &[], around, path),
                },
                _ => PassedOperator::Applied,
            })
            .collect();
        let operator = self.follow(next, &args, around, path);
        path.pop();
        operator
    }

    /// The operator the helper `d` of a substitution passes on, with the arguments it gives
    /// it; `F <- F` makes a helper of no parameters that names the instantiating module's F
    fn substituted(d: &Def) -> Option<(&lower::Name, &[Ast])> {
        match &d.body {
            Ast::Ident(n) if d.instance == lower::InstanceRole::Substitution => Some((n, &[])),
            Ast::Apply(_, args) => lower::passed_operator(d).map(|n| (n, args.as_slice())),
            _ => None,
        }
    }

    /// How many instance parameters the LET definition `d` takes without reading them: a
    /// library module declares no constant, so its definitions only hand them to each other,
    /// and the Java methods TLC puts in the place of some take none
    fn unread_params(&self, d: &Def) -> usize {
        match &d.origin {
            Some((module, _)) if self.loader.standard.library.contains(module) => {
                d.params.len() - lower::pinst::written_arity(d)
            }
            _ => 0,
        }
    }

    /// The argument that passes `operator` on, in the place of `helper`
    fn argument(&self, helper: &Ast, operator: PassedOperator) -> Ast {
        match operator {
            PassedOperator::Applied => helper.clone(),
            PassedOperator::Literal(params, body) => Ast::Lambda(params, Box::new(body)),
            PassedOperator::Parameter(at) => match &self.scope[at].1 {
                ScopedName::Operator(name) => Ast::Ident(lower::Name::new(name.as_str())),
                ScopedName::Def(..) | ScopedName::Value => helper.clone(),
            },
        }
    }

    fn read(&mut self, a: &Ast) -> Ast {
        let around = self.scope.len();
        match a {
            Ast::Ident(n) => {
                let helper = self.definition(n, around);
                if helper.is_none_or(|(d, _)| Self::substituted(d).is_none()) {
                    return Ast::Ident(self.renamed(n));
                }
                let operator = self.passed(n, &[], around);
                return self.argument(a, operator);
            }
            Ast::Lambda(ps, body) => {
                if let Some((n, args)) = Self::threaded(ps, body) {
                    let args: Vec<_> = args
                        .iter()
                        .map(|arg| match arg {
                            Ast::Ident(q) => self.passed(q, &[], around),
                            _ => PassedOperator::Applied,
                        })
                        .collect();
                    let operator = self.passed(n, &args, around);
                    if !matches!(operator, PassedOperator::Applied) {
                        return self.argument(a, operator);
                    }
                }
                self.bind_values(ps);
            }
            Ast::Apply(n, args) => {
                if let Some((_, ScopedName::Def(d, _))) = self.lexical(n, around) {
                    let Some(args) = args.get(self.unread_params(d)..) else {
                        self.malformed = Some(format!(
                            "{n} takes {} arguments but is given {}",
                            d.params.len(),
                            args.len()
                        ));
                        return a.clone();
                    };
                    if args.is_empty() {
                        return Ast::Ident(n.clone());
                    }
                    let args = args.iter().map(|x| self.read(x)).collect();
                    return Ast::Apply(n.clone(), args);
                }
                let args = args.iter().map(|x| self.read(x)).collect();
                return Ast::Apply(self.renamed(n), args);
            }
            Ast::Let(defs, body) => {
                let within = around + defs.len();
                for d in defs {
                    let bound = ScopedName::Def(d.clone(), within);
                    self.scope.push((d.name.clone(), bound));
                }
                let defs = defs
                    .iter()
                    .map(|d| {
                        let params = self.bind_params(d);
                        let body = self.read(&d.body);
                        self.scope.truncate(within);
                        let unread = self.unread_params(d);
                        Arc::new(Def {
                            name: d.name.clone(),
                            params: params[unread..].to_vec(),
                            op_arity: d.op_arity[unread..].to_vec(),
                            body,
                            in_recursive: d.in_recursive,
                            origin: d.origin.clone(),
                            instance: d.instance,
                        })
                    })
                    .collect();
                let body = self.read(body);
                self.scope.truncate(around);
                return Ast::Let(defs, Box::new(body));
            }
            // the sets are outside the names' scope, but no name bound beside them can also be
            // an operator read in them
            Ast::Quant(_, bs, _) | Ast::SetMap(_, bs) | Ast::FuncCons(bs, _) => {
                self.bind_values(bs.iter().flat_map(|b| &b.names));
            }
            Ast::Choose(b, _) | Ast::SetFilter(b, _) => self.bind_values(&b.names),
            _ => {}
        }
        let read = lower::map_children(a, &mut |c| self.read(c));
        self.scope.truncate(around);
        read
    }
}

/// `scope` with the definitions of a LET
fn spec_let<'b>(scope: &SpecScope<'b>, defs: &'b [Arc<Def>]) -> SpecScope<'b> {
    spec_bind(scope.clone(), SpecBinding::Let(defs))
}

fn spec_bind<'b>(up: SpecScope<'b>, binding: SpecBinding<'b>) -> SpecScope<'b> {
    Some(Rc::new(SpecFrame { binding, up }))
}

/// What an operator applied to arguments in a SPECIFICATION stands for, where TLC sees through
/// the application
struct SpecOperator<'b> {
    body: &'b Ast,
    /// The definition, which a LAMBDA has none of
    def: Option<&'b Def>,
    params: &'b [String],
    /// The scope the operator is defined in
    up: SpecScope<'b>,
}

impl<'b> SpecOperator<'b> {
    /// The scope of the body applied to `args` in `caller`; none where an operator parameter
    /// takes something other than a name or a LAMBDA
    fn call(self, args: &'b [Ast], caller: &SpecScope<'b>) -> Option<SpecScope<'b>> {
        let arities = self.def.map_or(&[][..], |d| &d.op_arity);
        let arities = arities.iter().copied().chain(std::iter::repeat(0));
        let formals = self.params.iter().zip(args).zip(arities);
        let up = self.up;
        formals.into_iter().try_fold(up, |up, ((p, arg), arity)| {
            let bound = match (arity, arg) {
                (0, _) => SpecBinding::Param(p, arg, caller.clone()),
                (_, Ast::Ident(_) | Ast::Lambda(..)) => {
                    SpecBinding::Operator(p, arg, caller.clone())
                }
                _ => return None,
            };
            Some(spec_bind(up, bound))
        })
    }
}

/// `scope` as SANY levels an expression read in it: a parameter is constant whatever its
/// argument is
fn spec_formal<'b>(scope: &SpecScope<'b>) -> SpecScope<'b> {
    const VALUE: &Ast = &Ast::Bool(true);
    let f = scope.as_ref()?;
    let binding = match &f.binding {
        SpecBinding::Param(p, ..) => SpecBinding::Param(p, VALUE, None),
        SpecBinding::Operator(p, ..) => SpecBinding::Operator(p, VALUE, None),
        SpecBinding::Let(defs) => SpecBinding::Let(defs),
    };
    spec_bind(spec_formal(&f.up), binding)
}

/// Every frame a name read in `scope` can reach, each after the frames it reads itself
fn spec_frames<'s, 'b>(scope: &'s SpecScope<'b>) -> Vec<&'s Rc<SpecFrame<'b>>> {
    fn visit<'s, 'b>(
        scope: &'s SpecScope<'b>,
        seen: &mut HashSet<*const SpecFrame<'b>>,
        out: &mut Vec<&'s Rc<SpecFrame<'b>>>,
    ) {
        let Some(f) = scope else { return };
        if !seen.insert(Rc::as_ptr(f)) {
            return;
        }
        visit(&f.up, seen, out);
        if let SpecBinding::Param(_, _, s) | SpecBinding::Operator(_, _, s) = &f.binding {
            visit(s, seen, out);
        }
        out.push(f);
    }
    let mut out = Vec::new();
    visit(scope, &mut HashSet::new(), &mut out);
    out
}

/// The definitions of `defs` whose names are in `names`, in order, through the bodies of the
/// ones kept, whose names join `names`
fn defs_read<'b>(defs: &'b [Arc<Def>], names: &mut HashSet<&'b str>) -> Vec<&'b Arc<Def>> {
    let mut kept = vec![false; defs.len()];
    loop {
        let mut more = false;
        for (d, kept) in defs.iter().zip(&mut kept) {
            if !*kept && names.contains(d.name.as_str()) {
                collect_ast_names(&d.body, names);
                (*kept, more) = (true, true);
            }
        }
        if !more {
            break;
        }
    }
    defs.iter()
        .zip(kept)
        .filter_map(|(d, kept)| kept.then_some(d))
        .collect()
}

/// The names a [`ClosedPart`] gives what its expression reads. An operator's body may read a
/// name another way than its caller does, so under a parameter each LET definition and
/// parameter gets a suffix, which the name of an action is shown without
/// ([`lower::strip_hygiene_suffix`])
enum ClosedNames<'b> {
    /// The names as written, which one lexical scope reads one way
    Written,
    /// A name for each frame of a parameter and each LET definition
    Apart {
        params: HashMap<*const SpecFrame<'b>, String>,
        defs: HashMap<(*const SpecFrame<'b>, *const Def), String>,
    },
}

impl<'b> ClosedNames<'b> {
    fn param(&self, f: &SpecFrame<'b>) -> Option<&String> {
        match self {
            ClosedNames::Written => None,
            ClosedNames::Apart { params, .. } => params.get(&std::ptr::from_ref(f)),
        }
    }

    /// The name of the definition `d` of the LET that heads `scope`; a LET in an operator
    /// applied twice is around the expression twice, once for each application
    fn def(&self, d: &Arc<Def>, scope: &SpecScope<'b>) -> Option<&String> {
        match self {
            ClosedNames::Written => None,
            ClosedNames::Apart { defs, .. } => {
                defs.get(&(Rc::as_ptr(scope.as_ref()?), Arc::as_ptr(d)))
            }
        }
    }

    /// The name `n` read in `scope`, none where it keeps its own
    fn read(&self, n: &lower::Name, scope: &SpecScope<'b>) -> Option<lower::Name> {
        let own = match spec_lookup(scope, n)? {
            SpecBound::Operator(_, Ast::Ident(m), s) => {
                return Some(self.read(m, s).unwrap_or_else(|| m.clone()));
            }
            SpecBound::Param(f, ..) | SpecBound::Operator(f, ..) => self.param(f)?,
            SpecBound::Let(d, s) => self.def(d, s)?,
        };
        Some(n.renamed(own.clone()))
    }

    /// The LET definition `d`, its body read in `scope`, under these names
    fn define(&self, d: &Arc<Def>, scope: &SpecScope<'b>) -> Arc<Def> {
        if matches!(self, ClosedNames::Written) {
            return d.clone();
        }
        Arc::new(Def {
            name: self.def(d, scope).unwrap_or(&d.name).clone(),
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body: self.rename(&d.body, scope),
            in_recursive: d.in_recursive,
            origin: d.origin.clone(),
            instance: d.instance,
        })
    }

    /// The LET definition of the parameter `f` binds to `arg`, read in `scope`; none for a
    /// parameter whose uses read the operator it names
    fn argument(&self, f: &SpecFrame<'b>, arg: &Ast, scope: &SpecScope<'b>) -> Option<Arc<Def>> {
        let (params, body) = match arg {
            Ast::Lambda(params, body) => (params.clone(), &**body),
            _ => (Vec::new(), arg),
        };
        Some(Arc::new(Def {
            name: self.param(f)?.clone(),
            op_arity: vec![0; params.len()],
            params,
            body: self.rename(body, scope),
            in_recursive: false,
            origin: None,
            instance: lower::InstanceRole::Plain,
        }))
    }

    /// `a`, read in `scope`, under these names; TLA+ forbids shadowing, so no binder in `a`
    /// takes a name `scope` binds
    fn rename(&self, a: &Ast, scope: &SpecScope<'b>) -> Ast {
        if matches!(self, ClosedNames::Written) {
            return a.clone();
        }
        let mut read = lower::map_children(a, &mut |c| self.rename(c, scope));
        if let Ast::Ident(n) | Ast::Apply(n, _) = &mut read
            && let Some(own) = self.read(n, scope)
        {
            *n = own;
        }
        read
    }
}

/// A name for each LET definition and parameter of `frames` apart from every name the closed
/// expression reads
fn names_apart<'b>(
    frames: &[(&Rc<SpecFrame<'b>>, ClosedBinding<'b>)],
    fresh: &mut FreshNames,
) -> ClosedNames<'b> {
    let mut params = HashMap::new();
    let mut defs = HashMap::new();
    for (f, binding) in frames {
        match (&f.binding, binding) {
            (SpecBinding::Param(p, ..), _) => {
                params.insert(Rc::as_ptr(f), fresh.apart(p));
            }
            // SANY names the definition of a LAMBDA so
            (SpecBinding::Operator(_, Ast::Lambda(..), _), _) => {
                params.insert(Rc::as_ptr(f), fresh.apart("LAMBDA"));
            }
            (SpecBinding::Let(_), ClosedBinding::Let(read)) => {
                for d in read {
                    defs.insert((Rc::as_ptr(f), Arc::as_ptr(d)), fresh.apart(&d.name));
                }
            }
            (SpecBinding::Operator(..) | SpecBinding::Let(_), _) => {}
        }
    }
    ClosedNames::Apart { params, defs }
}

/// Rewrites a next-state action under an applied operator so the split every engine shares
/// ([`warpspec_sema::actions`]) finds TLC's actions. A parameter TLC reaches there is no
/// definition, so its cast to one throws, where the closed expression reads a LET definition.
/// `Tool.getActionsAppl` catches the throw at the nearest definition or `\E` around it, which
/// it adds whole after the actions the definition's body had already added
struct ActionSplit<'l, 'a> {
    loader: &'l Loader<'a>,
    applied: &'l AppliedNames,
    fresh: RefCell<FreshNames>,
    steps: Cell<usize>,
}

/// What TLC's split of an expression comes to
enum Splits {
    /// The shared split finds the same actions
    AsWritten,
    /// The shared split of `ast` finds TLC's actions. Where one of them is a part of another,
    /// so `ast` generates more successors than the expression as written, `repeats` is the
    /// condition on which TLC finds them ([`ActionSplit::reached`])
    Rewritten { ast: Ast, repeats: Option<Ast> },
    /// The split throws, after adding the actions of `kept`, on the condition `repeats`
    Throws {
        kept: Vec<Ast>,
        repeats: Option<Ast>,
        by: Throw,
    },
}

/// What TLC throws while it splits
#[derive(Clone, Copy)]
enum Throw {
    /// The cast of a parameter or a bound name to a definition
    Cast,
    /// A number or a string as an action
    NotBoolean,
}

impl Splits {
    /// The split of an expression that holds this one, where `around` puts a part back in it
    fn map(self, around: impl Fn(Ast) -> Ast) -> Self {
        match self {
            Splits::AsWritten => Splits::AsWritten,
            Splits::Rewritten { ast, repeats } => Splits::Rewritten {
                ast: around(ast),
                repeats: repeats.map(around),
            },
            Splits::Throws { kept, repeats, by } => Splits::Throws {
                kept: kept.into_iter().map(&around).collect(),
                repeats: repeats.map(around),
                by,
            },
        }
    }
}

/// The conditions `a` and `b` as one
fn both(a: Option<Ast>, b: Option<Ast>) -> Option<Ast> {
    match (a, b) {
        (Some(a), Some(b)) => Some(Ast::And(vec![a, b])),
        (a, b) => a.or(b),
    }
}

/// How a call names its operator
#[derive(Clone, Copy)]
enum Called {
    /// By its own name, or by one [`AppliedNames`] holds
    Name,
    /// By an operator parameter bound to the symbol that names the operator
    Parameter,
}

/// Whether `params` are those the parser gives the LAMBDA of an operator symbol passed as an
/// argument, which no name in a spec is spelled as
fn is_symbol_lambda(params: &[String]) -> bool {
    !params.is_empty() && params.iter().all(|p| p == "$l" || p == "$r")
}

/// Whether `a` applies an operator symbol TLC finds in its table of the language's operators
/// (`BuiltInOPs`), not in a module
fn is_language_symbol(a: &Ast) -> bool {
    match a {
        Ast::Bin(op, ..) => matches!(
            *op,
            "=" | "#"
                | "=>"
                | "<=>"
                | "\\in"
                | "\\notin"
                | "\\subseteq"
                | "\\cup"
                | "\\cap"
                | "\\"
                | "\\cdot"
                | "-+->"
        ),
        Ast::And(_)
        | Ast::Not(_)
        | Ast::Prefix(..)
        | Ast::Prime(_)
        | Ast::Unchanged(_)
        | Ast::Temporal(..)
        | Ast::Product(_) => true,
        _ => false,
    }
}

/// A definition a call in an action names, as [`ActionSplit::call`] splits it
struct SplitCall<'b> {
    def: &'b Def,
    /// The scope of the definition
    up: SpecScope<'b>,
}

impl ActionSplit<'_, '_> {
    const MAX_STEPS: usize = 1_000_000;

    /// `Tool.getActions` of `a`, read in `scope`
    fn actions<'b>(&'b self, a: &'b Ast, scope: &SpecScope<'b>, depth: u32) -> L<Splits> {
        self.steps.set(self.steps.get() + 1);
        if depth > MAX_SPLIT_DEPTH || self.steps.get() > Self::MAX_STEPS {
            return Err(cyclic("SPECIFICATION"));
        }
        Ok(match a {
            Ast::Label(x) => self
                .actions(x, scope, depth)?
                .map(|x| Ast::Label(Box::new(x))),
            Ast::Let(defs, x) => self
                .actions(x, &spec_let(scope, defs), depth)?
                .map(|x| Ast::Let(defs.clone(), Box::new(x))),
            Ast::Or(xs) => self.disjuncts(xs, scope, depth)?,
            Ast::Quant(false, bounds, x)
                if !bounds.iter().any(|b| {
                    // TLC keeps an unbounded `\E` whole, and one whose domain reads the state
                    matches!(&b.set, Ast::Ident(n) if n.as_str() == lower::UNBOUNDED)
                        || self.loader.spec_level(&b.set, scope) > Level::Constant
                }) =>
            {
                let names = bounds.iter().flat_map(|b| &b.names);
                match self.actions(x, &spec_values(scope, names), depth)? {
                    Splits::AsWritten => Splits::AsWritten,
                    Splits::Throws { .. } => Splits::Rewritten {
                        ast: Ast::And(vec![a.clone()]),
                        repeats: None,
                    },
                    Splits::Rewritten { ast, repeats } => Splits::Rewritten {
                        ast: Ast::Quant(false, bounds.clone(), Box::new(ast)),
                        repeats: repeats.map(|r| Ast::Quant(true, bounds.clone(), Box::new(r))),
                    },
                }
            }
            Ast::Num(_) | Ast::Str(_) | Ast::At | Ast::Lambda(..) => Splits::Throws {
                kept: Vec::new(),
                repeats: None,
                by: Throw::NotBoolean,
            },
            Ast::Ident(n) => self.call(a, n, &[], scope, depth, Called::Name)?,
            Ast::Apply(n, args) => self.call(a, n, args, scope, depth, Called::Name)?,
            _ => Splits::AsWritten,
        })
    }

    /// The split of the disjunction of `xs`
    fn disjuncts<'b>(&'b self, xs: &'b [Ast], scope: &SpecScope<'b>, depth: u32) -> L<Splits> {
        let mut kept = Vec::new();
        let (mut rewritten, mut repeated) = (false, None);
        for x in xs {
            match self.actions(x, scope, depth)? {
                Splits::AsWritten => kept.push(x.clone()),
                Splits::Rewritten { ast, repeats } => {
                    kept.push(ast);
                    (rewritten, repeated) = (true, both(repeated, repeats));
                }
                Splits::Throws {
                    kept: more,
                    repeats,
                    by,
                } => {
                    kept.extend(more);
                    return Ok(Splits::Throws {
                        kept,
                        repeats: both(repeated, repeats),
                        by,
                    });
                }
            }
        }
        Ok(if rewritten {
            Splits::Rewritten {
                ast: Ast::Or(kept),
                repeats: repeated,
            }
        } else {
            Splits::AsWritten
        })
    }

    /// The split of the call `a` of the operator symbol an operator parameter is bound to,
    /// which the parser reads as the LAMBDA of `body`. TLC looks the symbol up: it reads one
    /// of the language as its operator, and casts the name of one a module defines
    fn symbol<'b>(
        &'b self,
        a: &'b Ast,
        body: &'b Ast,
        args: &'b [Ast],
        scope: &SpecScope<'b>,
        depth: u32,
    ) -> L<Splits> {
        Ok(match body {
            Ast::Or(_) => match self.disjuncts(args, scope, depth)? {
                Splits::AsWritten => Splits::Rewritten {
                    ast: Ast::Or(args.to_vec()),
                    repeats: None,
                },
                splits => splits,
            },
            Ast::Apply(n, _) => self.call(a, n, args, scope, depth, Called::Parameter)?,
            _ if is_language_symbol(body) => Splits::Rewritten {
                ast: Ast::And(vec![a.clone()]),
                repeats: None,
            },
            _ => Splits::Throws {
                kept: Vec::new(),
                repeats: None,
                by: Throw::Cast,
            },
        })
    }

    /// `Tool.getActionsAppl` of the call `a` of `n`
    fn call<'b>(
        &'b self,
        a: &'b Ast,
        n: &'b lower::Name,
        args: &'b [Ast],
        scope: &SpecScope<'b>,
        depth: u32,
        called: Called,
    ) -> L<Splits> {
        let throws = || Splits::Throws {
            kept: Vec::new(),
            repeats: None,
            by: Throw::Cast,
        };
        let cast = matches!(called, Called::Parameter)
            || self.applied.operators.contains(&n.site())
            || self.applied.lambdas.contains(n.as_str());
        if self.applied.values.contains(n.as_str()) {
            return Ok(throws());
        }
        let call = match spec_lookup(scope, n) {
            // a parameter of a definition in the split, or a bound name
            Some(SpecBound::Param(..) | SpecBound::Operator(..)) => return Ok(throws()),
            Some(SpecBound::Let(d, _))
                if self.applied.lambdas.contains(n.as_str()) && is_symbol_lambda(&d.params) =>
            {
                return self.symbol(a, &d.body, args, scope, depth);
            }
            Some(SpecBound::Let(d, s)) => SplitCall {
                def: d,
                up: s.clone(),
            },
            // the shared split reads a definition of the module as TLC does
            None if !cast => return Ok(Splits::AsWritten),
            None => match self.loader.site_def(n).map_err(refused_reference)? {
                Some((id, d)) if !self.loader.java_def(id) => SplitCall { def: d, up: None },
                _ => return Ok(throws()),
            },
        };
        let d = call.def;
        // an argument that reads the state fails to evaluate where SANY's level lets TLC try
        if d.params.len() != args.len()
            || args
                .iter()
                .any(|x| self.loader.spec_level(x, scope) > Level::Constant)
        {
            return Ok(if cast { throws() } else { Splits::AsWritten });
        }
        if self.loader.substitutes(d) {
            return Ok(Splits::AsWritten);
        }
        let inner = spec_values(&call.up, &d.params);
        Ok(match self.actions(&d.body, &inner, depth + 1)? {
            Splits::AsWritten => Splits::AsWritten,
            Splits::Rewritten { ast, repeats } => Splits::Rewritten {
                ast: self.copy(&call, ast, args, scope)?,
                repeats: repeats
                    .map(|r| self.reached(&call, r, args, scope))
                    .transpose()?,
            },
            Splits::Throws {
                mut kept, repeats, ..
            } => {
                let mut reached = None;
                if !kept.is_empty() {
                    let body = match kept.len() {
                        1 => kept.remove(0),
                        _ => Ast::Or(kept),
                    };
                    kept = vec![self.copy(&call, body, args, scope)?];
                    let inside = repeats.unwrap_or(Ast::Bool(true));
                    reached = Some(self.reached(&call, inside, args, scope)?);
                }
                if cast {
                    return Ok(Splits::Throws {
                        kept,
                        repeats: reached,
                        by: Throw::Cast,
                    });
                }
                kept.push(self.binding(d, &[], Ast::And(vec![a.clone()]), &[]));
                Splits::Rewritten {
                    ast: match kept.len() {
                        1 => kept.remove(0),
                        _ => Ast::Or(kept),
                    },
                    repeats: reached,
                }
            }
        })
    }

    /// The condition on which TLC finds the actions of `call` applied to `args`, and not the
    /// whole of it alone: a constant formula that is TRUE where it computes each argument, and
    /// each argument and domain inside the definition (`inside`), with no error
    fn reached<'b>(
        &'b self,
        call: &SplitCall<'b>,
        inside: Ast,
        args: &[Ast],
        scope: &SpecScope<'b>,
    ) -> L<Ast> {
        let arities = call.def.op_arity.iter().chain(std::iter::repeat(&0));
        let values: Vec<_> = args
            .iter()
            .zip(arities)
            .filter(|(_, arity)| **arity == 0)
            .map(|(x, _)| x.clone())
            .collect();
        // listing a set computes its one member and compares it with nothing
        let computed = (!values.is_empty()).then(|| {
            let bound = lower::Bound {
                names: vec![self.fresh.borrow_mut().apart("v")],
                tuple: false,
                set: Ast::SetEnum(vec![Ast::Tuple(values)]),
                shares_set: false,
            };
            Ast::Quant(false, vec![bound], Box::new(Ast::Bool(true)))
        });
        let inside = match inside {
            Ast::Bool(true) => None,
            inside => Some(self.copy(call, inside, args, scope)?),
        };
        Ok(both(computed, inside).unwrap_or(Ast::Bool(true)))
    }

    /// `call` of a definition named and applied as its own but with the body `body`
    fn copy<'b>(
        &'b self,
        call: &SplitCall<'b>,
        body: Ast,
        args: &[Ast],
        scope: &SpecScope<'b>,
    ) -> L<Ast> {
        // the body moves to the call, where a name bound since its definition may capture it
        let mut read = HashSet::new();
        collect_ast_names(&body, &mut read);
        for p in &call.def.params {
            read.remove(p.as_str());
        }
        let mut at = scope;
        while let Some(f) = at
            && !call.up.as_ref().is_some_and(|up| Rc::ptr_eq(f, up))
        {
            let captures = match &f.binding {
                SpecBinding::Param(p, ..) | SpecBinding::Operator(p, ..) => read.contains(p),
                SpecBinding::Let(defs) => defs.iter().any(|d| read.contains(d.name.as_str())),
            };
            if captures {
                return Err(unsupported(format!(
                    "the action {} TLC splits in part, which reads a name its caller binds",
                    call.def.name
                )));
            }
            at = &f.up;
        }
        Ok(self.binding(call.def, &call.def.params, body, args))
    }

    /// `LET D(params) == body IN D(args)`, `D` shown under the name of `d`
    fn binding(&self, d: &Def, params: &[String], body: Ast, args: &[Ast]) -> Ast {
        let name = self.fresh.borrow_mut().apart(&d.name);
        let call = lower::Name::synthetic(name.as_str());
        let def = Def {
            name,
            params: params.to_vec(),
            op_arity: match params {
                [] => Vec::new(),
                _ => d.op_arity.clone(),
            },
            body,
            in_recursive: false,
            origin: None,
            instance: lower::InstanceRole::Plain,
        };
        let call = match args {
            [] => Ast::Ident(call),
            _ => Ast::Apply(call, args.to_vec()),
        };
        Ast::Let(vec![Arc::new(def)], Box::new(call))
    }
}

/// `scope` with `names` bound to values: the parameters of a definition or the names of a `\E`
fn spec_values<'b>(
    scope: &SpecScope<'b>,
    names: impl IntoIterator<Item = &'b String>,
) -> SpecScope<'b> {
    const VALUE: &Ast = &Ast::Bool(true);
    names.into_iter().fold(scope.clone(), |up, n| {
        spec_bind(up, SpecBinding::Param(n, VALUE, None))
    })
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

/// Keep a failed lookup at the exact position where TLC would perform it
fn schedule<T>(steps: &mut Vec<StartupStep>, result: L<T>) -> Option<T> {
    match result {
        Ok(t) => Some(t),
        Err(stop) => {
            steps.push(StartupStep::Fail(startup_error(stop)));
            None
        }
    }
}

/// A loading error as startup raises it
fn startup_error(stop: Stop) -> StartupError {
    match stop {
        Stop::Config(m) => StartupError::Config(m),
        Stop::ConstantCheck { message } => StartupError::ConstantCheck(message),
        Stop::Spec(m) => StartupError::Spec(m),
        Stop::Unsupported(m) => StartupError::Unsupported(m),
        other => unreachable!("non-loading error {other:?}"),
    }
}

/// What TLC's root table holds for a name a cfg field gives ([`Loader::root_name`])
enum RootName<'l> {
    /// A definition: the root scope's own as loaded, or the written one a `<-` binds
    Definition(OpId, &'l Arc<Def>),
    /// A value TLC holds in the name's place: the cfg's or a built-in constant, a table, or a
    /// Java method's
    Value(Held),
    /// Nothing the root table holds: undefined, a state variable, a theorem or another
    /// module's LOCAL definition
    Undefined,
}

/// A cfg field naming a definition, as TLC's refusals of it name it
#[derive(Clone, Copy, Debug)]
enum CfgField {
    Init,
    Next,
    Invariant,
    Constraint,
    ActionConstraint,
    View,
    Symmetry,
    RlReward,
    Periodic,
    Property,
    Possible,
}

impl CfgField {
    /// How TLC's messages name the field
    fn word(self) -> &'static str {
        match self {
            CfgField::Init => "initial predicate",
            CfgField::Next => "next state action",
            CfgField::Invariant => "invariant",
            CfgField::Constraint => "constraint",
            CfgField::ActionConstraint => "action constraint",
            CfgField::View => "view function",
            CfgField::Symmetry => "symmetry function",
            CfgField::RlReward => "rlreward",
            CfgField::Periodic => "periodic",
            CfgField::Property => "property",
            CfgField::Possible => "possible",
        }
    }

    /// How the cfg names the field
    fn cfg_word(self) -> &'static str {
        match self {
            CfgField::Init => "INIT",
            CfgField::Next => "NEXT",
            CfgField::Invariant => "INVARIANT",
            CfgField::Constraint => "CONSTRAINT",
            CfgField::ActionConstraint => "ACTION_CONSTRAINT",
            CfgField::View => "VIEW",
            CfgField::Symmetry => "SYMMETRY",
            CfgField::RlReward => "_RL_REWARD",
            CfgField::Periodic => "_PERIODIC",
            CfgField::Property => "PROPERTY",
            CfgField::Possible => "_POSSIBLE",
        }
    }
}

/// A value TLC's root table holds for a name, as TLC shows it when a field refuses it
struct Held {
    /// Whether it is TRUE, which an INVARIANT, PROPERTY or constraint checks no further
    is_true: bool,
    shown: String,
}

/// How TLC prints the method value of the Java method `java`. Where the catalog records no
/// signature the shown text is the method's name, a difference of presentation alone
fn method_value(java: JavaOverride) -> String {
    java.method_value().unwrap_or_else(|| {
        let op = java.operator();
        format!("<Java Method: {}.{}>", op.module, op.name)
    })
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
    /// Literal and arithmetic semantics fixed before loading
    pub integers: crate::IntegerPolicy,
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
    /// counterexample or its register writes (breadth-first search; a run that finalizes in the
    /// interpreter reads its cfg instead)
    pub counterexample: bool,
    /// Who runs the cfg's ALIAS and POSTCONDITIONs once a breadth-first check ends
    pub finalizers: FinalizerOwner,
    /// TLC's `-fp`, the fingerprint polynomial whose hash codes order TLC's Java hash maps
    /// and `TLCGet("config").fingerprint` reports, at random where it is not given
    pub fp: Option<u8>,
    /// TLC's `-seed`, as the bits of its Java long, which `TLCGet("config").seed` reports, at
    /// random where it is not given
    pub seed: Option<u64>,
    /// Threads the search may use
    pub workers: u32,
    /// Who chose `workers`, which decides whether the spec sees it
    pub worker_choice: WorkerChoice,
    /// Collect per-action coverage counts (`--coverage`)
    pub coverage: bool,
    /// Write explored states / state graph (`--dump-dot`, `--dump-states`)
    pub dump: Option<crate::diag::DumpOption>,
    /// The checks the command line adds once the search ends, in its order: counterexample
    /// files to write (`--dump-trace-json`, `--dump-trace-tla`) and TLC's `-postCondition`s
    pub command_checks: Vec<crate::diag::CommandCheck>,
    /// Print each state of a counterexample as the cfg's VIEW of it (TLC's `-view`)
    pub view_trace: Option<ViewTraceOption>,
    /// Continue searching past invariant/deadlock violations (`--continue`)
    pub continue_search: bool,
    /// How to group continued failures and choose the exit code
    pub continue_policy: warpspec_abi::check_order::ContinueExitPolicy,
    /// True when running under `--simulate`, so `TLCGet("config").mode` returns `"simulate"`
    pub simulate_mode: bool,
    /// Maximum behavior length in states for iterative deepening
    pub dfid: Option<std::num::NonZeroU32>,
    /// Java system properties (`-Dname=value`) and profile (`Native` vs `Java`), controlling
    /// `TLCGet("-D...")` and action composition (`\cdot`)
    pub jvm: warpspec_sema::JvmProperties,
    /// Whether TLC loads `_TLCTrace.tla` at startup for trace-exploration spec generation
    /// (`false` under `-noGenerateSpecTE` / `-noTE` / `-noGenerateSpecTEBin` / `-noTEBin` /
    /// `-tool` / `-continue` or for `*_TTrace*` spec files)
    pub generate_spec_te: bool,
    /// TLC's `-tool` framing for error messages held as ALIAS values
    pub tool_messages: bool,
}

impl Options {
    /// The workers TLC is taken to run the check on, which `TLCGet("config").worker` reports
    /// and which decide the totals and registers a finalizer can read
    pub fn tlc_workers(&self) -> u32 {
        match self.worker_choice {
            WorkerChoice::Requested => self.workers,
            WorkerChoice::Automatic => 1,
        }
    }
}

/// Who chose the threads in [`Options::workers`]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum WorkerChoice {
    /// The command line, as TLC's `-workers` does, so the spec runs as on that many of TLC's
    /// workers
    #[default]
    Requested,
    /// WarpSpec, to fit the machine. The spec runs as on the one worker TLC has by default,
    /// so its answer does not depend on how many cores the machine has
    Automatic,
}

/// How TLC's `-view` prints a counterexample
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ViewTraceOption {
    /// Print the states TLC's `-difftrace` does not show whole by the variables that changed
    pub diff: bool,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            integers: crate::IntegerPolicy::Math,
            lib_first: Vec::new(),
            libs: Vec::new(),
            skip_liveness: false,
            no_deadlock: false,
            slots: None,
            after_assigned: AfterAssigned::default(),
            max_set_size: DEFAULT_MAX_SET_SIZE,
            counterexample: false,
            finalizers: FinalizerOwner::Interpreter,
            fp: None,
            seed: None,
            workers: 1,
            worker_choice: WorkerChoice::default(),
            coverage: false,
            dump: None,
            command_checks: Vec::new(),
            view_trace: None,
            continue_search: false,
            continue_policy: warpspec_abi::check_order::ContinueExitPolicy::RankedPrimary,
            simulate_mode: false,
            dfid: None,
            jvm: warpspec_sema::JvmProperties::default(),
            generate_spec_te: true,
            tool_messages: false,
        }
    }
}

pub use warpspec_sema::evaluation::AfterAssigned;

/// A load's result: a refusal, or an error in the spec or cfg as TLC reports it
type L<T> = Result<T, Stop>;

/// One ordered item extracted from a SPECIFICATION conjunction
enum SpecItem<'b> {
    Conjunct(SpecPart<'b>),
    BoxSub(SpecPart<'b>),
}

/// A SPECIFICATION as `SpecProcessor.processConfigSpec` splits it
#[derive(Default)]
struct SpecParts<'b> {
    /// The initial predicates and the subscript of `[][Next]_v`, in order
    items: Vec<SpecItem<'b>>,
    /// The next-state action
    next: Option<SpecPart<'b>>,
    /// The temporal conjuncts a liveness check assumes
    fair: Vec<SpecPart<'b>>,
    /// Where the `[]P` that ends the split is, which TLC rejects once the constant conjuncts
    /// before it have run
    invalid: Option<String>,
}

/// An expression of a SPECIFICATION with the LET definitions and parameters around it, which
/// TLC keeps as the context of the `Action` it makes of the expression
#[derive(Clone)]
struct SpecPart<'b> {
    ast: &'b Ast,
    scope: SpecScope<'b>,
    /// Whether an INSTANCE's substitutions wrap the expression (`SubstInNode`), where TLC
    /// sees through no operator applied to arguments and splits no action
    substituted: bool,
}

/// A [`SpecPart`] as one expression that binds each LET definition and parameter it reads
struct ClosedPart<'b> {
    ast: Ast,
    /// What each LET around the expression came from, outermost first
    around: Vec<ClosedBinding<'b>>,
    /// The expression as written, none where [`ActionSplit`] rewrote it
    source: Option<&'b Ast>,
}

impl ClosedPart<'_> {
    /// This part with each definition around it that holds no temporal formula made an operator
    /// its uses apply. TLC binds the LETs and parameters of a SPECIFICATION to values it
    /// evaluates again at each use (`Tool.getOpContext` with no caching), where an evaluation
    /// keeps the value of a LET definition for its later uses
    fn each_use(self) -> Self {
        // no name in a spec is spelled so
        const USE: &str = "$use";
        fn holds_temporal(a: &Ast) -> bool {
            matches!(a, Ast::Temporal(op, ..) if *op != "ENABLED")
                || lower::children(a).into_iter().any(holds_temporal)
        }
        fn apply(a: &Ast, names: &HashSet<String>) -> Ast {
            match a {
                Ast::Ident(n) if names.contains(n.as_str()) => {
                    Ast::Apply(n.clone(), vec![Ast::Bool(true)])
                }
                a => lower::map_children(a, &mut |c| apply(c, names)),
            }
        }
        fn around(a: &Ast, lets: usize, names: &mut HashSet<String>) -> Ast {
            let Ast::Let(defs, body) = a else {
                return apply(a, names);
            };
            if lets == 0 {
                return apply(a, names);
            }
            let used = |d: &Def| d.params.is_empty() && !holds_temporal(&d.body);
            names.extend(defs.iter().filter(|d| used(d)).map(|d| d.name.clone()));
            let defs = defs
                .iter()
                .map(|d| {
                    let mut own = Def {
                        name: d.name.clone(),
                        params: d.params.clone(),
                        op_arity: d.op_arity.clone(),
                        body: apply(&d.body, names),
                        in_recursive: d.in_recursive,
                        origin: d.origin.clone(),
                        instance: d.instance,
                    };
                    if used(d) {
                        own.params.push(USE.to_owned());
                        own.op_arity.push(0);
                    }
                    Arc::new(own)
                })
                .collect();
            Ast::Let(defs, Box::new(around(body, lets - 1, names)))
        }
        ClosedPart {
            ast: around(&self.ast, self.around.len(), &mut HashSet::new()),
            ..self
        }
    }
}

/// A [`ClosedPart`] before its LETs are put around its expression
struct Closing<'b> {
    /// The definitions of each LET, outermost first
    lets: Vec<Vec<Arc<Def>>>,
    body: Ast,
    around: Vec<ClosedBinding<'b>>,
    source: &'b Ast,
    applied: AppliedNames,
    fresh: FreshNames,
}

impl<'b> Closing<'b> {
    /// The LETs around `a`
    fn within(lets: &[Vec<Arc<Def>>], a: Ast) -> Ast {
        lets.iter()
            .rev()
            .fold(a, |a, defs| Ast::Let(defs.clone(), Box::new(a)))
    }

    /// The LETs around `body`, the expression as written or as [`ActionSplit`] rewrote it
    fn close(self, rewritten: Option<Ast>) -> ClosedPart<'b> {
        let source = rewritten.is_none().then_some(self.source);
        let body = rewritten.unwrap_or(self.body);
        ClosedPart {
            ast: Self::within(&self.lets, body),
            around: self.around,
            source,
        }
    }
}

/// Which names of a [`Closing`] TLC reads as parameters, where the closed expression reads a
/// definition
#[derive(Default)]
struct AppliedNames {
    /// The parameters that take a value, under the names of their LET definitions
    values: HashSet<String>,
    /// The LAMBDAs operator parameters are bound to, under the names of their LET definitions
    lambdas: HashSet<String>,
    /// The occurrences of the operators that operator parameters are bound to
    operators: HashSet<lower::SiteId>,
}

/// Names no expression reads yet
struct FreshNames {
    taken: HashSet<String>,
    next: usize,
}

impl FreshNames {
    /// A name shown as `n` is ([`lower::strip_hygiene_suffix`]), apart from every other
    fn apart(&mut self, n: &str) -> String {
        loop {
            let own = format!("{}${}", lower::strip_hygiene_suffix(n), self.next);
            self.next += 1;
            if !self.taken.contains(&own) {
                return own;
            }
        }
    }
}

/// The source of one LET a [`ClosedPart`] puts around its expression
enum ClosedBinding<'b> {
    /// The definitions of a LET in the spec the expression reads
    Let(Vec<&'b Arc<Def>>),
    /// An argument, which the LET defines its parameter as
    Argument(&'b Ast),
}

/// The refusal of a reference the binding pass did not settle, which stops loading
fn refused_reference(why: ReferenceError) -> Stop {
    unsupported(why.to_string())
}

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
    /// ([`crate::run`]): a POSTCONDITION reads the counterexample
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
    let cfg_text = std::fs::read_to_string(cfg_path).map_err(|e| {
        Stop::ConfigFile(
            cfg::ErrorKind::Unreadable,
            format!("cannot read {cfg_name}: {e}"),
        )
    })?;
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
    let cfg = cfg::parse_with_range(cfg_name, cfg_text, opts.integers.range()).map_err(|d| {
        match cfg::out_of_range_numeral(&d.diagnostic) {
            Some(n) => numeral_error(opts.integers, n, crate::NumeralSite::Cfg),
            None => Stop::ConfigFile(d.kind, d.to_string()),
        }
    })?;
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
    let mut option_modules: Vec<&str> = Vec::new();
    for check in &opts.command_checks {
        if let crate::diag::CommandCheck::Postcondition { module, .. } = check
            && !option_modules.contains(&module.as_str())
        {
            option_modules.push(module);
        }
    }
    // the library TLC loads the spec from: the module of each `-postCondition` loads beside
    // the root module, before it
    let spec_library = option_modules
        .iter()
        .fold(base_library.clone(), |lib, m| lib.beside(*m));
    // TLC parses the module it builds for the cfg's _POSSIBLE predicates after the spec,
    // extending the root module and `_Possible`, whose operators wrap them
    let library = match cfg.possible.is_empty() {
        true => spec_library.clone(),
        false => spec_library.clone().beside(POSSIBLE_MODULE),
    };
    // load the trace dependency in the same graph, but do not extend it into the root
    let graph = if opts.generate_spec_te {
        library.clone().beside("_TLCTrace")
    } else {
        library.clone()
    };
    let checked = check_file(spec, &graph);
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
            Ok(_) if opts.integers == crate::IntegerPolicy::Math => None,
            Ok(m) => numeral_past_i32(m).map(|n| n.to_string()),
        };
        if let Some(n) = numeral {
            return Err(numeral_error(opts.integers, &n, crate::NumeralSite::Spec));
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

    let mut out = Vec::new();
    let scopes = Scopes::new(&sources, &standard_mods, checked.root());
    // TLC checks the cfg against the spec once, in its own order, before anything reads it
    let lowered = warpspec_sema::cfg::from_config(cfg.clone()).map_err(|e| match e {
        warpspec_sema::CfgError::Config(m) => config(m),
        warpspec_sema::CfgError::TooBig(n) => {
            numeral_error(opts.integers, &n, crate::NumeralSite::Cfg)
        }
        warpspec_sema::CfgError::Unsupported(m) => unsupported(m),
        e @ warpspec_sema::CfgError::TableRowAfterValue { .. } => unsupported(e.to_string()),
    })?;
    let plan_error = |e: PlanError| match e {
        PlanError::Config(m) => config(m),
        PlanError::Refusal(m) => unsupported(m.to_string()),
    };
    // the modules TLC processes the cfg against, those it loads to write a trace included
    let load_order = |library: &Library| {
        warpspec_syntax::tlc_loaded_modules(spec, library, opts.generate_spec_te).map_err(
            |errors| {
                let errors: Vec<String> = errors.iter().map(ToString::to_string).collect();
                Stop::Spec(errors.join("\n"))
            },
        )
    };
    let loaded = load_order(&spec_library)?;
    // the modules only a `-postCondition` loads, which the spec cannot name
    let option_only: HashSet<String> = match option_modules.is_empty() {
        true => HashSet::new(),
        false => {
            let of_spec = load_order(&base_library)?;
            loaded
                .iter()
                .filter(|m| !of_spec.contains(m) && !STANDARD.contains(&m.as_str()))
                .cloned()
                .collect()
        }
    };
    let clashes = locals::Clashes::of(&sources, checked.root(), &option_only);
    let resolved = checked
        .spec()
        .ok_or_else(|| Stop::Spec("the spec SANY accepted has no resolved graph".to_string()))?;
    let sany = LoadedModules::of(&resolved, &loaded).map_err(plan_error)?;
    let plan =
        SpecProcessor::plan(sany, &lowered.base, &lowered.scoped_values).map_err(plan_error)?;
    let parsed = parsed_modules(&checked);
    let bindings = bindings::Bindings::new(&scopes, &plan, &option_only);
    let mut scope = LoadScope {
        bindings: &bindings,
        let_overrides: scopes.let_overrides(
            plan.declarations()
                .iter()
                .filter(|(_, d)| {
                    d.source() == DeclSource::Replacement
                        || matches!(d.binding(), Binding::Table(_))
                })
                .map(|(_, d)| bindings::lowered(d.name())),
        ),
        sources: &sources,
        standard: &standard_mods,
        clashes: &clashes,
        scoping: Scoping {
            option_only: option_only.clone(),
            ..Scoping::default()
        },
        apart: Apart::new(),
        substitutions: HashSet::new(),
        substituted_copies: HashSet::new(),
    };
    if !cfg.possible.is_empty() {
        load_module(&mut scope, POSSIBLE_MODULE, &mut out)?;
    }
    for m in &option_modules {
        load_module(&mut scope, m, &mut out)?;
    }
    load_module(&mut scope, checked.root(), &mut out)?;
    if let Some(m) = out
        .iter()
        .find(|m| option_only.contains(&m.name) && !m.variables.is_empty())
    {
        return Err(unsupported(format!(
            "the module {}, which only -postCondition loads and which declares variables",
            m.name
        )));
    }
    // one namespace holds a constant of each name, and only the spec's has a cfg value
    let (apart, of_spec): (Vec<&Module>, Vec<&Module>) =
        out.iter().partition(|m| option_only.contains(&m.name));
    for m in apart {
        let shared = m.constants.iter().find(|&c| {
            of_spec.iter().any(|s| {
                s.constants.contains(c)
                    || s.variables.contains(c)
                    || s.defs.iter().any(|d| d.name == *c)
            })
        });
        if let Some(c) = shared {
            return Err(unsupported(format!(
                "the constant {c} of module {}, which only -postCondition loads, beside the spec's own {c}",
                m.name
            )));
        }
    }
    scope.let_overrides.install(&mut out, checked.root());
    let scoping = scope.scoping;
    let apart = scope.apart;
    let substitutions = scope.substitutions;
    let locals = local_names(&sources, checked.root());

    let interner = {
        // TLC parses and interns the spec's tokens and string literals before
        // `SpecProcessor.processConfigPossible` loads `_Possible`, so `_Possible`'s
        // names must come after the spec's own interned strings
        let spec_names = warpspec_syntax::tlc_interned_names_with_spec_te(
            spec,
            &spec_library,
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
    // namespace of definitions does not model; a declared constant's occurrences read its
    // declaration through the binding plan, and the cfg fields its root table entry, so a
    // constant of such a name is bound as TLC binds it
    let instantiates_java = out.iter().filter(|m| m.name != POSSIBLE_MODULE).any(|m| {
        m.instantiated_modules()
            .into_iter()
            .any(|i| STANDARD.contains(&i) && !PROOF.contains(&i))
    });
    if instantiates_java
        && let Some(n) = out
            .iter()
            .flat_map(|m| m.defs.iter().map(|d| &d.name))
            .find(|n| is_standard_op(n))
    {
        return Err(unsupported(format!(
            "{n}, which the spec defines beside an INSTANCE of a standard module that TLC computes {n} for in Java"
        )));
    }
    let fresh = Unkept::new(&sources);
    let standard = StandardScope {
        library: checked
            .sources()
            .iter()
            .filter(|f| !source_only_copy(f, bundled::source))
            .map(|f| f.name.to_string())
            .filter(|n| {
                !STANDARD.contains(&n.as_str())
                    && !PROOF.contains(&n.as_str())
                    && (bundled::source(n).is_some() || n == POSSIBLE_MODULE)
            })
            .collect(),
    };
    let mut loader = Loader::new(
        &out,
        &bindings,
        scoping,
        &locals,
        standard,
        interner,
        opts.integers,
    )?;
    loader.bind_scopes(&apart);
    loader.proof = checked.sources().iter().any(|f| PROOF.contains(&&*f.name));
    loader.sany_levels = sany_levels(&checked);
    loader.substitutions = substitutions;
    loader.substituted_copies = scope.substituted_copies;
    loader.parsed = parsed;
    let mut program = loader.finish(&cfg, opts, mode, &fresh, &bindings)?;
    program.modules = checked
        .sources()
        .iter()
        .filter_map(|f| f.path.clone())
        .collect();
    Ok(program)
}

fn numeral_error(policy: crate::IntegerPolicy, numeral: &str, site: crate::NumeralSite) -> Stop {
    match policy {
        crate::IntegerPolicy::Math => unsupported(format!(
            "the numeral {numeral} exceeds the signed 64-bit range"
        )),
        crate::IntegerPolicy::Tlc32
            if site == crate::NumeralSite::Cfg && numeral.starts_with('-') =>
        {
            unsupported(format!(
                "negative configuration integer {numeral} exceeds the signed 32-bit range"
            ))
        }
        crate::IntegerPolicy::Tlc32 => Stop::NumberTooBig {
            site,
            numeral: numeral.to_owned(),
        },
    }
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
    bindings: &'s bindings::Bindings<'s>,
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
    /// The definitions of the modules around each nested module that were renamed apart, by the
    /// nested module's name: each name it reads one by, and the new one
    nested: HashMap<String, Vec<(String, String)>>,
    /// The modules only a `-postCondition` loads, which the spec cannot name
    option_only: HashSet<String>,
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
    for (instance_index, mut inst) in m.instances.clone().into_iter().enumerate() {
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
        scope.bindings.implicit(&mut inst, &group);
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
                        // expansion also carries private helpers for the copied bodies;
                        // only exports become local declarations of the importing module
                        let local = inst.local
                            && scope
                                .bindings
                                .plan
                                .symbol(&inst.module, &d.name)
                                .is_some_and(|s| s.is_exported());
                        if local {
                            imported.push(d.name.clone());
                        }
                        if wraps || local {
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
    // make cfg-bound infix and prefix calls ordinary Apply sites before expansion,
    // so each occurrence owns a name and keeps its source scope through copies
    let user = |n: &str| visible.contains(n) || scope.bindings.affects(n);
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

    locals::rename_local_clashes(
        &mut m,
        &imported,
        scope.clashes,
        scope.bindings.plan,
        &mut scope.scoping,
    )?;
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
    fn collect_exported_standard_defs(
        scope: &LoadScope<'_>,
        root_mod: &str,
        prefix: &str,
        defs: &mut Vec<Arc<Def>>,
    ) {
        let mut visited = HashSet::new();
        let mut stack = vec![root_mod.to_string()];
        while let Some(name) = stack.pop() {
            if !visited.insert(name.clone()) {
                continue;
            }
            let m = if let Some((sm, _)) = scope.standard.get(&name) {
                let locals: HashSet<&str> = sm
                    .decls
                    .iter()
                    .filter_map(|d| match d {
                        lower::Decl::Sym {
                            name, local: true, ..
                        } => Some(name.as_str()),
                        _ => None,
                    })
                    .collect();
                for d in &sm.defs {
                    if locals.contains(d.name.as_str()) {
                        continue;
                    }
                    defs.push(Arc::new(Def {
                        name: format!("{prefix}!__std_{name}!{}", d.name),
                        params: d.params.clone(),
                        op_arity: d.op_arity.clone(),
                        body: d.body.clone(),
                        in_recursive: d.in_recursive,
                        origin: Some((name.clone(), d.name.clone())),
                        instance: lower::InstanceRole::LetLevelOnly,
                    }));
                }
                sm
            } else if let Some(Ok(um)) = scope.sources.get(&name) {
                um
            } else {
                continue;
            };
            for ext in &m.extends {
                stack.push(ext.clone());
            }
            for inst in &m.instances {
                if !inst.local {
                    stack.push(inst.module.clone());
                }
            }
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
                scope.bindings.implicit(&mut inst, group);
                match scope.let_overrides.expand(&mut inst, group, &body) {
                    Ok(x) => {
                        let prefix = if inst.name.is_empty() {
                            String::new()
                        } else {
                            format!("{}!", inst.name)
                        };
                        let is_exported = |d: &Def| {
                            d.instance != lower::InstanceRole::Substitution
                                && d.name.strip_prefix(&prefix).is_some_and(|inner| {
                                    scope
                                        .bindings
                                        .plan
                                        .symbol(&inst.module, inner)
                                        .is_some_and(|s| s.is_exported())
                                })
                        };
                        let kept: HashSet<String> = x.defs.iter().map(|d| d.name.clone()).collect();
                        let mut defs: Vec<Arc<Def>> = x
                            .defs
                            .into_iter()
                            .map(|d| {
                                if is_exported(&d) {
                                    d
                                } else {
                                    let instance = match d.instance {
                                        lower::InstanceRole::Plain => {
                                            lower::InstanceRole::LetPrivate
                                        }
                                        lower::InstanceRole::SubstitutedCopy => {
                                            lower::InstanceRole::LetPrivateSubstituted
                                        }
                                        other => other,
                                    };
                                    Arc::new(Def {
                                        name: d.name.clone(),
                                        params: d.params.clone(),
                                        op_arity: d.op_arity.clone(),
                                        body: d.body.clone(),
                                        in_recursive: d.in_recursive,
                                        origin: d.origin.clone(),
                                        instance,
                                    })
                                }
                            })
                            .collect();
                        // `LetOverrides::expand` prunes definitions unreachable from `body` when
                        // the instantiated module declares variables; retain pruned definitions as
                        // level-only so TLC's `getLevelBound` still walks every exported def in
                        // SANY's `LetInNode.getLets()`
                        let pruned_any = group.iter().any(|gm| {
                            gm.defs
                                .iter()
                                .any(|d| !kept.contains(&format!("{prefix}{}", d.name)))
                        });
                        if pruned_any && let Ok(full) = lower::expand(&inst, group) {
                            let full = if inst.params.is_empty() {
                                Ok(full)
                            } else {
                                lower::pinst::parameterize(&inst, group, full)
                            };
                            if let Ok(full) = full {
                                for d in full.defs {
                                    if kept.contains(&d.name) {
                                        continue;
                                    }
                                    let instance = if is_exported(&d) {
                                        lower::InstanceRole::LetLevelOnly
                                    } else {
                                        lower::InstanceRole::LetPrivateLevelOnly
                                    };
                                    defs.push(Arc::new(Def {
                                        name: d.name.clone(),
                                        params: d.params.clone(),
                                        op_arity: d.op_arity.clone(),
                                        body: d.body.clone(),
                                        in_recursive: d.in_recursive,
                                        origin: d.origin.clone(),
                                        instance,
                                    }));
                                }
                            }
                        }
                        // Standard modules are skipped by `load_module`, but SANY still places
                        // their exported definitions (e.g. `Naturals` `a - b == CHOOSE n : ...`)
                        // into `LetInNode.getLets()`, so TLC's `getLevelBound` walks their TLA+
                        // bodies
                        collect_exported_standard_defs(scope, &inst.module, &prefix, &mut defs);
                        Ast::Let(defs, Box::new(body))
                    }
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

/// The definition a cfg substitution (`C <- D`) makes for the declared constant `C`: `D`'s
/// invocation, which TLC computes anew at each use of `C`
struct Substitution {
    /// The first module to process the selected declaration
    module: String,
    /// The constant, `C`
    constant: String,
    /// The definition substituted for it, `D`, by name
    by: String,
    /// `D` itself
    of: OpId,
    arity: usize,
}

/// What TLC's startup computes in a definition's place ([`Loader::startup_target`])
#[derive(Clone, Copy, Debug)]
enum StartupTarget {
    /// Nothing: the cfg gives the definition a value
    Valued,
    /// The definition itself
    Own,
    /// The written definition a replacement binds, whose value TLC keeps on that definition
    /// while each replaced use invokes its body anew
    Invoked(OpId),
    /// A Java method's implementation or a table's helper, whose one value both names read
    Shared(OpId),
}

/// A written definition a replacement binds: the ordinary definition its own name reads,
/// whose value startup keeps, and the uncached invocation of its body every replaced use
/// reads, which never sees that kept value
#[derive(Clone, Copy, Debug)]
struct WrittenOp {
    ordinary: OpId,
    invocation: OpId,
}

/// The definitions of every loaded module in one namespace, and the cfg's bindings
struct Loader<'a> {
    modules: &'a [Module],
    defs: Vec<Arc<Def>>,
    /// What `modules` holds of each definition whose body [`PassedOperators`] rewrote
    rewritten: HashMap<OpId, Arc<Def>>,
    /// Each definition's module of origin and its name there
    origins: Vec<(String, String)>,
    /// The modules only a `-postCondition` loads, whose ASSUMEs TLC does not check and whose
    /// constants no cfg value reaches
    option_only: HashSet<String>,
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
    /// Each loaded definition whose name another already took, of which `ambiguous` refuses
    /// every use, with its module: startup never computes one
    /// ([`Self::check_dropped`])
    dropped: Vec<(usize, Arc<Def>)>,
    vars: HashMap<String, u32>,
    var_names: Vec<String>,
    /// The plan's values by their ids, then each table's function, by the same ids as the
    /// resolver and the final program
    const_table: Vec<Value>,
    /// The function from argument tuples holding each cfg table
    table_values: HashMap<TableId, ConstId>,
    /// What TLC prints applying each cfg table to the wrong number of arguments
    table_arity_errors: HashMap<TableId, Arc<str>>,
    /// What the cfg binds, whose root table every cfg field naming a definition reads
    plan: &'a InitialBindings,
    /// The ordinary definition and the uncached invocation of each written definition a
    /// replacement binds
    written_ops: HashMap<WrittenOpId, WrittenOp>,
    skipped: HashSet<String>,
    /// Each use bound to its source declaration after all copies have been made
    references: References,
    /// Whether a standard module the interpreter skips is loaded, whose definitions a cfg
    /// name the spec does not define may be
    proof: bool,
    /// The definitions an INSTANCE expansion makes for its substitutions
    substitutions: HashSet<String>,
    substituted_copies: HashSet<String>,
    standard: StandardScope,
    cfg_budget: Budget<'static>,
    interner: Interner,
    /// The strings the resolved program states, named as the resolver meets them
    names: NameTable,
    /// What the plan's lookup of each loaded definition where its module wrote it finds,
    /// where a cfg binding on its declaration or body puts something in its place
    rebound: HashMap<OpId, Resolution>,
    /// SANY's level of each zero-argument definition, by the loaded module it is in scope of
    /// and its name there (0 constant, 1 state, 2 action, 3 temporal)
    sany_levels: HashMap<(String, String), u8>,
    /// Each definition a module other than the root sees alone renamed apart, by its new
    /// name: that module and the definition's name there
    renamed: HashMap<String, (String, String)>,
    /// Each uncached invocation of a written definition, with the definition it invokes
    replaced_defs: HashMap<OpId, OpId>,
    /// Resolved `(origin_module, origin_name)` targets overridden in `cfg.constants`, including
    /// overrides scoped to inheriting modules, so `LET INSTANCE` bindings never bypass them
    cfg_overrides: HashSet<(Option<String>, String)>,
    /// The parsed syntax trees of the loaded modules beyond the standard ones, nested ones
    /// too, by name, which say where a lowered expression is written ([`Self::locate`])
    parsed: HashMap<String, Rc<warpspec_syntax::ast::Module>>,
}

/// What a cfg replacement of a standard operator, `Seq <- LimitedSeq`, may reach
struct StandardScope {
    /// The loaded library modules beyond the standard ones: TLC computes some of their
    /// operators in Java, past a replacement of a standard operator their definitions read,
    /// where the interpreter may evaluate the definition
    library: HashSet<String>,
}

impl<'a> Loader<'a> {
    fn new(
        modules: &'a [Module],
        bindings: &bindings::Bindings<'a>,
        scoping: Scoping,
        locals: &HashSet<String>,
        standard: StandardScope,
        interner: Interner,
        integers: crate::IntegerPolicy,
    ) -> L<Self> {
        let Scoping {
            skipped,
            renamed,
            option_only,
            ..
        } = scoping;
        let cfg_overrides = bindings.let_overrides();
        let mut l = Loader {
            modules,
            option_only,
            defs: Vec::new(),
            rewritten: HashMap::new(),
            origins: Vec::new(),
            copied: Vec::new(),
            homes: Vec::new(),
            scopes: Vec::new(),
            index: HashMap::new(),
            ambiguous: HashMap::new(),
            dropped: Vec::new(),
            vars: HashMap::new(),
            var_names: Vec::new(),
            const_table: Vec::new(),
            table_values: HashMap::new(),
            table_arity_errors: HashMap::new(),
            plan: bindings.plan,
            written_ops: HashMap::new(),
            skipped,
            references: References::default(),
            proof: false,
            substitutions: HashSet::new(),
            substituted_copies: HashSet::new(),
            standard,
            interner,
            cfg_budget: Budget::outside_eval(integers),
            names: NameTable::default(),
            rebound: HashMap::new(),
            sany_levels: HashMap::new(),
            renamed,
            replaced_defs: HashMap::new(),
            cfg_overrides,
            parsed: HashMap::new(),
        };
        for (mi, m) in modules.iter().enumerate() {
            for d in &m.defs {
                let (om, on) = warpspec_sema::scoped::written_as(m, d);
                // a LOCAL definition renamed apart is still its module's, by the name it was
                // written as, which a scoped override names
                let origin = match l.renamed.get(&on) {
                    Some((owner, x)) if *owner == om => (om, x.clone()),
                    _ => (om, on),
                };
                match l.index.get(&d.name) {
                    // only repeated imports of the same declaration can share a slot
                    Some(&id)
                        if l.origins[id.index()] == origin
                            && *l.defs[id.index()] == **d
                            && !m.named_copies.contains(&d.name)
                            && !m.copied_by.contains_key(&d.name)
                            && l.homes[id.index()].is_some_and(|home| {
                                let first = &modules[home];
                                !first.named_copies.contains(&d.name)
                                    && !first.copied_by.contains_key(&d.name)
                            }) => {}
                    // a LOCAL definition may share its name with another module's, and each
                    // module reads its own, which one namespace cannot tell apart
                    Some(_) => {
                        l.ambiguous
                            .insert(d.name.clone(), distinct_declarations(&d.name));
                        l.dropped.push((mi, d.clone()));
                    }
                    None => {
                        let id = OpId::from_index(l.defs.len());
                        // the bodies SANY's scope of the loading module gives the definition
                        let (scope, name) = match l.renamed.get(&d.name) {
                            Some((owner, x)) => (owner.as_str(), x.as_str()),
                            None => (m.name.as_str(), d.name.as_str()),
                        };
                        let r = bindings.plan.lookup(LookupSite::Occurrence {
                            module: scope,
                            name,
                        });
                        let rebound = match r.source {
                            Source::Declaration(_) => true,
                            Source::Body(b) => {
                                bindings.plan.bodies().at(b).source() != BodySource::Java
                            }
                            Source::Builtin | Source::Written | Source::Nothing => false,
                        };
                        if rebound {
                            l.rebound.insert(id, r);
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
        // a LOCAL definition named like a standard operator is its own module's, and the
        // standard one everyone else's, which one namespace cannot tell apart where a binder
        // kept the definition from being renamed
        for n in locals
            .iter()
            .filter(|n| is_standard_op(n) && l.index.contains_key(*n))
        {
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
        l.bind_constants()?;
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

    fn cfg_value(&self, v: &cfg::Value) -> L<Value> {
        Ok(match v {
            cfg::Value::Int(n) => Value::Int(*n),
            cfg::Value::Str(s) => Value::Str(self.interner.atom(s)),
            cfg::Value::Bool(b) => Value::Bool(*b),
            cfg::Value::Model(m) => Value::Model(self.interner.atom(m)),
            cfg::Value::Set(xs) => Value::set(
                xs.iter()
                    .map(|x| self.cfg_value(x))
                    .collect::<L<Vec<_>>>()?,
                self.cfg_budget,
                false,
            )
            .map_err(value_err)?,
            cfg::Value::Tuple(xs) => Value::seq(
                xs.iter()
                    .map(|x| self.cfg_value(x))
                    .collect::<L<Vec<_>>>()?,
                self.cfg_budget,
            )
            .map_err(value_err)?,
        })
    }

    /// What TLC's root table (`defns`) holds for the name `n` a cfg field gives: the plan's
    /// root lookup, as the loaded program implements it. Every cfg field reads a name here
    fn root_name(&self, n: &str) -> L<RootName<'_>> {
        let definition = |id: OpId| RootName::Definition(id, &self.defs[id.index()]);
        Ok(match self.plan.lookup(LookupSite::Root(n)).meaning {
            Meaning::Own(key) => definition(self.own_definition(key, n)?),
            Meaning::Written(w) => definition(self.invocation(w).ok_or_else(|| {
                unsupported(format!(
                    "the replacement of {n}, which no loaded definition computes"
                ))
            })?),
            Meaning::Value(c) => {
                let v = &self.const_table[c.index()];
                let mut shown = String::new();
                v.write_tla(&mut shown);
                RootName::Value(Held {
                    is_true: matches!(v, Value::Bool(true)),
                    shown,
                })
            }
            Meaning::Native(java) => RootName::Value(Held {
                is_true: false,
                shown: method_value(java),
            }),
            Meaning::Table(t) => RootName::Value(Held {
                is_true: false,
                shown: self.table_shown(t)?,
            }),
            Meaning::Variable(_) | Meaning::Absent => RootName::Undefined,
        })
    }

    /// The loaded definition that implements the declaration `key`, which the root's scope
    /// selects for `n`: the one loaded under `n` whose text is the declaration's
    fn own_definition(&self, key: DeclKey, n: &str) -> L<OpId> {
        let name = bindings::lowered(n);
        if let Some(why) = self.ambiguous.get(name) {
            return Err(unsupported(why.clone()));
        }
        let written = self.plan.declaration(key).written();
        self.index
            .get(name)
            .copied()
            .filter(|id| {
                let (m, x) = &self.origins[id.index()];
                written.is_none_or(|(wm, wx)| wm == m && wx == x)
            })
            .ok_or_else(|| {
                unsupported(format!(
                    "the definition {n}, which no loaded definition computes"
                ))
            })
    }

    /// What the name `n` a cfg finalizer field gives stands for, as TLC's lookup finds it
    fn cfg_target(&self, n: &str) -> L<CfgTarget> {
        Ok(match self.root_name(n)? {
            RootName::Definition(id, d) if d.params.is_empty() => CfgTarget::Definition(id),
            RootName::Definition(..) => CfgTarget::Parameterized,
            RootName::Value(_) => CfgTarget::Constant,
            RootName::Undefined => CfgTarget::Undefined,
        })
    }

    /// The definition the root name `n` stands for, none where TLC's table holds a value or
    /// nothing in its place
    fn root_definition(&self, n: &str) -> Option<(OpId, &Arc<Def>)> {
        match self.root_name(n).ok()? {
            RootName::Definition(id, d) => Some((id, d)),
            RootName::Value(_) | RootName::Undefined => None,
        }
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

    /// Whether TLC computes definition `id` in Java, so its lookup of the name finds a method
    /// and no definition; a library module may write others, such as `RTnow` of RealTime, and a
    /// spec may give a definition of its own the name of a method
    fn java_def(&self, id: OpId) -> bool {
        let (module, name) = &self.origins[id.index()];
        let arity = lower::pinst::written_arity(&self.defs[id.index()]);
        warpspec_sema::overrides::installed(module, name, arity)
    }

    /// The definition the occurrence `n` of the lowered trees reads: the binding pass's target
    /// where a cfg binding or Java method changes it, else the declaration as its module
    /// wrote it; none for a variable, a value, a method or a table
    fn site_def(&self, n: &lower::Name) -> Result<Option<(OpId, &Arc<Def>)>, ReferenceError> {
        let id = match self.references.occurrence(n)? {
            Occurrence::Bound(b) => match b.target {
                Target::Operator(id) => id,
                Target::Native(..) | Target::Value(_) | Target::Table { .. } => return Ok(None),
            },
            Occurrence::Variable(_) | Occurrence::Undefined => return Ok(None),
            Occurrence::Global if self.ambiguous.contains_key(n.as_str()) => return Ok(None),
            Occurrence::Global => match self.index.get(n.as_str()) {
                Some(&id) => id,
                None => return Ok(None),
            },
        };
        Ok(Some((id, &self.defs[id.index()])))
    }

    /// Whether the cfg binds the loaded definition `id` to something other than its written
    /// body: a `<-`, value or table on its declaration, or a module-scoped value or `<-` on
    /// the body it reads
    fn cfg_rebinds(&self, id: OpId) -> bool {
        self.rebound.contains_key(&id)
    }

    /// Refuses the CONSTRAINT or ACTION_CONSTRAINT `field` naming `n`, the definition `id`,
    /// where a module-scoped binding on its body is read elsewhere, by an occurrence in the
    /// spec or by the reference a cfg `_POSSIBLE` in `possible` makes: TLC stores the
    /// constraint on the definition's node in the binding's place, which no engine reproduces
    fn constraint_keeps_bindings(
        &self,
        field: &'static str,
        n: &cfg::Name,
        id: OpId,
        possible: &[cfg::Name],
    ) -> L<()> {
        let read = |source: Source| {
            self.references.reads(source)
                || possible.iter().any(|p| {
                    let r = self.plan.lookup(LookupSite::Generated(p.as_str()));
                    r.source == source
                })
        };
        match self.rebound.get(&id) {
            Some(r) if matches!(r.source, Source::Body(_)) && read(r.source) => Err(unsupported(
                PlanRefusal::ConstraintOverScopedBinding {
                    field,
                    name: n.name.clone(),
                }
                .to_string(),
            )),
            Some(_) | None => Ok(()),
        }
    }

    /// Whether TLC bounds the level of `a` above constant (`getLevelBound`), through the
    /// definitions it names and every argument of its calls
    fn above_constant(&self, a: &Ast) -> bool {
        level::module_level(self, a, LevelSemantics::TlcBound) > Level::Constant
    }

    /// What TLC's startup computes in the place of the definition `id`, by the binding TLC's
    /// lookup reads for it where its module wrote it
    fn startup_target(&self, id: OpId) -> StartupTarget {
        let Some(r) = self.rebound.get(&id) else {
            return StartupTarget::Own;
        };
        match r.meaning {
            Meaning::Value(_) | Meaning::Table(_) => StartupTarget::Valued,
            Meaning::Written(w) => StartupTarget::Invoked(self.written_ops[&w].ordinary),
            Meaning::Native(java) => match self.native_definition_named(java) {
                Some(e) if self.defs[e.index()].params.is_empty() => StartupTarget::Shared(e),
                _ => StartupTarget::Valued,
            },
            Meaning::Own(_) | Meaning::Variable(_) | Meaning::Absent => StartupTarget::Own,
        }
    }

    /// TLC's startup over `ops` (see [`StartupPlan`]), where `copies` are the cfg's substitutions
    /// for declared constants, each definition computed in the place [`Self::startup_target`]
    /// gives. TLC computes a module's substitutions in the order of SANY's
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
        mut walk: ModuleWalk,
        assumes: &[(String, Expr)],
        seeded: bool,
    ) -> L<StartupPlan> {
        let effects = op_effects(ops);
        let makes_strings = op_makes_strings(ops, &self.interner);
        let repeat_shows = op_repeat_shows(ops, assumes, seeded, &makes_strings);
        let shows = |id: OpId| effects[id.index()] || makes_strings[id.index()];
        // a definition that draws is computed in its place too, as the search refuses a draw
        let draws = ops_reaching(ops, is_draw_bi);
        // a LET INSTANCE includes unused operator bodies. Run the definition at its
        // scheduled site and refuse only if evaluation actually reaches one
        let unevaluated = op_unevaluated(ops);
        let mut at = 0usize;
        // a replaced definition another module wrote runs its replacement once more at
        // startup, in that module's place, which the interpreter does not follow
        if let Some((name, module, by)) = self
            .plan
            .replaced_outside_root()
            .map(|(n, m, w)| (n, m, self.written_ops[&w].ordinary))
            .find(|&(_, _, by)| repeat_shows[by.index()])
        {
            return Err(unsupported(format!(
                "the cfg replaces {name}, which {module} defines, by {}, which prints, sets TLC's registers, writes a file or reads one the spec may change, and which TLC computes once more at startup for {module}",
                ops[by.index()].name
            )));
        }
        let root = self.modules.len().saturating_sub(1);
        let mut visits: Vec<_> = self.modules.iter().enumerate().collect();
        let order: HashMap<_, _> = self
            .plan
            .modules()
            .names()
            .enumerate()
            .map(|(i, n)| (n, i))
            .collect();
        // expanded inner modules retain their lexical order beside their enclosing module
        visits.sort_by_key(|(_, m)| order.get(m.name.as_str()).copied().unwrap_or(root));
        for (mi, m) in visits {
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
            let subs: Vec<&Substitution> = copies.iter().filter(|c| c.module == m.name).collect();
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
                let arity = self.defs[c.of.index()].params.len();
                if arity != c.arity {
                    walk.fail(StartupError::Config(format!(
                        "The configuration file substitutes for {} with {} of different number of arguments.", c.constant, c.by
                    )));
                    return Ok(walk.finish(self.plan.clone()));
                }
                if arity != 0 {
                    continue;
                }
                if mi != root && repeat_shows[c.of.index()] {
                    return Err(unsupported(format!(
                        "the cfg substitutes {}, which prints, sets TLC's registers, writes a file or reads one the spec may change, for the constant {} of the extended module {}, which TLC computes again for each module extending it",
                        c.by, c.constant, m.name
                    )));
                }
                walk.substitute(ConstantSubstitution {
                    at,
                    constant: c.constant.clone(),
                    by: c.by.clone(),
                    op: c.of,
                    on_failure: if !ops[c.of.index()].constant
                        || self.above_constant(&self.defs[c.of.index()].body)
                    {
                        SubstituteFailure::StopsCfg
                    } else {
                        SubstituteFailure::Dropped
                    },
                });
                at += 1;
            }
            for d in m.startup_defs() {
                let Some(&id) = orig_index.get(&d.name) else {
                    continue;
                };
                let loaded = self.rewritten.get(&id);
                let id = id.index();
                if !Arc::ptr_eq(d, loaded.unwrap_or(&self.defs[id])) {
                    continue;
                }
                // a theorem's or assumption's statement is no operator definition, which alone
                // TLC computes
                if self.homes[id] != Some(mi) || !d.params.is_empty() || self.statement(id) {
                    continue;
                }
                // a value the cfg gives the definition is what TLC holds for it, and a
                // replacement is computed in its place
                let target = self.startup_target(OpId::from_index(id));
                let effective = match target {
                    StartupTarget::Valued => None,
                    StartupTarget::Own => Some(OpId::from_index(id)),
                    StartupTarget::Invoked(e) | StartupTarget::Shared(e) => Some(e),
                };
                // TLC keeps a replacement's value on the replacing definition alone, so each
                // use of the replaced name computes that definition's written body anew,
                // printing again, where a Java method or a table keeps one value for both
                let replaced_by = match target {
                    StartupTarget::Shared(e) if e.index() != id => Some(e),
                    StartupTarget::Shared(_)
                    | StartupTarget::Valued
                    | StartupTarget::Own
                    | StartupTarget::Invoked(_) => None,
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
                    let needs_evaluation =
                        !self.standard.library.contains(&m.name) && unevaluated[e.index()];
                    let destination = if self
                        .root_definition(&ops[e.index()].name)
                        .is_some_and(|(id, _)| id == e)
                    {
                        Destination::DeclarationAndRoot
                    } else {
                        Destination::Declaration
                    };
                    walk.define(
                        DefinitionSite {
                            at,
                            op: e,
                            destination,
                            slot: DefinitionSlot::of(OpId::from_index(id), e),
                        },
                        shows(e) || draws[e.index()] || needs_evaluation,
                    );
                }
                at += 1;
            }
        }
        Ok(walk.finish(self.plan.clone()))
    }

    /// Refuses a spec whose startup would show a definition of `dropped`: TLC computes each
    /// without parameters at startup whether the spec uses it or not, and one that prints,
    /// draws, makes a string or reaches what the interpreter does not evaluate does more there
    /// than hold a value nothing reads. `g` resolves the definitions compiled into `ops`
    fn check_dropped(&self, g: &Globals<'_>, ops: &[OpDef]) -> L<()> {
        if self.dropped.is_empty() {
            return Ok(());
        }
        let shows = |e: &Expr| {
            matches!(e.kind, ExprKind::Unsupported(_))
                || matches!(&e.kind, ExprKind::Builtin(bi, _)
                    if is_effect_bi(bi) || is_draw_bi(bi) || makes_strings_bi(bi, &self.interner))
        };
        // a name two definitions share is compiled as the kept one, and counted as the dropped
        // one by its spelling, since a use may mean either
        let either = HashMap::new();
        let g = Globals {
            ambiguous: &either,
            ..*g
        };
        let compile = |d: &Def, om: &str, on: &str| {
            let params: Vec<u32> = d.op_arity.iter().map(|&n| n as u32).collect();
            warpspec_sema::resolve::java_def_body(g.library, om, on, &params, true)
                .or_else(|| Resolver::new(&g).def(d).ok())
        };
        // the kept definitions using such a name were compiled to a refusal
        let recompiled: HashMap<usize, Option<Expr>> = self
            .defs
            .iter()
            .enumerate()
            .filter(|(_, d)| self.dropped.iter().any(|(_, x)| mentions(&d.body, &x.name)))
            .map(|(i, d)| {
                let (om, on) = &self.origins[i];
                (i, compile(d, om, on))
            })
            .collect();
        let dropped: Vec<(&Def, Option<Expr>)> = self
            .dropped
            .iter()
            .map(|(mi, d)| {
                let (om, on) = warpspec_sema::scoped::written_as(&self.modules[*mi], d);
                (&**d, compile(d, &om, &on))
            })
            .collect();
        let mut hit = vec![false; ops.len()];
        let mut shown: HashSet<&str> = HashSet::new();
        loop {
            let mut changed = false;
            let reaches = |body: Option<&Expr>, hit: &[bool]| {
                body.is_none_or(|e| reaches_expr(e, hit, shows))
            };
            let names = |d: &Def, shown: &HashSet<&str>| shown.iter().any(|n| mentions(&d.body, n));
            for (i, op) in ops
                .iter()
                .enumerate()
                .filter(|(i, _)| !hit[*i])
                .collect::<Vec<_>>()
            {
                let body = recompiled.get(&i).map_or(Some(&op.body), Option::as_ref);
                if reaches(body, &hit) || self.defs.get(i).is_some_and(|d| names(d, &shown)) {
                    hit[i] = true;
                    changed = true;
                }
            }
            for (d, body) in &dropped {
                if !shown.contains(d.name.as_str())
                    && (reaches(body.as_ref(), &hit) || names(d, &shown))
                {
                    shown.insert(&d.name);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        match self.dropped.iter().find(|(mi, d)| {
            d.params.is_empty()
                && shown.contains(d.name.as_str())
                && !self.is_statement(&self.modules[*mi], d)
        }) {
            Some((_, d)) => Err(unsupported(format!(
                "{}, one of which may show what startup computes of it",
                distinct_declarations(&d.name)
            ))),
            None => Ok(()),
        }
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

    /// Pushes the uncached invocation of the definition `of`, a copy of its tree under its
    /// name that no name of the index reaches, and returns its id
    fn push_invocation(&mut self, of: OpId) -> OpId {
        let id = OpId::from_index(self.defs.len());
        let d = &self.defs[of.index()];
        let copy = Def {
            name: d.name.clone(),
            params: d.params.clone(),
            op_arity: d.op_arity.clone(),
            body: d.body.clone(),
            in_recursive: d.in_recursive,
            instance: d.instance,
            origin: d.origin.clone(),
        };
        self.defs.push(Arc::new(copy));
        let origin = self.origins[of.index()].clone();
        self.origins.push(origin);
        self.copied.push(false);
        self.homes.push(None);
        let scope = self.scopes[of.index()].clone();
        self.scopes.push(scope);
        self.replaced_defs.insert(id, of);
        id
    }

    /// Share a helper's syntax with Java while keeping a separate compiled body
    fn java_helper(&mut self, source: usize) -> OpId {
        let id = OpId::from_index(self.defs.len());
        self.defs.push(self.defs[source].clone());
        self.origins.push(self.origins[source].clone());
        self.copied.push(false);
        self.homes.push(None);
        self.scopes.push(self.scopes[source].clone());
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
        let mut at = Vec::new();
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
        let mut scopes = FreshScopes::new(slots, self.scopes.clone(), special);
        for (a, scope) in &at {
            scopes.place(a, scope);
        }
        (scopes, specials)
    }

    /// The definition a name `n` means past the cfg's replacements, as the compiler resolves
    /// it, unless two loaded modules define it differently
    fn resolve_op(&self, n: &lower::Name) -> Result<Option<OpId>, ReferenceError> {
        Ok(self.site_def(n)?.map(|(id, _)| id))
    }

    fn finish(
        mut self,
        cfg: &Config,
        opts: &Options,
        mode: LoadMode,
        fresh: &Unkept<'_>,
        bindings: &bindings::Bindings<'_>,
    ) -> L<Program> {
        // Snapshot the definition table before any invocation copy is pushed, so
        // Java-overridden operators that the interpreter evaluates from their built-in TLA+
        // bodies never pick up cfg overrides on other operators
        let orig_index = self.index.clone();
        let orig_len = self.defs.len();
        // TLC evaluates the definition a replacement binds directly, past the value startup
        // keeps on that definition: `C <- D` and `F <- D` (scoped or not) point `C` and `F` at
        // `D`'s `OpDefNode`, so each of their uses computes `D`'s body anew. Every written
        // definition a binding reads gets one uncached invocation, apart from the definition
        // its own name reads
        let plan = bindings.plan;
        let mut written: Vec<WrittenOpId> = plan
            .declarations()
            .iter()
            .map(|(_, d)| d.binding())
            .chain(
                plan.bodies()
                    .iter()
                    .filter(|(_, b)| b.source() != BodySource::Java)
                    .map(|(_, b)| b.binding()),
            )
            .filter_map(|b| match b {
                Binding::Definition(w) => Some(w),
                Binding::Value(_) | Binding::Native(_) | Binding::Table(_) => None,
            })
            .collect();
        written.sort();
        written.dedup();
        let mut copy_ids: HashSet<OpId> = HashSet::new();
        for w in written {
            let name = bindings::lowered(plan.written().get(w).name());
            let ordinary = *orig_index
                .get(name)
                .ok_or_else(|| unsupported(format!("missing definition of {name}")))?;
            let invocation = self.push_invocation(ordinary);
            copy_ids.insert(invocation);
            self.written_ops.insert(
                w,
                WrittenOp {
                    ordinary,
                    invocation,
                },
            );
        }
        // TLC computes the definition the cfg substitutes for a declared constant as it reads
        // the cfg, keeping its value on that definition alone
        let mut copies: Vec<Substitution> = plan
            .declarations()
            .iter()
            .filter(|(_, d)| d.kind() == DeclKind::Constant)
            .filter_map(|(_, d)| match d.binding() {
                Binding::Definition(w) => Some((d, w)),
                Binding::Value(_) | Binding::Native(_) | Binding::Table(_) => None,
            })
            .map(|(d, w)| {
                let of = self.written_ops[&w].ordinary;
                let module = plan.modules().constant_owner(d.key()).ok_or_else(|| {
                    unsupported(format!("missing declaring module for {}", d.name()))
                })?;
                Ok(Substitution {
                    module: module.to_owned(),
                    constant: bindings::lowered(d.name()).to_string(),
                    by: bindings::lowered(plan.written().get(w).name()).to_string(),
                    of,
                    arity: d.arity(),
                })
            })
            .collect::<L<_>>()?;
        copies.sort_by(|a, b| (&a.constant, &a.by).cmp(&(&b.constant, &b.by)));
        // When any cfg operator override is active, clone any non-Java helper definitions
        // transitively referenced inside Java-overridden TLA+ bodies so Java-overridden bodies
        // evaluate against un-overridden built-in helpers while user calls still see cfg overrides
        let has_op_override = !self.rebound.is_empty()
            || !copy_ids.is_empty()
            || plan.declarations().iter().any(|(_, d)| {
                d.kind() == DeclKind::Definition || d.source() == DeclSource::Replacement
            });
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
                let clean_id = self.java_helper(hid);
                let name = self.defs[hid].name.clone();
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
        // value at startup, and a copy the cfg substitutes for a constant is not one. A
        // module-scoped `<-` on the method's body keeps the entry: the uses it binds already
        // call the replacement, while TLC's root table, which another `<-` naming the method
        // reads, still holds the Java method
        let natives: HashMap<OpId, BuiltinId> = self
            .defs
            .iter()
            .enumerate()
            .filter_map(|(i, d)| {
                let id = OpId::from_index(i);
                let (om, on) = &self.origins[i];
                if !self.standard.library.contains(om) || copy_ids.contains(&id) {
                    return None;
                }
                let base = warpspec_sema::resolve::unqualified(&d.name);
                let written = self.renamed.get(base).map_or(base, |(_, x)| x.as_str());
                let (op, n) = JavaNative::of(om, on)?;
                (written == on && n == op_params[i].len()).then_some((id, BuiltinId::Java(op)))
            })
            .collect();
        // Lowering a recursive function `f[i \in S] == ...` inlines `f`'s constructor into
        // `f!app` wherever `f` appears as a value (e.g., `Apply0(f)` or `DOMAIN f`). Restore
        // those self-value occurrences to `Ast::Ident(f)` so they go through `f`'s cached
        // startup domain rather than re-evaluating `S` on every recursive step.
        {
            fn replace_self_whole(a: &Ast, target: &Ast, name: &str) -> Ast {
                if a == target {
                    return Ast::Ident(lower::Name::new(name));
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
                        || self.cfg_rebinds(OpId::from_index(owner_id))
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
        self.references = bindings.references(&self, &orig_index)?;
        PassedOperators::rewrite(&mut self)?;
        let const_names = self.const_names();
        let (fresh_scopes, specials) = self.fresh_scopes();
        let mut fresh_names: Vec<(u32, String)> = fresh_scopes
            .slots
            .iter()
            .map(|(n, &k)| (k, n.clone()))
            .collect();
        fresh_names.sort();
        let fresh_names: Vec<String> = fresh_names.into_iter().map(|(_, n)| n).collect();
        let var_ids: HashMap<String, VarId> = self
            .vars
            .iter()
            .map(|(n, &i)| (n.clone(), VarId::from_index(i as usize)))
            .collect();
        let empty_cfg_overrides: HashSet<(Option<String>, String)> = HashSet::new();
        // the Java helpers read their modules' text, which no cfg binding changes
        let java_refs = References::new(var_ids);
        let applied = AppliedParameters::default();
        let java_g = Globals {
            references: &java_refs,
            library: &self.standard.library,
            table_arity_errors: &self.table_arity_errors,
            cfg_overrides: &empty_cfg_overrides,
            ops: &java_index,
            op_params: &op_params,
            ambiguous: &self.ambiguous,
            natives: &natives,
            skipped: &self.skipped,
            interner: &self.interner,
            names: &self.names,
            fresh: &fresh_scopes,
            applied: &applied,
        };
        let g = Globals {
            references: &self.references,
            library: &self.standard.library,
            table_arity_errors: &self.table_arity_errors,
            cfg_overrides: &self.cfg_overrides,
            ops: &self.index,
            op_params: &op_params,
            ambiguous: &self.ambiguous,
            natives: &natives,
            skipped: &self.skipped,
            interner: &self.interner,
            names: &self.names,
            fresh: &fresh_scopes,
            applied: &applied,
        };
        // the operators TLC computes in Java, their copies included
        let java_operators: HashSet<OpId> = (0..self.defs.len())
            .chain(specials.iter().map(|(id, _)| id.index()))
            .enumerate()
            .filter(|&(_, id)| {
                let (module, name) = &self.origins[id];
                let arity = lower::pinst::written_arity(&self.defs[id]);
                warpspec_sema::overrides::installed(module, name, arity)
            })
            .map(|(i, _)| OpId::from_index(i))
            .collect();
        // each definition, then each copy an instance's ENABLED reads its variables apart in
        let compiled = (0..self.defs.len())
            .map(|id| (id, None))
            .chain(specials.iter().map(|(id, f)| (id.index(), Some(f.clone()))));
        let mut locations = locations::Locations::default();
        let mut ops: Vec<OpDef> = compiled
            .map(|(id, apart): (usize, Option<Scope>)| -> L<OpDef> {
                let (d, (om, on), params) = (&self.defs[id], &self.origins[id], &op_params[id]);
                let mut uses_cfg_replace = self.replaced_defs.contains_key(&OpId::from_index(id));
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
                    None => {
                        let mut c = match apart {
                            Some(f) => Resolver::primed_apart(globals, f),
                            None => Resolver::new(globals),
                        };
                        let e = c.def(d).map_err(refused_reference)?;
                        if !use_java_g {
                            uses_cfg_replace |= c.used_replace();
                        }
                        e
                    }
                };
                if let Some(parsed) = self.parsed.get(om) {
                    locations::record(parsed, on, &d.body, &body, &mut Vec::new(), &mut locations);
                }
                let read_once = warpspec_sema::resolve::read_once(&body, params);
                let recursive = d.in_recursive;
                let library = self.library_def(OpId::from_index(id));
                Ok(OpDef {
                    name: d.name.clone(),
                    params: params.clone(),
                    literal_body: warpspec_sema::overrides::StartupLiteral::of(&d.body).is_some(),
                    written_operands: warpspec_sema::resolve::written_operands(d),
                    read_once,
                    body,
                    constant: false,
                    startup: Default::default(),
                    startup_reads_state: false,
                    least_level: 0,
                    uses_cfg_replace,
                    recursive,
                    library,
                    rec_fn: false,
                    rec_dom_owner: None,
                })
            })
            .collect::<L<_>>()?;
        self.check_dropped(&g, &ops)?;
        // the level of a body that reaches what the interpreter does not compile, such as an
        // INSTANCE it does not expand, is SANY's, by which TLC tells what it computes at
        // startup; any other body shows its level
        let unevaluated = op_unevaluated(&ops);
        for (i, op) in ops.iter_mut().enumerate() {
            if unevaluated[i] {
                op.least_level = op.least_level.max(self.sany_level(i));
            }
        }
        let levels = crate::level::op_levels(&ops, LevelSemantics::TlcBound);
        let sany_levels = crate::level::op_levels(&ops, LevelSemantics::SanyLexical);
        let volatile = op_volatile(&ops);
        let effectful = op_effectful(&ops);
        let makes_strings = op_makes_strings(&ops, &self.interner);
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
            // eagerly computing its entries. A body that is a bare numeral or string is a
            // `NumeralNode` or `StringNode`, not an `OpApplNode`, so `SpecProcessor.processConstantDefns`
            // leaves it as an `OpDefNode` rather than folding it into `defns` (`-3` is `Neg`
            // and `TRUE`/`FALSE` are `Bool`, which SANY represents as `OpApplNode` and folds)
            let keepable = op.params.is_empty()
                && !v
                && !op.body.is_bare_literal()
                && i < self.defs.len()
                && !self.statement(i)
                && !copy_ids.contains(&OpId::from_index(i))
                && !java_clean_ids.contains(&OpId::from_index(i))
                && (self.copied[i] || !fresh.contains(&self.origins[i].0))
                // no definition holds what an instance substitutes, so its effects wait for a use
                && !(effectful[i] && self.substitutions.contains(&op.name));
            op.startup = warpspec_sema::evaluation::Startup::of(l, keepable, op.rec_fn);
            op.startup_reads_state = (op.startup.keeps_value() || op.startup.keeps_domain())
                && sany_levels[i] > Level::Constant;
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
                && let Some(shape) = MemoShape::of(&op.body.kind)
            {
                cache_plan[i].state_memo = Some((read_vars[i].iter().copied().collect(), shape));
            }
        }
        for op in &mut ops {
            refuse_effectful_let_inst_subs(&mut op.body, &effectful);
        }
        // where TLC reads a definition it keeps a value for as written all the same
        let mut as_written = WrittenReads::default();
        for (i, op) in ops.iter().enumerate() {
            let source = match i.checked_sub(self.defs.len()) {
                Some(copy) => specials[copy].0.index(),
                None => i,
            };
            self.written_reads(source, &op.body, &ops, &effectful, fresh, &mut as_written);
        }
        let as_written = RefCell::new(as_written);
        let locations = RefCell::new(locations);
        let resolve = |a: &Ast| -> L<Expr> {
            let mut e = Resolver::new(&g).top(a).map_err(refused_reference)?;
            refuse_effectful_let_inst_subs(&mut e, &effectful);
            Ok(e)
        };
        // records where `a`, a part of a definition's body, wrote what `e` evaluates
        let record = |a: &Ast, e: &Expr| {
            let Some((i, mut path)) = (self.defs.iter().enumerate())
                .find_map(|(i, d)| Some((i, lower::ast_path(&d.body, a)?)))
            else {
                return;
            };
            self.written_reads(i, e, &ops, &effectful, fresh, &mut as_written.borrow_mut());
            let (module, original) = &self.origins[i];
            if let Some(parsed) = self.parsed.get(module) {
                locations::record(
                    parsed,
                    original,
                    a,
                    e,
                    &mut path,
                    &mut locations.borrow_mut(),
                );
            }
        };
        let top = |a: &Ast| -> L<Expr> {
            let e = resolve(a)?;
            record(a, &e);
            Ok(e)
        };
        let closed = |part: &ClosedPart<'_>| -> L<Expr> {
            let whole = resolve(&part.ast)?;
            let mut e = &whole;
            for binding in &part.around {
                let ExprKind::Let(group, body) = &e.kind else {
                    break;
                };
                match binding {
                    ClosedBinding::Let(defs) => {
                        for (d, l) in defs.iter().zip(&group.defs) {
                            record(&d.body, &l.body);
                        }
                    }
                    ClosedBinding::Argument(arg) => {
                        for d in &group.defs {
                            record(arg, &d.body);
                        }
                    }
                }
                e = body;
            }
            if let Some(source) = part.source {
                record(source, e);
            }
            Ok(whole)
        };
        let effects = op_effects(&ops);
        // a part TLC evaluates as a value, where an effect shows how often it does
        let evaluated = |part: ClosedPart<'_>| -> L<Expr> {
            let e = closed(&part)?;
            let mut at = &e;
            for _ in &part.around {
                let ExprKind::Let(group, body) = &at.kind else {
                    break;
                };
                if group
                    .defs
                    .iter()
                    .any(|d| expr_reaches(&d.body, &effects, is_effect_bi))
                {
                    return closed(&part.each_use());
                }
                at = body;
            }
            Ok(e)
        };
        let level = |e: &Expr| crate::level::bound(&ops, e, &None);

        let mut fields = ConfigSteps::default();
        let reference = |n: &cfg::Name, op| ConfigReference {
            name: n.name.clone(),
            level: self.original_level(n.as_str(), op),
            op,
        };
        let body_location = |id: OpId| {
            let (m, n) = self.origins.get(id.index())?;
            lower::body_location(self.parsed.get(m)?, n)
        };
        let mut check_locations = HashMap::new();
        // TLC selects the body, not a reference to the value installed at startup.
        // keep ordinary calls for non-folded definitions, including recursive domains
        let mut written = |id: OpId| -> L<Expr> {
            let expr = if ops[id.index()].startup.keeps_value() {
                top(&self.defs[id.index()].body)?
            } else {
                Expr::new(ExprKind::Call(id, Vec::new()))
            };
            if let Some(at) = body_location(id) {
                check_locations.insert(expr.id(), at);
            }
            Ok(expr)
        };
        // TLC's lookup of a field's name in its root table, as `processConfig` refuses it
        let read_field = |field: CfgField, n: &cfg::Name| -> L<OpId> {
            let word = field.word();
            match self.root_name(n.as_str())? {
                RootName::Definition(id, d) if d.params.is_empty() => Ok(id),
                RootName::Definition(..) if matches!(field, CfgField::Property) => Err(config(
                    format!("TLC requires {n} not to take any argument."),
                )),
                RootName::Definition(..) => Err(config(format!(
                    "TLC requires {word} not to take any argument, but one was given: {n}"
                ))),
                RootName::Value(_) if matches!(field, CfgField::Symmetry) => Err(unsupported(
                    format!("the SYMMETRY {n}, which names a value rather than a definition"),
                )),
                RootName::Value(_) => Err(config(format!("The {word} {n} cannot be a constant."))),
                RootName::Undefined if self.proof => Err(unsupported(format!(
                    "the {} {n} named in the cfg, which a standard module the interpreter skips may define",
                    field.cfg_word()
                ))),
                RootName::Undefined => Err(config(format!(
                    "The {word} {n} specified in the configuration file\nis not defined in the specification."
                ))),
            }
        };

        let predicate = |field: CfgField, n: &cfg::Name| -> L<Option<OpId>> {
            match self.root_name(n.as_str())? {
                RootName::Value(Held { is_true: true, .. }) => Ok(None),
                RootName::Value(Held { shown, .. }) => Err(Stop::ConstantCheck {
                    message: format!("The {} of {n} is equal to {shown}", field.word()),
                }),
                _ => read_field(field, n).map(Some),
            }
        };
        let mut invariants = Vec::new();
        for n in &cfg.invariants {
            let Some(entry) = schedule(&mut fields.invariants, predicate(CfgField::Invariant, n))
            else {
                continue;
            };
            let Some(id) = entry else {
                fields
                    .invariants
                    .push(StartupStep::ConstantInvariant(n.name.clone()));
                continue;
            };
            if let Some(expr) = schedule(&mut fields.invariants, written(id)) {
                fields
                    .invariants
                    .push(StartupStep::Invariant(reference(n, id)));
                invariants.push((n.name.clone(), expr));
            }
        }
        let mut spec_checks = Vec::new();
        let mut init_sources = Vec::new();
        let mut fairness = Vec::new();
        let mut spec_init_names: Option<Vec<String>> = None;
        let mut spec_next_name: Option<String> = None;
        let mut spec_action = None;
        let mut spec_split = None;
        let mut init_level = Level::Constant;
        let (init, next) = if let Some(s) = &cfg.specification {
            let behavior = (|| {
                if cfg.init.is_some() || cfg.next.is_some() {
                    return Err(config(
                        "the cfg names SPECIFICATION and INIT or NEXT, where TLC takes one or the other",
                    ));
                }
                let d = match self.root_name(s.as_str())? {
                    RootName::Definition(id, d) if d.params.is_empty() => {
                        fields.behavior.push(StartupStep::Behavior(
                            BehaviorSelection::Specification(reference(s, id)),
                        ));
                        d
                    }
                    RootName::Definition(..) => {
                        return Err(config(format!(
                            "TLC requires {s} not to take any argument."
                        )));
                    }
                    RootName::Value(Held { shown, .. }) => {
                        return Err(config(format!("The value of {s} is equal to {shown}")));
                    }
                    RootName::Undefined if self.proof => {
                        return Err(unsupported(format!(
                            "the SPECIFICATION {s} named in the cfg, which a standard module the interpreter skips may define"
                        )));
                    }
                    RootName::Undefined => {
                        return Err(config(format!(
                            "The name {s} specified in the configuration file\nis not defined in the specification."
                        )));
                    }
                };
                let SpecParts {
                    items,
                    next,
                    fair,
                    invalid,
                } = self.spec_parts(d)?;
                fairness = fair
                    .iter()
                    .map(|p| evaluated(self.close_part(p)?))
                    .collect::<L<_>>()?;
                let mut inits = Vec::new();
                let mut sources = Vec::new();
                for item in &items {
                    match item {
                        SpecItem::Conjunct(p) => {
                            let c = self.spec_conjunct(p, &ops)?;
                            spec_checks.extend(c.checks);
                            if c.state {
                                sources.push(c.source.or_else(|| self.part_source(p)));
                                inits.push(p);
                            }
                        }
                        SpecItem::BoxSub(sub) => {
                            if self.subscript_cycles(&self.close_part(sub)?.ast)? {
                                spec_checks.push(SpecConstant::SubscriptCycle);
                            }
                        }
                    }
                }
                init_sources = sources
                    .into_iter()
                    .collect::<Option<Vec<_>>>()
                    .unwrap_or_default();
                spec_init_names = inits.iter().map(|p| p.global_name()).collect();
                spec_next_name = next.as_ref().and_then(SpecPart::global_name);
                if let Some(loc) = invalid {
                    spec_checks.push(SpecConstant::CannotHandleFormula {
                        spec: s.name.clone(),
                        loc,
                    });
                }
                // TLC reports a missing initial predicate once it has checked the constant
                // conjuncts, so the check does
                // each conjunct compiled where it is written, which decides what an ENABLED in
                // it primes apart
                let mut inits = inits
                    .into_iter()
                    .map(|p| {
                        let part = self.close_part(p)?;
                        let bare = part.around.is_empty();
                        let e = evaluated(part)?;
                        // TLC bounds a predicate in the context of the LETs around it, as
                        // `spec_conjunct` did, not as a LET whose definitions count
                        if bare {
                            init_level = init_level.max(level(&e));
                        }
                        Ok(e)
                    })
                    .collect::<L<Vec<_>>>()?;
                let init = match inits.len() {
                    0 | 1 => inits.pop(),
                    _ => Some(Expr::new(ExprKind::And(inits))),
                };
                let next = next.map(|p| self.close_action(&p)).transpose()?;
                let action = next.as_ref().map(|(p, _)| closed(p)).transpose()?;
                if let Some((p, reached)) = next {
                    spec_action = Some(p.ast);
                    spec_split = reached.as_ref().map(&resolve).transpose()?;
                }

                Ok((init, action))
            })();
            schedule(&mut fields.behavior, behavior).unwrap_or_default()
        } else {
            let init = cfg.init.as_ref().and_then(|n| {
                let id = schedule(&mut fields.behavior, read_field(CfgField::Init, n))?;
                fields
                    .behavior
                    .push(StartupStep::Behavior(BehaviorSelection::Init(reference(
                        n, id,
                    ))));
                init_sources.extend(self.init_source(&self.defs[id.index()].body));
                spec_init_names = Some(vec![n.name.clone()]);
                schedule(&mut fields.behavior, written(id))
            });
            let next = cfg.next.as_ref().and_then(|n| {
                let id = schedule(&mut fields.behavior, read_field(CfgField::Next, n))?;
                fields
                    .behavior
                    .push(StartupStep::Behavior(BehaviorSelection::Next(reference(
                        n, id,
                    ))));
                spec_next_name = Some(n.name.clone());
                // the action splitter needs the declaration to name its actions and
                // indexes its written body directly, without evaluating this call
                Some(Expr::new(ExprKind::Call(id, Vec::new())))
            });
            if cfg.init.is_none() && cfg.next.is_none() {
                fields
                    .behavior
                    .push(StartupStep::Behavior(BehaviorSelection::Absent));
            }
            (init, next)
        };
        if cfg.specification.is_none()
            && let Some(i) = &init
        {
            init_level = level(i);
        }
        if init_level > Level::State {
            fields
                .behavior
                .push(StartupStep::Fail(StartupError::Unsupported(
                    "an initial predicate that is not a state predicate".into(),
                )));
        }
        let cfg_has_init = cfg.specification.is_some() || cfg.init.is_some();
        // with no variables, TLC finds no state only where startup left no initial predicate.
        // it evaluates any other over the one empty state, which may fail or deadlock
        let init = if self.var_names.is_empty() && cfg_has_init && init.is_none() {
            if cfg.invariants.is_empty() && cfg.properties.is_empty() {
                Some(Expr::bool(false))
            } else {
                // startup requires the predicate for the checks it does not drop as TRUE
                if !(cfg.postconditions.is_empty() && cfg.possible.is_empty()) {
                    fields
                        .behavior
                        .push(StartupStep::Fail(StartupError::Unsupported(
                            "a POSTCONDITION or _POSSIBLE beside an INVARIANT or PROPERTY of a \
                             SPECIFICATION with no initial predicate and no variables"
                                .into(),
                        )));
                }
                None
            }
        } else {
            init
        };
        let fingerprint_source = spec_init_names.as_deref().and_then(|names| {
            let [name] = names else { return None };
            let (_, def) = self.root_definition(name)?;
            let Ast::Bin("=", _, rhs) = &def.body else {
                return None;
            };
            match &**rhs {
                Ast::Ident(_) => Some(FingerprintSource::Constant),
                _ => self.locate(rhs).map(FingerprintSource::Expression),
            }
        });

        let mut notes = Vec::new();
        let mut unchecked = Vec::new();
        let mut prop_parts = Vec::new();
        let mut opaque_asts: Vec<(&Ast, usize)> = Vec::new();
        for n in &cfg.properties {
            let Some(Some(id)) = schedule(&mut fields.properties, predicate(CfgField::Property, n))
            else {
                continue;
            };
            let d = &self.defs[id.index()];
            let start = prop_parts.len();
            let result = (|| {
                let liveness = || {
                    unsupported(format!(
                        "the PROPERTY {n}, which conjoins more than []P, [][A]_v and state predicates"
                    ))
                };
                let mut parts = Vec::new();
                self.safety_parts(n.as_str(), &d.body, true, &mut parts, 0)?;
                let has_opaque = parts.iter().any(|p| matches!(p, Part::Opaque { .. }));
                if opts.skip_liveness && !has_opaque {
                    // only []P stays checked, as an invariant; initial, action and temporal
                    // conjuncts are left to a check with liveness on, as the compiled tier does
                    if parts.iter().any(|p| !matches!(p, Part::Always(..))) {
                        unchecked.push(n.name.clone());
                    }
                    parts.retain(|p| matches!(p, Part::Always(..)));
                    if parts.is_empty() {
                        return Ok(());
                    }
                }
                let (mut n_always, mut n_inits, mut n_actions, mut n_temporal) = (0, 0, 0, 0);
                for part in parts {
                    match part {
                        Part::Always(name, p) => {
                            let e = top(p)?;
                            if level(&e) > Level::State {
                                return Err(liveness());
                            }
                            prop_parts.push(PropPart::Always { name, expr: e });
                            n_always += 1;
                        }
                        Part::Init(name, p) => {
                            let e = top(p)?;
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
                            let e = top(a)?;
                            if level(&e) > Level::Action {
                                return Err(liveness());
                            }
                            prop_parts.push(PropPart::Action { name, expr: e });
                            n_actions += 1;
                        }
                        Part::Live(a) => {
                            prop_parts.push(PropPart::Live {
                                property: n.name.clone(),
                                expr: top(a)?,
                            });
                            n_temporal += 1;
                        }
                        Part::Opaque { name, whole, ast } => {
                            let expr = Box::new(top(ast)?);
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
                Ok(())
            })();
            fields.properties.push(StartupStep::Property(
                reference(n, id),
                start..prop_parts.len(),
            ));
            schedule(&mut fields.properties, result);
        }
        if !unchecked.is_empty() {
            notes.push(format!(
                "SAFETY ONLY: PROPERTY {} not checked (--skip-liveness)",
                unchecked.join(", ")
            ));
        }

        let mut constraints = WrittenConstraints::default();
        for (field, names, steps, exprs, max, step) in [
            (
                CfgField::Constraint,
                &cfg.constraints,
                &mut fields.constraints,
                &mut constraints.state,
                Level::State,
                StartupStep::Constraint as fn(_, _) -> _,
            ),
            (
                CfgField::ActionConstraint,
                &cfg.action_constraints,
                &mut fields.action_constraints,
                &mut constraints.action,
                Level::Action,
                StartupStep::ActionConstraint,
            ),
        ] {
            for n in names {
                let Some(Some(id)) = schedule(steps, predicate(field, n)) else {
                    continue;
                };
                let kept = match levels[id.index()] > max {
                    true => Err(unsupported(format!(
                        "the {} {n} exceeds {max} level",
                        field.cfg_word()
                    ))),
                    false => written(id),
                }
                .map(|expr| exprs.cfg(&n.name, expr))
                .map_err(startup_error);
                steps.push(step(reference(n, id), kept));
                // TLC discards the binding even where startup folded the constraint to TRUE
                schedule(
                    steps,
                    self.constraint_keeps_bindings(field.cfg_word(), n, id, &cfg.possible),
                );
            }
        }
        if let Some(n) = &cfg.rl_reward
            && let Some(id) = schedule(&mut fields.reward, read_field(CfgField::RlReward, n))
        {
            fields.reward.push(StartupStep::Reward(reference(n, id)));
        }
        if let Some(n) = &cfg.periodic
            && let Some(id) = schedule(&mut fields.periodic, read_field(CfgField::Periodic, n))
        {
            fields
                .periodic
                .push(StartupStep::Periodic(reference(n, id)));
        }
        let mut possible = Vec::new();
        for n in &cfg.possible {
            match read_field(CfgField::Possible, n) {
                Ok(id) => {
                    possible.push(reference(n, id));
                    if possible.last().is_some_and(|r| r.level == Level::Temporal) {
                        fields
                            .possible
                            .push(StartupStep::ValidatePossible(std::mem::take(&mut possible)));
                        fields.possible.push(StartupStep::Fail(StartupError::Config(format!("The possible of {n} is equal to a temporal formula; only state- and action-level predicates are supported"))));
                        break;
                    }
                }
                Err(e) => {
                    fields
                        .possible
                        .push(StartupStep::ValidatePossible(std::mem::take(&mut possible)));
                    schedule::<()>(&mut fields.possible, Err(e));
                    break;
                }
            }
        }
        let possible_checks = if possible.is_empty() {
            None
        } else {
            let generated = self.possible(&possible, &mut constraints);
            fields
                .possible
                .push(StartupStep::ValidatePossible(possible));
            let checks = schedule(&mut fields.possible, generated);
            let installation = self
                .plan
                .generated_conflict()
                .map_or(GeneratedModule::Installed, GeneratedModule::Refused);
            fields
                .possible
                .push(StartupStep::InstallPossible(installation));
            if !matches!(mode, LoadMode::Bfs | LoadMode::Finalized)
                || opts.continue_search
                || opts.simulate_mode
                || opts.dfid.is_some()
            {
                fields
                    .possible
                    .push(StartupStep::Fail(StartupError::Unsupported(
                        "the cfg's _POSSIBLE".into(),
                    )));
            }
            checks
        };
        let mut view_trace = None;
        let view = cfg.view.as_ref().and_then(|n| {
            let id = schedule(&mut fields.view, read_field(CfgField::View, n))?;
            view_trace = opts.view_trace.map(|option| view::ViewTrace {
                name: n.as_str().to_string(),
                labels: view::labels(&self, id.index()),
                diff: option.diff,
            });
            fields.view.push(StartupStep::View(reference(n, id)));
            if levels[id.index()] > Level::State {
                fields
                    .view
                    .push(StartupStep::Fail(StartupError::Unsupported(format!(
                        "the VIEW {n}, which is not a state predicate"
                    ))));
            }
            schedule(&mut fields.view, written(id))
        });
        let view_projection = view
            .as_ref()
            .map(|v| ViewProjection::analyze(v, &ops, self.var_names.len()))
            .unwrap_or_default();
        let symmetry = cfg.symmetry.as_ref().and_then(|n| {
            let id = schedule(&mut fields.symmetry, read_field(CfgField::Symmetry, n))?;
            if levels[id.index()] > Level::Constant {
                fields
                    .symmetry
                    .push(StartupStep::Fail(StartupError::Unsupported(format!(
                        "the SYMMETRY {n}, which is not constant"
                    ))));
            }
            fields
                .symmetry
                .push(StartupStep::Symmetry(reference(n, id)));
            schedule(&mut fields.symmetry, written(id))
        });
        // TLC does not reject an undefined or constant ALIAS when reading the cfg: if no
        // counterexample trace is printed the check passes, and when a trace is printed TLC
        // reports the alias error in `_ALIASEvalError` on each state (handled by the ALIAS pass).
        let cfg_op = |n: &cfg::Name| -> L<CfgOp> {
            Ok(CfgOp {
                name: n.as_str().to_string(),
                target: self.cfg_target(n.as_str())?,
            })
        };
        let alias = cfg.alias.as_ref().map(cfg_op).transpose()?;
        // TLC's depth-first checker looks up and evaluates none of the command line's
        let command_checks = match opts.dfid {
            Some(_) => Vec::new(),
            None => opts
                .command_checks
                .iter()
                .map(|c| self.command_check(c, &ops, body_location))
                .collect::<L<Vec<_>>>()?,
        };
        // TLC loads the definitions but its depth-first checker never schedules postconditions
        let resolved_postconditions: Vec<CfgOp> =
            cfg.postconditions.iter().map(cfg_op).collect::<L<_>>()?;
        let postconditions = if opts.dfid.is_some() {
            Vec::new()
        } else {
            resolved_postconditions
        };
        let postcondition_locations = postconditions
            .iter()
            .map(|c| body_location(c.op()?))
            .collect();
        // the definitions TLC's finalizers evaluate, which reach whatever they call
        let finalizer_roots: Vec<OpId> = alias
            .iter()
            .chain(&postconditions)
            .filter_map(CfgOp::op)
            .chain(possible_checks.as_ref().map(|p| p.check))
            .chain(command_checks.iter().filter_map(ProgramCheck::op))
            .collect();
        // TLC does not reject a temporal-level NEXT at config load time (`SpecProcessor.processConfigInitAndNext`):
        // if Init yields no states or Next short-circuits before evaluating a temporal operator, TLC succeeds;
        // otherwise reaching `ExprKind::Temporal` at runtime raises `EC.TLC_ENCOUNTERED_FORMULA_IN_PREDICATE` (exit 75).

        let mut assumes = Vec::new();
        for m in self
            .modules
            .iter()
            .filter(|m| !self.option_only.contains(&m.name))
        {
            // TLC's `Tool.checkAssumptions()` skips `AXIOM` statements (`!isAxiom[i]`).
            for a in m.assumes.iter().filter(|a| !a.is_axiom) {
                let at = format!("{} of module {}", a.range, m.name);
                let read = PassedOperators::expression(&self, &at, &a.expr, |_| {})?;
                let expr = top(read.as_ref().unwrap_or(&a.expr))?;
                assumes.push((at, expr));
            }
        }
        if next.is_none()
            && (opts.skip_liveness || matches!(mode, LoadMode::Simulate { .. } | LoadMode::Conform))
            && !self.var_names.is_empty()
        {
            fields.mode_error = Some(StartupError::Unsupported(
                "a missing Next outside full breadth-first checking".into(),
            ));
        }
        let walk = fields.ordered(ops.len(), alias.iter().chain(&postconditions));
        let startup = self.startup(
            &orig_index,
            &ops,
            &copies,
            walk,
            &assumes,
            opts.seed.is_some(),
        )?;
        // TLC keeps the value of a definition reaching an effect only from the step of startup
        // that computes it, so one startup never computes is computed at each use instead of
        // holding the value its first use after startup gives
        let effects = op_effects(&ops);
        for (id, op) in ops.iter_mut().enumerate() {
            if op.startup.keeps_value()
                && effects[id]
                && !startup.storage.is_eager(OpId::from_index(id))
            {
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
                let id = match step {
                    StartupStep::Define(d, _) => d.op,
                    StartupStep::Substitute(c) => c.op,
                    _ => continue,
                };
                let (om, on) = &self.origins[id.index()];
                if writes[id.index()] && *om != root.name {
                    return Err(unsupported(format!(
                        "{om}!{on}, a definition of another module than the root that writes a file at startup, which TLC computes in an order the interpreter does not reproduce"
                    )));
                }
            }
        }
        for (_, d) in self.plan.declarations().iter() {
            let by = match d.binding() {
                Binding::Definition(w) => self.invocation(w),
                Binding::Native(java) => self.native_definition_named(java),
                Binding::Value(_) | Binding::Table(_) => None,
            };
            if let Some(id) = by
                && writes[id.index()]
            {
                let name = d.name();
                let by = &self.defs[id.index()].name;
                return Err(unsupported(format!(
                    "the cfg's {name} <- {by}, where {by} writes a file, which TLC does once for the substitution and again for the definition"
                )));
            }
        }
        // a module-scoped `<-`, the root's own module included, computes its replacement at
        // startup in the replaced body's place too
        let mut scoped: Vec<(OpId, Meaning)> = self
            .rebound
            .iter()
            .filter(|(_, r)| matches!(r.source, Source::Body(_)))
            .map(|(&id, r)| (id, r.meaning))
            .collect();
        scoped.sort_unstable_by_key(|(id, _)| id.index());
        for (replaced, meaning) in scoped {
            let by = match meaning {
                Meaning::Written(w) => self.invocation(w),
                Meaning::Native(java) => self.native_definition_named(java),
                Meaning::Own(_)
                | Meaning::Value(_)
                | Meaning::Table(_)
                | Meaning::Variable(_)
                | Meaning::Absent => None,
            };
            if let Some(id) = by
                && writes[id.index()]
            {
                let (m, x) = &self.origins[replaced.index()];
                let by = &self.defs[id.index()].name;
                return Err(unsupported(format!(
                    "the cfg's {x} <-[{m}] {by}, where {by} writes a file, which TLC computes at startup in the replaced body's place as well as for the definition"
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
        // startup may still drop some, so what is decided here covers every one of them
        let lowered_constraints = || {
            let WrittenConstraints { state, action } = &constraints;
            state.lowered().chain(action.lowered())
        };
        let dumps_trace = command_checks
            .iter()
            .any(|c| matches!(c, ProgramCheck::TraceDump(_)));
        let sites = (opts.coverage || dumps_trace)
            .then(|| {
                let init = spec_init_names.as_ref().and_then(|names| names.first());
                let init = init.map(|n| {
                    self.written_definition(n)
                        .map_or_else(|| n.clone(), |id| self.defs[id.index()].name.clone())
                });
                let root = self.modules.last()?;
                Some(sites::Sites::new(&root.name, &self.parsed, init))
            })
            .flatten();
        let spec_info = SpecInfo {
            inits: spec_init_names.and_then(|ns| {
                ns.iter()
                    .map(|n| self.def_spec_entry(n))
                    .collect::<Option<Vec<_>>>()
            }),
            actions: spec_next_name.and_then(|n| {
                let (id, _) = self.root_definition(&n)?;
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
                self.def_spec_entry(&n).map(|e| vec![e])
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
            actionconstraints: (constraints.action.lowered().next().is_none())
                .then_some(Vec::new()),
            constraints: (constraints.state.lowered().next().is_none()).then_some(Vec::new()),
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
            // keyed by the lowered spelling the uses carry, naming the definition the `<-`
            // finally binds rather than the name it wrote, which may itself be bound
            replacements: bindings
                .plan
                .declarations()
                .iter()
                .filter(|(_, d)| d.source() == DeclSource::Replacement)
                .filter_map(|(_, d)| {
                    let Binding::Definition(w) = d.binding() else {
                        return None;
                    };
                    let by = bindings.plan.written().get(w).name();
                    Some((
                        bindings::lowered(d.name()).to_string(),
                        bindings::lowered(by).to_string(),
                    ))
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
        let uses = crate::uses::Analysis::new(&ops, &names);
        let impure = |e: &Expr| !uses.expr(e).is_pure();
        let runtime = uses.any_op_impure()
            || init.iter().chain(&next).any(impure)
            || invariants.iter().any(|(_, e)| impure(e))
            || prop_parts
                .iter()
                .filter(|p| matches!(p, PropPart::Always { .. } | PropPart::Opaque { .. }))
                .any(|p| impure(p.expr()))
            || lowered_constraints().any(impure);
        // the check always drives trace printing and post-search finalizers through one
        // schedule where its caller leaves them to it and its search stops at its first
        // failure, even with no ALIAS, `_POSSIBLE` or POSTCONDITION, so trace recovery prints
        // land in TLC's order around the error and behavior headers
        let named = alias.is_some() || !postconditions.is_empty() || possible_checks.is_some();
        if let (Some(trace), Some(body)) = (&view_trace, &view) {
            // a definition startup computed keeps the value it drew, which the row checks
            let u = uses.expr(body).without(crate::uses::Uses::DRAWS);
            if u.observable() || u.varies() {
                return Err(unsupported(format!(
                    "-view with the VIEW {}, whose value or effects depend on when TLC evaluates it to print a state",
                    trace.name
                )));
            }
            if trace.diff && alias.is_some() {
                return Err(unsupported("-view and -difftrace with an ALIAS"));
            }
        }
        let finalizes = match mode {
            // the TLC stream needs a display schedule for each continued trace
            LoadMode::Finalized => {
                !opts.continue_search
                    || named
                    || command_checks.iter().any(|c| c.op().is_some())
                    || opts.continue_policy
                        == warpspec_abi::check_order::ContinueExitPolicy::TlcLastRaise
            }
            LoadMode::Bfs => {
                !opts.continue_search && opts.finalizers == FinalizerOwner::Interpreter
            }
            LoadMode::Simulate { .. } | LoadMode::Conform => false,
        };
        let observe_counterexample = {
            // a walk that prints, writes, draws or reads what can change is one TLC's worker
            // makes visibly
            let observed = |e: &Expr| {
                let u = uses.expr(e);
                u.observable() || u.varies()
            };
            let walk = init.iter().chain(&next).chain(&view).any(observed);
            // the worker evaluates the ALIAS on its counterexample even with no POSTCONDITION;
            // without any named finalizer or printing walk, nothing observes the witness walk
            let finalizer = (finalizes && (named || !command_checks.is_empty()))
                || (mode != LoadMode::Finalized && opts.counterexample);
            warpspec_abi::trace_recovery::WorkerObservers::from_sources(finalizer, walk)
        };
        let uses_trace = {
            init.iter()
                .chain(&next)
                .chain(invariants.iter().map(|(_, e)| e))
                .chain(prop_parts.iter().map(PropPart::expr))
                .chain(lowered_constraints())
                .chain(&view)
                .chain(&fairness)
                .any(|e| uses.expr(e).any_of(crate::uses::Uses::TRACE))
        };
        let uses_pick_successor = {
            let leaf = |bi: &BuiltinId| matches!(bi, BuiltinId::Java(JavaNative::PickSuccessor));
            let hit = ops_reaching(&ops, leaf);
            init.iter()
                .chain(&next)
                .chain(invariants.iter().map(|(_, e)| e))
                .chain(prop_parts.iter().map(PropPart::expr))
                .chain(lowered_constraints())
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
            next.as_ref().is_some_and(|e| expr_reaches(e, &hit, leaf))
        };
        let on_full = match runtime || view.is_some() || symmetry.is_some() {
            true => OnFull::Stop,
            false => OnFull::EndOfLevel,
        };
        let slots = opts.slots.map(|max| SlotBound { max, on_full });
        let interned_at_load = interner.ranked();
        let replay_trace = named || view_trace.is_some();
        let frozen = FrozenProgram {
            module_name: self
                .modules
                .last()
                .expect("loaded root module")
                .name
                .clone(),
            cache_plan,
            action_source,
            fp: opts.fp,
            seed: opts.seed,
            simulation_seed: match mode {
                LoadMode::Simulate { seed } => seed,
                LoadMode::Bfs | LoadMode::Finalized | LoadMode::Conform => None,
            },
            workers: opts.workers,
            tlc_workers: opts.tlc_workers(),
            model_values,
            model_order,
            uses_trace,
            uses_random_search,
            spec_info,
            view_projection,
            view_trace,
            uses_pick_successor,
            interned_at_load,
            hir: ResolvedProgram {
                vars: var_names,
                fresh: fresh_names,
                ops: Ops::new(ops),
                consts: const_names,
                names,
                as_written: as_written.into_inner(),
            },
            plan: CheckPlan {
                init,
                next,
                invariants,
                view,
                symmetry,
                fairness,
                assumes,
                startup,
                alias,
                postconditions,
            },
            init_sources,
            locations: locations.into_inner(),
            applied_parameters: applied.into_names(),
            java_operators,
            has_specification: cfg.specification.is_some(),
            fingerprint_source,
            spec_checks,
            spec_split,
            prop_parts,
            prop_locs,
            check_locations,
            postcondition_locations,
            possible_checks,
            prop_call_names,
            skip_liveness: opts.skip_liveness,
            written_constraints: constraints,
            possible: !cfg.possible.is_empty(),
            replay_trace,
            uses,
            check_deadlock: cfg.check_deadlock() && !opts.no_deadlock,
            slots,
            after_assigned: opts.after_assigned,
            integers: opts.integers,
            max_set_size: opts.max_set_size,
            observe_counterexample,
            finalizes,
            coverage: opts.coverage,
            dump: opts.dump.clone(),
            command_checks,
            sites,
            continue_search: opts.continue_search.then_some(opts.continue_policy),
            simulate_mode: opts.simulate_mode,
            dfid: opts.dfid,
            jvm: opts.jvm.clone(),
            generate_spec_te: opts.generate_spec_te,
            tool_messages: opts.tool_messages,
            notes,
        };
        let caches = frozen.cache_plan.iter().map(OpCache::of).collect();
        Ok(Program {
            modules: Vec::new(),
            frozen: Arc::new(frozen),
            interner,
            atoms,
            caches,
            consts: self.const_table,
        })
    }

    fn init_source(&self, a: &Ast) -> Option<InitSource> {
        self.init_node(a, true)
    }

    /// The source of an initial predicate of the SPECIFICATION, a LET definition's body
    /// where `part` names one
    fn part_source(&self, part: &SpecPart<'_>) -> Option<InitSource> {
        match part.ast {
            Ast::Ident(n) if let Some(bound) = spec_lookup(&part.scope, n) => match bound {
                SpecBound::Let(d, _) => self.init_node(&d.body, false),
                SpecBound::Param(..) | SpecBound::Operator(..) => None,
            },
            a => self.init_source(a),
        }
    }

    fn init_node(&self, a: &Ast, resolve: bool) -> Option<InitSource> {
        let text = match a {
            Ast::Num(n) => n.to_string(),
            _ => self.locate(a)?,
        };
        let target = match a {
            // a refused occurrence stopped loading where the INIT was compiled
            Ast::Ident(n) if resolve => &self.site_def(n).ok()??.1.body,
            _ => a,
        };
        let parts = match target {
            Ast::And(xs) | Ast::Or(xs) => xs.iter().map(|x| self.init_node(x, false)).collect(),
            Ast::Quant(_, _, body) => vec![self.init_node(body, false)],
            _ => Vec::new(),
        };
        Some(InitSource {
            text,
            parts,
            literal: matches!(a, Ast::Num(_) | Ast::Str(_)),
        })
    }

    /// The definition as the spec wrote it that the root name `name` stands for, through any
    /// cfg replacement
    fn written_definition(&self, name: &str) -> Option<OpId> {
        let (id, _) = self.root_definition(name)?;
        Some(self.replaced_defs.get(&id).copied().unwrap_or(id))
    }

    /// Source location metadata for operator definition `name` in `TLCGet("spec")`.
    fn def_spec_entry(&self, name: &str) -> Option<SpecEntry> {
        let id = self.written_definition(name)?;
        let eff = self.defs[id.index()].name.as_str();
        if QualifiedName::parse(eff).is_qualified() {
            return None;
        }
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

    fn original_level(&self, name: &str, id: OpId) -> Level {
        match self.plan.lookup(LookupSite::Root(name)).meaning {
            Meaning::Own(key) => self.plan.declaration(key).level(),
            Meaning::Written(w) => self.plan.written().get(w).level(),
            _ => None,
        }
        .unwrap_or_else(|| level::from_rank(self.sany_level(id.index())))
    }

    /// The check `check` of the command line, whose operator TLC finds as its own module sees
    /// it (`ModuleNode.getOpDef`): the definition that module or one it extends wrote, past
    /// whatever the cfg puts in its place
    fn command_check(
        &self,
        check: &crate::diag::CommandCheck,
        ops: &[OpDef],
        location: impl Fn(OpId) -> Option<String>,
    ) -> L<ProgramCheck> {
        let (module, operator) = match check {
            crate::diag::CommandCheck::TraceDump(dump) => {
                return Ok(ProgramCheck::TraceDump(dump.clone()));
            }
            crate::diag::CommandCheck::Postcondition { module, operator } => (module, operator),
        };
        let missing = || {
            unsupported(format!(
                "Could not find operator: {operator} in module: {module}"
            ))
        };
        let written = self
            .plan
            .symbol(module, operator)
            .and_then(|s| self.plan.declaration(s.key()).written())
            .ok_or_else(missing)?;
        let unread = || {
            unsupported(format!(
                "-postCondition {module}!{operator}, which no definition the check loads computes"
            ))
        };
        // an INSTANCE in the module copies the definition with what it substitutes, so the
        // module's own copy comes before the one it was made from
        let id = [module.as_str(), written.0]
            .into_iter()
            .find_map(|m| {
                let home = self.modules.iter().position(|x| x.name == *m)?;
                let id = (0..self.origins.len()).find(|&i| {
                    self.homes[i] == Some(home)
                        && self.origins[i].0 == written.0
                        && self.origins[i].1 == written.1
                });
                let hidden = self
                    .dropped
                    .iter()
                    .any(|(at, d)| *at == home && d.name == bindings::lowered(operator));
                match (id, hidden) {
                    (Some(id), false) => Some(Ok(OpId::from_index(id))),
                    (_, true) => Some(Err(unread())),
                    (None, false) => None,
                }
            })
            .ok_or_else(unread)??;
        let params = &ops[id.index()].params;
        let args = params
            .iter()
            .map(|_| {
                Expr::unsupported(format!(
                    "the postcondition {operator} reads its parameter, which TLC evaluates unbound"
                ))
            })
            .collect();
        if params.iter().any(|&arity| arity > 0) {
            return Err(unsupported(format!(
                "the postcondition {operator}, whose parameter is an operator, which TLC evaluates unbound"
            )));
        }
        let at = location(id).ok_or_else(|| {
            unsupported(format!(
                "a -postCondition {module}!{operator} whose definition has no source location"
            ))
        })?;
        Ok(ProgramCheck::Postcondition(NamedCheck {
            name: operator.clone(),
            op: id,
            args,
            at,
        }))
    }

    /// Lower only validated names into the generated module's exported scope
    fn possible(
        &self,
        possible: &[ConfigReference],
        constraints: &mut WrittenConstraints,
    ) -> L<PossibleChecks> {
        // the loader loads `_Possible` beside the root module whenever the cfg names a
        // predicate, so its exported operators must belong to `_Possible` alone; otherwise
        // TLC's generated module extending both fails semantic analysis
        // the generated module extends `_Possible`, whose operators the loaded namespace holds
        let possible_op = |name: &str| {
            self.index
                .get(name)
                .copied()
                .filter(|id| self.origins[id.index()].0 == POSSIBLE_MODULE)
        };
        for name in POSSIBLE_EXPORTS {
            match possible_op(name) {
                Some(_) => {}
                _ => {
                    return Err(unsupported(format!(
                        "the cfg's _POSSIBLE beside a definition of {name} in the spec"
                    )));
                }
            }
        }
        let track = possible_op(POSSIBLE_TRACK).expect("checked in POSSIBLE_EXPORTS");
        let check = possible_op(POSSIBLE_CHECK).expect("checked in POSSIBLE_EXPORTS");
        let mut preds = Vec::with_capacity(possible.len());
        for (i, entry) in possible.iter().enumerate() {
            let n = &entry.name;
            let id = entry.op;
            if possible[..i].iter().any(|p| p.name == *n)
                || self.plan.lookup(LookupSite::Generated(n)).meaning == Meaning::Absent
            {
                return Err(Stop::Spec(
                    warpspec_syntax::cfg::POSSIBLE_ANALYSIS_FAILED.into(),
                ));
            }
            let pred = self.generated(n, id)?;
            let literal = self.names.name(&self.interner, n);
            let name = || Expr::new(ExprKind::Lit(Literal::Str(literal)));
            let tracked = Expr::new(ExprKind::Call(track, vec![pred, name()]));
            match entry.level {
                Level::Constant | Level::State => constraints.state.tracking(tracked),
                Level::Action => constraints.action.tracking(tracked),
                Level::Temporal => unreachable!("temporal name rejected during validation"),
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
        Ok(PossibleChecks { check, preds })
    }

    /// What the reference TLC's generated `_POSSIBLE` module makes to the root's `n`, whose
    /// root table entry is the definition `id`, evaluates
    fn generated(&self, n: &str, id: OpId) -> L<Expr> {
        let r = self.plan.lookup(LookupSite::Generated(n));
        let call = |id: OpId| Expr::new(ExprKind::Call(id, Vec::new()));
        Ok(match (r.source, r.meaning) {
            (Source::Body(_), Meaning::Value(c)) => {
                Expr::new(ExprKind::Const(ConstId::from_index(c.index())))
            }
            (Source::Body(_), Meaning::Written(w)) => {
                call(self.invocation(w).ok_or_else(|| {
                    unsupported(format!(
                        "the replacement of {n}, which no loaded definition computes"
                    ))
                })?)
            }
            (Source::Body(_), Meaning::Native(java)) => match self.native_target(java, n) {
                Some(Target::Native(bi, 0)) => Expr::new(ExprKind::Builtin(bi, Vec::new())),
                Some(Target::Operator(id)) if self.defs[id.index()].params.is_empty() => call(id),
                _ => {
                    return Err(unsupported(format!(
                        "the _POSSIBLE {n}, whose body the cfg binds to a Java method of arguments"
                    )));
                }
            },
            (Source::Body(_), Meaning::Table(_)) => {
                return Err(unsupported(format!(
                    "the _POSSIBLE {n}, whose body the cfg binds to a table"
                )));
            }
            _ => call(id),
        })
    }

    /// The parts of the SPECIFICATION `spec`, as `SpecProcessor.processConfigSpec` splits it:
    /// through conjunctions, LETs, names, and operators applied to arguments, each part read in
    /// the scope of the LET definitions and parameters around it
    fn spec_parts<'b>(&'b self, spec: &'b Def) -> L<SpecParts<'b>> {
        let mut parts = SpecParts::default();
        let whole = SpecPart {
            ast: &spec.body,
            scope: None,
            substituted: self.substitutes(spec),
        };
        self.walk_spec(&whole, &mut parts, 0)?;
        Ok(parts)
    }

    /// Records in `out` the calls `e`, a part of the definition `site`, makes of definitions
    /// startup keeps values for that TLC reads as written there
    fn written_reads(
        &self,
        site: usize,
        e: &Expr,
        ops: &[OpDef],
        effectful: &[bool],
        unkept: &Unkept<'_>,
        out: &mut WrittenReads,
    ) {
        if let ExprKind::Call(id, args) = &e.kind
            && args.is_empty()
            && ops[id.index()].startup.keeps_value()
            && self.reads_as_written(site, id.index(), unkept)
        {
            out.add(e.id(), *id, effectful[id.index()]);
        }
        e.each_child(&mut |c| self.written_reads(site, c, ops, effectful, unkept, out));
    }

    /// Whether the definition `site` reads the definition `callee` as written: what an instance
    /// substitutes, and what the module that wrote `site` reads so by the name it has there
    fn reads_as_written(&self, site: usize, callee: usize, unkept: &Unkept<'_>) -> bool {
        let Some(name) = self.defs.get(callee).map(|d| &d.name) else {
            return false;
        };
        if self.substitutions.contains(name) {
            return true;
        }
        if !self.copied[site] {
            return false;
        }
        let (home, written) = &self.origins[site];
        let (module, original) = &self.origins[callee];
        // a copy names what its module names by one prefix; a definition of that module itself
        // keeps its name even where the copy was renamed apart
        let local = match module == home {
            true => Some(original.as_str()),
            false => (self.defs[site].name.strip_suffix(written.as_str()))
                .and_then(|prefix| name.strip_prefix(prefix)),
        };
        local.is_some_and(|local| unkept.reads_as_written(home, local))
    }

    /// Whether the body of `d` is wrapped in an INSTANCE's substitutions
    fn substitutes(&self, d: &Def) -> bool {
        matches!(
            d.instance,
            lower::InstanceRole::SubstitutedCopy | lower::InstanceRole::LetPrivateSubstituted
        ) || self.substituted_copies.contains(&d.name)
    }

    fn walk_spec<'b>(
        &'b self,
        part: &SpecPart<'b>,
        parts: &mut SpecParts<'b>,
        depth: u32,
    ) -> L<()> {
        if depth > MAX_SPLIT_DEPTH {
            return Err(cyclic("SPECIFICATION"));
        }
        let SpecPart {
            ast: a,
            scope,
            substituted,
        } = part;
        let at = |ast: &'b Ast| SpecPart {
            ast,
            ..part.clone()
        };
        // the body of `d`, which `scope` binds the parameters of
        let into = |d: &'b Def, scope: SpecScope<'b>| SpecPart {
            ast: &d.body,
            scope,
            substituted: *substituted || self.substitutes(d),
        };
        match a {
            Ast::And(xs) => {
                for x in xs {
                    self.walk_spec(&at(x), parts, depth + 1)?;
                    if parts.invalid.is_some() {
                        break;
                    }
                }
                Ok(())
            }
            Ast::Temporal("[]", xs, _) if xs.len() == 1 => {
                // TLC reads SANY's level of the operand here, not its level in context
                match liveness::spec_box(&xs[0], |x| self.spec_level(x, &spec_formal(scope))) {
                    SpecBox::Next(step) => {
                        if parts.next.is_some() {
                            return Err(unsupported(
                                "a SPECIFICATION with two [][Next]_vars parts",
                            ));
                        }
                        parts.next = Some(at(step.action));
                        parts.items.push(SpecItem::BoxSub(at(step.subscript)));
                    }
                    // defer the error until preceding constant conjuncts have run
                    SpecBox::Invalid(inner) => {
                        parts.invalid = Some(
                            self.locate(inner)
                                .unwrap_or_else(|| "[]P in SPECIFICATION".into()),
                        );
                    }
                    SpecBox::Assumption => parts.fair.push(part.clone()),
                }
                Ok(())
            }
            // ENABLED makes a state predicate, which TLC conjoins into Init
            // (`SpecProcessor.processConfigSpec` falls through to `getLevelBound <= 1`)
            Ast::Temporal("ENABLED", _, _) => {
                parts.items.push(SpecItem::Conjunct(self.conjunct(part)));
                Ok(())
            }
            Ast::Temporal(op, _, _)
                if liveness::fairness(a).is_some() || matches!(*op, "<>" | "~>") =>
            {
                parts.fair.push(part.clone());
                Ok(())
            }
            Ast::Temporal(op, _, _) => Err(unsupported(format!(
                "the temporal operator {op} in SPECIFICATION"
            ))),
            // a part that holds no temporal formula is a constant or an initial predicate,
            // which `spec_conjunct` reads
            _ if self.spec_level(a, scope) != Level::Temporal => {
                parts.items.push(SpecItem::Conjunct(self.conjunct(part)));
                Ok(())
            }
            Ast::Let(defs, body) => {
                let inner = SpecPart {
                    ast: body,
                    scope: spec_let(scope, defs),
                    substituted: *substituted,
                };
                self.walk_spec(&inner, parts, depth + 1)
            }
            Ast::Ident(n) => {
                let named = match spec_lookup(scope, n) {
                    Some(SpecBound::Param(_, arg, s)) => Some(SpecPart {
                        ast: arg,
                        scope: s.clone(),
                        substituted: *substituted,
                    }),
                    Some(SpecBound::Let(d, s)) if d.params.is_empty() => Some(into(d, s.clone())),
                    Some(SpecBound::Let(..) | SpecBound::Operator(..)) => None,
                    None => self.spec_def(n)?.map(|d| into(d, None)),
                };
                match named {
                    Some(p) => self.walk_spec(&p, parts, depth + 1),
                    None => {
                        parts.fair.push(part.clone());
                        Ok(())
                    }
                }
            }
            Ast::Apply(n, args) => {
                match self.spec_operator(n, scope, args)? {
                    // TLC keeps an application inside an INSTANCE's substitutions whole
                    Some(op) if !*substituted => {
                        let body = op.body;
                        let substituted = op.def.is_some_and(|d| self.substitutes(d));
                        let scope = op.call(args, scope).ok_or_else(|| {
                            unsupported(format!(
                                "the SPECIFICATION's {n} applied to an operator the \
                                 loader cannot name"
                            ))
                        })?;
                        let inner = SpecPart {
                            ast: body,
                            scope,
                            substituted,
                        };
                        self.walk_spec(&inner, parts, depth + 1)
                    }
                    _ => {
                        parts.fair.push(part.clone());
                        Ok(())
                    }
                }
            }
            _ => {
                parts.fair.push(part.clone());
                Ok(())
            }
        }
    }

    /// Refuses the operator `n` of an instance the loader did not expand: nothing is known of
    /// it, and it may hold the behavior
    fn expanded(&self, n: &str) -> L<()> {
        match QualifiedName::parse(n).path().next() {
            Some(inst) if self.skipped.contains(inst) => Err(unsupported(format!(
                "{n}, of the INSTANCE {inst}, which the interpreter does not expand"
            ))),
            _ => Ok(()),
        }
    }

    /// The operator `n`, read in `scope`, that TLC sees through where it is applied to `args`:
    /// a definition of the spec that is not RECURSIVE, or the definition or LAMBDA an operator
    /// parameter is bound to
    fn spec_operator<'b>(
        &'b self,
        n: &lower::Name,
        scope: &SpecScope<'b>,
        args: &[Ast],
    ) -> L<Option<SpecOperator<'b>>> {
        let (d, up) = match spec_lookup(scope, n) {
            Some(SpecBound::Let(d, s)) => (d, s.clone()),
            Some(SpecBound::Operator(_, Ast::Ident(m), s)) => {
                return self.spec_operator(m, s, args);
            }
            Some(SpecBound::Operator(_, Ast::Lambda(params, body), s)) => {
                let op = SpecOperator {
                    body,
                    def: None,
                    params,
                    up: s.clone(),
                };
                return Ok((params.len() == args.len()).then_some(op));
            }
            Some(SpecBound::Param(..) | SpecBound::Operator(..)) => return Ok(None),
            None => {
                self.expanded(n)?;
                match self.site_def(n).map_err(refused_reference)? {
                    Some((id, d)) if !self.java_def(id) => (d, None),
                    _ => return Ok(None),
                }
            }
        };
        let whole = d.in_recursive || d.params.len() != args.len();
        Ok((!whole).then(|| SpecOperator {
            body: &d.body,
            def: Some(d),
            params: &d.params,
            up,
        }))
    }

    /// The constant or initial predicate `part`, at the argument a parameter stands for, as
    /// TLC reads one (`LazyValue`)
    fn conjunct<'b>(&self, part: &SpecPart<'b>) -> SpecPart<'b> {
        let mut part = part.clone();
        while let Ast::Ident(n) = part.ast
            && let Some(SpecBound::Param(_, arg, s)) = spec_lookup(&part.scope, n)
        {
            part = SpecPart {
                ast: arg,
                scope: s.clone(),
                substituted: part.substituted,
            };
        }
        part
    }

    /// `part` as one expression, in the LETs it reads a definition of and a LET for each
    /// parameter it reads
    fn close_part<'b>(&'b self, part: &SpecPart<'b>) -> L<ClosedPart<'b>> {
        Ok(self.closing(part)?.close(None))
    }

    /// The next-state action `part` as one expression, which splits into the actions TLC splits
    /// `part` into ([`ActionSplit`]). TLC keeps an action an INSTANCE's substitutions wrap
    /// whole and unnamed, as it does a conjunction. Beside it stands the condition on which TLC
    /// finds those actions, where an evaluation decides it ([`ActionSplit::reached`])
    fn close_action<'b>(&'b self, part: &SpecPart<'b>) -> L<(ClosedPart<'b>, Option<Ast>)> {
        let applied = spec_frames(&part.scope)
            .iter()
            .any(|f| !matches!(f.binding, SpecBinding::Let(_)));
        if !applied {
            return Ok((self.close_part(part)?, None));
        }
        let mut closing = self.closing(part)?;
        if part.substituted {
            let whole = Ast::And(vec![closing.body.clone()]);
            return Ok((closing.close(Some(whole)), None));
        }
        let fresh = std::mem::replace(
            &mut closing.fresh,
            FreshNames {
                taken: HashSet::new(),
                next: 0,
            },
        );
        let split = ActionSplit {
            loader: self,
            applied: &closing.applied,
            fresh: RefCell::new(fresh),
            steps: Cell::new(0),
        };
        let scope = closing
            .lets
            .iter()
            .fold(None, |scope, defs| spec_let(&scope, defs));
        let (rewritten, repeats) = match split.actions(&closing.body, &scope, 0)? {
            Splits::AsWritten
            // the split throws the same error for a number or a string
            | Splits::Throws {
                by: Throw::NotBoolean,
                ..
            } => (None, None),
            Splits::Rewritten { ast, repeats } => (Some(ast), repeats),
            Splits::Throws { by: Throw::Cast, .. } => {
                return Err(unsupported(
                    "a parameter of an operator in the SPECIFICATION as its next-state action, \
                     which TLC casts to a definition",
                ));
            }
        };
        let reached = repeats
            .filter(|r| *r != Ast::Bool(true))
            .map(|r| Closing::within(&closing.lets, r));
        Ok((closing.close(rewritten), reached))
    }

    /// The definitions `part` reads, and its expression under their names
    fn closing<'b>(&'b self, part: &SpecPart<'b>) -> L<Closing<'b>> {
        // the frames the expression reads, through what the ones it reads hold
        let mut names = HashSet::new();
        collect_ast_names(part.ast, &mut names);
        let mut frames = Vec::new();
        for f in spec_frames(&part.scope).into_iter().rev() {
            let binding = match &f.binding {
                SpecBinding::Param(p, arg, _) | SpecBinding::Operator(p, arg, _) => {
                    if !names.contains(p) {
                        continue;
                    }
                    collect_ast_names(arg, &mut names);
                    ClosedBinding::Argument(arg)
                }
                SpecBinding::Let(defs) => {
                    let read = defs_read(defs, &mut names);
                    if read.is_empty() {
                        continue;
                    }
                    ClosedBinding::Let(read)
                }
            };
            frames.push((f, binding));
        }
        frames.reverse();

        // the LETs of one lexical scope already nest as they are written. an operator's body
        // may give a name of the caller's another meaning, so there each name is kept apart
        let applied = frames
            .iter()
            .any(|(_, b)| matches!(b, ClosedBinding::Argument(_)));
        let mut fresh = FreshNames {
            taken: names.iter().map(ToString::to_string).collect(),
            next: 0,
        };
        let own = if applied {
            names_apart(&frames, &mut fresh)
        } else {
            ClosedNames::Written
        };

        let mut lets = Vec::new();
        let mut around = Vec::new();
        let mut applied = AppliedNames::default();
        for (f, binding) in frames {
            let defs = match (&f.binding, &binding) {
                (SpecBinding::Param(_, arg, s), _) | (SpecBinding::Operator(_, arg, s), _) => {
                    if let (SpecBinding::Operator(..), Ast::Ident(m)) = (&f.binding, arg) {
                        applied.operators.insert(m.site());
                    }
                    let Some(d) = own.argument(f, arg, s) else {
                        continue;
                    };
                    match &f.binding {
                        SpecBinding::Operator(..) => applied.lambdas.insert(d.name.clone()),
                        _ => applied.values.insert(d.name.clone()),
                    };
                    vec![d]
                }
                (SpecBinding::Let(_), ClosedBinding::Let(defs)) => {
                    let inner = Some(Rc::clone(f));
                    defs.iter().map(|d| own.define(d, &inner)).collect()
                }
                (SpecBinding::Let(_), ClosedBinding::Argument(_)) => {
                    unreachable!("a LET frame closes as its definitions")
                }
            };
            lets.push(defs);
            around.push(binding);
        }
        Ok(Closing {
            lets,
            body: own.rename(part.ast, &part.scope),
            around,
            source: part.ast,
            applied,
            fresh,
        })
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
            mut name: &'b lower::Name,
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
                            name = next_name;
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
                            .site_def(name)
                            .map_err(refused_reference)?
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
                    let Some((id, d)) = loader.site_def(n).map_err(refused_reference)? else {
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
    fn spec_conjunct<'b>(&'b self, part: &SpecPart<'b>, ops: &[OpDef]) -> L<SpecConjunct> {
        let mut out = SpecConjunct::default();
        self.spec_unfold(part, ops, &mut out, 0)?;
        Ok(out)
    }

    fn spec_unfold<'b>(
        &'b self,
        part: &SpecPart<'b>,
        ops: &[OpDef],
        out: &mut SpecConjunct,
        depth: u32,
    ) -> L<()> {
        if depth > MAX_SPLIT_DEPTH {
            return Err(cyclic("SPECIFICATION"));
        }
        let SpecPart {
            ast: a,
            scope,
            substituted,
        } = part;
        let at = |ast: &'b Ast, scope: &SpecScope<'b>| SpecPart {
            ast,
            scope: scope.clone(),
            substituted: *substituted,
        };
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
        if let Ast::Ident(n) = a
            && spec_lookup(scope, n).is_none()
        {
            self.expanded(n)?;
        }
        match a {
            Ast::Bool(true) => Ok(()),
            Ast::Bool(false) => {
                out.checks.push(SpecConstant::False("FALSE".into()));
                Ok(())
            }
            Ast::And(xs) => xs
                .iter()
                .try_for_each(|x| self.spec_unfold(&at(x, scope), ops, out, depth + 1)),
            Ast::Let(defs, body) => {
                let inner = at(body, &spec_let(scope, defs));
                self.spec_unfold(&inner, ops, out, depth + 1)
            }
            Ast::Ident(n) => match spec_lookup(scope, n) {
                Some(SpecBound::Param(_, arg, s)) => {
                    self.spec_unfold(&at(arg, s), ops, out, depth + 1)
                }
                // TLC makes a definition of state level an initial predicate and sees
                // through any other, except one whose body is a literal TLC gave a value
                // at startup, which its lookup of the name returns in place of the
                // definition
                Some(SpecBound::Let(d, s)) if d.params.is_empty() => {
                    if let Some(v) = self.startup_literal(&d.body) {
                        out.checks
                            .push(SpecConstant::Equals(n.to_string(), v.to_string()));
                        Ok(())
                    } else if self.spec_level(&d.body, s) == Level::State {
                        out.state = true;
                        Ok(())
                    } else {
                        let inner = SpecPart {
                            substituted: *substituted || self.substitutes(d),
                            ..at(&d.body, s)
                        };
                        self.spec_unfold(&inner, ops, out, depth + 1)
                    }
                }
                Some(SpecBound::Let(..) | SpecBound::Operator(..)) => Err(unsupported(format!(
                    "the operator {n} named without arguments in the SPECIFICATION"
                ))),
                None => self.spec_name(a, n, ops, out),
            },
            Ast::Apply(n, args) => {
                // TLC leaves a RECURSIVE operator, an operator of the standard modules and any
                // operator inside an INSTANCE's substitutions whole, so they are a state
                // predicate or nothing TLC can check
                let op = match self.spec_operator(n, scope, args)? {
                    Some(op) if !*substituted => op,
                    _ => return leaf(out),
                };
                let (body, def) = (op.body, op.def);
                let Some(inner) = op.call(args, scope) else {
                    return leaf(out);
                };
                let inner = SpecPart {
                    ast: body,
                    scope: inner,
                    substituted: def.is_some_and(|d| self.substitutes(d)),
                };
                self.spec_unfold(&inner, ops, out, depth + 1)
            }
            _ => leaf(out),
        }
    }

    /// A name `n` outside any LET or parameter in a conjunct of the SPECIFICATION: a constant
    /// TLC checks at startup, or a state predicate
    fn spec_name(
        &self,
        ident: &Ast,
        n: &lower::Name,
        ops: &[OpDef],
        out: &mut SpecConjunct,
    ) -> L<()> {
        let refuse = || {
            Err(unsupported(format!(
                "the SPECIFICATION's conjunct {n}, a constant TLC does not read as TRUE or FALSE"
            )))
        };
        let held = |out: &mut SpecConjunct, v: &Value| {
            match v {
                Value::Bool(true) => {}
                Value::Bool(false) => out.checks.push(SpecConstant::False(n.to_string())),
                v => out
                    .checks
                    .push(SpecConstant::Equals(n.to_string(), v.to_string())),
            }
            Ok(())
        };
        // TLC's lookup of the conjunct: what a cfg binding or Java method put in its place,
        // else the declaration as written or one of TLC's predefined names
        let replaced = match self.references.occurrence(n).map_err(refused_reference)? {
            Occurrence::Bound(b) => match b.meaning {
                Meaning::Value(c) => return held(out, &self.const_table[c.index()]),
                Meaning::Native(java) => {
                    out.checks
                        .push(SpecConstant::Equals(n.to_string(), method_value(java)));
                    return Ok(());
                }
                Meaning::Table(t) => {
                    out.checks
                        .push(SpecConstant::Equals(n.to_string(), self.table_shown(t)?));
                    return Ok(());
                }
                Meaning::Written(_) => b.rebound,
                Meaning::Own(_) | Meaning::Variable(_) | Meaning::Absent => false,
            },
            Occurrence::Variable(_) | Occurrence::Undefined | Occurrence::Global => {
                let r = self.plan.lookup(LookupSite::Occurrence {
                    module: self.plan.root_module(),
                    name: n,
                });
                match (r.source, r.meaning) {
                    (Source::Builtin, Meaning::Value(c)) => {
                        return held(out, &self.const_table[c.index()]);
                    }
                    (Source::Builtin, Meaning::Native(java)) => {
                        out.checks
                            .push(SpecConstant::Equals(n.to_string(), method_value(java)));
                        return Ok(());
                    }
                    // TLC's lookup finds the variable's declaration, which it shows by where
                    // it is written
                    (_, Meaning::Variable(_)) => {
                        let at = self.variable_location(n).ok_or_else(|| {
                            unsupported(format!(
                                "the SPECIFICATION's conjunct {n}, a variable whose declaration the loader cannot place"
                            ))
                        })?;
                        out.checks
                            .push(SpecConstant::Declaration(n.to_string(), at));
                        return Ok(());
                    }
                    _ => false,
                }
            }
        };
        match self.site_def(n).map_err(refused_reference)? {
            Some(_) if self.spec_level(ident, &None) > Level::State => Err(unsupported(format!(
                "the SPECIFICATION's conjunct {n}, which is above state level"
            ))),
            Some((id, d))
                if d.params.is_empty()
                    && ops[id.index()].constant
                    && !self.above_constant(ident) =>
            {
                if !replaced && ops[id.index()].startup.keeps_value() {
                    out.checks.push(SpecConstant::Def(n.to_string(), id));
                    Ok(())
                } else if !replaced && let Some(v) = self.startup_literal(&d.body) {
                    out.checks
                        .push(SpecConstant::Equals(n.to_string(), v.to_string()));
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

    /// Where the state variable `n` is declared, as SANY's `toString` of its declaration
    /// gives it, looked for in the root module first and then in the modules loaded before
    /// it, latest first, so the answer never depends on a map's iteration order
    fn variable_location(&self, n: &str) -> Option<String> {
        let loaded = self.modules.iter().rev();
        loaded
            .filter_map(|m| self.parsed.get(&m.name))
            .find_map(|m| {
                m.units.iter().find_map(|u| match u {
                    warpspec_syntax::ast::Unit::Variables { names, .. } => names
                        .iter()
                        .find(|i| &*i.name == n)
                        .map(|i| format!("{} of module {}", i.range, m.name.name)),
                    _ => None,
                })
            })
    }

    /// The value TLC's startup (`SpecProcessor.processConstants`) gives `a` itself, which
    /// its lookup of a definition whose body is `a` returns: a numeral's or a string's. A
    /// numeral past TLC's integers stops TLC at startup, as the loader does anywhere
    fn startup_literal(&self, a: &Ast) -> Option<Value> {
        use warpspec_sema::overrides::StartupLiteral;
        Some(match StartupLiteral::of(a)? {
            StartupLiteral::Number(n) => Value::Int(n),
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

    fn spec_def(&self, n: &lower::Name) -> L<Option<&Arc<Def>>> {
        Ok(self
            .site_def(n)
            .map_err(refused_reference)?
            .map(|(_, d)| d)
            .filter(|d| d.params.is_empty()))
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
            // nullary recursion has no changing arguments to terminate a split cycle
            Ast::Ident(n)
                if !self.substituted_copies.contains(n.as_str())
                    && let Some((_, d)) = self.site_def(n).map_err(refused_reference)?
                    && d.in_recursive
                    && d.params.is_empty() =>
            {
                self.safety_parts(n, &d.body, whole, out, depth + 1)?;
            }
            // the scoped split must consult startup values before opening a definition
            Ast::Ident(_) | Ast::Apply(..) | Ast::Let(..) | Ast::Quant(true, ..) | Ast::Bool(_) => {
                out.push(Part::Opaque {
                    name: name.to_string(),
                    whole,
                    ast: a,
                })
            }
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
                    Property::Initial(p) => Part::Init(name.to_string(), p),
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
                call_names.insert(e.id(), n.to_string());
                for (arg, e_arg) in args.iter().zip(e_args) {
                    self.record_prop_meta(arg, e_arg, locs, call_names);
                }
            }
            (Ast::Ident(n), _) => {
                call_names.insert(e.id(), n.to_string());
            }
            (Ast::Apply(_, args), ExprKind::Call(_, e_args)) => {
                for (arg, e_arg) in args.iter().zip(e_args) {
                    self.record_prop_meta(arg, e_arg, locs, call_names);
                }
            }
            (Ast::Lambda(_, body), ExprKind::Lambda(lam)) => {
                self.record_prop_meta(body, &lam.body, locs, call_names);
            }
            (Ast::Temporal(_, xs, _), ExprKind::Temporal(_, exs)) => {
                for (x, ex) in xs.iter().zip(exs) {
                    self.record_prop_meta(x, ex, locs, call_names);
                }
            }
            _ => {}
        }
    }
}

impl<'b> ModuleNames<'b> for &'b Loader<'_> {
    fn global(&self, n: &lower::Name) -> Global<'b> {
        match self.references.occurrence(n) {
            Ok(Occurrence::Variable(_)) => return Global::Variable,
            Ok(Occurrence::Bound(b)) => match b.target {
                // the method the cfg bound, which a `Foo <- TLCGet` names `Foo` at the use
                Target::Native(bi, _) => {
                    return JavaOp::of_builtin(bi)
                        .map_or(Global::Opaque(Level::Constant), Global::Java);
                }
                Target::Value(_) | Target::Table { .. } => return Global::Constant,
                Target::Operator(_) => {}
            },
            // every walked tree is a definition's or an ASSUME's, whose compilation refuses
            // the occurrence and stops loading
            Err(_) | Ok(Occurrence::Undefined) => return Global::Opaque(Level::Constant),
            Ok(Occurrence::Global) => {}
        }
        match self.site_def(n).ok().flatten() {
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
        n: &'b lower::Name,
        args: &'b [Ast],
        env: &Self::Env,
        sem: LevelSemantics,
    ) -> Resolved<'b, Self::Env> {
        if let Some(r) = env.resolve_local(n, args, sem) {
            return r;
        }
        match spec_lookup(&env.outer, n) {
            Some(SpecBound::Param(_, arg, s) | SpecBound::Operator(_, arg, s)) => {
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
        // a round binds each definition to read the ones before it and those of the round before.
        // only one a RECURSIVE declares is named by an earlier one, and a path of names meets
        // each once, so it goes back at most that many rounds
        let rounds = 1 + defs.iter().filter(|d| d.in_recursive).count();
        (0..rounds).fold(env.clone(), |env, _| env.bind_let(defs))
    }
}

/// Lists each ENABLED, WF and SF in `a`, a body stated in `scope`, with the scope, and those
/// inside an instance with the variables they prime apart
fn stated_apart<'b>(
    a: &'b Ast,
    scope: &DefScope,
    at: &mut Vec<(&'b Ast, DefScope)>,
    roots: &mut Vec<(&'b Ast, Scope)>,
) {
    if FreshScopes::primes_apart(a) {
        at.push((a, scope.clone()));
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
            if f.contains(n.as_str()) {
                if let Some(i) = from
                    && let Some(read) = self.reads.get_mut(i)
                {
                    *read = true;
                }
            // a refused occurrence stops loading where its definition is compiled
            } else if let Ok(Some(h)) = self.loader.resolve_op(n)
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
                if let Some(i) = from
                    && let Some(calls) = self.calls.get_mut(i)
                {
                    calls.push(j);
                }
            }
        }
        for c in lower::children(a) {
            self.visit(c, f, from);
        }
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

/// Why a use of `name` is refused where two loaded modules define it apart
fn distinct_declarations(name: &str) -> String {
    format!("distinct declarations of {name} in the loaded modules")
}

/// Whether `n` is an operator symbol, such as `+` or `\ominus`, rather than an identifier
fn is_symbol(n: &str) -> bool {
    n.starts_with('\\') || !n.chars().all(|c| c.is_alphanumeric() || c == '_')
}

/// Whether `n` is an operator of the standard modules a cfg may name as a replacement
fn is_standard_op(n: &str) -> bool {
    BuiltinId::named(n).is_some()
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
fn op_repeat_shows(
    ops: &[OpDef],
    assumes: &[(String, Expr)],
    seeded: bool,
    makes_strings: &[bool],
) -> Vec<bool> {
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
        for ((s, &d), &st) in shows.iter_mut().zip(&draws).zip(makes_strings) {
            *s |= d && st;
        }
    }
    shows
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

/// A check the command line adds, as the loaded program makes it
#[derive(Debug)]
pub(crate) enum ProgramCheck {
    TraceDump(crate::diag::TraceDump),
    Postcondition(NamedCheck),
}

impl ProgramCheck {
    /// The definition it evaluates
    pub(crate) fn op(&self) -> Option<OpId> {
        match self {
            ProgramCheck::TraceDump(_) => None,
            ProgramCheck::Postcondition(check) => Some(check.op),
        }
    }
}

/// The operator a `-postCondition` names
#[derive(Debug)]
pub(crate) struct NamedCheck {
    /// Its name as the command gives it
    pub(crate) name: String,
    pub(crate) op: OpId,
    /// What stands for each parameter, which TLC leaves unbound: a refusal where it is read
    pub(crate) args: Vec<Expr>,
    /// Where its definition is written, as TLC names it in its error
    pub(crate) at: String,
}

/// Non-LOCAL operators exported by [`POSSIBLE_MODULE`], which clash in TLC's synthetic module
/// extending both the root module and `_Possible`
const POSSIBLE_EXPORTS: [&str; 4] = [POSSIBLE_TRACK, "_Counts", POSSIBLE_CHECK, "_PrintCounts"];

/// Which definitions may reach an operation the interpreter cannot evaluate
fn op_unevaluated(ops: &[OpDef]) -> Vec<bool> {
    ops_reaching_expr(ops, |e| matches!(e.kind, ExprKind::Unsupported(_)))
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

/// Which operators may make a string when evaluated, as `\o` and `ToString` do, beyond those
/// `interner` holds from the parsed spec, which TLC interns, ranking it, as it makes it: TLC makes the strings of a constant
/// definition as it computes every one at startup, in their order, so a definition that
/// makes one is evaluated at startup too
fn op_makes_strings(ops: &[OpDef], interner: &Interner) -> Vec<bool> {
    ops_reaching(ops, |bi| makes_strings_bi(bi, interner))
}

/// Whether `bi` may make a string ([`op_makes_strings`])
fn makes_strings_bi(bi: &BuiltinId, interner: &Interner) -> bool {
    bi.may_make_string(|name| interner.get(name).is_some())
}

/// Whether `bi` draws at random
fn is_draw_bi(bi: &BuiltinId) -> bool {
    matches!(
        bi,
        BuiltinId::RandomElement
            | BuiltinId::Java(
                JavaNative::RandomSubset
                    | JavaNative::RandomSetOfSubsets
                    | JavaNative::RandomSubsetSet
            )
    )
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
    let mut hit = vec![false; ops.len()];
    loop {
        let mut changed = false;
        for (i, op) in ops.iter().enumerate() {
            if !hit[i] && reaches_expr(&op.body, &hit, leaf) {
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
    reaches_expr(
        e,
        hit,
        |e| matches!(&e.kind, ExprKind::Builtin(bi, _) if leaf(bi)),
    )
}

/// Whether `e` reaches an expression `leaf` picks, or an operator `hit` marks
fn reaches_expr(e: &Expr, hit: &[bool], leaf: impl Fn(&Expr) -> bool + Copy) -> bool {
    if leaf(e) {
        return true;
    }
    match &e.kind {
        ExprKind::Call(id, _) | ExprKind::OpRef(id) if hit[id.index()] => true,
        _ => {
            let mut any = false;
            e.each_child(&mut |c| any = any || reaches_expr(c, hit, leaf));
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_java_helper_cannot_rebind_the_original_copied_reference() {
        let dir = std::env::temp_dir().join(format!("warpspec-java-helper-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("M.tla");
        std::fs::write(&path, "---- MODULE M ----\nEXTENDS Z\nVARIABLE x\nI == INSTANCE Z\nInit == x = I!F\nInv == x = 2 /\\ I!G = 1\nNext == UNCHANGED x\n====\n").unwrap();
        let lib = Library::default().with_module("Z", "---- MODULE Z ----\nG == 1\nF == G\n====\n");
        let checked = check_file(&path, &lib);
        std::fs::remove_dir_all(dir).unwrap();
        let sources: HashMap<_, _> = checked
            .sources()
            .iter()
            .map(|f| {
                (
                    f.name.to_string(),
                    lower::lower(&f.module).map_err(|e| e.to_string()),
                )
            })
            .collect();
        let standard = HashMap::new();
        let scopes = Scopes::new(&sources, &standard, "M");
        let cfg = warpspec_sema::cfg::from_config(
            cfg::parse(
                "M.cfg",
                "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT G = 2\n",
            )
            .unwrap(),
        )
        .unwrap();
        let loaded: Vec<String> = checked
            .sources()
            .iter()
            .map(|f| f.name.to_string())
            .collect();
        let sany = LoadedModules::of(&checked.spec().unwrap(), &loaded).unwrap();
        let plan = SpecProcessor::plan(sany, &cfg.base, &cfg.scoped_values).unwrap();
        let bindings = bindings::Bindings::new(&scopes, &plan, &HashSet::new());
        let z = sources["Z"].clone().unwrap();
        let mut m = sources["M"].clone().unwrap();
        let copied = lower::expand(&m.instances[0], std::slice::from_ref(&z)).unwrap();
        m.defs.extend(copied.defs);
        m.origins.extend(copied.origins);
        m.internal_refs.extend(copied.internal_refs);
        let modules = [z, m];
        let mut loader = Loader::new(
            &modules,
            &bindings,
            Scoping::default(),
            &HashSet::new(),
            StandardScope {
                library: HashSet::new(),
            },
            Interner::default(),
            crate::IntegerPolicy::Math,
        )
        .unwrap();
        loader.bind_scopes(&Apart::new());
        let source = loader.index["I!F"].index();
        let helper = loader.java_helper(source);
        assert!(Arc::ptr_eq(
            &loader.defs[source],
            &loader.defs[helper.index()]
        ));
        let Meaning::Value(value) = plan.lookup(LookupSite::Root("G")).meaning else {
            panic!("the cfg gives G a value")
        };
        let refs = bindings.references(&loader, &loader.index).unwrap();
        let Ast::Ident(site) = &loader.defs[source].body else {
            panic!("expected I!G")
        };
        let Ok(Occurrence::Bound(bound)) = refs.occurrence(site) else {
            panic!("the copy's I!G is bound")
        };
        assert_eq!(
            bound.target,
            Target::Value(ConstId::from_index(value.index()))
        );
    }

    /// `body` under a LET of `defs`, as [`PassedOperators`] rewrites it where PJ is a library
    /// module
    fn passed_operators(tag: &str, defs: Vec<Def>, body: Ast) -> L<Option<Ast>> {
        let dir =
            std::env::temp_dir().join(format!("warpspec-passed-{tag}-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("M.tla");
        std::fs::write(
            &path,
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n",
        )
        .unwrap();
        let checked = check_file(&path, &Library::default());
        std::fs::remove_dir_all(dir).unwrap();
        let file = &checked.sources()[0];
        let module = lower::lower(&file.module).unwrap();
        let sources = HashMap::from([("M".to_string(), Ok(module.clone()))]);
        let standard = HashMap::new();
        let scopes = Scopes::new(&sources, &standard, "M");
        let cfg = cfg::parse("M.cfg", "INIT Init\nNEXT Next\n").unwrap();
        let cfg = warpspec_sema::cfg::from_config(cfg).unwrap();
        let sany = LoadedModules::of(&checked.spec().unwrap(), &["M".to_string()]).unwrap();
        let plan = SpecProcessor::plan(sany, &cfg.base, &cfg.scoped_values).unwrap();
        let bindings = bindings::Bindings::new(&scopes, &plan, &HashSet::new());
        let modules = [module];
        let loader = Loader::new(
            &modules,
            &bindings,
            Scoping::default(),
            &HashSet::new(),
            StandardScope {
                library: HashSet::from(["PJ".to_string()]),
            },
            Interner::default(),
            crate::IntegerPolicy::Math,
        )
        .unwrap();
        let defs = defs.into_iter().map(Arc::new).collect();
        PassedOperators::expression(&loader, "Inv", &Ast::Let(defs, Box::new(body)), |_| {})
    }

    /// A LET definition an expansion makes
    fn expanded(name: &str, params: &[&str], body: Ast, instance: lower::InstanceRole) -> Def {
        Def {
            name: name.into(),
            params: params.iter().map(|p| (*p).to_string()).collect(),
            op_arity: vec![0; params.len()],
            body,
            in_recursive: false,
            origin: Some(("PJ".into(), "S".into())),
            instance,
        }
    }

    fn ident(name: &str) -> Ast {
        Ast::Ident(lower::Name::new(name))
    }

    fn apply(name: &str, args: Vec<Ast>) -> Ast {
        Ast::Apply(lower::Name::new(name), args)
    }

    #[test]
    fn substitutions_that_lead_back_to_themselves_name_no_operator() {
        let helper = |i: usize| format!("I{i}!__sub_F");
        let chain = |ends: Vec<Ast>| {
            let defs = ends.into_iter().enumerate().map(|(i, body)| {
                expanded(&helper(i), &[], body, lower::InstanceRole::Substitution)
            });
            passed_operators(
                "cycle",
                defs.collect(),
                apply("Fold", vec![ident(&helper(0))]),
            )
        };
        for steps in 1..=3 {
            let cycle = (0..steps).map(|i| ident(&helper((i + 1) % steps)));
            let read = chain(cycle.collect());
            assert!(matches!(read, Ok(None)), "{steps} steps: {read:?}");
        }

        // a chain as long that ends in a literal operator still passes the literal
        let literal = expanded("G", &["a", "b"], Ast::Num(0), lower::InstanceRole::Plain);
        let mut defs: Vec<_> = (0..3)
            .map(|i| {
                let next = if i == 2 { "G".into() } else { helper(i + 1) };
                expanded(
                    &helper(i),
                    &[],
                    ident(&next),
                    lower::InstanceRole::Substitution,
                )
            })
            .collect();
        defs.push(Def {
            origin: None,
            ..literal
        });
        let read = passed_operators("cycle", defs, apply("Fold", vec![ident(&helper(0))]));
        let Ok(Some(Ast::Let(_, body))) = read else {
            panic!("expected a rewritten LET: {read:?}")
        };
        let lambda = Ast::Lambda(vec!["a".into(), "b".into()], Box::new(Ast::Num(0)));
        assert_eq!(*body, apply("Fold", vec![lambda]));
    }

    #[test]
    fn a_library_call_short_of_its_instance_parameters_is_a_fault() {
        let call = |args| {
            let s = expanded(
                "I!S",
                &["I!/m", "I!/n", "a"],
                ident("a"),
                lower::InstanceRole::SubstitutedCopy,
            );
            passed_operators("arity", vec![s], apply("I!S", args))
        };
        let read = call(vec![Ast::Num(1), Ast::Num(2), Ast::Num(3)]);
        let Ok(Some(Ast::Let(defs, body))) = read else {
            panic!("expected a rewritten LET: {read:?}")
        };
        assert_eq!(defs[0].params, ["a"]);
        assert_eq!(*body, apply("I!S", vec![Ast::Num(3)]));

        // one argument would fit the definition once it drops its instance parameters
        let Err(Stop::Fault(why)) = call(vec![Ast::Num(3)]) else {
            panic!("a malformed call is no refusal")
        };
        assert_eq!(why, "Inv: I!S takes 3 arguments but is given 1");
    }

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
            .filter_map(|s| match s {
                StartupStep::Define(d, _) => Some(prog.hir.ops[d.op].name.as_str()),
                _ => None,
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
        let prog = load_case(
            "const_view_printt",
            &[("M", print_t)],
            "M",
            "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n",
        )
        .expect("the VIEW is checked after startup");
        assert!(matches!(prog.plan.startup.steps.last(),Some(StartupStep::View(r)) if r.name=="V"));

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
    /// The check, on its own machine, in TLC's order
    #[default]
    Interpreter,
    /// The caller, which orders them after finalizers of its own (`_POSSIBLE`, `-dumpTrace`)
    Caller,
}
