//! What a check evaluates once its names are resolved: the program ([`ResolvedProgram`]) and
//! the cfg's parts read against it ([`CheckPlan`]), with TLC's startup order
//! ([`StartupPlan`])
//!
//! Neither holds an evaluated value: the values the cfg gives constants stay with the engine
//! that evaluates them, named here by [`ConstId`]

use crate::binding::{InitialBindings, LoadedModules, PlanRefusal};
use crate::evaluation::DefinitionSlot;
use crate::hir::{ConstId, Expr, Names, OpId, Ops, VarId};
use crate::level::Level;
use std::collections::HashSet;
use std::ops::Range;
use std::sync::Arc;

/// A spec's names bound once: its state variables, its operators and the constants the cfg
/// gives values
#[derive(Debug, Default)]
pub struct ResolvedProgram {
    /// The state variables, in TLC's order, by [`VarId`]
    pub vars: Vec<String>,
    /// The variables an instance's ENABLED primes apart from what the instance substitutes
    /// for them, whose slots in an ENABLED's witness follow `vars`'
    /// ([`crate::hir::FreshVar`])
    pub fresh: Vec<String>,
    /// Every global operator, by [`OpId`]
    pub ops: Ops,
    /// The constants the cfg gives values, by [`ConstId`]
    pub consts: Vec<String>,
    /// The strings the program states, by [`crate::hir::Name`]
    pub names: Names,
}

impl ResolvedProgram {
    /// The name of the state variable `v`
    pub fn var_name(&self, v: VarId) -> &str {
        &self.vars[v.index()]
    }

    /// The name of the cfg constant `c`
    pub fn const_name(&self, c: ConstId) -> &str {
        &self.consts[c.index()]
    }

    /// The operator the spec defines as `name`, if any
    pub fn op_named(&self, name: &str) -> Option<OpId> {
        self.ops
            .iter()
            .find_map(|(id, d)| (d.name == name).then_some(id))
    }
}

/// The cfg's parts a check evaluates, resolved against a [`ResolvedProgram`]. It holds no
/// constraint: which of them a check asks is known only once startup has run
/// ([`crate::startup::ActiveChecks`])
#[derive(Debug)]
pub struct CheckPlan {
    /// The initial predicate, none where the SPECIFICATION conjoins no state predicate, which
    /// TLC reports once it has read the spec's constant conjuncts
    pub init: Option<Expr>,
    /// The next-state action
    pub next: Option<Expr>,
    /// The cfg's INVARIANTs, by name, in cfg order
    pub invariants: Vec<(String, Expr)>,
    /// The cfg's VIEW
    pub view: Option<Expr>,
    /// The cfg's SYMMETRY
    pub symmetry: Option<Expr>,
    /// The SPECIFICATION's fairness conjuncts; none for INIT and NEXT
    pub fairness: Vec<Expr>,
    /// Each ASSUME, with where it is (`line l, col c to ... of module M`)
    pub assumes: Vec<(String, Expr)>,
    /// What TLC computes at startup, in its order
    pub startup: StartupPlan,
    /// The cfg's ALIAS, which TLC evaluates only on the states of a trace it prints
    pub alias: Option<CfgOp>,
    /// The cfg's POSTCONDITIONs, in cfg order, which TLC evaluates once the search ends
    pub postconditions: Vec<CfgOp>,
}

impl CheckPlan {
    /// Every expression here that the search evaluates on states: Init, Next, the invariants,
    /// the VIEW, the SYMMETRY and the fairness conjuncts
    pub fn checked_exprs(&self) -> impl Iterator<Item = &Expr> {
        self.init
            .iter()
            .chain(&self.next)
            .chain(self.invariants.iter().map(|(_, e)| e))
            .chain(self.identity_reads())
            .chain(&self.fairness)
    }

    /// The VIEW and SYMMETRY, which a state's fingerprint comes from
    pub fn identity_reads(&self) -> impl Iterator<Item = &Expr> {
        self.view.iter().chain(&self.symmetry)
    }
}

/// A definition the cfg names that TLC looks up only when it evaluates it, so a name
/// nothing defines is no error until then
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CfgOp {
    /// The name the cfg gives
    pub name: String,
    /// What the name stands for, through the cfg's replacements
    pub target: CfgTarget,
}

impl CfgOp {
    /// The parameterless definition the name stands for, none where it stands for no such
    /// definition
    pub fn op(&self) -> Option<OpId> {
        match self.target {
            CfgTarget::Definition(id) => Some(id),
            CfgTarget::Undefined | CfgTarget::Parameterized | CfgTarget::Constant => None,
        }
    }
}

/// What a name the cfg gives a finalizer stands for, as TLC's lookup of it finds it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CfgTarget {
    /// A definition without parameters
    Definition(OpId),
    /// Nothing the spec declares or defines
    Undefined,
    /// A definition that takes arguments
    Parameterized,
    /// A value TLC's root table holds in the name's place: the cfg's, a table or a Java
    /// method's, which TLC refuses as a constant
    Constant,
}

/// One immutable program for the checker and every other startup consumer
#[derive(Clone, Debug)]
pub struct StartupPlan {
    /// Modules in TLC order, with private scopes distinct from exports
    pub modules: Arc<LoadedModules>,
    /// Lookup before the first constant is computed
    pub bindings: InitialBindings,
    /// The only order in which startup can commit effects or report errors
    pub steps: Vec<StartupStep>,
    /// Storage schedule for references evaluated during startup
    pub storage: StartupStorage,
}

/// First use permitted to retain a result, independent of whether evaluation succeeded
#[derive(Clone, Copy, Debug)]
struct Visit {
    first: usize,
    eager: bool,
}

/// Definition storage is separate from the root table that cfg fields read
#[derive(Clone, Debug, Default)]
pub struct StartupStorage(Vec<Option<Visit>>);

impl StartupStorage {
    /// Whether the definition's first write has been reached
    pub fn keeps(&self, id: OpId, at: usize) -> bool {
        matches!(self.0.get(id.index()), Some(Some(v)) if v.first <= at)
    }

    /// Whether the definition is evaluated in the startup walk
    pub fn is_eager(&self, id: OpId) -> bool {
        matches!(self.0.get(id.index()), Some(Some(v)) if v.eager)
    }

    fn visit(&mut self, id: OpId, at: usize, eager: bool) {
        self.0[id.index()]
            .get_or_insert(Visit { first: at, eager })
            .eager |= eager;
    }
}

/// Destination of a successful evaluation, selected by declaration identity
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Destination {
    /// The declaration alone, as for a constant substitution
    Declaration,
    /// The declaration still owns its original entry in the root table
    DeclarationAndRoot,
}

/// A declared constant replacement evaluated in its declaring module
#[derive(Clone, Debug)]
pub struct ConstantSubstitution {
    /// Position in the module walk
    pub at: usize,
    /// Name of the declared constant
    pub constant: String,
    /// Replacement as written in the cfg
    pub by: String,
    /// The declaration whose tool object receives the result, never its root entry
    pub op: OpId,
    /// Whether an evaluation failure is a configuration error
    pub on_failure: SubstituteFailure,
}

/// One declaration visited in module order
#[derive(Clone, Debug)]
pub struct DefinitionSite {
    /// Position in the module walk
    pub at: usize,
    /// Definition selected by the original binding
    pub op: OpId,
    /// Whether a previous declaration write satisfies this visit
    pub slot: DefinitionSlot,
    /// The root slot points at this very declaration
    pub destination: Destination,
}

/// What a definition startup cannot compute does, where the interpreter refuses it rather than
/// TLC failing to compute it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefinitionRefusal {
    /// Startup shows what computing it does, or reads its value
    Stops,
    /// Only a finalizer names it and computing it shows nothing. A search that prints no trace
    /// needs no value, and any other evaluates the definition, which refuses it there
    LeftToUse,
}

/// A cfg name resolved to a definition in the initial root table
#[derive(Clone, Debug)]
pub struct ConfigReference {
    /// Raw cfg spelling
    pub name: String,
    /// Level of the selected SANY declaration before any override of its body
    pub level: Level,
    /// Definition to read if startup has not replaced the root entry
    pub op: OpId,
}

/// The behavior entry being processed, including an omitted behavior
#[derive(Clone, Debug)]
pub enum BehaviorSelection {
    /// Decompose the specification
    Specification(ConfigReference),
    /// Select the initial predicate
    Init(ConfigReference),
    /// Select the next-state relation
    Next(ConfigReference),
    /// No behavior supplied
    Absent,
}

/// What installing the generated tracking module would change
#[derive(Clone, Debug)]
pub enum GeneratedModule {
    /// The generated references preserve existing bindings
    Installed,
    /// Reprocessing the module would change the bindings
    Refused(PlanRefusal),
}

/// Which of TLC's configuration errors a [`ConfigError`] is, each with its own message code
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConfigFault {
    /// A replacement takes a different number of arguments than what it replaces
    ReplacementArity,
    /// A constant's replacement does not evaluate to a constant
    NonConstantReplacement,
    /// A field names an operator that takes arguments
    TakesArguments,
    /// A field names what the specification does not define
    Undefined,
    /// A checked name already holds a value
    HasValue,
    /// Nothing gives the initial predicate
    MissingInit,
    /// A field names a constant where TLC reads a definition
    IsConstant,
    /// An operator equals a value that is neither a behavior nor a property
    NotBoolean,
    /// A conjunct of the SPECIFICATION or a PROPERTY is FALSE
    TriviallyFalse,
    /// An action-level conjunct of the SPECIFICATION is not `[][A]_v`
    ActionConjunct,
    /// Any other error, which TLC reports without a code of its own
    General,
}

/// A configuration error as TLC reports it (exit 151)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConfigError {
    /// Which error it is
    pub fault: ConfigFault,
    /// TLC's text for it
    pub message: String,
}

impl ConfigError {
    /// The error `fault` with the text `message`
    pub fn new(fault: ConfigFault, message: impl Into<String>) -> Self {
        Self {
            fault,
            message: message.into(),
        }
    }
}

impl From<&str> for ConfigError {
    fn from(message: &str) -> Self {
        Self::new(ConfigFault::General, message)
    }
}

/// A failure discovered during lowering, emitted only at its place in startup
#[derive(Clone, Debug)]
pub enum StartupError {
    /// An invalid configuration
    Config(ConfigError),
    /// A constant check that is not TRUE
    ConstantCheck(String),
    /// SANY rejects the module TLC generates, with its message
    GeneratedModule(String),
    /// A TLC error raised by a value the cfg writes, which ends the run
    Raised(String),
    /// A construct with no supported execution
    Unsupported(String),
}

/// One operation in SpecProcessor order
#[derive(Clone, Debug)]
pub enum StartupStep {
    /// Evaluate a declared constant replacement
    Substitute(ConstantSubstitution),
    /// Evaluate a definition at its own or a replaced slot
    Define(DefinitionSite, DefinitionRefusal),
    /// Read an invariant before behavior selection
    Invariant(ConfigReference),
    /// A TRUE invariant supplied directly in the initial table
    ConstantInvariant(String),
    /// Select or decompose the behavior
    Behavior(BehaviorSelection),
    /// Resolve the parts of one property in order
    Property(ConfigReference, Range<usize>),
    /// Check only the requirements of the remaining predicates
    RequireBehavior,
    /// Read a state constraint. It reaches the search only if the root entry is still the
    /// definition, and only then does the second field apply: the place of its lowered body,
    /// or why no search can ask it
    Constraint(ConfigReference, Result<usize, StartupError>),
    /// Read an action constraint, as [`Self::Constraint`] does a state constraint
    ActionConstraint(ConfigReference, Result<usize, StartupError>),
    /// Read the reward from the pre-fold table
    Reward(ConfigReference),
    /// Read the periodic hook
    Periodic(ConfigReference),
    /// Validate all names before generating references
    ValidatePossible(Vec<ConfigReference>),
    /// Install only a binding-compatible tracking module
    InstallPossible(GeneratedModule),
    /// Read the state projection
    View(ConfigReference),
    /// Compute and validate the permutation group
    Symmetry(ConfigReference),
    /// Emit the error at its scheduled position
    Fail(StartupError),
}

/// Lowered fields, grouped by their TLC processing site rather than their source order
#[derive(Default)]
pub struct ConfigSteps {
    /// Invariant lookups
    pub invariants: Vec<StartupStep>,
    /// Behavior selection and decomposition
    pub behavior: Vec<StartupStep>,
    /// Property lookups and decomposition
    pub properties: Vec<StartupStep>,
    /// State constraints
    pub constraints: Vec<StartupStep>,
    /// Action constraints
    pub action_constraints: Vec<StartupStep>,
    /// Pre-fold reward lookup
    pub reward: Vec<StartupStep>,
    /// Periodic operator lookup
    pub periodic: Vec<StartupStep>,
    /// Tracking module validation and installation
    pub possible: Vec<StartupStep>,
    /// State projection
    pub view: Vec<StartupStep>,
    /// Permutation group
    pub symmetry: Vec<StartupStep>,
    /// A search mode the valid configuration cannot start
    pub mode_error: Option<StartupError>,
}

impl ConfigSteps {
    /// Produce the program before selecting the definitions that must run eagerly
    pub fn ordered<'a>(
        self,
        operators: usize,
        finalizers: impl Iterator<Item = &'a CfgOp>,
    ) -> ModuleWalk {
        let mut steps = self.invariants;
        steps.extend(self.behavior);
        steps.extend(self.properties);
        steps.push(StartupStep::RequireBehavior);
        steps.extend(self.constraints);
        steps.extend(self.action_constraints);
        steps.extend(self.reward);
        steps.extend(self.periodic);
        steps.extend(self.possible);
        steps.extend(self.view);
        steps.extend(self.symmetry);
        steps.extend(self.mode_error.map(StartupStep::Fail));
        let finalizers = finalizers.filter_map(CfgOp::op).collect();
        let mut readers = HashSet::new();
        for step in &steps {
            match step {
                StartupStep::Invariant(r)
                | StartupStep::Behavior(
                    BehaviorSelection::Specification(r)
                    | BehaviorSelection::Init(r)
                    | BehaviorSelection::Next(r),
                )
                | StartupStep::Property(r, _)
                | StartupStep::Constraint(r, _)
                | StartupStep::ActionConstraint(r, _)
                | StartupStep::View(r)
                | StartupStep::Symmetry(r) => {
                    readers.insert(r.op);
                }
                StartupStep::ValidatePossible(names) => readers.extend(names.iter().map(|r| r.op)),
                StartupStep::Behavior(BehaviorSelection::Absent)
                | StartupStep::ConstantInvariant(_)
                | StartupStep::Substitute(_)
                | StartupStep::Define(..)
                | StartupStep::RequireBehavior
                | StartupStep::Reward(_)
                | StartupStep::Periodic(_)
                | StartupStep::InstallPossible(_)
                | StartupStep::Fail(_) => {}
            }
        }
        ModuleWalk {
            fields: steps,
            readers,
            finalizers,
            storage: StartupStorage(vec![None; operators]),
            steps: Vec::new(),
        }
    }
}

/// Builds the definition walk before the ordered fields that will observe its writes
pub struct ModuleWalk {
    fields: Vec<StartupStep>,
    /// Definitions whose root entry startup itself reads
    readers: HashSet<OpId>,
    /// Definitions whose root entry only the end of a search reads
    finalizers: HashSet<OpId>,
    storage: StartupStorage,
    steps: Vec<StartupStep>,
}

impl ModuleWalk {
    /// Schedule a replacement at its declaring module, before any definitions there
    pub fn substitute(&mut self, c: ConstantSubstitution) {
        self.storage.visit(c.op, c.at, false);
        self.steps.push(StartupStep::Substitute(c));
    }

    /// Defer only pure definitions that have no reader of the root entry
    pub fn define(&mut self, site: DefinitionSite, observable: bool) {
        let on_refusal = if observable || self.readers.contains(&site.op) {
            Some(DefinitionRefusal::Stops)
        } else if self.finalizers.contains(&site.op) {
            Some(DefinitionRefusal::LeftToUse)
        } else {
            None
        };
        self.storage.visit(site.op, site.at, on_refusal.is_some());
        if let Some(on_refusal) = on_refusal {
            self.steps.push(StartupStep::Define(site, on_refusal));
        }
    }

    /// Stop at the current module position, after all preceding effects
    pub fn fail(&mut self, error: StartupError) {
        self.steps.push(StartupStep::Fail(error));
    }

    /// Seal the walk and the ordered configuration in one program
    pub fn finish(mut self, bindings: InitialBindings) -> StartupPlan {
        self.steps.extend(self.fields);
        StartupPlan {
            modules: Arc::clone(bindings.modules()),
            bindings,
            steps: self.steps,
            storage: self.storage,
        }
    }
}

/// What TLC does when computing a cfg substitution's definition at startup fails, by the
/// level it bounds the body at (`getLevelBound` in `SpecProcessor.processConstantDefns`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SubstituteFailure {
    /// A constant-level body: TLC drops the error, keeps no value, and computes the
    /// definition again at each use, which raises the error there
    Dropped,
    /// A body above constant level: TLC stops as it reads the cfg (code 2281)
    StopsCfg,
}

#[cfg(test)]
mod tests {
    use super::{ResolvedProgram, StartupStorage};
    use crate::hir::{ConstId, Expr, Names, OpDef, OpId, Ops, VarId};

    fn op(name: &str) -> OpDef {
        OpDef {
            name: name.into(),
            literal_body: false,
            written_operands: Some(0),
            params: Vec::new(),
            body: Expr::bool(true),
            constant: true,
            startup: crate::evaluation::Startup::PerUse,
            startup_reads_state: false,
            least_level: 0,
            read_once: Vec::new(),
            uses_cfg_replace: false,
            recursive: false,
            library: false,
            rec_fn: false,
            rec_dom_owner: None,
        }
    }

    /// The program names each typed id back, and finds an operator by its name
    #[test]
    fn ids_name_their_owners() {
        let ops = Ops::new(vec![op("Init"), op("Next")]);
        let p = ResolvedProgram {
            vars: vec!["x".into(), "y".into()],
            fresh: Vec::new(),
            ops,
            consts: vec!["N".into()],
            names: Names::default(),
        };
        assert_eq!(p.var_name(VarId::from_index(1)), "y");
        assert_eq!(p.const_name(ConstId::from_index(0)), "N");
        assert_eq!(p.op_named("Next"), Some(OpId::from_index(1)));
        assert_eq!(p.op_named("Missing"), None);
    }

    /// Startup keeps an operator's value from its own step on, and never for one it skips
    #[test]
    fn startup_keeps_a_value_from_its_step() {
        let mut order = StartupStorage(vec![None; 2]);
        order.visit(OpId::from_index(0), 3, true);
        let (a, b) = (OpId::from_index(0), OpId::from_index(1));
        assert!(!order.keeps(a, 2));
        assert!(order.keeps(a, 3));
        assert!(!order.keeps(b, 1_000));
        assert!(order.is_eager(a));
        assert!(!order.is_eager(b));
        assert!(!order.is_eager(OpId::from_index(9)));
    }
}
