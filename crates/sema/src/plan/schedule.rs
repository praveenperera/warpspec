//! What TLC does at startup, in its order: the definitions it computes as it walks the modules,
//! then the cfg's fields ([`super::ConfigSteps`]), sealed into one [`StartupPlan`]

use std::collections::{BTreeMap, HashSet};
use std::ops::Range;
use std::sync::Arc;

use super::{BehaviorSelection, ConfigError, ConfigReference, ConfigSource};
use crate::binding::{InitialBindings, LoadedModules, PlanRefusal};
use crate::evaluation::DefinitionSlot;
use crate::hir::OpId;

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
    /// The cfg entry behind each step that has one, by the step's place
    sources: BTreeMap<usize, ConfigSource>,
    /// The expression each INVARIANT step reads, by the step's place
    checks: BTreeMap<usize, CheckIndex>,
}

impl StartupPlan {
    /// The cfg entry the step at `at` comes from, none for a step of the module walk or one
    /// that follows from the cfg as a whole
    pub fn source(&self, at: usize) -> Option<ConfigSource> {
        self.sources.get(&at).copied()
    }

    /// The invariant the step at `at` reads, none where it reads none
    pub fn check(&self, at: usize) -> Option<CheckIndex> {
        self.checks.get(&at).copied()
    }

    /// How many invariant steps the plan schedules
    pub(super) fn checks(&self) -> usize {
        self.checks.len()
    }
}

/// The row of an invariant in [`super::CheckPlan::invariants`], which only the plan that
/// schedules its step gives out
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CheckIndex(usize);

impl CheckIndex {
    pub(super) fn new(row: usize) -> Self {
        Self(row)
    }

    pub(super) fn row(self) -> usize {
        self.0
    }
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

    /// The definitions of the walk, in the order of their first visits
    pub fn in_order(&self) -> Vec<OpId> {
        let visited = self.0.iter().enumerate();
        let mut visits: Vec<_> = visited
            .filter_map(|(i, v)| Some((v.as_ref()?.first, i)))
            .collect();
        visits.sort_unstable();
        visits
            .into_iter()
            .map(|(_, i)| OpId::from_index(i))
            .collect()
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

/// What installing the generated tracking module would change
#[derive(Clone, Debug)]
pub enum GeneratedModule {
    /// The generated references preserve existing bindings
    Installed,
    /// Reprocessing the module would change the bindings
    Refused(PlanRefusal),
}

/// What checks a spec without counting the states that witness the cfg's `_POSSIBLE` predicates,
/// as only the breadth-first search of the CPU on its own does
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Uncounted {
    Continue,
    Simulate,
    Generate,
    Dfid,
    Conform,
}

impl Uncounted {
    /// The option that asked for it, none where a command of its own did
    pub fn option(self) -> Option<&'static str> {
        match self {
            Self::Continue => Some("--continue"),
            Self::Simulate => Some("--simulate"),
            Self::Generate => Some("--generate"),
            Self::Dfid => Some("--dfid"),
            Self::Conform => None,
        }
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
    /// The cfg's `_POSSIBLE` predicates, in a check that does not count them
    UncountedPossible(Uncounted),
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

/// Builds the definition walk before the ordered fields that will observe its writes
pub struct ModuleWalk {
    fields: Vec<StartupStep>,
    /// The cfg entry behind a step of `fields`, by its place there
    sources: Vec<(usize, ConfigSource)>,
    /// The expression of each invariant step of `fields`, by its place there
    checks: Vec<(usize, CheckIndex)>,
    /// Definitions whose root entry startup itself reads
    readers: HashSet<OpId>,
    /// Definitions whose root entry only the end of a search reads
    finalizers: HashSet<OpId>,
    storage: StartupStorage,
    steps: Vec<StartupStep>,
}

impl ModuleWalk {
    pub(super) fn new(
        fields: Vec<StartupStep>,
        sources: Vec<(usize, ConfigSource)>,
        checks: Vec<(usize, CheckIndex)>,
        readers: HashSet<OpId>,
        finalizers: HashSet<OpId>,
        operators: usize,
    ) -> Self {
        Self {
            fields,
            sources,
            checks,
            readers,
            finalizers,
            storage: StartupStorage(vec![None; operators]),
            steps: Vec::new(),
        }
    }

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
        let walked = self.steps.len();
        self.steps.extend(self.fields);
        StartupPlan {
            modules: Arc::clone(bindings.modules()),
            bindings,
            steps: self.steps,
            storage: self.storage,
            sources: (self.sources.into_iter())
                .map(|(at, source)| (walked + at, source))
                .collect(),
            checks: (self.checks.into_iter())
                .map(|(at, check)| (walked + at, check))
                .collect(),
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
mod tests;
