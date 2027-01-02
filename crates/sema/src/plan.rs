//! What a check evaluates once its names are resolved: the program ([`ResolvedProgram`]) and
//! the cfg's parts read against it ([`CheckPlan`]), with TLC's startup order
//! ([`StartupPlan`])
//!
//! Neither holds an evaluated value: the values the cfg gives constants stay with the engine
//! that evaluates them, named here by [`ConstId`]

mod config;
mod fields;
mod schedule;

pub use config::{
    BehaviorRequest, BehaviorSelection, ConfigError, ConfigFault, ConfigField, ConfigReference,
    ConfigSource, RootTarget, Selection,
};
pub use fields::ConfigSteps;
pub use schedule::{
    CheckIndex, ConstantSubstitution, DefinitionRefusal, DefinitionSite, Destination,
    GeneratedModule, ModuleWalk, StartupError, StartupPlan, StartupStep, StartupStorage,
    SubstituteFailure, Uncounted,
};

use crate::hir::{ConstId, Expr, Names, OpId, Ops, VarId};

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
    /// Each startup step in order, with the cfg entry it comes from and the expression it reads.
    /// An error where the plan's expressions are not those its steps were scheduled for
    pub fn scheduled(&self) -> Result<impl Iterator<Item = Scheduled<'_>>, UnpairedInvariant> {
        let scheduled = self.startup.checks();
        if scheduled != self.invariants.len() {
            return Err(UnpairedInvariant::Count {
                scheduled,
                expressions: self.invariants.len(),
            });
        }
        for (at, step) in self.startup.steps.iter().enumerate() {
            if let StartupStep::Invariant(r) = step
                && let Some((name, _)) = self.startup.check(at).map(|check| self.invariant(check))
                && name != r.name
            {
                return Err(UnpairedInvariant::Name {
                    scheduled: r.name.clone(),
                    expression: name.to_owned(),
                });
            }
        }
        Ok(
            (self.startup.steps.iter().enumerate()).map(|(at, step)| Scheduled {
                step,
                source: self.startup.source(at),
                invariant: self.startup.check(at).map(|check| self.invariant(check)),
            }),
        )
    }

    /// The name and expression of the INVARIANT `check`
    pub fn invariant(&self, check: CheckIndex) -> (&str, &Expr) {
        let (name, expr) = &self.invariants[check.row()];
        (name, expr)
    }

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

/// One startup step with what it was scheduled from
#[derive(Clone, Copy, Debug)]
pub struct Scheduled<'p> {
    /// What startup does
    pub step: &'p StartupStep,
    /// The cfg entry it comes from, if it comes from one
    pub source: Option<ConfigSource>,
    /// The name and expression it reads, for an INVARIANT
    pub invariant: Option<(&'p str, &'p Expr)>,
}

/// How a plan's invariant expressions fail to be those its startup steps read
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnpairedInvariant {
    /// There are more or fewer expressions than steps
    Count {
        scheduled: usize,
        expressions: usize,
    },
    /// The expression in a step's row belongs to another invariant
    Name {
        scheduled: String,
        expression: String,
    },
}

impl std::fmt::Display for UnpairedInvariant {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Count {
                scheduled,
                expressions,
            } => write!(
                f,
                "startup schedules {scheduled} invariants and the plan holds {expressions}"
            ),
            Self::Name {
                scheduled,
                expression,
            } => write!(
                f,
                "startup schedules the invariant {scheduled} where the plan holds {expression}"
            ),
        }
    }
}

impl std::error::Error for UnpairedInvariant {}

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

#[cfg(test)]
mod tests;
