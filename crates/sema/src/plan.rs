//! What a check evaluates once its names are resolved: the program ([`ResolvedProgram`]) and
//! the cfg's parts read against it ([`CheckPlan`]), with TLC's startup order
//! ([`StartupOrder`])
//!
//! Neither holds an evaluated value: the values the cfg gives constants stay with the engine
//! that evaluates them, named here by [`ConstId`]

use crate::evaluation::DefinitionSlot;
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

/// The cfg's parts a check evaluates, resolved against a [`ResolvedProgram`]
#[derive(Debug)]
pub struct CheckPlan {
    /// The initial predicate, none where the SPECIFICATION conjoins no state predicate, which
    /// TLC reports once it has read the spec's constant conjuncts
    pub init: Option<Expr>,
    /// The next-state action
    pub next: Expr,
    /// The cfg's INVARIANTs, by name, in cfg order
    pub invariants: Vec<(String, Expr)>,
    /// The cfg's CONSTRAINTs, then the constraints `_POSSIBLE` adds
    pub constraints: Vec<Expr>,
    /// The cfg's ACTION_CONSTRAINTs, then those `_POSSIBLE` adds
    pub action_constraints: Vec<Expr>,
    /// The cfg's VIEW
    pub view: Option<Expr>,
    /// The cfg's SYMMETRY
    pub symmetry: Option<Expr>,
    /// The SPECIFICATION's fairness conjuncts; none for INIT and NEXT
    pub fairness: Vec<Expr>,
    /// Each ASSUME, with where it is (`line l, col c to ... of module M`)
    pub assumes: Vec<(String, Expr)>,
    /// What TLC computes at startup, in its order
    pub startup: StartupOrder,
    /// The cfg's ALIAS, which TLC evaluates only on the states of a trace it prints
    pub alias: Option<CfgOp>,
    /// The cfg's POSTCONDITIONs, in cfg order, which TLC evaluates once the search ends
    pub postconditions: Vec<CfgOp>,
}

impl CheckPlan {
    /// Every expression the search evaluates on states: Init, Next, the invariants, both
    /// kinds of constraint, the VIEW, the SYMMETRY and the fairness conjuncts
    pub fn checked_exprs(&self) -> impl Iterator<Item = &Expr> {
        self.init
            .iter()
            .chain(std::iter::once(&self.next))
            .chain(self.invariants.iter().map(|(_, e)| e))
            .chain(&self.constraints)
            .chain(&self.action_constraints)
            .chain(&self.view)
            .chain(&self.symmetry)
            .chain(&self.fairness)
    }

    /// What trace recovery evaluates as it rebuilds a trace by fingerprint before TLC's
    /// finalizers read it: Init and Next for the states, the constraints that keep them, and
    /// the VIEW and SYMMETRY their fingerprints come from
    pub fn recovery_reads(&self) -> impl Iterator<Item = &Expr> {
        self.init.iter().chain(self.successor_reads())
    }

    /// Next and the expressions that filter and identify each successor
    pub fn successor_reads(&self) -> impl Iterator<Item = &Expr> {
        std::iter::once(&self.next)
            .chain(&self.constraints)
            .chain(&self.action_constraints)
            .chain(&self.view)
            .chain(&self.symmetry)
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
            CfgTarget::Assigned
            | CfgTarget::Undefined
            | CfgTarget::Parameterized
            | CfgTarget::Unclassified => None,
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
    /// A value assigned by the configuration to a constant or definition
    Assigned,
    /// A name two modules define, one hidden from the spec or
    /// one the cfg replaces by what defines nothing, which TLC looks up in ways the loader does
    /// not model
    Unclassified,
}

/// TLC's startup (`SpecProcessor.processConstantDefns`) as an engine follows it. TLC walks
/// the modules in the order they load: for each, it computes the definition the cfg
/// substitutes for each of its constants (`C <- D`), then each of the module's definitions
/// without parameters at constant level, through the cfg's override of it. A definition
/// replaced by another (`F <- G`) computes `G` in `F`'s place, and one the cfg gives a value
/// (`F = v`) computes nothing. TLC keeps the value of the definition it computes at a step,
/// and computes any other it reaches there that it has not kept yet anew, so a substitution
/// computed before a definition's step leaves it to be computed again there
#[derive(Clone, Debug, Default)]
pub struct StartupOrder {
    /// The steps an engine computes: every substitution, whose failure TLC drops or stops on
    /// by its level ([`SubstituteFailure`]), and each definition that prints, sets a register
    /// or makes a string, which TLC ranks as it makes it
    pub steps: Vec<StartupStep>,
    /// For each operator, the step of TLC's whole walk at which TLC keeps its value,
    /// `u32::MAX` where startup never does; numbered with the steps an engine skips too
    pub keeps_at: Vec<u32>,
    /// Definitions computed in this walk because doing so shows: one that prints, sets a
    /// register, draws or makes a string. An engine computes any other at its first use
    pub eager: Vec<bool>,
}

impl StartupOrder {
    /// Whether startup keeps the value of `id` once it computes it at step `at`: its own step
    /// has come
    pub fn keeps(&self, id: OpId, at: u32) -> bool {
        self.keeps_at.get(id.index()).is_some_and(|&k| k <= at)
    }

    /// Whether startup computes `id` eagerly at a step of its own
    pub fn is_eager(&self, id: OpId) -> bool {
        self.eager.get(id.index()).copied().unwrap_or(false)
    }
}

/// One step of [`StartupOrder`], with its place in TLC's whole walk
#[derive(Clone, Debug)]
pub struct StartupStep {
    /// The step's place in TLC's walk, counting the steps an engine skips
    pub at: u32,
    /// What the step computes
    pub kind: StartupKind,
}

/// What a [`StartupStep`] computes
#[derive(Clone, Debug)]
pub enum StartupKind {
    /// The definition `by`, which the cfg substitutes for the declared constant `constant`
    /// and TLC computes as it reads the cfg
    Substitute {
        constant: String,
        by: String,
        op: OpId,
        /// What TLC does when computing `by` fails
        on_failure: SubstituteFailure,
    },
    /// A constant definition, the one the cfg replaces it by where it does
    Define(OpId, DefinitionSlot),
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
    use super::{ResolvedProgram, StartupOrder};
    use crate::hir::{ConstId, Expr, Names, OpDef, OpId, Ops, VarId};

    fn op(name: &str) -> OpDef {
        OpDef {
            name: name.into(),
            literal_body: false,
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
        let order = StartupOrder {
            steps: Vec::new(),
            keeps_at: vec![3, u32::MAX],
            eager: vec![true, false],
        };
        let (a, b) = (OpId::from_index(0), OpId::from_index(1));
        assert!(!order.keeps(a, 2));
        assert!(order.keeps(a, 3));
        assert!(!order.keeps(b, 1_000));
        assert!(order.is_eager(a));
        assert!(!order.is_eager(b));
        assert!(!order.is_eager(OpId::from_index(9)));
    }
}
