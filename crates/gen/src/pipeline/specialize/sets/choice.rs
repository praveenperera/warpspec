//! The sets an `IF` or a `CASE` chooses between, tested one branch at a time

use warpspec_sema::hir::{Expr, ExprKind};

use super::super::env::Env;

/// The branches of an `IF` or `CASE` yet to be tried, in the frames it is evaluated in
pub(in crate::pipeline::specialize) struct Choice<'a> {
    branches: Branches<'a>,
    pub env: Env<'a>,
}

#[derive(Clone, Copy)]
enum Branches<'a> {
    If {
        test: &'a Expr,
        yes: &'a Expr,
        no: &'a Expr,
    },
    Case {
        case: &'a Expr,
        arms: &'a [(Expr, Expr)],
        other: Option<&'a Expr>,
    },
    Only(&'a Expr),
}

/// What TLC does first with a [`Choice`]
pub(in crate::pipeline::specialize) enum Arm<'a> {
    /// Evaluates `test`, then `set` where it holds and `rest` where it does not
    Tested {
        test: &'a Expr,
        set: &'a Expr,
        rest: Choice<'a>,
    },
    /// Evaluates the branch no test guards
    Other(&'a Expr),
    /// Fails, no guard of this `CASE` having held
    None(&'a Expr),
}

impl<'a> Choice<'a> {
    pub(in crate::pipeline::specialize) fn of(e: &'a Expr, env: Env<'a>) -> Option<Self> {
        let branches = if let ExprKind::If(test, yes, no) = &e.kind {
            Branches::If { test, yes, no }
        } else if let ExprKind::Case(arms, other) = &e.kind {
            Branches::Case {
                case: e,
                arms,
                other: other.as_deref(),
            }
        } else {
            return None;
        };
        Some(Self { branches, env })
    }

    /// The sets it chooses between
    pub(super) fn sets(&self) -> Vec<&'a Expr> {
        match self.branches {
            Branches::If { yes, no, .. } => vec![yes, no],
            Branches::Case { arms, other, .. } => {
                arms.iter().map(|(_, set)| set).chain(other).collect()
            }
            Branches::Only(set) => vec![set],
        }
    }

    /// What a test of it is called where it is no Boolean
    pub(in crate::pipeline::specialize) fn what(&self) -> &'static str {
        match self.branches {
            Branches::If { .. } | Branches::Only(_) => "an IF condition",
            Branches::Case { .. } => "a CASE guard",
        }
    }

    pub(in crate::pipeline::specialize) fn first(&self) -> Arm<'a> {
        let rest = |branches| Choice {
            branches,
            env: self.env.clone(),
        };
        match self.branches {
            Branches::If { test, yes, no } => Arm::Tested {
                test,
                set: yes,
                rest: rest(Branches::Only(no)),
            },
            Branches::Case { case, arms, other } => match (arms.split_first(), other) {
                (Some(((test, set), arms)), _) => Arm::Tested {
                    test,
                    set,
                    rest: rest(Branches::Case { case, arms, other }),
                },
                (None, Some(set)) => Arm::Other(set),
                (None, None) => Arm::None(case),
            },
            Branches::Only(set) => Arm::Other(set),
        }
    }
}
