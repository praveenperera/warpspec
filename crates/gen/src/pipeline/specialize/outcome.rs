//! How a walked path ends: with a value, in a TLC error, or declined

use crate::pipeline::DeclineRule;
use warpspec_sema::hir::ExprId;
use warpspec_value::ResourceStop;
use warpspec_value::canon::{AdmissionError, Decline as ValueDecline};

use super::super::admission::Decline;
use super::super::control;
use super::super::control::ControlledError;
use super::super::core_ir::{Action, Block, End, Judge, Stmt};
use super::super::types::LowerError;
use super::super::types::{CoreVal, DeclineReason, FaultSiteId};
use super::R;

/// The regions a walk that certainly fails ends with: a raise, or a choice known only at run
/// time between two such regions. Nothing here yields a value, which [`Halt`] relies on
#[derive(Clone, Debug)]
pub(crate) enum Fails {
    Raise(FaultSiteId),
    If {
        cond: CoreVal,
        then: Box<Failing>,
        els: Box<Failing>,
    },
}

/// Statements, then the regions that end them by failing
#[derive(Clone, Debug)]
pub(crate) struct Failing {
    pub stmts: Vec<Stmt>,
    pub fails: Fails,
}

impl Fails {
    /// The end of a value block
    pub fn end(self) -> End {
        match self {
            Fails::Raise(s) => End::Raise(s),
            Fails::If { cond, then, els } => End::If {
                cond,
                then: Box::new(then.block()),
                els: Box::new(els.block()),
            },
        }
    }

    /// The end of an action region
    pub fn action(self) -> Action {
        match self {
            Fails::Raise(s) => Action::Raise(s),
            Fails::If { cond, then, els } => Action::If {
                cond,
                then: Box::new(then.action()),
                els: Box::new(els.action()),
            },
        }
    }

    /// The end of a judge
    pub fn judge(self) -> Judge {
        match self {
            Fails::Raise(s) => Judge::Raise(s),
            Fails::If { cond, then, els } => Judge::If {
                cond,
                then: Box::new(then.judge()),
                els: Box::new(els.judge()),
            },
        }
    }
}

impl Failing {
    pub(super) fn block(self) -> Block {
        Block {
            stmts: self.stmts,
            end: self.fails.end(),
        }
    }

    pub(super) fn action(self) -> Action {
        prefix(self.stmts, self.fails.action())
    }

    pub(super) fn judge(self) -> Judge {
        judge_prefix(self.stmts, self.fails.judge())
    }
}

/// `a` after `stmts`
pub(crate) fn prefix(stmts: Vec<Stmt>, a: Action) -> Action {
    if stmts.is_empty() {
        a
    } else {
        Action::Do(stmts, Box::new(a))
    }
}

/// `j` after `stmts`
pub(crate) fn judge_prefix(stmts: Vec<Stmt>, j: Judge) -> Judge {
    if stmts.is_empty() {
        j
    } else {
        Judge::Do(stmts, Box::new(j))
    }
}

/// Why a walk stopped before giving a value
#[derive(Debug)]
pub(crate) enum Halt {
    /// Every path from here fails: the regions that raise, which close the enclosing one
    Fails(Fails),
    /// The compiler does not know TLC's answer from here: a trap on a path a run takes only
    /// under a condition, otherwise the whole check is declined
    Decline(Decline),
    /// The control stopped the compilation
    Halted(control::Halt),
}

impl From<DeclineReason> for Halt {
    fn from(reason: DeclineReason) -> Self {
        Halt::Decline(reason.into())
    }
}

impl From<control::Halt> for Halt {
    fn from(h: control::Halt) -> Self {
        Halt::Halted(h)
    }
}

/// A walk that stopped a whole root
pub(super) fn refused(h: Halt) -> ControlledError {
    match h {
        Halt::Decline(doubt) => doubt.into_reason().into(),
        Halt::Halted(h) => ControlledError::Halted(h),
        // a root closes every path that fails into its regions
        Halt::Fails(_) => DeclineReason::InitialEvaluation.into(),
    }
}

/// Why a walk the program can do without was declined, or the defect or halt that stopped it
pub(super) fn declined(h: Halt) -> Result<DeclineReason, ControlledError> {
    match refused(h) {
        ControlledError::Lower(LowerError::Declined(why)) => Ok(why),
        e => Err(e),
    }
}

/// A canonical-value decline as the compiler's: TLC's answer depends on how its heap holds the
/// value, so the check runs in the interpreter
pub(super) fn decline(d: ValueDecline, expr: Option<ExprId>) -> DeclineReason {
    DeclineReason::IdentitySensitive {
        op: None,
        expr,
        why: d.to_string(),
    }
}

/// A value larger than this pass lists, of `size` members (none past `usize`) at `expr`: a
/// limit of the engine, never a TLC error
pub(super) fn too_large<T>(what: &'static str, size: Option<usize>, expr: Option<ExprId>) -> R<T> {
    let size = size.and_then(|n| u64::try_from(n).ok()).unwrap_or(u64::MAX);
    Err(Halt::from(DeclineReason::ResourceLimit {
        expr,
        stop: ResourceStop::TooLarge { what, size },
    }))
}

/// A construct this pass does not compile
pub(super) fn unsupported<T>(rule: DeclineRule, why: impl Into<String>) -> R<T> {
    Err(Halt::from(rule.with_detail(why)))
}

/// A startup value that did not admit as canonical, named by `slot`
pub(super) fn admission(slot: String, err: &AdmissionError) -> Halt {
    Halt::from(DeclineReason::StartupAdmission {
        slot,
        err: err.clone(),
    })
}
