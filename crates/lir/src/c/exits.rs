//! Labeled blocks and breaks as structured C: where a block's result goes and when an exit needs a
//! flag

use super::dialect::Dialect;
use crate::build::reachable_stmts;
use crate::ir::{Block, Label, Stmt};

/// Target of a labeled block on [`FnEmitter`](super::function::FnEmitter)'s `labels`.
#[derive(Clone)]
pub(super) enum BlockResult {
    /// `Stmt::Labeled`: exits must carry no value (`Exit { value: None }`).
    Stmt,
    /// Unit-typed `ExprKind::Block`: exits may carry no value or a `Ty::Unit` expression.
    UnitExpr,
    /// Value-producing `ExprKind::Block`: exits must assign a value into this hoisted temp.
    Value(String),
}

/// Active labeled block context on [`FnEmitter`](super::function::FnEmitter)'s `labels`.
pub(super) struct LabelFrame {
    pub(super) label: Label,
    /// Kind of labeled block and optional hoisted result variable (`ws_blk<n>`).
    pub(super) result: BlockResult,
    /// Exit flag (`ws_ex<n>`) when an `Exit` targeting `label` occurs inside a nested loop
    /// or native C++ `switch` within this block.
    pub(super) exit_flag: Option<String>,
    pub(super) scope: BreakScope,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum BreakScope {
    Label,
    Switch,
    Loop,
}

impl BreakScope {
    pub(super) fn switch(self) -> Self {
        match self {
            Self::Loop => Self::Loop,
            Self::Label | Self::Switch => Self::Switch,
        }
    }
}

/// Only native switches and loops intercept a break intended for the label.
/// An MSL switch lowered to an if chain leaves the enclosing scope unchanged.
pub(super) fn needs_exit_flag(target: Label, b: &Block, d: Dialect, scope: BreakScope) -> bool {
    let exits = |body| needs_exit_flag(target, body, d, scope);
    reachable_stmts(b).iter().any(|s| match s {
        Stmt::Exit { label, .. } => *label == target && scope != BreakScope::Label,
        Stmt::If { then, els, .. } => exits(then) || els.as_ref().is_some_and(exits),
        Stmt::While { body, .. } | Stmt::Loop { body } => {
            needs_exit_flag(target, body, d, BreakScope::Loop)
        }
        Stmt::Block(b) => exits(b),
        Stmt::Switch { scrutinee, arms } => {
            let inner = if d.by_halves(&scrutinee.ty) {
                scope
            } else {
                scope.switch()
            };
            arms.iter()
                .any(|a| needs_exit_flag(target, &a.body, d, inner))
        }
        Stmt::Labeled { .. }
        | Stmt::Let { .. }
        | Stmt::LetRef { .. }
        | Stmt::Assign { .. }
        | Stmt::Expr(_)
        | Stmt::Break
        | Stmt::Continue
        | Stmt::Return(_) => false,
    })
}
