//! Which statements control reaches, and whether it can fall through

use crate::ir::{Block, ExprKind, Func, SinkCall, Stmt};
use crate::walk::{Node, Walk};

/// The statements through the first one that cannot fall through
pub(crate) fn reachable_stmts(b: &Block) -> &[Stmt] {
    match b.stmts.iter().position(stmt_diverges) {
        Some(last) => &b.stmts[..=last],
        None => &b.stmts,
    }
}

pub(crate) fn func_has_sink_pruned(f: &Func) -> bool {
    Node::Block(&f.body).any(Walk::Reachable, |node| matches!(node, Node::Expr(e) if matches!(e.kind, ExprKind::Sink(SinkCall::Pruned(_)))))
}

pub(crate) fn block_diverges(b: &Block) -> bool {
    !Flow::block(b).falls_through
}

pub(super) fn stmt_diverges(s: &Stmt) -> bool {
    !Flow::stmt(s).falls_through
}

/// Ways control can leave a statement and resume in its enclosing block, loop or label
#[derive(Default)]
pub(super) struct Flow {
    falls_through: bool,
    breaks: bool,
    exits: bool,
}

impl Flow {
    const NEXT: Self = Self {
        falls_through: true,
        breaks: false,
        exits: false,
    };

    fn block(b: &Block) -> Self {
        let mut flow = Self::NEXT;
        for stmt in &b.stmts {
            let next = Self::stmt(stmt);
            flow.breaks |= next.breaks;
            flow.exits |= next.exits;
            flow.falls_through = next.falls_through;
            if !flow.falls_through {
                break;
            }
        }
        flow
    }

    fn either(self, other: Self) -> Self {
        Self {
            falls_through: self.falls_through || other.falls_through,
            breaks: self.breaks || other.breaks,
            exits: self.exits || other.exits,
        }
    }

    fn stmt(s: &Stmt) -> Self {
        match s {
            Stmt::Return(_) | Stmt::Continue => Self::default(),
            Stmt::Break => Self {
                breaks: true,
                ..Self::default()
            },
            Stmt::Exit { .. } => Self {
                exits: true,
                ..Self::default()
            },
            Stmt::Block(b) => Self::block(b),
            Stmt::If { then, els, .. } => {
                Self::block(then).either(els.as_ref().map_or(Self::NEXT, Self::block))
            }
            Stmt::Switch { arms, .. } => arms
                .iter()
                .map(|a| Self::block(&a.body))
                .reduce(Self::either)
                .unwrap_or(Self::NEXT),
            Stmt::While { body, .. } | Stmt::Loop { body } => {
                let inner = Self::block(body);
                Self {
                    falls_through: matches!(s, Stmt::While { .. }) || inner.breaks,
                    breaks: false,
                    exits: inner.exits,
                }
            }
            // the builder and verifier only permit exits to the innermost label
            Stmt::Labeled { body, .. } => {
                let inner = Self::block(body);
                Self {
                    falls_through: inner.falls_through || inner.exits,
                    exits: false,
                    breaks: inner.breaks,
                }
            }
            Stmt::Let { .. } | Stmt::LetRef { .. } | Stmt::Assign { .. } | Stmt::Expr(_) => {
                Self::NEXT
            }
        }
    }
}
