//! Preorder traversal of borrowed LIR. A place is visited once, before its indices
//! in base-to-tip order. An expression block owns a separate statement sequence.

#![deny(
    clippy::wildcard_enum_match_arm,
    clippy::match_wildcard_for_single_variants,
    clippy::too_many_lines,
    clippy::struct_excessive_bools,
    clippy::unwrap_used,
    clippy::indexing_slicing
)]

use std::convert::Infallible;

use crate::build::reachable_stmts;
use crate::ir::{Arg, Block, Expr, ExprKind, Place, Stmt};

#[derive(Clone, Copy)]
pub(crate) enum Walk {
    All,
    Reachable,
    /// Only operands of the expression, stopping at expression blocks.
    Operands,
}

#[derive(Clone, Copy)]
pub(crate) enum Access<'a> {
    Assign,
    MutableBorrow,
    Shared,
    Argument { function: &'a str, index: usize },
}

#[derive(Clone, Copy)]
pub(crate) enum Node<'a> {
    Block(&'a Block),
    Stmt(&'a Stmt),
    Expr(&'a Expr),
    Place(&'a Place, Access<'a>),
}

impl Place {
    pub(crate) fn indices<'a, E>(
        &'a self,
        f: &mut impl FnMut(&'a Expr) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
            Self::Local(_) => Ok(()),
            Self::Field(base, _) => base.indices(f),
            Self::Index(base, index) => {
                base.indices(f)?;
                f(index)
            }
        }
    }
}

impl<'a> Node<'a> {
    fn argument(function: &'a str, index: usize, arg: &'a Arg) -> Self {
        match arg {
            Arg::Value(x) => Self::Expr(x),
            Arg::Place(p) => Self::Place(p, Access::Argument { function, index }),
        }
    }

    pub(crate) fn children<E>(
        self,
        walk: Walk,
        mut f: impl FnMut(Self) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
            Self::Block(b) => {
                let stmts = match walk {
                    Walk::All => &b.stmts[..],
                    Walk::Reachable => reachable_stmts(b),
                    Walk::Operands => return Ok(()),
                };
                for s in stmts {
                    f(Self::Stmt(s))?;
                }
            }
            Self::Place(p, _) => p.indices(&mut |i| f(Self::Expr(i)))?,
            Self::Stmt(s) => match s {
                Stmt::Let { init: e, .. }
                | Stmt::Expr(e)
                | Stmt::Return(Some(e))
                | Stmt::Exit { value: Some(e), .. } => f(Self::Expr(e))?,
                Stmt::LetRef { place, mutable, .. } => f(Self::Place(
                    place,
                    if *mutable {
                        Access::MutableBorrow
                    } else {
                        Access::Shared
                    },
                ))?,
                Stmt::Assign { place, value } => {
                    f(Self::Place(place, Access::Assign))?;
                    f(Self::Expr(value))?;
                }
                Stmt::If { cond, then, els } => {
                    f(Self::Expr(cond))?;
                    f(Self::Block(then))?;
                    if let Some(other) = els {
                        f(Self::Block(other))?;
                    }
                }
                Stmt::While { cond, body } => {
                    f(Self::Expr(cond))?;
                    f(Self::Block(body))?;
                }
                Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
                    f(Self::Block(body))?
                }
                Stmt::Switch { scrutinee, arms } => {
                    f(Self::Expr(scrutinee))?;
                    for arm in arms {
                        f(Self::Block(&arm.body))?;
                    }
                }
                Stmt::Break
                | Stmt::Continue
                | Stmt::Return(None)
                | Stmt::Exit { value: None, .. } => {}
            },
            Self::Expr(e) => match &e.kind {
                ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Const(_) => {}
                ExprKind::Block { body, .. } => f(Self::Block(body))?,
                ExprKind::Unary(_, x)
                | ExprKind::Cast(x)
                | ExprKind::Field(x, _)
                | ExprKind::Fill(x) => f(Self::Expr(x))?,
                ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
                    f(Self::Expr(a))?;
                    f(Self::Expr(b))?;
                }
                ExprKind::Select(c, a, b) => {
                    f(Self::Expr(c))?;
                    f(Self::Expr(a))?;
                    f(Self::Expr(b))?;
                }
                ExprKind::Intrinsic(_, xs)
                | ExprKind::Array(xs)
                | ExprKind::Tuple(xs)
                | ExprKind::Host(_, xs)
                | ExprKind::Arena(_, xs) => {
                    for x in xs {
                        f(Self::Expr(x))?;
                    }
                }
                ExprKind::Sink(s) => {
                    for x in s.operands() {
                        f(Self::Expr(x))?;
                    }
                }
                ExprKind::Call { func, args, .. } => {
                    for (index, arg) in args.iter().enumerate() {
                        f(Self::argument(func, index, arg))?;
                    }
                }
            },
        }
        Ok(())
    }

    pub(crate) fn try_visit<E>(
        self,
        walk: Walk,
        f: &mut impl FnMut(Self) -> Result<(), E>,
    ) -> Result<(), E> {
        f(self)?;
        self.children(walk, |child| child.try_visit(walk, f))
    }

    pub(crate) fn visit(self, walk: Walk, mut f: impl FnMut(Self)) {
        let Ok(()) = self.try_visit(walk, &mut |n| {
            f(n);
            Ok::<_, Infallible>(())
        });
    }

    pub(crate) fn any(self, walk: Walk, mut f: impl FnMut(Self) -> bool) -> bool {
        self.try_visit(walk, &mut |n| if f(n) { Err(()) } else { Ok(()) })
            .is_err()
    }
}

impl Walk {
    pub(crate) fn expressions<'a>(self, b: &'a Block, mut f: impl FnMut(&'a Expr)) {
        Node::Block(b).visit(self, |n| {
            if let Node::Expr(e) = n {
                f(e);
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{Int, Label, Local, SinkCall, Ty};
    use crate::opt::statement_cost;

    fn literal(n: i128) -> Expr {
        Expr {
            kind: ExprKind::Int(n),
            ty: Ty::Int(Int::U32),
        }
    }

    #[test]
    fn nested_indices_and_unreachable_tails_obey_the_selected_walk() {
        let index = Expr {
            ty: Ty::Int(Int::U32),
            kind: ExprKind::Block {
                label: Label(0),
                body: Block {
                    stmts: vec![
                        Stmt::Exit {
                            label: Label(0),
                            value: Some(literal(2)),
                        },
                        Stmt::Expr(literal(3)),
                    ],
                },
            },
        };
        let base = Place::Index(Box::new(Place::Local(Local(0))), Box::new(literal(1)));
        let call = Expr {
            ty: Ty::Unit,
            kind: ExprKind::Call {
                func: "store".into(),
                args: vec![
                    Arg::Place(Place::Index(Box::new(base), Box::new(index))),
                    Arg::Value(literal(4)),
                ],
                sink: false,
            },
        };
        let root = Block {
            stmts: vec![
                Stmt::Expr(call.clone()),
                Stmt::Expr(Expr {
                    ty: Ty::Unit,
                    kind: ExprKind::Sink(SinkCall::Pruned(Box::new(literal(5)))),
                }),
                Stmt::Return(None),
                Stmt::Expr(literal(6)),
            ],
        };
        let values = |walk: Walk| {
            let mut out = Vec::new();
            walk.expressions(&root, |expr| {
                if let ExprKind::Int(n) = expr.kind {
                    out.push(n)
                }
            });
            out
        };
        assert_eq!(values(Walk::All), [1, 2, 3, 4, 5, 6]);
        assert_eq!(values(Walk::Reachable), [1, 2, 4, 5]);
        assert!(!call.any(&|e| matches!(e.kind, ExprKind::Int(2))));
        assert!(call.any(&|e| matches!(e.kind, ExprKind::Int(4))));
        assert_eq!(statement_cost(&Stmt::Expr(call)), 9);
        assert_eq!(statement_cost(&Stmt::Block(root)), 1);
    }
}
