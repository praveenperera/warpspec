//! Borrowed and mutable traversals of LIR, sharing one canonical child order:
//!
//! - `Block`: statements in order (`b.stmts`, or `reachable_stmts(b)` for `Walk::Reachable`;
//!   skipped by `Walk::Operands`).
//! - `Place`: visited once, before its `Place::Index` expressions in base-to-tip order
//!   (`Place::Field` descends into its base).
//! - `Stmt`: `Let`/`Expr`/`Return(Some)`/`Exit(Some)` visit their expression; `LetRef` visits its
//!   place; `Assign` visits `place` then `value`; `If` visits `cond`, `then`, then `els`; `While`
//!   visits `cond` then `body`; `Loop`/`Labeled`/`Block` visit `body`; `Switch` visits `scrutinee`
//!   then each arm's `body` in order; `Break`/`Continue`/`Return(None)`/`Exit(None)` have no
//!   children.
//! - `Expr`: `Int`/`Bool`/`Local`/`Const` have no children; `Block` visits `body`;
//!   `Unary`/`Cast`/`Field`/`Fill` visit their single operand; `Binary`/`Index` visit left then
//!   right; `Select` visits condition, then-value, else-value;
//!   `Intrinsic`/`Array`/`Tuple`/`Host`/`Arena` visit elements in order; `Sink` visits
//!   `operands()`/`operands_mut()` in order; `Call` visits `args` in order (`Arg::Value` as an
//!   expression, `Arg::Place` as a place).
//!
//! Borrowed walks are preorder through [`Node`]; mutable walks descend through [`MutVisitor`] and
//! `walk_*_mut` so passes can run before or after child visits. Neither walk uses wildcard arms,
//! so adding a new LIR node kind fails to compile until both walks place it.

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

    pub(crate) fn indices_mut(&mut self, f: &mut impl FnMut(&mut Expr)) {
        match self {
            Self::Local(_) => {}
            Self::Field(base, _) => base.indices_mut(f),
            Self::Index(base, index) => {
                base.indices_mut(f);
                f(index);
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

/// Mutable LIR traversal whose default methods descend through [`walk_block_mut`],
/// [`walk_stmt_mut`], [`walk_place_mut`] and [`walk_expr_mut`] in the module's canonical child
/// order.
pub(crate) trait MutVisitor: Sized {
    fn visit_block(&mut self, b: &mut Block) {
        walk_block_mut(self, b);
    }

    fn visit_stmt(&mut self, s: &mut Stmt) {
        walk_stmt_mut(self, s);
    }

    fn visit_place(&mut self, p: &mut Place) {
        walk_place_mut(self, p);
    }

    fn visit_expr(&mut self, e: &mut Expr) {
        walk_expr_mut(self, e);
    }
}

pub(crate) fn walk_block_mut<V: MutVisitor>(v: &mut V, b: &mut Block) {
    for s in &mut b.stmts {
        v.visit_stmt(s);
    }
}

pub(crate) fn walk_place_mut<V: MutVisitor>(v: &mut V, p: &mut Place) {
    p.indices_mut(&mut |index| v.visit_expr(index));
}

pub(crate) fn walk_stmt_mut<V: MutVisitor>(v: &mut V, s: &mut Stmt) {
    match s {
        Stmt::Let { init: e, .. }
        | Stmt::Expr(e)
        | Stmt::Return(Some(e))
        | Stmt::Exit { value: Some(e), .. } => v.visit_expr(e),
        Stmt::LetRef { place, .. } => v.visit_place(place),
        Stmt::Assign { place, value } => {
            v.visit_place(place);
            v.visit_expr(value);
        }
        Stmt::If { cond, then, els } => {
            v.visit_expr(cond);
            v.visit_block(then);
            if let Some(other) = els {
                v.visit_block(other);
            }
        }
        Stmt::While { cond, body } => {
            v.visit_expr(cond);
            v.visit_block(body);
        }
        Stmt::Loop { body } | Stmt::Labeled { body, .. } | Stmt::Block(body) => {
            v.visit_block(body);
        }
        Stmt::Switch { scrutinee, arms } => {
            v.visit_expr(scrutinee);
            for arm in arms {
                v.visit_block(&mut arm.body);
            }
        }
        Stmt::Break | Stmt::Continue | Stmt::Return(None) | Stmt::Exit { value: None, .. } => {}
    }
}

pub(crate) fn walk_expr_mut<V: MutVisitor>(v: &mut V, e: &mut Expr) {
    match &mut e.kind {
        ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Const(_) => {}
        ExprKind::Block { body, .. } => v.visit_block(body),
        ExprKind::Unary(_, x) | ExprKind::Cast(x) | ExprKind::Field(x, _) | ExprKind::Fill(x) => {
            v.visit_expr(x)
        }
        ExprKind::Binary(_, a, b) | ExprKind::Index(a, b) => {
            v.visit_expr(a);
            v.visit_expr(b);
        }
        ExprKind::Select(c, a, b) => {
            v.visit_expr(c);
            v.visit_expr(a);
            v.visit_expr(b);
        }
        ExprKind::Intrinsic(_, xs)
        | ExprKind::Array(xs)
        | ExprKind::Tuple(xs)
        | ExprKind::Host(_, xs)
        | ExprKind::Arena(_, xs) => {
            for x in xs {
                v.visit_expr(x);
            }
        }
        ExprKind::Sink(s) => {
            for x in s.operands_mut() {
                v.visit_expr(x);
            }
        }
        ExprKind::Call { args, .. } => {
            for arg in args {
                match arg {
                    Arg::Value(x) => v.visit_expr(x),
                    Arg::Place(p) => v.visit_place(p),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::{
        ArenaFn, Arm, BinOp, HostFn, Int, Intrinsic, Label, Local, SinkCall, Ty, UnOp,
    };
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

    fn expr(kind: ExprKind) -> Expr {
        Expr {
            kind,
            ty: Ty::Int(Int::U32),
        }
    }

    fn block(stmts: Vec<Stmt>) -> Block {
        Block { stmts }
    }

    fn nested_place(a: Expr, b: Expr) -> Place {
        Place::Index(
            Box::new(Place::Field(
                Box::new(Place::Index(Box::new(Place::Local(Local(0))), Box::new(a))),
                0,
            )),
            Box::new(b),
        )
    }

    fn all_variant_exprs(next: &mut impl FnMut() -> Expr) -> Vec<Expr> {
        vec![
            expr(ExprKind::Unary(UnOp::Neg, Box::new(next()))),
            expr(ExprKind::Cast(Box::new(next()))),
            expr(ExprKind::Field(Box::new(next()), 0)),
            expr(ExprKind::Fill(Box::new(next()))),
            expr(ExprKind::Binary(
                BinOp::Add,
                Box::new(next()),
                Box::new(next()),
            )),
            expr(ExprKind::Index(Box::new(next()), Box::new(next()))),
            expr(ExprKind::Select(
                Box::new(next()),
                Box::new(next()),
                Box::new(next()),
            )),
            expr(ExprKind::Intrinsic(Intrinsic::Min, vec![next(), next()])),
            expr(ExprKind::Array(vec![next(), next()])),
            expr(ExprKind::Tuple(vec![next(), next()])),
            expr(ExprKind::Host(HostFn::RegGet, vec![next(), next()])),
            expr(ExprKind::Arena(ArenaFn::Eq, vec![next(), next()])),
            expr(ExprKind::Sink(SinkCall::Emit(Box::new(next())))),
            expr(ExprKind::Call {
                func: "f".into(),
                args: vec![
                    Arg::Value(next()),
                    Arg::Place(nested_place(next(), next())),
                    Arg::Value(next()),
                ],
                sink: false,
            }),
            expr(ExprKind::Block {
                label: Label(2),
                body: block(vec![Stmt::Exit {
                    label: Label(2),
                    value: Some(next()),
                }]),
            }),
        ]
    }

    /// Constructs a block exercising every `Stmt`, `ExprKind`, `Place` and `Arg` variant with
    /// strictly ascending integer literals (`1..=N`) in the canonical operand visit order.
    fn all_variants_block() -> (Block, i128) {
        let mut n = 0i128;
        let mut next = || {
            n += 1;
            literal(n)
        };
        let mut stmts = vec![
            Stmt::Let {
                local: Local(1),
                init: next(),
            },
            Stmt::LetRef {
                local: Local(2),
                place: nested_place(next(), next()),
                mutable: false,
            },
            Stmt::Assign {
                place: nested_place(next(), next()),
                value: next(),
            },
            Stmt::If {
                cond: next(),
                then: block(vec![Stmt::Expr(next())]),
                els: Some(block(vec![Stmt::Expr(next())])),
            },
            Stmt::While {
                cond: next(),
                body: block(vec![Stmt::Expr(next()), Stmt::Continue, Stmt::Break]),
            },
            Stmt::Loop {
                body: block(vec![Stmt::Expr(next())]),
            },
            Stmt::Labeled {
                label: Label(1),
                body: block(vec![Stmt::Exit {
                    label: Label(1),
                    value: Some(next()),
                }]),
            },
            Stmt::Block(block(vec![
                Stmt::Exit {
                    label: Label(1),
                    value: None,
                },
                Stmt::Expr(next()),
            ])),
            Stmt::Switch {
                scrutinee: next(),
                arms: vec![
                    Arm {
                        cases: vec![0],
                        default: false,
                        body: block(vec![Stmt::Expr(next())]),
                    },
                    Arm {
                        cases: vec![],
                        default: true,
                        body: block(vec![Stmt::Expr(next())]),
                    },
                ],
            },
        ];
        stmts.extend(all_variant_exprs(&mut next).into_iter().map(Stmt::Expr));
        stmts.push(Stmt::Return(Some(next())));
        stmts.push(Stmt::Return(None));
        (block(stmts), n)
    }

    #[test]
    fn borrowed_and_mutable_walks_visit_every_operand_and_place_in_the_same_order() {
        #[derive(Default)]
        struct RecordMut {
            events: Vec<String>,
        }

        impl MutVisitor for RecordMut {
            fn visit_place(&mut self, p: &mut Place) {
                self.events.push(format!("place:{}", p.root().0));
                walk_place_mut(self, p);
            }

            fn visit_expr(&mut self, e: &mut Expr) {
                if let ExprKind::Int(v) = e.kind {
                    self.events.push(format!("int:{v}"));
                    e.kind = ExprKind::Int(v * 10);
                }
                walk_expr_mut(self, e);
            }
        }

        let (mut root, count) = all_variants_block();
        let mut borrowed_events = Vec::new();
        Node::Block(&root).visit(Walk::All, |node| match node {
            Node::Place(p, _) => borrowed_events.push(format!("place:{}", p.root().0)),
            Node::Expr(Expr {
                kind: ExprKind::Int(v),
                ..
            }) => borrowed_events.push(format!("int:{v}")),
            Node::Block(_) | Node::Stmt(_) | Node::Expr(_) => {}
        });

        let mut mutable = RecordMut::default();
        mutable.visit_block(&mut root);

        assert_eq!(borrowed_events, mutable.events);
        let ints: Vec<i128> = borrowed_events
            .iter()
            .filter_map(|e| e.strip_prefix("int:")?.parse().ok())
            .collect();
        let expected: Vec<i128> = (1..=count).collect();
        assert_eq!(ints, expected);
        // places appear once per outermost place: LetRef, Assign, Call Arg::Place
        assert_eq!(
            borrowed_events
                .iter()
                .filter(|e| e.starts_with("place:"))
                .count(),
            3
        );

        let mut rewritten = Vec::new();
        Walk::All.expressions(&root, |e| {
            if let ExprKind::Int(v) = e.kind {
                rewritten.push(v);
            }
        });
        let expected_rewritten: Vec<i128> = (1..=count).map(|v| v * 10).collect();
        assert_eq!(rewritten, expected_rewritten);
    }
}
