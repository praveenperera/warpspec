//! The one walk over a node's direct subexpressions, with the frames and repetition each is under

use super::{Expr, ExprKind, PathEl};
use std::sync::Arc;

/// Extra local frames around a child, and whether the parent can evaluate it repeatedly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ChildScope {
    Once(u32),
    Repeated(u32),
}

impl ChildScope {
    pub(crate) fn frames(self) -> u32 {
        match self {
            Self::Once(n) | Self::Repeated(n) => n,
        }
    }
}

// Keep evaluation order and binder depth in one exhaustive match. Only the
// borrow and access to a potentially shared lambda differ between walks.
macro_rules! visit_children {
    ($kind:expr, $visit:ident, $lambda:expr $(, $mut:ident)?) => {{
        use ChildScope::{Once, Repeated};
        use ExprKind::*;
        match $kind {
            Lit(_) | Const(_) | EvalError(_) | Unsupported(_) | Local(_) | Var(_)
            | Primed(_) | OpRef(_) => {}
            Lambda(l) => {
                if let Some(l) = ($lambda)(l) {
                    $visit(& $($mut)? l.body, Repeated(1));
                }
            }
            Fresh(v) => $visit(& $($mut)? v.sub, Once(0)),
            Prime(x) | Label(x) | Not(x) | Field(x, _) | Unchanged(x) => $visit(x, Once(0)),
            Enabled(x) => $visit(x, Repeated(0)),
            Call(_, xs) | CallLocal(_, xs) | Builtin(_, xs) | And(xs) | Or(xs)
            | SetEnum(xs) | Tuple(xs) | Product(xs) => {
                for x in xs {
                    $visit(x, Once(0));
                }
            }
            Temporal(_, xs) => {
                for x in xs {
                    $visit(x, Repeated(0));
                }
            }
            Implies(a, b) | Equiv(a, b) | Eq(a, b) | Neq(a, b) | In(a, b)
            | NotIn(a, b) | FuncSet(a, b) => {
                $visit(a, Once(0));
                $visit(b, Once(0));
            }
            SquareAct(a, b) | AngleAct(a, b) | Compose(a, b) => {
                $visit(a, Repeated(0));
                $visit(b, Repeated(0));
            }
            If(c, a, b) => {
                $visit(c, Once(0));
                $visit(a, Once(0));
                $visit(b, Once(0));
            }
            Case(arms, other) => {
                for (p, e) in arms {
                    $visit(p, Once(0));
                    $visit(e, Once(0));
                }
                if let Some(o) = other {
                    $visit(o, Once(0));
                }
            }
            Let(g, body) => {
                for d in & $($mut)? g.defs {
                    $visit(& $($mut)? d.body, Repeated(1 + u32::from(!d.params.is_empty())));
                }
                $visit(body, Once(1));
            }
            Quant(_, bs, body) | FuncCons(bs, body) | SetMap(body, bs) => {
                // Domains see the outer scope. Later domains can be read again.
                let frames = bs.len() as u32;
                for (i, b) in bs.into_iter().enumerate() {
                    $visit(& $($mut)? b.set, if i == 0 { Once(0) } else { Repeated(0) });
                }
                $visit(body, Repeated(frames));
            }
            Choose(b, body) | SetFilter(b, body) => {
                $visit(& $($mut)? b.set, Once(0));
                $visit(body, Repeated(1));
            }
            Record(fs) | RecordSet(fs) => {
                for (_, e) in fs {
                    $visit(e, Once(0));
                }
            }
            Except(g, updates) => {
                $visit(g, Once(0));
                for (path, e) in updates {
                    for el in path {
                        if let PathEl::Idx(indices) = el {
                            for i in indices {
                                $visit(i, Once(0));
                            }
                        }
                    }
                    $visit(e, Once(1));
                }
            }
            App(g, args) => {
                $visit(g, Once(0));
                for arg in args {
                    $visit(arg, Once(0));
                }
            }
        }
    }};
}

impl ExprKind {
    pub(crate) fn scoped_children<'a>(&'a self, mut visit: impl FnMut(&'a Expr, ChildScope)) {
        visit_children!(self, visit, Some);
    }

    /// Calls `f` on each direct subexpression
    pub fn each_child<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        self.scoped_children(|child, _| f(child));
    }

    /// Calls `f` on each direct subexpression mutably. Shared lambda bodies stay untouched.
    pub fn each_child_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        let mut visit = |child: &mut Expr, _| f(child);
        visit_children!(self, visit, Arc::get_mut, mut);
    }
}
