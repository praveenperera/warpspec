//! Which definitions an evaluation can use, and whether the values kept for them can still change

use warpspec_sema::hir::{Expr, ExprKind, OpId};
use warpspec_tlc_value::order;

use crate::eval::{Fold, Machine, RootEntry};
use crate::load::{Program, PropPart};
use crate::value::{Lazy, Value};

/// The expressions the search evaluates, those of the properties included
pub(crate) fn searched_exprs<'p>(m: &Machine<'p>) -> impl Iterator<Item = &'p Expr> {
    m.checked_exprs()
        .chain(m.prog.prop_parts.iter().map(PropPart::expr))
}

/// Definitions by id
#[derive(Clone, Debug)]
pub(crate) struct Reached(Vec<bool>);

impl Reached {
    /// The definitions evaluating `roots` can use
    pub(crate) fn from<'p>(prog: &Program, roots: impl IntoIterator<Item = &'p Expr>) -> Self {
        fn visit(e: &Expr, reached: &mut [bool], found: &mut Vec<OpId>) {
            if let ExprKind::Call(id, _) | ExprKind::OpRef(id) = &e.kind
                && !std::mem::replace(&mut reached[id.index()], true)
            {
                found.push(*id);
            }
            e.each_child(&mut |c| visit(c, reached, found));
        }
        let ops = &prog.hir.ops;
        let mut reached = vec![false; ops.len()];
        let mut found = Vec::new();
        for e in roots {
            visit(e, &mut reached, &mut found);
        }
        while let Some(id) = found.pop() {
            visit(&ops[id].body, &mut reached, &mut found);
            // the entries of a recursive function read the domain its owner keeps
            if let Some(owner) = ops.saved_domain_owner(id)
                && !std::mem::replace(&mut reached[owner.index()], true)
            {
                found.push(owner);
            }
        }
        Self(reached)
    }

    /// The definitions the search can use
    pub(crate) fn by_search(m: &Machine<'_>) -> Self {
        Self::from(m.prog, searched_exprs(m))
    }

    pub(crate) fn holds(&self, op: usize) -> bool {
        self.0[op]
    }

    /// Whether every constant startup evaluated for these definitions has the order TLC keeps it
    /// in for good. A lazy one is made from settled parts, which each machine lists alike
    pub(crate) fn settled(&self, prog: &Program) -> bool {
        let settled = |v: &Value| order::stamp(v).pending() == 0;
        prog.consts.iter().all(settled)
            && prog.caches.iter().enumerate().all(|(i, op)| {
                !self.holds(i)
                    || op.memo.borrow().value().is_none_or(settled)
                        && match &*op.root.borrow() {
                            RootEntry::Value(v) => settled(v),
                            RootEntry::Definition | RootEntry::Function | RootEntry::Withheld => {
                                true
                            }
                        }
            })
    }

    /// Whether no later evaluation of these definitions can compute, list or sort a constant they
    /// share, so each evaluation in one state gives what the last one there gave
    pub(crate) fn fixed(&self, prog: &Program) -> bool {
        prog.consts.iter().all(is_fixed)
            && prog.caches.iter().enumerate().all(|(i, op)| {
                let startup = prog.hir.ops.as_slice()[i].startup;
                !self.holds(i)
                    || match &*op.memo.borrow() {
                        Fold::Pending => !startup.keeps_value(),
                        Fold::Folded(v) => is_fixed(v),
                        Fold::Unfolded => true,
                        Fold::Withheld => false,
                    } && match &*op.rec_dom.borrow() {
                        Fold::Pending => !startup.keeps_domain(),
                        Fold::Folded(sets) => sets.iter().all(is_fixed),
                        Fold::Unfolded => true,
                        Fold::Withheld => false,
                    }
            })
    }
}

/// Whether no evaluation can change what TLC holds of `v`
fn is_fixed(v: &Value) -> bool {
    if let Value::Lazy(l) = v
        && matches!(
            **l,
            Lazy::Interval(..) | Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Any
        )
    {
        return true;
    }
    let stamp = order::stamp(v);
    stamp.pending() == 0 && !stamp.holds_lazy()
}
