//! Values of sets of functions, records and tuples with a part no one can list. TLC asks the
//! parts in order whether they are empty, so an empty one makes the whole finite

use warpspec_sema::hir::{Expr, ExprId, ExprKind};

use super::super::env::Env;
use super::super::{R, Spec, St, static_bool, unsupported};
use super::SetVal;
use crate::pipeline::analysis::{LazyForm, SetClass};
use crate::pipeline::core_ir::{CoreBinOp, CoreVal};

const INFINITE: &str = "an infinite set as a value";

impl<'a> Spec<'a> {
    /// Whether `e` is a set of functions, records or tuples with an infinite part
    pub(in crate::pipeline::specialize) fn has_infinite_part(
        &self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> bool {
        let infinite = |x: &'a Expr| {
            self.form(st, x, env) == SetClass::Lazy(LazyForm::Infinite)
                || self.has_infinite_part(x, env, st)
        };
        if let ExprKind::FuncSet(d, r) = &e.kind {
            infinite(d) || infinite(r)
        } else if let ExprKind::RecordSet(fs) = &e.kind {
            fs.iter().any(|(_, x)| infinite(x))
        } else if let ExprKind::Product(xs) = &e.kind {
            xs.iter().any(infinite)
        } else {
            false
        }
    }

    /// The members of `e`, for which [`Self::has_infinite_part`] holds, where an empty part
    /// leaves it finite
    pub(in crate::pipeline::specialize) fn beside_infinite(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<CoreVal> {
        let id = Some(e.id());
        let mut set = self.set_val(e, env, st)?;
        while let SetVal::Doubtful(inner) | SetVal::Sourced(inner) = set {
            set = *inner;
        }
        let none = CoreVal::Static(self.op(self.tree.set(Vec::new()), id)?);
        let SetVal::FuncSet(domain, range) = &set else {
            let empty = self.holds_nothing(&set, id)?;
            return self.cond(empty, |_| Ok(none), |_| unsupported(INFINITE));
        };
        let no_key = self.holds_nothing(domain, id)?;
        let function = self.op(self.tree.seq(Vec::new()), id)?;
        let only = CoreVal::Static(self.op(self.tree.set(vec![function]), id)?);
        self.cond(
            no_key,
            |_| Ok(only),
            |s| {
                let empty = s.holds_nothing(range, id)?;
                s.cond(empty, |_| Ok(none), |_| unsupported(INFINITE))
            },
        )
    }

    /// Whether `set` has no member, asked of its parts in TLC's order up to the first that
    /// tells
    fn holds_nothing(&mut self, set: &SetVal<'a>, id: Option<ExprId>) -> R<CoreVal> {
        match set {
            SetVal::Nat | SetVal::Int | SetVal::Strings | SetVal::Sequences(_) => {
                Ok(self.bool(false))
            }
            SetVal::Value(v) => {
                let v = self.enumerable(v.clone(), id)?;
                self.is_empty_set(&v, id)
            }
            SetVal::Listed(xs) => Ok(self.bool(xs.is_empty())),
            SetVal::Interval(lo, hi) => self.compare(CoreBinOp::Gt, lo.clone(), hi.clone(), id),
            SetVal::Doubtful(inner) | SetVal::Sourced(inner) => self.holds_nothing(inner, id),
            SetVal::FuncSet(domain, range) => {
                let no_key = self.holds_nothing(domain, id)?;
                self.cond(
                    no_key,
                    |s| Ok(s.bool(false)),
                    |s| s.holds_nothing(range, id),
                )
            }
            SetVal::RecordSet(fields) => {
                let sets: Vec<_> = fields.iter().map(|(_, set)| set).collect();
                self.some_empty(&sets, id)
            }
            SetVal::Product(sets) => self.some_empty(&sets.iter().collect::<Vec<_>>(), id),
            SetVal::Opaque
            | SetVal::Any
            | SetVal::Subset(_)
            | SetVal::Union(_)
            | SetVal::Intersect(..)
            | SetVal::Difference(..)
            | SetVal::Filter { .. } => unsupported("whether a set TLC holds lazily is empty"),
        }
    }

    fn some_empty(&mut self, sets: &[&SetVal<'a>], id: Option<ExprId>) -> R<CoreVal> {
        let Some((first, rest)) = sets.split_first() else {
            return Ok(self.bool(false));
        };
        let empty = self.holds_nothing(first, id)?;
        match static_bool(&empty) {
            Some(true) => Ok(empty),
            Some(false) => self.some_empty(rest, id),
            None => self.short(false, empty, |s| s.some_empty(rest, id)),
        }
    }
}
