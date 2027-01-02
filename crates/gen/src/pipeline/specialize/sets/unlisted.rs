//! Values of sets of functions, records and tuples with a part no one can list. TLC asks the
//! parts in order whether they are empty, so an empty one makes the whole finite

use warpspec_sema::hir::{BuiltinId as B, Expr, ExprId, ExprKind, Literal};

use super::super::env::Env;
use super::super::{R, Spec, St, static_bool, unsupported};
use super::SetVal;
use crate::pipeline::analysis::{LazyForm, SetClass, unwrap_set};
use crate::pipeline::core_ir::{CoreBinOp, CoreVal};

pub(in crate::pipeline::specialize) const INFINITE: &str = "an infinite set as a value";

/// What TLC says of a set with a part it cannot list
pub(in crate::pipeline::specialize) const UNLISTED: &str =
    "Attempted to enumerate a set that is not enumerable";

/// A set TLC builds and cannot list, or a tuple with one, which no compiled value holds
#[derive(Clone, Copy, Debug, Default)]
pub(in crate::pipeline::specialize) struct Unheld {
    /// Whether it is one of TLC's `Enumerable` sets, which fail only when they are listed
    pub enumerable: bool,
    /// Whether TLC can print it
    pub prints: bool,
    /// Whether it is known to be infinite
    pub infinite: bool,
    /// Whether it is a tuple
    pub function: bool,
}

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

    /// What `e` denotes, where that is a set TLC builds and cannot list or a tuple with one
    pub(in crate::pipeline::specialize) fn unheld(
        &self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> Option<Unheld> {
        let (e, env) = &unwrap_set(self.input, self.form_scope(st), &self.facts.effects, e, env)?;
        if let ExprKind::Tuple(xs) = &e.kind {
            let parts = xs.iter().filter_map(|x| self.unheld(x, env, st));
            return parts
                .reduce(|a, b| Unheld {
                    prints: a.prints && b.prints,
                    ..a
                })
                .map(|part| Unheld {
                    prints: part.prints,
                    function: true,
                    ..Unheld::default()
                });
        }
        let ExprKind::Builtin(b, args) = &e.kind else {
            return None;
        };
        match (b, args.as_slice()) {
            (B::Nat | B::IntSet | B::Strings, []) => Some(Unheld {
                prints: true,
                infinite: true,
                ..Unheld::default()
            }),
            (B::Seq, [base]) => Some(Unheld {
                prints: self.unheld(base, env, st).is_none_or(|s| s.prints),
                ..Unheld::default()
            }),
            // one with no enumeration beside it is what TLC gives for an empty set
            (B::Union, [a, b]) => {
                let (left, right) = (self.unheld_set(a, env, st), self.unheld_set(b, env, st));
                let (one, other) = match (left, right) {
                    (Some(l), Some(r)) => {
                        return Some(Unheld {
                            enumerable: true,
                            prints: l.prints && r.prints,
                            infinite: l.infinite || r.infinite,
                            function: false,
                        });
                    }
                    (Some(one), None) => (one, b),
                    (None, Some(one)) => (one, a),
                    (None, None) => return None,
                };
                let some = self.written_members(other, env, st)?;
                Some(Unheld {
                    enumerable: some || one.enumerable,
                    ..one
                })
            }
            (B::BigUnion, [sets]) => {
                let (sets, env) = &unwrap_set(
                    self.input,
                    self.form_scope(st),
                    &self.facts.effects,
                    sets,
                    env,
                )?;
                let ExprKind::SetEnum(xs) = &sets.kind else {
                    return None;
                };
                let [only] = xs.as_slice() else {
                    return None;
                };
                let only = self.unheld_set(only, env, st)?;
                Some(Unheld {
                    enumerable: true,
                    infinite: only.infinite,
                    ..Unheld::default()
                })
            }
            _ => None,
        }
    }

    fn unheld_set(&self, e: &'a Expr, env: &Env<'a>, st: &St) -> Option<Unheld> {
        self.unheld(e, env, st).filter(|set| !set.function)
    }

    /// Evaluates the parts of `e`, for which [`Self::unheld`] holds, as TLC does to build it
    pub(in crate::pipeline::specialize) fn unheld_parts(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St,
    ) -> R<()> {
        let Some((tuple, at)) = self.unwrap_set_tracked(st, e, env) else {
            return unsupported(INFINITE);
        };
        let ExprKind::Tuple(xs) = &tuple.kind else {
            return self.set_val(e, env, st).map(drop);
        };
        for x in xs {
            if self.unheld(x, &at, st).is_some() {
                self.unheld_parts(x, &at, st)?;
            } else {
                self.value(x, &at, st)?;
            }
        }
        Ok(())
    }

    /// Whether the set `e` has a member, where its syntax tells
    fn written_members(&self, e: &'a Expr, env: &Env<'a>, st: &St) -> Option<bool> {
        let (e, _) = unwrap_set(self.input, self.form_scope(st), &self.facts.effects, e, env)?;
        if let ExprKind::SetEnum(xs) = &e.kind {
            return Some(!xs.is_empty());
        }
        let ExprKind::Builtin(B::Range, args) = &e.kind else {
            return None;
        };
        let [lo, hi] = args.as_slice() else {
            return None;
        };
        match (&lo.kind, &hi.kind) {
            (ExprKind::Lit(Literal::Int(lo)), ExprKind::Lit(Literal::Int(hi))) => Some(lo <= hi),
            _ => None,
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
