//! Which comparisons an error of TLC's may end
//!
//! TLC compares two sets it has not listed part by part, in an order their values do not show,
//! and stops at the first two parts of different kinds, where the values alone only differ. So
//! values that may hold such a set are compared only where every part of one is of the other's
//! kind, which no comparison of TLC's fails on, or where the run proves that of the values it
//! has

use std::collections::BTreeMap;

use warpspec_sema::hir::{Expr, ExprId};

use super::builtin::holds_set;
use super::env::Env;
use super::value::{comparable, contains_model, mixed};
use super::{CoreVal, R, Spec, St, sorts};
use crate::pipeline::types::Sort;

/// The fields of a record sort by name
type Row = BTreeMap<String, Sort>;

/// Whether every value of `a` and every value of `b` are of one kind at every part. A set of
/// no members is of the kind of any set
fn alike(a: &Sort, b: &Sort) -> bool {
    match (a, b) {
        (Sort::Bottom, x) | (x, Sort::Bottom) => uniform(x),
        (Sort::Set(x), Sort::Set(y)) | (Sort::Seq(x), Sort::Seq(y)) => alike(x, y),
        (Sort::Tuple(xs), Sort::Seq(y)) | (Sort::Seq(y), Sort::Tuple(xs)) => {
            xs.iter().all(|x| alike(x, y))
        }
        (Sort::Tuple(xs), Sort::Tuple(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| alike(x, y))
        }
        // TLC compares equal-length records by field name and value in lockstep, stopping at the
        // first field whose name matches with incompatible value kinds
        (Sort::Record(_) | Sort::Variants(_), Sort::Record(_) | Sort::Variants(_)) => {
            let (xs, ys) = (sorts::rows(a), sorts::rows(b));
            let same_names =
                |x: &Row, y: &Row| x.values().zip(y.values()).all(|(x, y)| alike(x, y));
            let compatible = |x: &Row, y: &Row| {
                x.len() != y.len() || x.iter().all(|(k, v)| y.get(k).is_none_or(|w| alike(v, w)))
            };
            xs.iter().chain(ys).all(|x| same_names(x, x))
                && xs.iter().all(|x| ys.iter().all(|y| compatible(x, y)))
        }
        (Sort::Function { dom: d, range: r }, Sort::Function { dom: e, range: s }) => {
            alike(d, e) && alike(r, s)
        }
        (Sort::Symbol, Sort::Symbol | Sort::Model | Sort::Str)
        | (Sort::Model | Sort::Str, Sort::Symbol) => true,
        (Sort::Bool, Sort::Bool)
        | (Sort::Int, Sort::Int)
        | (Sort::Str, Sort::Str)
        | (Sort::Model, Sort::Model) => true,
        _ => false,
    }
}

/// Whether the values of `a` and `b` are told apart, or refused, before TLC compares a part of
/// either: one has no parts, one is a set and the other is none, or one is the empty sequence,
/// whose length comes first
fn partless(a: &Sort, b: &Sort) -> bool {
    let bare = |s: &Sort| match s {
        Sort::Bool | Sort::Int | Sort::Str | Sort::Symbol | Sort::Model => true,
        Sort::Seq(x) => **x == Sort::Bottom,
        Sort::Tuple(xs) => xs.is_empty(),
        Sort::Set(_)
        | Sort::Record(_)
        | Sort::Variants(_)
        | Sort::Function { .. }
        | Sort::Dynamic
        | Sort::Bottom => false,
    };
    let set = |s: &Sort| matches!(s, Sort::Set(_));
    let known = |s: &Sort| !matches!(s, Sort::Dynamic | Sort::Bottom);
    bare(a) || bare(b) || known(a) && known(b) && set(a) != set(b)
}

/// Whether the values of `s` are all of one kind
fn uniform(s: &Sort) -> bool {
    matches!(s, Sort::Bottom) || alike(s, s)
}

impl<'a> Spec<'a> {
    /// Whether TLC may hold a set it has not listed in the value `v` of `e`
    pub(super) fn may_be_unlisted(
        &self,
        st: &St<'a>,
        e: &'a Expr,
        env: &Env<'a>,
        v: &CoreVal,
    ) -> bool {
        holds_set(&sorts::of(v)) && !self.computed_val(st, e, env, v)
    }

    /// Declines a comparison of values of `a` with values of `b` that TLC may end with an
    /// error the values do not show, where it may hold a set in one `unlisted`
    pub(super) fn compared(
        &self,
        a: &Sort,
        b: &Sort,
        id: Option<ExprId>,
        unlisted: impl FnOnce(&Self) -> bool,
    ) -> R<()> {
        if (!holds_set(a) && !holds_set(b)) || self.settles(a, b) || !unlisted(self) {
            return Ok(());
        }
        mixed(
            id,
            "a comparison with a set TLC may compare by parts of several kinds".into(),
        )
    }

    /// Whether the run's arena compares a value of `a` with one of `b`. It answers only where
    /// every part of one compares with every part of the other in any order, and otherwise
    /// stops the run
    fn proven_by_run(&self, a: &Sort, b: &Sort) -> bool {
        self.has_arena() && !comparable(a, b, self.types)
    }

    /// Whether no comparison of a value of `a` with one of `b` fails, however TLC holds them
    pub(super) fn settles(&self, a: &Sort, b: &Sort) -> bool {
        self.proven_by_run(a, b)
            || partless(a, b)
            || alike(a, b) && !(self.types.clash() && (contains_model(a) || contains_model(b)))
    }

    /// Declines the membership of `x` in a set TLC may not have listed, which refuses a member
    /// of another kind than its own
    pub(super) fn tested(&self, x: &CoreVal, set: &CoreVal, id: Option<ExprId>) -> R<()> {
        let (x, member) = (sorts::of(x), sorts::elem(&sorts::of(set)));
        // members of several kinds are tested in an order the set does not show
        let told = match member {
            Sort::Bottom => x == Sort::Bottom,
            Sort::Dynamic => false,
            _ => true,
        };
        if self.proven_by_run(&x, &member) || told && self.settles(&x, &member) {
            return Ok(());
        }
        mixed(
            id,
            "a member of another kind than those of a set TLC may not have listed".into(),
        )
    }

    /// [`Self::compared`] for the members `vs` of one set, the values of `xs`
    pub(super) fn members_compared(
        &self,
        st: &St<'a>,
        xs: &'a [Expr],
        vs: &[CoreVal],
        env: &Env<'a>,
        id: Option<ExprId>,
    ) -> R<()> {
        let unlisted = |s: &Self| {
            xs.iter()
                .zip(vs)
                .any(|(x, v)| s.may_be_unlisted(st, x, env, v))
        };
        let mut sorts: Vec<Sort> = Vec::new();
        for s in vs.iter().map(sorts::of) {
            if !sorts.contains(&s) {
                sorts.push(s);
            }
        }
        let doubt = (sorts.iter().enumerate())
            .flat_map(|(i, a)| sorts[..i].iter().map(move |b| (b, a)))
            .find(|(a, b)| !self.settles(a, b));
        match doubt {
            Some((a, b)) => self.compared(a, b, id, unlisted),
            None => Ok(()),
        }
    }
}
