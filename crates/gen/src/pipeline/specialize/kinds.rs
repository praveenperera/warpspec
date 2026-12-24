//! Which comparisons an error of TLC's may end
//!
//! TLC compares two sets it has not listed part by part, in an order their values do not show,
//! and stops at the first two parts of different kinds, where the values alone only differ. So
//! values that may hold such a set are compared only where every part of one is of the other's
//! kind, which no comparison of TLC's fails on

use warpspec_sema::hir::{Expr, ExprId};

use super::builtin::holds_set;
use super::env::Env;
use super::value::{contains_model, mixed};
use super::{CoreVal, R, Spec, sorts};
use crate::pipeline::types::Sort;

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
        (Sort::Record(xs), Sort::Record(ys)) => {
            xs.keys().eq(ys.keys()) && xs.values().zip(ys.values()).all(|(x, y)| alike(x, y))
        }
        (Sort::Function { dom: d, range: r }, Sort::Function { dom: e, range: s }) => {
            alike(d, e) && alike(r, s)
        }
        (Sort::Bool, Sort::Bool)
        | (Sort::Int, Sort::Int)
        | (Sort::Str, Sort::Str)
        | (Sort::Model, Sort::Model) => true,
        _ => false,
    }
}

/// Whether the values of `s` are all of one kind
fn uniform(s: &Sort) -> bool {
    matches!(s, Sort::Bottom) || alike(s, s)
}

impl<'a> Spec<'a> {
    /// Whether TLC may hold a set it has not listed in the value `v` of `e`
    pub(super) fn may_be_unlisted(&self, e: &'a Expr, env: &Env<'a>, v: &CoreVal) -> bool {
        holds_set(&sorts::of(v)) && !self.computed(e, env)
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

    /// Whether no comparison of a value of `a` with one of `b` fails, however TLC holds them
    fn settles(&self, a: &Sort, b: &Sort) -> bool {
        alike(a, b) && !(self.typed_models && (contains_model(a) || contains_model(b)))
    }

    /// Declines the membership of `x` in a set TLC may not have listed, which refuses a member
    /// of another kind than its own
    pub(super) fn tested(&self, x: &CoreVal, set: &CoreVal, id: Option<ExprId>) -> R<()> {
        let (x, member) = (sorts::of(x), sorts::elem(&sorts::of(set)));
        if (member != Sort::Bottom || x == Sort::Bottom) && self.settles(&x, &member) {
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
        xs: &'a [Expr],
        vs: &[CoreVal],
        env: &Env<'a>,
        id: Option<ExprId>,
    ) -> R<()> {
        let unlisted = |s: &Self| xs.iter().zip(vs).any(|(x, v)| s.may_be_unlisted(x, env, v));
        let ss: Vec<Sort> = vs.iter().map(sorts::of).collect();
        let Some((first, rest)) = ss.split_first() else {
            return Ok(());
        };
        match rest.iter().find(|s| !self.settles(first, s)) {
            Some(other) => self.compared(first, other, id, unlisted),
            None => Ok(()),
        }
    }
}
