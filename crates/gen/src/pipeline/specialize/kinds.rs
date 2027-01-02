//! Which comparisons an error of TLC's may end
//!
//! TLC compares two sets it has not listed part by part, in an order their values do not show,
//! and stops at the first two parts of different kinds, where the values alone only differ. So
//! values that may hold such a set are compared only where every part of one is of the other's
//! kind, which no comparison of TLC's fails on, or where the run proves that of the values it
//! has

use std::collections::BTreeMap;

use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind};
use warpspec_value::canon::Node;

use super::builtin::holds_set;
use super::env::Env;
use super::value::{comparable, contains_model, disjoint_value_class, mixed};
use super::{CoreVal, R, Spec, St, sorts};
use crate::pipeline::analysis::FuncKind;
use crate::pipeline::types::{DeclineReason, Sort};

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

/// Whether any empty function in a value of `s`, a function TLC holds as `kind`, converts to the
/// empty record: one on an interval does not, and an equality with a record fails on it
pub(super) fn one_empty(s: &Sort, kind: FuncKind) -> bool {
    let inner = |s: &Sort| one_empty(s, FuncKind::Unknown);
    let converts = || kind.converts_empty_to_record() == Some(true);
    match s {
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Symbol | Sort::Model => true,
        Sort::Set(x) => inner(x),
        Sort::Tuple(xs) => (!xs.is_empty() || converts()) && xs.iter().all(inner),
        Sort::Seq(x) => converts() && inner(x),
        Sort::Function { dom, range } => converts() && inner(dom) && inner(range),
        Sort::Record(fs) => fs.values().all(inner),
        Sort::Variants(rows) => rows.iter().all(|fs| fs.values().all(inner)),
        Sort::Dynamic => false,
    }
}

/// Whether a value of `s` holds a set or a function of no members, whose kind it does not show
fn unshown(s: &Sort) -> bool {
    match s {
        Sort::Bottom => true,
        _ => within(s, unshown),
    }
}

/// Whether some part of `s` has values of several kinds
fn mixes(s: &Sort) -> bool {
    match s {
        Sort::Dynamic => true,
        _ => within(s, mixes),
    }
}

/// Whether `test` holds of a part right below `s`
fn within(s: &Sort, test: fn(&Sort) -> bool) -> bool {
    match s {
        Sort::Bottom
        | Sort::Dynamic
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model => false,
        Sort::Set(x) | Sort::Seq(x) => test(x),
        Sort::Tuple(xs) => xs.iter().any(test),
        Sort::Function { dom, range } => test(dom) || test(range),
        Sort::Record(_) | Sort::Variants(_) => {
            sorts::rows(s).iter().any(|row| row.values().any(test))
        }
    }
}

/// Whether the values of `s` are all of one kind
fn uniform(s: &Sort) -> bool {
    matches!(s, Sort::Bottom) || alike(s, s)
}

impl<'a> Spec<'a> {
    /// Whether TLC may hold a set it has not listed in the value `v` of `e`
    pub(super) fn may_be_unlisted(&self, st: &St, e: &'a Expr, env: &Env<'a>, v: &CoreVal) -> bool {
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

    /// Declines a set that may have members of several kinds, which TLC compares where it builds
    /// the set at once
    pub(super) fn one_kind(&self, set: &CoreVal, id: Option<ExprId>) -> R<()> {
        if uniform(&sorts::elem(&sorts::of(set))) {
            return Ok(());
        }
        mixed(
            id,
            "membership in a set whose lazy TLC form the syntax does not tell".into(),
        )
    }

    /// Declines a test of `x` against `set`, unless TLC answers it alike from the members of the
    /// set and from the parts it built the set from. Every part of `x` has to be of the kind of
    /// the members' at that place, so no comparison fails in either form, and no function in `x`
    /// may be an empty one that fails where the equal member does not, as `empties_alike` tells
    pub(super) fn either_form(
        &mut self,
        x: &CoreVal,
        empties_alike: bool,
        set: &CoreVal,
        id: Option<ExprId>,
    ) -> R<()> {
        let (xs, member) = (sorts::of(x), sorts::elem(&sorts::of(set)));
        let clash = self.types.clash() && (contains_model(&xs) || contains_model(&member));
        if clash || !alike(&xs, &member) || !empties_alike {
            return mixed(
                id,
                "membership in a set whose lazy TLC form the syntax does not tell".into(),
            );
        }
        self.tested_untold = true;
        Ok(())
    }

    /// Notes `v`, the value of `e`, where it is a set that TLC keeps by parts whose kinds it does
    /// not show: a member of `{"a"} \X {}` is compared with `"a"`, and one of
    /// `{Q \in SUBSET {"a"} : Q = {}}` has its members compared with `"a"`
    pub(super) fn lose_parts(&mut self, e: &'a Expr, env: &Env<'a>, st: &St, v: &CoreVal) {
        if self.parts_lost {
            return;
        }
        let sort = sorts::of(v);
        let listed = match v {
            CoreVal::Static(c) => matches!(c.node(), Node::Set(_)),
            CoreVal::Dynamic(..) => matches!(
                e.kind,
                ExprKind::SetEnum(_)
                    | ExprKind::SetMap(..)
                    | ExprKind::SetFilter(..)
                    | ExprKind::Product(_)
                    | ExprKind::RecordSet(_)
                    | ExprKind::FuncSet(..)
                    | ExprKind::Builtin(
                        BuiltinId::Union
                            | BuiltinId::BigUnion
                            | BuiltinId::Intersect
                            | BuiltinId::SetMinus,
                        _
                    )
            ),
        };
        // a set of several kinds may have others keep members of one
        if listed && mixes(&sort) {
            self.parts_lost = true;
            return;
        }
        let hidden = match &e.kind {
            ExprKind::Product(_) | ExprKind::RecordSet(_) | ExprKind::FuncSet(..) => {
                sort == sorts::set(Sort::Bottom)
            }
            ExprKind::SetFilter(..) => unshown(&sort),
            ExprKind::Builtin(b, _) => match b {
                BuiltinId::Union | BuiltinId::BigUnion => sort == sorts::set(Sort::Bottom),
                BuiltinId::Intersect | BuiltinId::SetMinus => unshown(&sort),
                _ => false,
            },
            _ => false,
        };
        if hidden {
            self.parts_lost = self.form(st, e, env).reduces() != Some(true);
        }
    }

    /// Declines the program where a set tested as [`Self::either_form`] says may be one
    /// [`Self::lose_parts`] noted, or hold its parts
    pub(super) fn parts_shown(&self) -> Result<(), DeclineReason> {
        match self.tested_untold && self.parts_lost {
            false => Ok(()),
            true => Err(DeclineReason::IdentitySensitive {
                op: None,
                expr: None,
                why: "membership in a set TLC may keep by parts an empty set does not show".into(),
            }),
        }
    }

    /// [`Self::compared`] for the members `vs` of one set, the values of `xs`
    pub(super) fn members_compared(
        &self,
        st: &St,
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
        // members of two kinds fail to sort in any order, however TLC holds the others
        let classes: Option<Vec<_>> = sorts.iter().map(disjoint_value_class).collect();
        let fails = classes.is_some_and(|cs| cs.iter().any(|c| *c != cs[0]));
        match doubt {
            Some((a, b)) if !fails => self.compared(a, b, id, unlisted),
            Some(_) | None => Ok(()),
        }
    }
}
