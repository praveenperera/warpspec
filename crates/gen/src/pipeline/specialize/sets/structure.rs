//! Membership in products and sets of records and functions, one part at a time

use crate::pipeline::DeclineRule;
use warpspec_abi::FaultCause;
use warpspec_sema::hir::ExprId;
use warpspec_value::canon::{CanonValue, Lockstep, Name, Node, RankedFields, WalkEnd, ops};

use super::super::sorts::Kind;
use super::super::value::{comparable, mixed};
use super::super::{
    Halt, MAX_UNROLL, R, Spec, St, members, sorts, static_int, too_large, unsupported,
};
use super::{SetVal, SetVals};
use crate::pipeline::analysis::FuncKind;
use crate::pipeline::core_ir::{ArenaOp, CoreVal, Sort};
use crate::pipeline::types::TrapReason;

/// The field names a record candidate may have
pub(super) enum RecordNames {
    /// Always these
    One(RankedFields<()>),
    /// One of these, which its domain tells at run time
    Any(Vec<RankedFields<()>>),
    /// The value has no record form known here
    Unknown,
}

impl<'a> Spec<'a> {
    /// A product that can be listed without forcing a lazy factor or changing a comparison
    pub(super) fn product_domain(
        &mut self,
        x: &CoreVal,
        parts: &[SetVal<'a>],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let keys = self.product_keys(parts, id)?;
        self.keyed_by(x, keys, id)
    }

    /// A powerset or set of functions as the domain of a function set. TLC lists it to compare
    /// it with the domain of `x`
    pub(super) fn listed_domain(
        &mut self,
        x: &CoreVal,
        set: &SetVal<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let keys = self.lazy_keys(set, id)?;
        self.keyed_by(x, keys, id)
    }

    /// The set `keys` where comparing it with the domain of `x` raises nothing, or the run's
    /// arena compares them as TLC does
    fn keyed_by(&mut self, x: &CoreVal, keys: Vec<CanonValue>, id: Option<ExprId>) -> R<CoreVal> {
        // TLC normalizes the candidate before checking its range in key order
        let dom = self.op(self.tree.set(keys), id)?;
        let key = sorts::elem(&sorts::of_value(&dom));
        if !self.has_arena() && !comparable(&sorts::domain(&sorts::of(x)), &key, self.types) {
            return mixed(
                id,
                "a function domain with uncertain key comparisons".into(),
            );
        }
        Ok(CoreVal::Static(dom))
    }

    /// The members of a lazy `set` of known parts, bounded before any is made
    fn lazy_keys(&mut self, set: &SetVal<'a>, id: Option<ExprId>) -> R<Vec<CanonValue>> {
        match set {
            SetVal::Subset(base) => {
                let base = self.key_factor(base, id)?;
                let size = u32::try_from(self.set_members(&base, id)?.len()).ok();
                self.fitting(size.and_then(|n| 2usize.checked_pow(n)), 1, id)?;
                let all = self.static_power(&base, id)?;
                Ok(self.set_members(&all, id)?.to_vec())
            }
            SetVal::FuncSet(dom, range) => {
                let dom = self.key_factor(dom, id)?;
                let range = self.key_factor(range, id)?;
                let keys = self.set_members(&dom, id)?.to_vec();
                let range = self.set_members(&range, id)?;
                let size = u32::try_from(keys.len()).ok();
                self.fitting(
                    size.and_then(|n| range.len().checked_pow(n)),
                    keys.len(),
                    id,
                )?;
                let choices = vec![range; keys.len()];
                let rows = ops::product_rows(choices, MAX_UNROLL, "a function domain");
                let rows = self.op(rows, id)?;
                let mut out = Vec::with_capacity(rows.len());
                for row in rows {
                    let graph = keys.iter().cloned().zip(row).collect();
                    out.push(self.op(self.tree.function(graph), id)?);
                }
                Ok(out)
            }
            SetVal::Product(parts) => self.product_keys(parts, id),
            SetVal::Value(_)
            | SetVal::Untold { .. }
            | SetVal::Unsettled(_)
            | SetVal::Doubtful(_)
            | SetVal::Listed(_)
            | SetVal::Nat
            | SetVal::Int
            | SetVal::Strings
            | SetVal::Interval(..)
            | SetVal::Sequences(_)
            | SetVal::Union(_)
            | SetVal::Intersect(..)
            | SetVal::Difference(..)
            | SetVal::RecordSet(_)
            | SetVal::Either { .. }
            | SetVal::Filter { .. }
            | SetVal::Sourced(_) => unsupported(
                DeclineRule::LazyValue,
                "a function set over a domain TLC keeps lazily",
            ),
        }
    }

    /// Charges the `count` members of `parts` parts each that a listing makes, if they fit
    fn fitting(&mut self, count: Option<usize>, parts: usize, id: Option<ExprId>) -> R<()> {
        match count {
            Some(n) if n <= MAX_UNROLL => {
                self.lists(Some(n as u64), id)?;
                self.charge(n.saturating_mul(parts.max(1)))
            }
            _ => too_large("a function domain", count, id),
        }
    }

    /// A part of a lazy domain as the set it is, whose members any two compare
    fn key_factor(&mut self, part: &SetVal<'a>, id: Option<ExprId>) -> R<CanonValue> {
        let set = match part {
            SetVal::Interval(lo, hi) => self.interval(lo, hi, id)?,
            SetVal::Value(v) => v.clone(),
            SetVal::Doubtful(inner) => return self.key_factor(inner, id),
            SetVal::Unsettled(inner) => return self.unsettled(|s| s.key_factor(inner, id)),
            SetVal::Subset(_) | SetVal::FuncSet(..) | SetVal::Product(_) => {
                let keys = self.lazy_keys(part, id)?;
                return self.op(self.tree.set(keys), id);
            }
            SetVal::Untold { .. }
            | SetVal::Listed(_)
            | SetVal::Nat
            | SetVal::Int
            | SetVal::Strings
            | SetVal::Sequences(_)
            | SetVal::Union(_)
            | SetVal::Intersect(..)
            | SetVal::Difference(..)
            | SetVal::Either { .. }
            | SetVal::RecordSet(_)
            | SetVal::Filter { .. }
            | SetVal::Sourced(_) => {
                return unsupported(
                    DeclineRule::LazyValue,
                    "a function set over a domain TLC keeps lazily",
                );
            }
        };
        let CoreVal::Static(set) = set else {
            return unsupported(
                DeclineRule::RuntimeOperand,
                "a lazy function domain over a set known only at run time",
            );
        };
        let elem = sorts::elem(&sorts::of_value(&set));
        if members(&set).is_none() || !comparable(&elem, &elem, self.types) {
            return mixed(
                id,
                "a lazy function domain without comparable members".into(),
            );
        }
        Ok(set)
    }

    /// Bound the rows and columns before materializing any interval
    fn product_keys(&mut self, parts: &[SetVal<'a>], id: Option<ExprId>) -> R<Vec<CanonValue>> {
        enum Factor<'v> {
            Listed(&'v CanonValue),
            Interval(i32, i32),
        }
        let mut factors = Vec::with_capacity(parts.len());
        let mut count = 1usize;
        for part in parts {
            let no_one_value = |part: &SetVal<'a>| matches!(part, SetVal::Listed(_));
            if no_one_value(part) || matches!(part, SetVal::Doubtful(set) if no_one_value(set)) {
                return mixed(
                    id,
                    "a function domain product with a factor no one value holds".into(),
                );
            }
            let (factor, size) = if let SetVal::Interval(lo, hi) = part
                && let (Some(lo), Some(hi)) = (static_int(lo), static_int(hi))
            {
                let size = (i64::from(hi) - i64::from(lo) + 1).max(0);
                (
                    Factor::Interval(lo, hi),
                    usize::try_from(size).unwrap_or(usize::MAX),
                )
            } else if let SetVal::Value(CoreVal::Static(set)) = part {
                let Node::Set(xs) = set.node() else {
                    return unsupported(
                        DeclineRule::OperandSort,
                        "a function domain product with a non-set factor",
                    );
                };
                if !matches!(
                    sorts::elem(&sorts::of_value(set)),
                    Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Symbol | Sort::Model
                ) {
                    return mixed(
                        id,
                        "a function domain product without comparable scalar factors".into(),
                    );
                }
                (Factor::Listed(set), xs.len())
            } else {
                return unsupported(
                    DeclineRule::RuntimeOperand,
                    "a function domain product without static factors",
                );
            };
            if size > MAX_UNROLL {
                return too_large("a function domain factor", Some(size), id);
            }
            // a later empty factor makes even an overflowing prefix empty
            count = count.saturating_mul(size);
            factors.push(factor);
        }
        if count > MAX_UNROLL {
            return too_large("a function domain product", Some(count), id);
        }
        self.lists(Some(count as u64), id)?;
        self.charge(count.saturating_mul(parts.len()))?;
        if count == 0 {
            return Ok(Vec::new());
        }
        let sets = factors
            .into_iter()
            .map(|factor| match factor {
                Factor::Listed(set) => Ok(set.clone()),
                Factor::Interval(lo, hi) => self.span(lo.into(), hi.into(), id),
            })
            .collect::<R<Vec<_>>>()?;
        let factors = sets
            .iter()
            .map(|set| self.set_members(set, id))
            .collect::<R<Vec<_>>>()?;
        let rows = self.op(
            ops::product_rows(factors, MAX_UNROLL, "a function domain product"),
            id,
        )?;
        let mut keys = Vec::with_capacity(rows.len());
        for row in rows {
            keys.push(self.op(self.tree.seq(row), id)?);
        }
        Ok(keys)
    }

    /// Whether the value `x` held whole is in the record set `product`. TLC tests no field of a
    /// record with more or fewer, and walks those of another in order until the names part. A
    /// name both lack may part them sooner than is known here, so the error of a field before
    /// the first one missing stops the run
    pub(super) fn whole_record(
        &mut self,
        x: &CoreVal,
        x_kind: FuncKind,
        product: &SetVals<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let fields: Vec<_> = product.iter().map(|(n, s)| (n.clone(), s)).collect();
        let keys = fields
            .iter()
            .map(|(n, _)| self.tree.str(n.clone()))
            .collect::<Result<Vec<_>, _>>();
        let keys = self.op(keys, id)?;
        let names = self.op(self.tree.set(keys.clone()), id)?;
        let have = self.on_arena_or_trap(ArenaOp::Domain, [x.clone()], id)?;
        if x_kind.converts_empty_to_record() != Some(true) {
            let empty = self.op(self.tree.set(Vec::new()), id)?;
            let is_empty = self.on_arena_or_trap(
                ArenaOp::Eq { reflexive: true },
                [have.clone(), CoreVal::Static(empty)],
                id,
            )?;
            let not_empty = self.not(is_empty);
            self.trap_unless(
                not_empty,
                TrapReason::MixedKinds,
                "testing an empty function whose domain may be an interval against a record set",
                id,
            )?;
        }
        let names = [have.clone(), CoreVal::Static(names)];
        let here = self.on_arena_or_trap(ArenaOp::Eq { reflexive: true }, names, id)?;
        self.cond(
            here,
            |s| {
                let mut acc = s.bool(true);
                for (key, (_, want)) in keys.iter().zip(&fields) {
                    acc = s.short(true, acc, |s| {
                        let v = s.apply(x.clone(), CoreVal::Static(key.clone()), id)?;
                        s.member(v, want, FuncKind::Unknown, st, id)
                    })?;
                }
                Ok(acc)
            },
            |s| {
                let count = s.on_arena_or_trap(ArenaOp::SetSize, [have.clone()], id)?;
                let want = s.int(fields.len())?;
                let alike = s.eq(count, want, id)?;
                s.raising(s.raising.entry(), |s| {
                    let mut acc = alike;
                    for (key, (_, want)) in keys.iter().zip(&fields) {
                        let key = CoreVal::Static(key.clone());
                        let pair = [key.clone(), have.clone()];
                        acc = s.short(true, acc, |s| {
                            let held = s.on_arena(ArenaOp::In, pair, id)?;
                            s.short(true, held, |s| {
                                let v = s.apply(x.clone(), key, id)?;
                                s.member(v, want, FuncKind::Unknown, st, id)
                            })
                        })?;
                    }
                    Ok(s.bool(false))
                })
            },
        )
    }

    /// Whether the record `x`, whose domain `have` is one of `rows`, is in the record set
    /// `product`
    pub(super) fn record_rows(
        &mut self,
        x: &CoreVal,
        have: &CoreVal,
        mut rows: Vec<RankedFields<()>>,
        product: &SetVals<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let Some(names) = rows.pop() else {
            return unsupported(
                DeclineRule::OperandSort,
                "record-set membership of a record with no form",
            );
        };
        if rows.is_empty() {
            return self.record_walk(x, &names, product, st, id);
        }
        let keys = names
            .iter()
            .map(|(n, ())| self.tree.str(n.clone()))
            .collect::<Result<Vec<_>, _>>();
        let keys = self.op(keys, id)?;
        let dom = self.op(self.tree.set(keys), id)?;
        let here = self.eq(have.clone(), CoreVal::Static(dom), id)?;
        self.cond(
            here,
            |s| s.record_walk(x, &names, product, st, id),
            |s| s.record_rows(x, have, rows, product, st, id),
        )
    }

    /// Whether the record `x` with the fields `names` is in the record set `product`, tested
    /// field by field in the names' rank order as `SetOfRcdsValue.member` does
    pub(super) fn record_walk(
        &mut self,
        x: &CoreVal,
        names: &RankedFields<()>,
        product: &SetVals<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let walk = product.lockstep(names).map_err(|e| {
            Halt::from(
                DeclineRule::IncomparableOperands
                    .with_detail(format!("a record-set test TLC cannot rank: {e:?}")),
            )
        })?;
        match walk {
            Lockstep::Lengths => Ok(self.bool(false)),
            Lockstep::Walk { prefix, end } => {
                let mut acc = self.bool(true);
                for pair in prefix {
                    let key = self.op(self.tree.str(pair.name.clone()), id)?;
                    acc = self.short(true, acc, |s| {
                        let v = s.apply(x.clone(), CoreVal::Static(key), id)?;
                        s.member(v, pair.want, FuncKind::Unknown, st, id)
                    })?;
                }
                match end {
                    WalkEnd::Matched => Ok(acc),
                    // the names part after every field before them held
                    WalkEnd::NameMismatch => self.short(true, acc, |s| Ok(s.bool(false))),
                }
            }
        }
    }

    /// The field names of a record candidate in rank order
    pub(super) fn record_names(&self, x: &CoreVal) -> R<RecordNames> {
        let ranked = |names: Vec<Name>| match RankedFields::new(
            names.into_iter().map(|n| (n, ())).collect(),
        ) {
            Ok(fields) => Ok(fields),
            Err(e) => unsupported(
                DeclineRule::IncomparableOperands,
                format!("a record whose fields TLC cannot rank: {e:?}"),
            ),
        };
        let names: Vec<_> = match (x, sorts::of(x)) {
            (CoreVal::Static(c), _) => match c.node() {
                Node::Rec(fs) => fs.iter().map(|(n, _)| n.clone()).collect(),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
                | Node::Unsorted(_)
                | Node::Seq(_)
                | Node::Fun(_) => return Ok(RecordNames::Unknown),
            },
            (CoreVal::Dynamic(..), Sort::Record(fs)) => {
                fs.keys().map(|k| self.ranked_name(k)).collect::<R<_>>()?
            }
            (CoreVal::Dynamic(..), Sort::Variants(rows)) => {
                let rows = rows
                    .iter()
                    .map(|fs| ranked(fs.keys().map(|k| self.ranked_name(k)).collect::<R<_>>()?))
                    .collect::<R<Vec<_>>>()?;
                return Ok(RecordNames::Any(rows));
            }
            (
                CoreVal::Dynamic(..),
                Sort::Bottom
                | Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Set(_)
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Function { .. }
                | Sort::Dynamic,
            ) => return Ok(RecordNames::Unknown),
        };
        ranked(names).map(RecordNames::One)
    }

    /// Whether `x` is a value TLC tests against a set of functions: a function, or a model
    /// value an untyped model compares as no member; TLC's error for any other value
    pub(super) fn function_like(&mut self, x: &CoreVal, id: Option<ExprId>) -> R<bool> {
        match (sorts::kind_of(x), sorts::of(x)) {
            (Some(Kind::Function), _) => Ok(true),
            (Some(Kind::Bool | Kind::Int | Kind::Str | Kind::Set), _) | (None, Sort::Bottom) => {
                self.fail(
                    FaultCause::EvalError,
                    "Attempted to check if a value that is no function is in a set of functions"
                        .into(),
                    id,
                )
            }
            (None, Sort::Model) => self.no_member(x, id).map(|_| false),
            (None, _) => unsupported(
                DeclineRule::VaryingShape,
                "a set-of-functions membership of a value of varying shape",
            ),
        }
    }
}

/// Field sets ranked as TLC's record product ranks them
pub(in crate::pipeline::specialize) fn ranked_fields<T>(
    fields: Vec<(warpspec_value::canon::Name, T)>,
) -> R<RankedFields<T>> {
    match RankedFields::new(fields) {
        Ok(fields) => Ok(fields),
        Err(e) => unsupported(
            DeclineRule::IncomparableOperands,
            format!("a record product whose fields TLC cannot rank: {e:?}"),
        ),
    }
}
