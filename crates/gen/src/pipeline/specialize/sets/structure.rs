//! Membership in products and sets of records and functions, one part at a time

use warpspec_abi::FaultCause;
use warpspec_sema::hir::ExprId;
use warpspec_value::canon::{
    CanonValue, Lockstep, Name, Node, Pair, RankError, RankedFields, WalkEnd, ops,
};

use super::super::value::{comparable, mixed};
use super::super::{
    Halt, MAX_UNROLL, R, Spec, St, model_member, sorts, static_int, too_large, unsupported,
};
use super::filter::stmts_pure;
use super::{SetVal, SetVals};
use crate::pipeline::analysis::FuncKind;
use crate::pipeline::core_ir::{ArenaOp, CoreVal, Sort};
use crate::pipeline::types::{DeclineReason, TrapReason};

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
        // TLC normalizes the candidate before checking its range in key order
        let keys = self.product_keys(parts, id)?;
        let dom = self.op(self.tree.set(keys), id)?;
        let key = sorts::elem(&sorts::of_value(&dom));
        if !comparable(&sorts::domain(&sorts::of(x)), &key, self.types) {
            return mixed(
                id,
                "a function domain product with uncertain key comparisons".into(),
            );
        }
        Ok(CoreVal::Static(dom))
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
                    return unsupported("a function domain product with a non-set factor");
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
                return unsupported("a function domain product without static factors");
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

    /// Whether the value `x` held whole is in the record set `product`. TLC walks the fields in
    /// order until the names part, so a record of other names fails no test of a field both
    /// have, whose errors stop the run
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
            let is_empty =
                self.on_arena_or_trap(ArenaOp::Eq, [have.clone(), CoreVal::Static(empty)], id)?;
            let not_empty = self.not(is_empty);
            self.trap_unless(
                not_empty,
                TrapReason::MixedKinds,
                "testing an empty function whose domain may be an interval against a record set",
                id,
            )?;
        }
        let names = [have.clone(), CoreVal::Static(names)];
        let here = self.on_arena_or_trap(ArenaOp::Eq, names, id)?;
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
                s.raising(s.raising.entry(), |s| {
                    for (key, (_, want)) in keys.iter().zip(&fields) {
                        let key = CoreVal::Static(key.clone());
                        let pair = [key.clone(), have.clone()];
                        let held = s.on_arena(ArenaOp::In, pair, id)?;
                        s.short(true, held, |s| {
                            let v = s.apply(x.clone(), key, id)?;
                            s.member(v, want, FuncKind::Unknown, st, id)
                        })?;
                    }
                    Ok(s.bool(false))
                })
            },
        )
    }

    /// Whether the record `x`, whose domain `have` is one of `rows`, is in one of the record sets
    /// `products`, tested in order
    pub(super) fn record_rows(
        &mut self,
        x: &CoreVal,
        have: &CoreVal,
        mut rows: Vec<RankedFields<()>>,
        products: &[&SetVals<'a>],
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let Some(names) = rows.pop() else {
            return unsupported("record-set membership of a record with no form");
        };
        if rows.is_empty() {
            return self.record_walks(x, &names, products, st, id);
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
            |s| s.record_walks(x, &names, products, st, id),
            |s| s.record_rows(x, have, rows, products, st, id),
        )
    }

    /// Whether the record `x` with the fields `names` is in one of the record sets `products`,
    /// tested in order, each field by field in the names' rank order as
    /// `SetOfRcdsValue.member` does
    pub(super) fn record_walks(
        &mut self,
        x: &CoreVal,
        names: &RankedFields<()>,
        products: &[&SetVals<'a>],
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        // TLC tests no field of a record with more or fewer
        let alike: Vec<_> = (products.iter().copied())
            .filter(|product| product.len() == names.len())
            .collect();
        let once = alike.len() > 1;
        let mut fields = Vec::with_capacity(names.len());
        for (name, ()) in names.iter() {
            let read = match once {
                true => match self.record_field(x, name, id) {
                    Ok(v) => Some(v),
                    Err(h @ Halt::Halted(_)) => return Err(h),
                    // only the tests that reach the field stop
                    Err(_) => None,
                },
                false => None,
            };
            fields.push((name.clone(), read));
        }
        let fields = ranked_fields(fields)?;
        let no = self.bool(false);
        alike.into_iter().try_fold(no, |found, product| {
            self.short(false, found, |s| s.record_walk(x, &fields, product, st, id))
        })
    }

    fn record_field(&mut self, x: &CoreVal, name: &Name, id: Option<ExprId>) -> R<CoreVal> {
        let key = self.op(self.tree.str(name.clone()), id)?;
        self.apply(x.clone(), CoreVal::Static(key), id)
    }

    /// Whether the record `x` is in the record set `product`, where `fields` holds the values
    /// of the fields read already
    fn record_walk(
        &mut self,
        x: &CoreVal,
        fields: &RankedFields<Option<CoreVal>>,
        product: &SetVals<'a>,
        st: &St,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let walk = product.lockstep(fields).map_err(unranked)?;
        let Lockstep::Walk { prefix, end } = walk else {
            return Ok(self.bool(false));
        };
        if end == WalkEnd::NameMismatch && self.cannot_fail(&prefix, st, id)? {
            return Ok(self.bool(false));
        }
        let mut acc = self.bool(true);
        for pair in prefix {
            acc = self.short(true, acc, |s| {
                let v = match pair.have {
                    Some(v) => v.clone(),
                    None => s.record_field(x, pair.name, id)?,
                };
                s.member(v, pair.want, FuncKind::Unknown, st, id)
            })?;
        }
        match end {
            WalkEnd::Matched => Ok(acc),
            // the names part after every field before them held
            WalkEnd::NameMismatch => self.short(true, acc, |s| Ok(s.bool(false))),
        }
    }

    /// Whether the tests of `pairs`, whose fields are read already, answer without an error or
    /// an effect, whatever they answer
    fn cannot_fail(
        &mut self,
        pairs: &[Pair<'_, SetVal<'a>, Option<CoreVal>>],
        st: &St,
        id: Option<ExprId>,
    ) -> R<bool> {
        let proven = self.fold_trial(|s| {
            for pair in pairs {
                let Some(v) = pair.have else {
                    return Ok(None);
                };
                s.open();
                let tested = s.member(v.clone(), pair.want, FuncKind::Unknown, st, id);
                let stmts = s.close();
                tested?;
                if !stmts_pure(&stmts) {
                    return Ok(None);
                }
            }
            Ok(Some(()))
        })?;
        Ok(proven.is_some())
    }

    /// The field names of a record candidate in rank order
    pub(super) fn record_names(&self, x: &CoreVal) -> R<RecordNames> {
        let ranked = |names: Vec<Name>| match RankedFields::new(
            names.into_iter().map(|n| (n, ())).collect(),
        ) {
            Ok(fields) => Ok(fields),
            Err(e) => unsupported(format!("a record whose fields TLC cannot rank: {e:?}")),
        };
        let names: Vec<_> = match (x, sorts::of(x)) {
            (CoreVal::Static(c), _) => match c.node() {
                Node::Rec(fs) => fs.iter().map(|(n, _)| n.clone()).collect(),
                Node::Bool(_)
                | Node::Int(_)
                | Node::Str(_)
                | Node::Model(_)
                | Node::Set(_)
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
        match sorts::of(x) {
            Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Variants(_)
            | Sort::Record(_)
            | Sort::Function { .. } => Ok(true),
            Sort::Model => match model_member(x, self.types.typed()) {
                Some(false) => Ok(false),
                Some(true) | None => self.model_fault(x, id),
            },
            Sort::Symbol | Sort::Dynamic => {
                unsupported("a set-of-functions membership of a value of varying shape")
            }
            Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Set(_) => self.fail(
                FaultCause::EvalError,
                "Attempted to check if a value that is no function is in a set of functions".into(),
                id,
            ),
        }
    }
}

/// The stop for fields TLC's walk over two records cannot rank
pub(in crate::pipeline::specialize) fn unranked(e: RankError) -> Halt {
    Halt::from(DeclineReason::UnsupportedFeature {
        why: format!("fields TLC cannot rank: {e:?}"),
    })
}

/// Field sets ranked as TLC's record product ranks them
pub(in crate::pipeline::specialize) fn ranked_fields<T>(
    fields: Vec<(warpspec_value::canon::Name, T)>,
) -> R<RankedFields<T>> {
    match RankedFields::new(fields) {
        Ok(fields) => Ok(fields),
        Err(e) => unsupported(format!(
            "a record product whose fields TLC cannot rank: {e:?}"
        )),
    }
}
