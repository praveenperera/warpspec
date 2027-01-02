//! A `\cup` the syntax does not prove TLC computes at once
//!
//! TLC compares the members of two sets it computes as it builds their union, and may end there
//! with an error. It compares none in a union it keeps lazily, whose tests stop at the first
//! operand that holds the member

use warpspec_sema::hir::ExprId;

use super::super::value::{comparable, mixed};
use super::super::{R, Spec, sorts};
use super::SetVal;
use crate::pipeline::analysis::UnionForm;
use crate::pipeline::core_ir::{CoreBinOp, CoreVal, Sort};

impl<'a> Spec<'a> {
    /// A union of `parts` TLC holds as `held`. Where it may build one enumeration, the members
    /// of the parts must compare and fit, as a test that stops in one part shows neither
    pub(super) fn union_val(
        &mut self,
        held: UnionForm,
        parts: Vec<SetVal<'a>>,
        id: Option<ExprId>,
    ) -> R<SetVal<'a>> {
        match held {
            UnionForm::Lazy(Some(order)) => return Ok(SetVal::Union(order.arrange(parts))),
            UnionForm::Lazy(None) => {}
            UnionForm::MayBuild => self.may_build(&parts, id)?,
        }
        Ok(SetVal::Doubtful(Box::new(SetVal::Union(parts))))
    }

    fn may_build(&mut self, parts: &[SetVal<'a>], id: Option<ExprId>) -> R<()> {
        let mut built = Vec::new();
        for part in parts {
            part.built(&mut built);
        }
        // a part that is no set is never built into one
        let set = |part: &Built| !matches!(part, Built::Set(v) if !may_be_set(&sorts::of(v)));
        if !built.iter().all(set) {
            return Ok(());
        }
        let mut members: Vec<Sort> = Vec::new();
        for part in &built {
            match part {
                Built::Set(v) if sorts::of(v) == Sort::Bottom => {}
                Built::Set(v) => members.push(sorts::elem(&sorts::of(v))),
                Built::Interval(..) => members.push(Sort::Int),
                Built::Entries(vs) => members.extend(vs.iter().map(sorts::of)),
                Built::Unknown => {
                    return mixed(
                        id,
                        "a union TLC may build of a set whose members the syntax does not tell"
                            .into(),
                    );
                }
            }
        }
        let clash = (members.iter().enumerate())
            .flat_map(|(i, a)| members[..i].iter().map(move |b| (b, a)))
            .any(|(a, b)| !comparable(a, b, self.types));
        if clash {
            return mixed(
                id,
                "a union TLC may build of sets whose members may not compare".into(),
            );
        }
        let most = built.iter().try_fold(0u64, |n, part| {
            (self.most_entries(part)).and_then(|m| n.checked_add(m))
        });
        if most.is_some_and(|n| n <= self.vector_limit()) {
            return Ok(());
        }
        let mut count = self.int(0)?;
        for part in &built {
            let n = match part {
                Built::Set(v) => self.set_count(v, id)?,
                Built::Interval(..) | Built::Entries(_) | Built::Unknown => {
                    match self.most_entries(part).map(usize::try_from) {
                        Some(Ok(n)) if n <= i32::MAX as usize => self.int(n)?,
                        _ => return self.lists(None, id),
                    }
                }
            };
            count = self.arith(CoreBinOp::Add, count, n, id)?;
        }
        self.check_count(count, id)
    }

    /// The most entries `part` lists, none where nothing bounds them
    fn most_entries(&mut self, part: &Built) -> Option<u64> {
        match part {
            Built::Set(v) => self.most(v).map(u64::from),
            Built::Interval(lo, hi) => {
                let (lo, hi) = (self.range_of(lo).lo?, self.range_of(hi).hi?);
                u64::try_from((i128::from(hi) - i128::from(lo) + 1).max(0)).ok()
            }
            Built::Entries(vs) => Some(vs.len() as u64),
            Built::Unknown => None,
        }
    }
}

/// Whether a value of `sort` may be a set
fn may_be_set(sort: &Sort) -> bool {
    matches!(sort, Sort::Set(_) | Sort::Dynamic | Sort::Bottom)
}

/// What a union TLC may build takes from one of its parts
enum Built {
    /// At most the members of this value
    Set(CoreVal),
    Interval(CoreVal, CoreVal),
    Entries(Vec<CoreVal>),
    Unknown,
}

impl SetVal<'_> {
    /// Adds to `out` what a union TLC builds may take from each part of this set
    fn built(&self, out: &mut Vec<Built>) {
        match self {
            SetVal::Value(v) | SetVal::Opaque(v) => out.push(Built::Set(v.clone())),
            SetVal::Doubtful(s) | SetVal::Unsettled(s) | SetVal::Sourced(s) => s.built(out),
            SetVal::Union(parts) => parts.iter().for_each(|s| s.built(out)),
            SetVal::Intersect(s, _) | SetVal::Difference(s, _) => s.built(out),
            SetVal::Filter { base, .. } => base.built(out),
            SetVal::Interval(lo, hi) => out.push(Built::Interval(lo.clone(), hi.clone())),
            SetVal::Listed(vs) => out.push(Built::Entries(vs.clone())),
            SetVal::Nat
            | SetVal::Int
            | SetVal::Strings
            | SetVal::Sequences(_)
            | SetVal::Subset(_)
            | SetVal::FuncSet(..)
            | SetVal::RecordSet(_)
            | SetVal::Product(_) => out.push(Built::Unknown),
        }
    }
}
