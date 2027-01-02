//! Operands read as the kind an operator needs
//!
//! TLC tests the kind of an operand when the operator runs, and raises the operator's error for
//! another kind. The sort of an operand often settles the test here. Where it does not, the run
//! tests the value, so no operator refuses an operand for its sort

use warpspec_abi::FaultCause;
use warpspec_sema::hir::ExprId;
use warpspec_value::canon::Node;

use super::{Fails, Halt, R, Spec, members, sorts};
use crate::pipeline::core_ir::{ArenaOp, CoreBinOp, CoreVal, Domain, Sort};
use crate::pipeline::types::TrapReason;

/// What an operator of the modules reads as a sequence
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Reads {
    /// What TLC turns into a tuple (`Value.toTuple`): a sequence, or a function on `1..n`
    Tuple,
    /// Such a value or a string, for `Len`, `Tail`, `SubSeq` and `\o`
    TupleOrString,
}

/// An operand that passed as a sequence, or whose operation on the run's arena tests it
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Sequence {
    /// A register whose sort is `Seq` or `Tuple`
    Packed(CoreVal),
    /// A value held whole, which may be no sequence
    Whole(CoreVal),
}

impl Spec<'_> {
    /// The operand `v` of `op` as the sequence it is to TLC, a function on `1..n` turned into
    /// one. TLC's error for a value that is none
    pub(super) fn sequence(
        &mut self,
        v: CoreVal,
        reads: Reads,
        op: &str,
        id: Option<ExprId>,
    ) -> R<Sequence> {
        match sorts::of(&v) {
            Sort::Seq(_) | Sort::Tuple(_) => Ok(Sequence::Packed(v)),
            Sort::Dynamic => {
                self.refuse_set(&v, expected(op), id)?;
                Ok(Sequence::Whole(v))
            }
            Sort::Str | Sort::Symbol if reads == Reads::TupleOrString => {
                Ok(Sequence::Whole(self.whole(v, id)))
            }
            Sort::Function { .. } => {
                let len = self.sequence_len(&v, reads, op, id)?;
                let most = self.longest(&v, id)?;
                let room = self.room_for(most);
                self.sequence_walk(len, room, id, |s, i, acc| {
                    let x = s.apply(v.clone(), i, id)?;
                    s.extend(true, acc, x, id)
                })
                .map(Sequence::Packed)
            }
            sort => self.no_sequence(&v, &sort, op, id),
        }
    }

    /// How long the operand `v` of `op` is as the sequence it is to TLC, and its error for a
    /// value that is none
    pub(super) fn sequence_len(
        &mut self,
        v: &CoreVal,
        reads: Reads,
        op: &str,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match (sorts::of(v), reads) {
            (Sort::Seq(_) | Sort::Tuple(_), _) => self.length(v, id),
            (Sort::Dynamic | Sort::Str | Sort::Symbol, Reads::TupleOrString) => {
                self.refuse_set(v, expected(op), id)?;
                self.on_arena(ArenaOp::Len, [v.clone()], id)
            }
            (Sort::Dynamic, Reads::Tuple) => {
                self.refuse_set(v, expected(op), id)?;
                let error = (FaultCause::ModuleError, expected(op));
                self.on_arena_as(ArenaOp::TupleLen, [v.clone()], error, id)
            }
            (Sort::Function { dom, .. }, _) => {
                let keys = self.domain(v.clone(), id)?;
                let (n, is_run) = self.run_of_keys(keys, &dom, id)?;
                self.check_printed(is_run, v, expected(op), id)?;
                Ok(n)
            }
            (sort, _) => self.no_sequence(v, &sort, op, id),
        }
    }

    /// The most elements the sequence `v`, or the function read as one, has where the layout
    /// tells, for a walk of them to unroll to
    pub(super) fn longest(&mut self, v: &CoreVal, id: Option<ExprId>) -> R<Option<u32>> {
        if let Sort::Function { .. } = sorts::of(v) {
            let keys = self.domain(v.clone(), id)?;
            return Ok((self.most(&keys)).filter(|&n| n as usize <= super::MAX_UNROLL));
        }
        let shape = self.shape(v);
        Ok(self.shapes.run(shape).1)
    }

    /// The size `n` of the set `keys` of members of sort `dom`, and whether the set is `1..n`.
    /// It is where all `n` distinct members lie in that range
    fn run_of_keys(
        &mut self,
        keys: CoreVal,
        dom: &Sort,
        id: Option<ExprId>,
    ) -> R<(CoreVal, CoreVal)> {
        if let CoreVal::Static(set) = &keys
            && let Some(xs) = members(set)
        {
            let is_run = xs
                .iter()
                .enumerate()
                .all(|(i, x)| matches!(x.node(), Node::Int(k) if usize::try_from(k) == Ok(i + 1)));
            return Ok((self.int(xs.len())?, self.bool(is_run)));
        }
        let n = self.cardinality(keys.clone(), id)?;
        let one = self.int(1)?;
        let is_run = match dom {
            Sort::Int => self.test_members(true, Domain::Set(keys), |s, key| {
                let lo = s.compare(CoreBinOp::Le, one, key.clone(), id)?;
                let hi = s.compare(CoreBinOp::Le, key, n.clone(), id)?;
                Ok(s.connect(true, lo, hi))
            })?,
            // only the empty function has no key that is no integer
            _ => {
                let none = self.int(0)?;
                self.eq(n.clone(), none, id)?
            }
        };
        Ok((n, is_run))
    }

    fn no_sequence<T>(&mut self, v: &CoreVal, sort: &Sort, op: &str, id: Option<ExprId>) -> R<T> {
        match sort {
            Sort::Bottom => self.no_value(op, id),
            _ => self.fail_printed(v, expected(op), id),
        }
    }

    /// Raises the module error `label` of a method that refuses `v`. TLC prints `v` in the
    /// message, which sorts every set in it, so a set it fails to sort raises that error instead
    pub(super) fn fail_printed<T>(
        &mut self,
        v: &CoreVal,
        label: String,
        id: Option<ExprId>,
    ) -> R<T> {
        self.sort_whole(v)?;
        self.fail(FaultCause::ModuleError, label, id)
    }

    /// Checks that `ok` holds, and raises the error of [`Self::fail_printed`] where it does not
    pub(super) fn check_printed(
        &mut self,
        ok: CoreVal,
        v: &CoreVal,
        label: String,
        id: Option<ExprId>,
    ) -> R<()> {
        if self.always_sorted(v) {
            return self.check(ok, FaultCause::ModuleError, label, id);
        }
        let kept = self.cond(ok, |s| Ok(s.bool(true)), |s| s.fail_printed(v, label, id));
        kept.map(drop)
    }

    /// Raises the error of [`Self::fail_printed`] where `v` is a set TLC may fail to sort,
    /// before an operation that refuses every set alike
    pub(super) fn refuse_set(&mut self, v: &CoreVal, label: String, id: Option<ExprId>) -> R<()> {
        if self.always_sorted(v) {
            return Ok(());
        }
        let is_set = self.is_set(v, id)?;
        let kept = self.cond(
            is_set,
            |s| s.fail_printed(v, label, id),
            |s| Ok(s.bool(true)),
        );
        kept.map(drop)
    }

    /// `part` as an integer. Where its sort tells it is none, the error of
    /// [`Self::fail_printed`] for the operand `whole` it is a part of
    pub(super) fn integer_printed(
        &mut self,
        part: CoreVal,
        whole: &CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let may_be = match &part {
            CoreVal::Static(c) => matches!(c.node(), Node::Int(_)),
            CoreVal::Dynamic(_, sort) => matches!(sort, Sort::Int | Sort::Dynamic | Sort::Bottom),
        };
        if may_be {
            return self.integer(part, FaultCause::ModuleError, id);
        }
        let label = "A value that is no integer was used as an integer".into();
        self.fail_printed(whole, label, id)
    }

    /// The end of a path that reads, for `what`, a part no value of its container has, such as
    /// an entry of a function that is always empty. A run that gets there stops without an answer
    pub(super) fn no_value<T>(&mut self, what: &str, id: Option<ExprId>) -> R<T> {
        let label = format!("{what} of a part the layout has no value for");
        let site = self.trap(TrapReason::OutsideUniverse, label, id);
        Err(Halt::Fails(Fails::Raise(site)))
    }
}

fn expected(op: &str) -> String {
    format!("{op} expected a sequence")
}
