//! The one value a pure state-level definition keeps, keyed by the variables it reads

use std::cell::RefCell;

use warpspec_sema::hir::{BuiltinId, ExprKind, OpDef, VarId};
use warpspec_tlc_value::order::OrderStamp;

use crate::error::R;
use crate::eval::Machine;
use crate::eval::context::{Ctx, St};
use crate::eval::filter::FilterSite;
use crate::value::{self, Items, Lazy, LazySet, Listed, Origin, Value};

/// The definitions a [`StateMemo`] keeps the value of, by the shape of their body: the load
/// plans a memo only for these, and [`StateMemo::get`] serves each of them
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum MemoShape {
    /// `{x \in S : P}`, which also keeps the walk of a filter it leaves lazy
    Filter,
    /// `{e : x \in S}`
    Map,
    /// `[x \in S |-> e]`
    Function,
    /// `\A x \in S : P` or `\E x \in S : P`
    Quantifier,
    /// `UNION S`, or `\cup`, `\cap` or `\` of a set the definition itself writes by a body a
    /// memo keeps: a set operation on plain values costs no more than reading its key
    SetOperation,
}

impl MemoShape {
    /// The shape of a definition whose body is `body`, if a memo can keep its value
    pub(crate) fn of(body: &ExprKind) -> Option<Self> {
        match body {
            ExprKind::SetFilter(..) => Some(Self::Filter),
            ExprKind::SetMap(..) => Some(Self::Map),
            ExprKind::FuncCons(..) => Some(Self::Function),
            ExprKind::Quant(..) => Some(Self::Quantifier),
            ExprKind::Builtin(BuiltinId::BigUnion, _) => Some(Self::SetOperation),
            ExprKind::Builtin(
                BuiltinId::Union | BuiltinId::Intersect | BuiltinId::SetMinus,
                sides,
            ) if sides.iter().any(|side| Self::of(&side.kind).is_some()) => {
                Some(Self::SetOperation)
            }
            _ => None,
        }
    }
}

/// What a [`StateMemo`] keys a kept value by: the values of the variables the definition
/// reads, and the [`OrderStamp`] of their orders when the evaluation began. A value is kept
/// only where its evaluation normalized none of them in place, and served only for identical
/// values that hold no list TLC may still normalize or that match its stamp, so a hit skips
/// no normalization TLC would make
#[derive(Clone)]
pub(crate) struct MemoKey {
    pub(super) vars: Vec<Value>,
    stamp: OrderStamp,
}

impl MemoKey {
    /// The key of `cx`'s state, none where a variable it reads is unset or holds a lazy
    /// value, whose listing an evaluation can change
    pub(super) fn capture(vars: &[VarId], cx: &Ctx) -> Option<Self> {
        let vars = vars
            .iter()
            .map(|&v| match cx.cur {
                St::None => None,
                St::Full(s) => s.get(v.index()).cloned(),
                St::Partial(s) => s.get(v.index()).and_then(Option::clone),
            })
            .collect::<Option<Vec<_>>>()?;
        let stamp = OrderStamp::of_all(&vars);
        (!stamp.holds_lazy()).then_some(Self { vars, stamp })
    }

    /// Whether a value kept under `kept` serves this key: identical values, and an evaluation
    /// here could normalize no list the kept one did not leave as it was. With no list left to
    /// normalize that holds at once; otherwise the stamps must match, as a list kept sorted
    /// may be one this key still holds as written
    pub(super) fn serves(&self, kept: &MemoKey) -> bool {
        (self.stamp.pending() == 0 || self.stamp == kept.stamp)
            && self
                .vars
                .iter()
                .zip(kept.vars.iter())
                .all(|(cur, k)| cur.identical(k))
    }

    /// Whether no evaluation can normalize a list of the key's values
    pub(super) fn is_settled(&self) -> bool {
        self.stamp.pending() == 0
    }

    /// Whether the evaluation since the key was captured normalized none of its values,
    /// which share their orders with the state's
    pub(super) fn unchanged(&self) -> bool {
        OrderStamp::of_all(&self.vars) == self.stamp
    }
}

/// One-entry cache for a pure, state-level 0-arg operator keyed solely by the subset of
/// state variables it actually reads (e.g. `totalOpOrder` reading only `opQ` while `opOrder'`
/// ranges over `SUBSET(opId' \X opId')`).
pub(crate) struct StateMemo {
    vars: Vec<VarId>,
    shape: MemoShape,
    pub(super) last: RefCell<Option<(MemoKey, StateResult)>>,
    /// The members a quantifier walked the value by, sorted and without repeats, where nothing
    /// can change them. A lazy value is an object of its own at each use, but a quantifier
    /// keeps only its members, which each evaluation in the same state lists alike
    pub(super) walk: RefCell<Option<(MemoKey, Items<Value>)>>,
}

#[derive(Clone)]
pub(super) enum StateResult {
    Value(Value),
    // only the passing members are immutable. The base and the filter each
    // have a source and a listing lifetime belonging to one evaluation
    Filter(Items<Value>, value::Walk),
    // SUBSET enumerates a normalized domain even when the expression that
    // produced it contains a UNION whose own walk can change
    Powerset {
        domain: Items<Value>,
        passed: Items<Value>,
    },
}

impl std::fmt::Debug for StateMemo {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("StateMemo")
    }
}

/// What [`StateMemo::get`] found: the value, or the key to keep the value the caller
/// evaluates under, captured before that evaluation
pub(crate) enum Memoized {
    Hit(Value),
    Miss(Option<MemoKey>),
}

/// A filter's view of the memo of the definition it evaluates, under the key captured
/// before the evaluation began
#[derive(Clone, Copy)]
pub(crate) struct MemoScope<'m> {
    memo: &'m StateMemo,
    key: &'m MemoKey,
}

impl MemoScope<'_> {
    pub(super) fn lookup(self) -> Option<StateResult> {
        self.memo.lookup(self.key)
    }

    pub(super) fn store(self, result: StateResult) {
        self.memo.store(self.key, result);
    }
}

impl StateMemo {
    pub(crate) fn new(vars: Vec<VarId>, shape: MemoShape) -> Self {
        Self {
            vars,
            shape,
            last: RefCell::new(None),
            walk: RefCell::new(None),
        }
    }

    pub(super) fn lookup(&self, key: &MemoKey) -> Option<StateResult> {
        let borrow = self.last.borrow();
        let (kept, val) = borrow.as_ref()?;
        key.serves(kept).then(|| val.clone())
    }

    /// The kept value for `cx`'s state, evaluating a filter here so its walk can be kept
    pub(crate) fn get<'p>(&self, m: &Machine<'p>, op: &'p OpDef, cx: &Ctx) -> R<Memoized> {
        let Some(key) = MemoKey::capture(&self.vars, cx) else {
            return Ok(Memoized::Miss(None));
        };
        let cached = self.lookup(&key);
        if let Some(StateResult::Value(v)) = cached {
            return Ok(Memoized::Hit(v));
        }
        match self.shape {
            MemoShape::Map
            | MemoShape::Function
            | MemoShape::Quantifier
            | MemoShape::SetOperation => Ok(Memoized::Miss(Some(key))),
            MemoShape::Filter => {
                let ExprKind::SetFilter(b, body) = &op.body.kind else {
                    unreachable!("the load plans a filter's memo only for a filter")
                };
                let _depth = m.enter()?;
                let base = m.eval(&b.set, &None, cx)?;
                if let Some(StateResult::Filter(xs, walk)) = cached
                    && value::can_reuse_filter(&base, &xs)
                {
                    return Ok(Memoized::Hit(Value::Lazy(LazySet::new(Lazy::Unreduced(
                        xs,
                        walk,
                        Origin::Filter(base, Listed::default()),
                    )))));
                }
                let site = FilterSite {
                    bind: b,
                    body,
                    env: &None,
                    cx,
                };
                let scope = MemoScope {
                    memo: self,
                    key: &key,
                };
                let v = site.eval(m, base, Some(scope))?;
                // a lazy filter caches only its completed walk inside filter
                if !matches!(v, Value::Lazy(_)) {
                    self.put(key, &v);
                }
                Ok(Memoized::Hit(v))
            }
        }
    }

    /// The value kept for `cx`'s state, or the one `evaluate` gives, kept for the next use
    pub(super) fn keep(&self, cx: &Ctx, evaluate: impl FnOnce() -> R<Value>) -> R<Value> {
        let Some(key) = MemoKey::capture(&self.vars, cx) else {
            return evaluate();
        };
        if let Some(StateResult::Value(v)) = self.lookup(&key) {
            return Ok(v);
        }
        let v = evaluate()?;
        self.put(key, &v);
        Ok(v)
    }

    /// The members kept for a quantifier over the value in `cx`'s state, or the key to keep the
    /// ones it lists under, captured before the evaluation
    pub(super) fn walked(&self, cx: &Ctx) -> Result<Items<Value>, Option<MemoKey>> {
        let key = MemoKey::capture(&self.vars, cx).ok_or(None)?;
        match self.walk.borrow().as_ref() {
            Some((kept, members)) if key.serves(kept) => Ok(members.clone()),
            _ => Err(Some(key)),
        }
    }

    pub(super) fn keep_walk(&self, key: MemoKey, members: &Items<Value>) {
        if members.iter().all(value::can_reuse) && key.unchanged() {
            *self.walk.borrow_mut() = Some((key, members.clone()));
        }
    }

    /// Keeps `val`, evaluated in the state `key` was captured from
    pub(crate) fn put(&self, key: MemoKey, val: &Value) {
        if value::can_reuse(val) && !val.needs_fingerprint_norm() && key.unchanged() {
            *self.last.borrow_mut() = Some((key, StateResult::Value(val.clone())));
        }
    }

    pub(super) fn store(&self, key: &MemoKey, result: StateResult) {
        if key.unchanged() {
            let key = MemoKey {
                vars: key.vars.clone(),
                stamp: key.stamp,
            };
            *self.last.borrow_mut() = Some((key, result));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_memo_serves_no_key_an_evaluation_would_normalize() {
        let b = value::Budget::TLC32_TEST;
        let names = value::Interner::default();
        let (a, z) = (names.atom("a"), names.atom("z"));
        let written = || {
            Value::insertion_record(
                vec![(z.clone(), Value::Int(1)), (a.clone(), Value::Int(2))],
                b,
            )
            .unwrap()
        };
        let sorted = Value::insertion_record(
            vec![(a.clone(), Value::Int(2)), (z.clone(), Value::Int(1))],
            b,
        )
        .unwrap();
        let memo = StateMemo::new(vec![VarId::from_index(0)], MemoShape::Map);
        let key = |v: &Value| {
            let state = [Value::Set(b.items(vec![v.clone()]).unwrap()), Value::Int(0)];
            MemoKey::capture(&memo.vars, &Ctx::succ(None, St::Full(&state))).expect("a strict key")
        };
        let served = |v: &Value| matches!(memo.lookup(&key(v)), Some(StateResult::Value(_)));

        // a value kept for a record as written serves the same record as written, which the
        // kept evaluation left as it was
        let rec = written();
        memo.put(key(&rec), &Value::Int(7));
        assert!(served(&rec));
        // and that record once normalized in place, which nothing can normalize again
        rec.normalize_order_in(value::Budget::TLC32_TEST).unwrap();
        assert_eq!(key(&rec).stamp.pending(), 0);
        assert!(served(&rec));

        // a value kept for a sorted record never serves an equal record still held as
        // written, which an evaluation could normalize where the kept one could not
        memo.put(key(&sorted), &Value::Int(7));
        assert!(served(&sorted));
        let pending = written();
        assert_eq!(key(&pending).stamp.pending(), 1);
        assert!(!served(&pending));
        pending
            .normalize_order_in(value::Budget::TLC32_TEST)
            .unwrap();
        assert!(served(&pending));

        // an evaluation that normalizes a key keeps nothing
        let memo = StateMemo::new(vec![VarId::from_index(0)], MemoShape::Quantifier);
        let fresh = written();
        let state = [fresh.clone(), Value::Int(0)];
        let before = MemoKey::capture(&memo.vars, &Ctx::succ(None, St::Full(&state))).unwrap();
        assert_eq!(before.stamp.pending(), 1);
        fresh.normalize_order_in(value::Budget::TLC32_TEST).unwrap();
        memo.put(before, &Value::TRUE);
        assert!(memo.last.borrow().is_none());
    }
}
