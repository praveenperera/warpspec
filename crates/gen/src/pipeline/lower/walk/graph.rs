//! A function held as a list of the keys it has, each with its value, in TLC's order. No value
//! depends on the order the keys arrived in, so equal functions have equal words

use warpspec_lir::build::{BlockBuilder, StagedLocal, StagedVal};
use warpspec_lir::ir::Int;
use warpspec_value::canon::CanonValue;

use super::super::compare::eq;
use super::super::rep::{Keys, Kind, Rep};
use super::super::stop::{LR, bug, carry};
use super::{Ctx, u64v};
use crate::pipeline::DeclineRule;
use crate::pipeline::core_ir::CoreVal;
use crate::pipeline::specialize::sorts;

/// A key and its value in the forms of another function
type ConvertEntry<'a> =
    dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal, StagedVal) -> LR<(StagedVal, StagedVal)> + 'a;

/// The form of one listed function
#[derive(Clone, Copy)]
pub(super) struct Graph<'r> {
    pub(super) keys: Keys,
    pub(super) key: &'r Rep,
    pub(super) range: &'r Rep,
    cap: u32,
}

impl<'r> Graph<'r> {
    /// The listed function `rep` is, none for any other form
    pub(super) fn of(rep: &'r Rep) -> Option<Self> {
        let Rep::Graph(keys, entry, cap) = rep else {
            return None;
        };
        let (key, range) = Rep::entry(entry)?;
        Some(Graph {
            keys: *keys,
            key,
            range,
            cap: *cap,
        })
    }

    /// How many keys `f` has
    pub(super) fn len(f: &StagedVal) -> LR<StagedVal> {
        Ok(f.clone().field(0)?)
    }

    fn part(f: &StagedVal, at: StagedVal, part: u32) -> LR<StagedVal> {
        Ok(f.clone().field(1)?.index(at)?.field(part)?)
    }

    /// The key at place `at` of `f`
    pub(super) fn key_at(f: &StagedVal, at: StagedVal) -> LR<StagedVal> {
        Self::part(f, at, 0)
    }

    /// The value at place `at` of `f`
    pub(super) fn value_at(f: &StagedVal, at: StagedVal) -> LR<StagedVal> {
        Self::part(f, at, 1)
    }
}

impl Ctx<'_> {
    /// Whether the function `f` has the key `key`, and the place it has or would take
    fn locate(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        g: Graph<'_>,
        f: &StagedVal,
        key: &StagedVal,
    ) -> LR<(StagedVal, StagedVal)> {
        let n = b.share("len", Graph::len(f)?)?;
        let lo = b.let_val("lo", u64v(0))?;
        let hi = b.let_val("hi", n.clone())?;
        carry(|held| {
            b.while_loop(lo.get().lt(hi.get())?, |b| {
                let middle = lo.get().wrapping_add(hi.get())?.shift_right(u64v(1))?;
                let middle = b.share("middle", middle)?;
                let other = held.hold(Graph::key_at(f, middle.clone()))?;
                let before = held.hold(self.l.less(b, g.key, other, key.clone()))?;
                let next = middle.clone().wrapping_add(u64v(1))?;
                b.if_else(
                    before,
                    |b| b.assign_local(&lo, next),
                    |b| b.assign_local(&hi, middle),
                )
            })
        })?;
        let found = b.let_val("found", StagedVal::bool(false))?;
        carry(|held| {
            b.if_then(lo.get().lt(n)?, |b| {
                let other = held.hold(Graph::key_at(f, lo.get()))?;
                let same = eq(b, g.key, &other, key, self.u())?;
                b.assign_local(&found, same)
            })
        })?;
        Ok((found.get(), lo.get()))
    }

    /// Whether `x` is a key of the function `f`, and its place there (0 when not)
    pub(super) fn graph_position(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        g: Graph<'_>,
        f: &StagedVal,
        x: &CoreVal,
    ) -> LR<(StagedVal, StagedVal)> {
        let Some((valid, key)) = self.graph_key(b, g, x)? else {
            return Ok((StagedVal::bool(false), u64v(0)));
        };
        let key = b.share("key", key)?;
        let (found, at) = self.locate(b, g, f, &key)?;
        let found = b.share("found", valid.and(found)?)?;
        let at = StagedVal::select(found.clone(), at, u64v(0))?;
        Ok((found, at))
    }

    /// The value `x` in the form of the keys, and whether any key may equal it. None for a
    /// constant no key of the form is
    fn graph_key(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        g: Graph<'_>,
        x: &CoreVal,
    ) -> LR<Option<(StagedVal, StagedVal)>> {
        if !self.u().comparable_key(g.keys, &sorts::of(x)) {
            return self.l.no(
                DeclineRule::IncompatibleRegisterForm,
                "a key of another shape than its function's keys",
            );
        }
        if let CoreVal::Static(c) = x {
            let key = g.key.konst(c, self.u())?;
            return Ok(key.map(|key| (StagedVal::bool(true), key)));
        }
        if let Keys::Scalar(k @ (Kind::Str | Kind::Model)) = g.keys {
            // a symbol may be of the other kind, which no key equals
            let (found, at) = self.position(b, x, k)?;
            return Ok(Some((found, at.cast(Int::U32)?)));
        }
        Ok(Some((StagedVal::bool(true), self.operand_in(b, x, g.key)?)))
    }

    /// Gives the function `out` the value `value` at `key`, in place of any it has there
    pub(super) fn enter(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        g: Graph<'_>,
        out: &StagedLocal,
        key: StagedVal,
        value: StagedVal,
    ) -> LR<()> {
        let key = b.share("key", key)?;
        let value = b.share("value", value)?;
        let (found, at) = self.locate(b, g, &out.get(), &key)?;
        carry(|held| {
            b.if_then(found.logical_not()?, |b| {
                let n = b.share("len", out.get().field(0)?)?;
                held.hold(self.guard_fail(b, n.clone().lt(u64v(u64::from(g.cap)))?, None))?;
                let to = b.let_val("move_to", n.clone())?;
                b.while_loop(to.get().gt(at.clone())?, |b| {
                    let from = to.get().wrapping_sub(u64v(1))?;
                    let entry = out.get().field(1)?.index(from.clone())?;
                    b.assign(out.place().field(1)?.index(to.get())?, entry)?;
                    b.assign_local(&to, from)
                })?;
                b.assign(out.place().field(0)?, n.wrapping_add(u64v(1))?)
            })
        })?;
        let entry = StagedVal::tuple(vec![key, value]);
        Ok(b.assign(out.place().field(1)?.index(at)?, entry)?)
    }

    /// A function with the values `parts` at the constant keys `keys`, each of which is known
    pub(super) fn graph_of(
        &self,
        g: Graph<'_>,
        parts: Vec<StagedVal>,
        keys: impl Iterator<Item = Option<CanonValue>>,
    ) -> LR<StagedVal> {
        let u = self.u();
        let mut entries = Vec::with_capacity(parts.len());
        for (part, key) in parts.into_iter().zip(keys) {
            let placed = key.and_then(|key| Some((u.key_index(g.keys, &key)?, key)));
            let Some((at, key)) = placed else {
                return self.l.no(
                    DeclineRule::IncompatibleRegisterForm,
                    "a function on a key no function the model holds has",
                );
            };
            let Some(key) = g.key.konst(&key, u)? else {
                return bug("a listed key outside the form of its sort");
            };
            entries.push((at, StagedVal::tuple(vec![key, part])));
        }
        if entries.len() > g.cap as usize {
            return bug("a function with more keys than its form has room for");
        }
        entries.sort_by_key(|(at, _)| *at);
        let entry = Rep::Tuple(vec![g.key.clone(), g.range.clone()]);
        let entries = entries.into_iter().map(|(_, entry)| entry).collect();
        Ok(Rep::seq(&entry, g.cap, entries, u)?)
    }

    /// The function `f` of form `from` in the listed form `to`, a part at a time
    pub(super) fn relisted(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        from: Graph<'_>,
        f: StagedVal,
        to: (&Rep, Graph<'_>),
        convert: &ConvertEntry<'_>,
    ) -> LR<StagedVal> {
        let (rep, to) = to;
        let f = b.share("fun_src", f)?;
        let n = b.share("len", Graph::len(&f)?)?;
        if from.cap > to.cap {
            self.guard_fail(b, n.clone().le(u64v(u64::from(to.cap)))?, None)?;
        }
        let out = b.let_val("fun_dst", rep.zero(self.u())?)?;
        b.assign(out.place().field(0)?, n.clone())?;
        // one order holds in every form of a key, so each entry keeps its place
        carry(|held| {
            b.for_range_val("i", u64v(0), n, |b, i| {
                let key = held.hold(Graph::key_at(&f, i.clone()))?;
                let value = held.hold(Graph::value_at(&f, i.clone()))?;
                let (key, value) = held.hold(convert(b, key, value))?;
                let entry = StagedVal::tuple(vec![key, value]);
                b.assign(out.place().field(1)?.index(i)?, entry)
            })
        })?;
        Ok(out.get())
    }
}
