//! The check that a state relates no two factors of a group too large to walk whole, where its
//! layout cannot tell
//!
//! A set of pairs may hold one value of `A` beside one of `B` in its layout while each pair a
//! state holds is of `A` or of `B` alone. So each state the search keeps is judged on its own,
//! as the interpreter judges it, by the rule of [`FactorSupport`]: a member of a set holds model
//! values of one factor at most, and what a function holds at a key a factor moves is of that
//! factor. Nothing else couples two factors
//!
//! [`FactorSupport`]: warpspec_sema::symmetry::FactorSupport

use warpspec_lir::build::{
    BlockBuilder, BuildResult, ConstRef, ModuleBuilder, StagedArg, StagedLocal, StagedVal as V,
};
use warpspec_lir::ir::{Pass, Ty};
use warpspec_sema::symmetry::FactorSupport;
use warpspec_value::canon::CanonValue;

use super::super::mask::{Bits, Way, each};
use super::super::rep::{Keys, Kind, Rep, index};
use super::super::stop::{LR, bug, carry};
use super::super::walk::{Lowering, u64v};
use super::super::words_ty;
use super::{Positions, has, holds_model, universes};
use crate::pipeline::symmetry::Group;

/// The function telling whether the factors of a state may be taken one after another
const SEPARABLE: &str = "symmetry_separable";

/// The tables of which factors move each value: [`UNMOVED`], [`SEVERAL`] or one more than the
/// factor's number, so a group may have any number of them
const MOVED: &str = "SYMMETRY_MOVED";

/// No factor moves the value
const UNMOVED: u64 = 0;

/// More than one factor moves the value
const SEVERAL: u64 = u64::MAX;

/// Emits [`SEPARABLE`] over the variables `checked`
pub(super) fn emit(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    group: &Group,
    checked: &[usize],
    words: u64,
) -> LR<()> {
    let guard = Guard::of(out, l, group, checked)?;
    carry(|held| {
        out.func(SEPARABLE, Ty::Bool, false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let mut b = f.body();
            let apart = b.let_val("apart", V::bool(true))?;
            for &i in checked {
                let rep = &l.var_reps[i];
                let value = held.hold(l.fields[i].read(&mut b, &s.get(), rep, l.u))?;
                let value = b.let_val(&format!("x{i}"), value)?;
                held.hold(guard.judge(&mut b, rep, &value.get(), &apart))?;
            }
            b.ret(apart.get())
        })
    })
}

/// Whether the factors of the state `t` may be taken one after another, after [`emit`]
pub(super) fn separable(b: &mut BlockBuilder<'_, '_>, t: &StagedLocal) -> BuildResult<V> {
    b.call(SEPARABLE, vec![StagedArg::local_ref(t)])
}

struct Guard<'a> {
    l: &'a Lowering<'a>,
    /// Of the model values and the strings beside them
    atoms: ConstRef,
    /// Of each listed universe some member may move
    positions: Vec<(Positions, ConstRef)>,
}

impl<'a> Guard<'a> {
    fn of(
        out: &mut ModuleBuilder,
        l: &'a Lowering<'a>,
        group: &Group,
        checked: &[usize],
    ) -> LR<Self> {
        let mut table = |name: &str, values: &[CanonValue]| {
            let moved: Vec<u64> = values
                .iter()
                .map(|v| match group.support_of(v) {
                    FactorSupport::None => UNMOVED,
                    FactorSupport::Single(f) => f as u64 + 1,
                    FactorSupport::Separable | FactorSupport::Coupled => SEVERAL,
                })
                .collect();
            out.add_u64_table(name, &moved)
        };
        let atoms = match l.u.values(Kind::Symbol) {
            [] => l.u.values(Kind::Model),
            symbols => symbols,
        };
        let atoms = table(MOVED, atoms)?;
        let mut listed = Vec::new();
        for &i in checked {
            universes(&l.var_reps[i], l.u, &mut listed);
        }
        let mut positions = Vec::with_capacity(listed.len());
        for id in listed {
            let values = match id {
                Positions::Mask(id) => l.u.universe(id).values(),
                Positions::Keys(c) => l.u.keys(Keys::Compound(c)),
            };
            let name = format!("{MOVED}_{}", positions.len());
            positions.push((id, table(&name, values)?));
        }
        Ok(Self {
            l,
            atoms,
            positions,
        })
    }

    fn positions(&self, id: Positions) -> LR<&ConstRef> {
        match self.positions.iter().find(|(held, _)| *held == id) {
            Some((_, table)) => Ok(table),
            None => bug("a moving universe without a table of the factors that move it"),
        }
    }

    /// The table of the keys of a function, none where no member moves one
    fn keys(&self, keys: Keys) -> LR<Option<&ConstRef>> {
        match keys {
            Keys::Scalar(Kind::Model | Kind::Symbol) => Ok(Some(&self.atoms)),
            Keys::Scalar(Kind::Bool | Kind::Int | Kind::Str) => Ok(None),
            Keys::Compound(c) => Positions::compound(c, self.l.u)
                .map(|id| self.positions(id))
                .transpose(),
        }
    }

    /// Clears `apart` where `x` relates two factors
    fn judge(&self, b: &mut BlockBuilder<'_, '_>, rep: &Rep, x: &V, apart: &StagedLocal) -> LR<()> {
        if !holds_model(rep, self.l.u) {
            return Ok(());
        }
        match rep {
            Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) => Ok(()),
            Rep::Graph(..) => bug("a listed function in a state"),
            Rep::Handle => bug("a handle in a state taken by factors"),
            Rep::Mask(id) => {
                let table = self.positions(Positions::Mask(*id))?;
                let Some(bits) = Bits::of(rep, x, self.l.u)? else {
                    return bug("a set of bits without words");
                };
                Ok(each(b, &bits, &Way::Up, x, &mut |b, at| {
                    let moved = b.share("moved", table.val().index(at)?)?;
                    keep(b, apart, at_most_one(moved)?)
                })?)
            }
            Rep::Members(e, _) => self.each_slot(b, x, &mut |b, member| {
                let moved = b.let_val("moved", u64v(UNMOVED))?;
                self.moved(b, e, &member, &moved)?;
                Ok(keep(b, apart, at_most_one(moved.get())?)?)
            }),
            Rep::Seq(e, _) => self.each_slot(b, x, &mut |b, item| self.judge(b, e, &item, apart)),
            Rep::Tuple(_) | Rep::Record(_) | Rep::Variants(_) => {
                self.each_part(b, rep, x, &mut |b, part, v| self.judge(b, part, v, apart))
            }
            Rep::Fun(keys, e) => {
                let table = self.keys(*keys)?;
                self.each_entry(b, *keys, x, &mut |b, key, value| {
                    let Some(table) = table else {
                        return self.judge(b, e, &value, apart);
                    };
                    let key = b.share("key_moved", table.val().index(key)?)?;
                    let moved = b.let_val("moved", u64v(UNMOVED))?;
                    self.moved(b, e, &value, &moved)?;
                    let inner = moved.get();
                    let own = inner
                        .clone()
                        .eq(u64v(UNMOVED))?
                        .or(inner.eq(key.clone())?)?;
                    let own = own.and(at_most_one(key.clone())?)?;
                    carry(|held| {
                        b.if_else(
                            key.eq(u64v(UNMOVED))?,
                            |b| held.hold(self.judge(b, e, &value, apart)),
                            |b| keep(b, apart, own),
                        )
                    })
                })
            }
        }
    }

    /// Joins to `moved` the factors that move `x`
    fn moved(&self, b: &mut BlockBuilder<'_, '_>, rep: &Rep, x: &V, moved: &StagedLocal) -> LR<()> {
        let u = self.l.u;
        if !holds_model(rep, u) {
            return Ok(());
        }
        let add = |b: &mut BlockBuilder<'_, '_>, table: &ConstRef, at: V| {
            let by = table.val().index(at)?;
            b.assign_local(moved, join(moved.get(), by)?)
        };
        match rep {
            Rep::Bool | Rep::Int => Ok(()),
            Rep::Graph(..) => bug("a listed function in a state"),
            Rep::Handle => bug("a handle in a state taken by factors"),
            Rep::Atom(_) => {
                let at = x.clone().cast(warpspec_lir::ir::Int::U64)?;
                Ok(add(b, &self.atoms, at)?)
            }
            Rep::Set(_) | Rep::Mask(_) => {
                let table = match rep {
                    Rep::Mask(id) => self.positions(Positions::Mask(*id))?,
                    _ => &self.atoms,
                };
                let Some(bits) = Bits::of(rep, x, u)? else {
                    return bug("a set of bits without words");
                };
                Ok(each(b, &bits, &Way::Up, x, &mut |b, at| add(b, table, at))?)
            }
            Rep::Members(e, _) | Rep::Seq(e, _) => {
                self.each_slot(b, x, &mut |b, item| self.moved(b, e, &item, moved))
            }
            Rep::Tuple(_) | Rep::Record(_) | Rep::Variants(_) => {
                self.each_part(b, rep, x, &mut |b, part, v| self.moved(b, part, v, moved))
            }
            Rep::Fun(keys, e) => {
                let table = self.keys(*keys)?;
                self.each_entry(b, *keys, x, &mut |b, key, value| {
                    if let Some(table) = table {
                        add(b, table, key)?;
                    }
                    self.moved(b, e, &value, moved)
                })
            }
        }
    }

    /// Runs `body` on each item of a sequence or member of a set held as its members
    fn each_slot(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &V,
        body: &mut dyn FnMut(&mut BlockBuilder<'_, '_>, V) -> LR<()>,
    ) -> LR<()> {
        carry(|held| {
            b.for_range_val("at", u64v(0), x.clone().field(0)?, |b, i| {
                let item = b.share("item", x.clone().field(1)?.index(i)?)?;
                held.hold(body(b, item))
            })
        })
    }

    /// Runs `body` on each part of a tuple or record, of the live alternative alone where there
    /// are some
    fn each_part(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        x: &V,
        body: &mut dyn FnMut(&mut BlockBuilder<'_, '_>, &Rep, &V) -> LR<()>,
    ) -> LR<()> {
        let parts: Vec<&Rep> = match rep {
            Rep::Tuple(parts) => parts.iter().collect(),
            Rep::Record(fields) => fields.iter().map(|(_, r)| r).collect(),
            Rep::Variants(rows) => {
                for (i, row) in rows.iter().enumerate() {
                    let live = x.clone().field(0)?.eq(V::u32(index(i)?))?;
                    let value = x.clone().field(index(i + 1)?)?;
                    carry(|held| b.if_then(live, |b| held.hold(body(b, row, &value))))?;
                }
                return Ok(());
            }
            _ => return bug("the parts of a value without any"),
        };
        for (i, part) in parts.into_iter().enumerate() {
            let value = x.clone().field(index(i)?)?;
            body(b, part, &value)?;
        }
        Ok(())
    }

    /// Runs `body` on the position of each key a function has and what it holds there
    fn each_entry(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        keys: Keys,
        x: &V,
        body: &mut dyn FnMut(&mut BlockBuilder<'_, '_>, V, V) -> LR<()>,
    ) -> LR<()> {
        let count = self.l.u.keys(keys).len() as u64;
        carry(|held| {
            b.for_range_val("key", u64v(0), u64v(count), |b, i| {
                b.if_then(has(&x.clone().field(0)?, &i)?, |b| {
                    let value = b.share("value", x.clone().field(1)?.index(i.clone())?)?;
                    held.hold(body(b, i, value))
                })
            })
        })
    }
}

/// Clears `apart` where `ok` does not hold
fn keep(b: &mut BlockBuilder<'_, '_>, apart: &StagedLocal, ok: V) -> BuildResult<()> {
    b.assign_local(apart, apart.get().and(ok)?)
}

/// The factors that move a value one of whose parts `a` move and the other `b`
fn join(a: V, b: V) -> BuildResult<V> {
    let same = b.clone().eq(u64v(UNMOVED))?.or(a.clone().eq(b.clone())?)?;
    let either = V::select(same, a.clone(), u64v(SEVERAL))?;
    V::select(a.eq(u64v(UNMOVED))?, b, either)
}

/// Whether `moved` is one factor or none
fn at_most_one(moved: V) -> BuildResult<V> {
    moved.ne(u64v(SEVERAL))
}
