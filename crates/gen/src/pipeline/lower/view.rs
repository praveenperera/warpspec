//! Structural keys for VIEW, independent of state offsets, field widths and padding
//!
//! The low word hashes the projected value structurally in TLC order using the same
//! splitmix64 tags and list mixer as the reference value crate (always listing set elements rather
//! than using its O(1) contiguous-interval shortcut). The second word mixes the canonical
//! packed projection independently. Neither word replaces the concrete row passed to the search

use warpspec_lir::build::{BlockBuilder, BuildResult, StagedLocal, StagedVal as V};
use warpspec_lir::ir::Int;
use warpspec_value::canon::{CanonValue, Node};

use super::mask::{Bits, Present, Way, each};
use super::mix;
use super::rep::{Rep, index};
use super::stop::{LR, bug, carry};
use super::walk::{Lowering, u64v};
use crate::pipeline::types::DeclineRule;

const BOOL: u64 = 0x9e37_79b9_7f4a_7c15;
const INT: u64 = 0x6a09_e667_f3bc_c908;
const STR: u64 = 0xbb67_ae85_84ca_a73b;
const MODEL: u64 = 0x3c6e_f372_fe94_f82b;
const SET: u64 = 0xa54f_f53a_5f1d_36f1;
const SEQ: u64 = 0x510e_527f_ade6_82d1;
const FUN: u64 = 0x1f83_d9ab_fb41_bd6b;
const LIST: u64 = 0x243f_6a88_85a3_08d3;

pub(super) const STEPS: [(u32, u64); 2] =
    [(30, 0xbf58_476d_1ce4_e5b9), (27, 0x94d0_49bb_1331_11eb)];

fn mix_u64(mut x: u64) -> u64 {
    for (shift, factor) in STEPS {
        x ^= x >> shift;
        x = x.wrapping_mul(factor);
    }
    x ^ (x >> 31)
}

fn add(b: &mut BlockBuilder<'_, '_>, h: &StagedLocal, v: V) -> BuildResult<()> {
    mix(b, h, v, &STEPS, 31)
}

fn start(b: &mut BlockBuilder<'_, '_>, tag: u64, v: V) -> BuildResult<StagedLocal> {
    let h = b.let_val("hash", u64v(tag))?;
    add(b, &h, v)?;
    Ok(h)
}

fn pair(b: &mut BlockBuilder<'_, '_>, key: V, value: V) -> BuildResult<V> {
    let h = b.let_val("pair", key)?;
    let rotated = value
        .clone()
        .shift_left(V::u32(32))?
        .bit_or(value.shift_right(V::u32(32))?)?;
    add(b, &h, rotated)?;
    Ok(h.get())
}

fn nonzero(x: V) -> BuildResult<V> {
    V::select(x.clone().eq(u64v(0))?, u64v(1), x)
}

fn finish(b: &mut BlockBuilder<'_, '_>, tag: u64, list: StagedLocal) -> BuildResult<V> {
    Ok(start(b, tag, nonzero(list.get())?)?.get())
}

fn scalar_u64(c: &CanonValue) -> LR<u64> {
    let (tag, bits) = match c.node() {
        Node::Bool(v) => (BOOL, u64::from(v)),
        Node::Int(i) => (INT, i64::from(i) as u64),
        Node::Str(n) => (STR, u64::from(n.rank())),
        Node::Model(n) => (MODEL, u64::from(n.rank())),
        _ => return bug("a compound value in a scalar universe"),
    };
    Ok(mix_u64(tag ^ bits))
}

impl Lowering<'_> {
    /// Hash exactly the active parts of a checked projection, in TLC order
    pub(super) fn view_hash(&self, b: &mut BlockBuilder<'_, '_>, x: V, rep: &Rep) -> LR<V> {
        let x = b.share("projected", x)?;
        match rep {
            Rep::Bool => Ok(V::select(x, u64v(mix_u64(BOOL ^ 1)), u64v(mix_u64(BOOL)))?),
            Rep::Int => Ok(start(b, INT, x.cast(Int::U64)?)?.get()),
            Rep::Atom(k) => {
                let hashes = self
                    .u
                    .values(*k)
                    .iter()
                    .map(|v| Ok(u64v(scalar_u64(v)?)))
                    .collect::<LR<Vec<_>>>()?;
                let table = V::array(warpspec_lir::ir::Ty::Int(Int::U64), hashes)?;
                Ok(table.index(x.cast(Int::U64)?)?)
            }
            Rep::Members(elem, _) => {
                let n = x.clone().field(0)?;
                let h = start(b, LIST, n.clone())?;
                carry(|held| {
                    b.for_range_val("member", u64v(0), n, |b, i| {
                        let child = held.hold(self.view_hash(b, x.field(1)?.index(i)?, elem))?;
                        add(b, &h, child)
                    })
                })?;
                Ok(finish(b, SET, h)?)
            }
            Rep::Seq(elem, spec) => {
                if let Some(id) = spec.pack {
                    let pack = self.u.seq_pack(id);
                    let n = pack.len(&x)?;
                    let h = start(b, LIST, n.clone())?;
                    carry(|held| {
                        b.for_range_val("member", u64v(0), n, |b, i| {
                            let item = pack.get(b, &x, i)?;
                            let child = held.hold(self.view_hash(b, item, elem))?;
                            add(b, &h, child)
                        })
                    })?;
                    return Ok(finish(b, SEQ, h)?);
                }
                let n = x.clone().field(0)?;
                let h = start(b, LIST, n.clone())?;
                carry(|held| {
                    b.for_range_val("member", u64v(0), n, |b, i| {
                        let child = held.hold(self.view_hash(b, x.field(1)?.index(i)?, elem))?;
                        add(b, &h, child)
                    })
                })?;
                Ok(finish(b, SEQ, h)?)
            }
            Rep::Tuple(parts) => {
                let h = b.let_val("hash", u64v(mix_u64(LIST ^ parts.len() as u64)))?;
                for (i, r) in parts.iter().enumerate() {
                    let child = self.view_hash(b, x.clone().field(index(i)?)?, r)?;
                    add(b, &h, child)?;
                }
                Ok(finish(b, SEQ, h)?)
            }
            Rep::Record(fields) => {
                let h = b.let_val("hash", u64v(mix_u64(LIST ^ fields.len() as u64)))?;
                for i in self.record_order(fields)? {
                    let (name, r) = &fields[i];
                    let Some(name) = self.tree.names().get(name) else {
                        return bug("unranked VIEW field");
                    };
                    let key = u64v(mix_u64(STR ^ u64::from(name.rank())));
                    let child = self.view_hash(b, x.clone().field(index(i)?)?, r)?;
                    let entry = pair(b, key, child)?;
                    add(b, &h, entry)?;
                }
                Ok(finish(b, FUN, h)?)
            }
            Rep::Set(k) => {
                let values = self.u.values(*k);
                let h = self.view_masked(b, x, Present::of(values.len()), values, None)?;
                Ok(finish(b, SET, h)?)
            }
            Rep::Fun(k, r) => {
                let values = x.clone().field(1)?;
                let (held, keys) = (b.share("keys", x.field(0)?)?, self.u.keys(*k));
                let present = self.u.present(*k);
                let h = self.view_masked(b, held, present, keys, Some((&values, &**r)))?;
                Ok(finish(b, FUN, h)?)
            }
            // the layout holds such a part of a VIEW in the arena, which no VIEW may read
            Rep::Graph(..) => self.no(
                DeclineRule::ViewOfChangingDomain,
                "a VIEW of a function built at run time",
            ),
            Rep::Variants(rows) => {
                let h = b.let_val("variant", u64v(0))?;
                for (i, row) in rows.iter().enumerate() {
                    let here = x.clone().field(0)?.eq(V::u32(index(i)?))?;
                    carry(|held| {
                        b.if_then(here, |b| {
                            let v =
                                held.hold(self.view_hash(b, x.clone().field(index(i + 1)?)?, row))?;
                            b.assign_local(&h, v)
                        })
                    })?;
                }
                Ok(h.get())
            }
            Rep::Mask(id) => {
                let universe = self.u.universe(*id);
                let Some(bits) = Bits::of(rep, &x, self.u)? else {
                    return bug("a set of bits without words");
                };
                let n = bits.clone().count()?.cast(Int::U64)?;
                let h = start(b, LIST, n)?;
                carry(|held| {
                    each(b, &bits, &Way::Up, &x, &mut |b, at| {
                        let member = universe.member(b, &at, self.u)?;
                        let child = held.hold(self.view_hash(b, member, universe.rep()))?;
                        add(b, &h, child)
                    })
                })?;
                Ok(finish(b, SET, h)?)
            }
            Rep::Handle => self.no(
                DeclineRule::IncompatibleRegisterForm,
                "a VIEW handle without a proven structural key",
            ),
        }
    }

    /// Hash the values of `universe` that `held` of form `present` has, in TLC order, each paired with
    /// what `values` holds at its position where the mask is a function's domain
    fn view_masked(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        held: V,
        present: Present,
        universe: &[CanonValue],
        values: Option<(&V, &Rep)>,
    ) -> LR<StagedLocal> {
        let n = present.bits(&held)?.count()?.cast(Int::U64)?;
        let h = start(b, LIST, n)?;
        for (i, key) in universe.iter().enumerate() {
            let member = present.has(held.clone(), &u64v(i as u64))?;
            carry(|held| {
                b.if_then(member, |b| {
                    let key = u64v(held.hold(constant_u64(key))?);
                    let item = match values {
                        Some((values, r)) => {
                            let value = values.clone().index(u64v(i as u64))?;
                            let value = held.hold(self.view_hash(b, value, r))?;
                            pair(b, key, value)?
                        }
                        None => key,
                    };
                    add(b, &h, item)
                })
            })?;
        }
        Ok(h)
    }
}

/// Hash a proven arena value by content. The id is only a selector into the seeded
/// alternatives: it has no meaning outside the arena that constructed it
fn constant_u64(v: &CanonValue) -> LR<u64> {
    let finish_u64 = |tag: u64, h: u64| mix_u64(tag ^ if h == 0 { 1 } else { h });
    let pair_u64 = |key: u64, value: u64| mix_u64(key ^ value.rotate_left(32));
    match v.node() {
        Node::Set(xs) | Node::Unsorted(xs) | Node::Seq(xs) => {
            let tag = if matches!(v.node(), Node::Set(_)) {
                SET
            } else {
                SEQ
            };
            let mut h = mix_u64(LIST ^ xs.len() as u64);
            for x in xs {
                h = mix_u64(h ^ constant_u64(x)?);
            }
            Ok(finish_u64(tag, h))
        }
        Node::Rec(fs) => {
            let mut h = mix_u64(LIST ^ fs.len() as u64);
            for (name, value) in fs {
                let key = mix_u64(STR ^ u64::from(name.rank()));
                let value = constant_u64(value)?;
                h = mix_u64(h ^ pair_u64(key, value));
            }
            Ok(finish_u64(FUN, h))
        }
        Node::Fun(graph) => {
            let mut h = mix_u64(LIST ^ graph.len() as u64);
            for (key, value) in graph {
                let key = constant_u64(key)?;
                let value = constant_u64(value)?;
                h = mix_u64(h ^ pair_u64(key, value));
            }
            Ok(finish_u64(FUN, h))
        }
        _ => scalar_u64(v),
    }
}

impl super::walk::ViewShape<'_> {
    /// Select by canonical identity, not TLC's partial equality across different sorts
    pub(super) fn match_value(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: &V,
        u: &super::rep::Universes,
        values: &[CanonValue],
        hash: Option<&StagedLocal>,
    ) -> LR<V> {
        let found = b.let_val("known", V::bool(false))?;
        for value in values {
            let Some(key) = self.rep.konst(value, u)? else {
                return Err(DeclineRule::IncompatibleRegisterForm
                    .with_detail("an unrepresentable interned VIEW value")
                    .into());
            };
            let same = super::compare::eq(b, &self.rep, x, &key, u)?;
            carry(|held| {
                b.if_then(same, |b| {
                    if let Some(out) = hash {
                        let h = u64v(held.hold(constant_u64(value))?);
                        b.assign_local(out, h)?;
                    }
                    b.assign_local(&found, V::bool(true))
                })
            })?;
        }
        Ok(found.get())
    }
}
