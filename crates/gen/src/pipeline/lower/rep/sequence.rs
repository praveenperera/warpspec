//! The packed element every sequence of a sort shares

use std::collections::BTreeMap;

use warpspec_value::canon::{CanonValue, Node};

use super::bounds::ValInfo;
use super::packed::{PackedElem, SeqPack};
use super::{Kind, PackId, Universes};
use crate::pipeline::core_ir::{CoreProgram, Sort};
use crate::pipeline::symmetry::Group;
use crate::pipeline::types::{LayoutPlan, VarRepr};

/// Capacity and storage form of a sequence register
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SeqSpec {
    pub cap: u32,
    pub pack: Option<PackId>,
}

impl SeqSpec {
    /// An unpacked array-backed sequence register of at most `cap` elements
    pub const fn unpacked(cap: u32) -> Self {
        Self { cap, pack: None }
    }

    /// A bit-packed sequence register of at most `cap` elements
    pub const fn packed(cap: u32, id: PackId) -> Self {
        Self {
            cap,
            pack: Some(id),
        }
    }
}

/// Bit width needed to hold every integer in `min..=max` when the span fits in 32 bits
fn bits_for_span(min: i64, max: i64) -> Option<u32> {
    if max < min {
        return None;
    }
    let span = i128::from(max) - i128::from(min);
    if span > i128::from(u32::MAX) {
        return None;
    }
    let bits = if span == 0 {
        0
    } else {
        64 - (span as u64).leading_zeros()
    };
    (bits <= 32).then_some(bits)
}

/// Bit width needed to hold `0..count` (`count >= 1`)
fn bits_for_count(count: usize) -> Option<u32> {
    if count == 0 {
        return None;
    }
    let max = u64::try_from(count - 1).ok()?;
    let bits = if max == 0 {
        0
    } else {
        64 - max.leading_zeros()
    };
    (bits <= 32).then_some(bits)
}

/// Element value bounds collected from state layouts and static constants for one sequence sort
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::pipeline::lower) enum ElemBounds {
    Bool,
    Atom(Option<Vec<CanonValue>>),
    Int { min: i64, max: i64 },
    Tuple(Vec<ElemBounds>),
    Record(BTreeMap<String, ElemBounds>),
    Unsupported,
}

impl ElemBounds {
    pub(in crate::pipeline::lower) fn from_repr(sort: &Sort, repr: &VarRepr) -> Self {
        match (sort, repr) {
            (Sort::Bool, VarRepr::Bool) => Self::Bool,
            (Sort::Str | Sort::Model | Sort::Symbol, VarRepr::Enum { values, .. }) => {
                if values.is_empty() {
                    Self::Atom(None)
                } else {
                    Self::Atom(Some(values.clone()))
                }
            }
            (Sort::Int, VarRepr::Int { min, max, .. }) => Self::Int {
                min: *min,
                max: *max,
            },
            (Sort::Int, VarRepr::Enum { values, .. }) => {
                let mut bounds: Option<(i64, i64)> = None;
                for v in values {
                    let Node::Int(i) = v.node() else {
                        return Self::Unsupported;
                    };
                    let n = i64::from(i);
                    bounds = Some(match bounds {
                        Some((lo, hi)) => (lo.min(n), hi.max(n)),
                        None => (n, n),
                    });
                }
                match bounds {
                    Some((min, max)) => Self::Int { min, max },
                    None => Self::Unsupported,
                }
            }
            (Sort::Tuple(ss), VarRepr::Tuple(rs)) if ss.len() == rs.len() => Self::Tuple(
                ss.iter()
                    .zip(rs)
                    .map(|(s, r)| Self::from_repr(s, r))
                    .collect(),
            ),
            (Sort::Record(fs), VarRepr::Record(rs)) if fs.len() == rs.len() => {
                let mut map = BTreeMap::new();
                for (name, s) in fs {
                    let Some((_, r)) = rs.iter().find(|(n, _)| n == name) else {
                        return Self::Unsupported;
                    };
                    map.insert(name.clone(), Self::from_repr(s, r));
                }
                Self::Record(map)
            }
            _ => Self::Unsupported,
        }
    }

    /// Bounds for sorts that need no layout integer range (`Bool` and `Atom` trees)
    fn default_for_sort(sort: &Sort) -> Option<Self> {
        match sort {
            Sort::Bool => Some(Self::Bool),
            Sort::Str | Sort::Model | Sort::Symbol => Some(Self::Atom(None)),
            Sort::Tuple(xs) if !xs.is_empty() => Some(Self::Tuple(
                xs.iter()
                    .map(Self::default_for_sort)
                    .collect::<Option<_>>()?,
            )),
            Sort::Record(fs) if !fs.is_empty() => Some(Self::Record(
                fs.iter()
                    .map(|(n, s)| Some((n.clone(), Self::default_for_sort(s)?)))
                    .collect::<Option<_>>()?,
            )),
            Sort::Bottom
            | Sort::Int
            | Sort::Set(_)
            | Sort::Seq(_)
            | Sort::Tuple(_)
            | Sort::Record(_)
            | Sort::Variants(_)
            | Sort::Function { .. }
            | Sort::Dynamic => None,
        }
    }

    pub(in crate::pipeline::lower) fn union(&mut self, other: &Self) -> bool {
        match (self, other) {
            (Self::Bool, Self::Bool) => false,
            (Self::Atom(a), Self::Atom(b)) => match (a, b) {
                (None, _) => false,
                (slot @ Some(_), None) => {
                    *slot = None;
                    true
                }
                (slot @ Some(_), Some(bs)) => {
                    let Some(xs) = slot.as_mut() else {
                        return false;
                    };
                    let before = xs.len();
                    for v in bs {
                        if !xs.contains(v) {
                            xs.push(v.clone());
                        }
                    }
                    if xs.len() > 16 {
                        *slot = None;
                        true
                    } else {
                        xs.len() != before
                    }
                }
            },
            (
                Self::Int {
                    min: a_lo,
                    max: a_hi,
                },
                Self::Int {
                    min: b_lo,
                    max: b_hi,
                },
            ) => {
                let lo = (*a_lo).min(*b_lo);
                let hi = (*a_hi).max(*b_hi);
                let changed = lo != *a_lo || hi != *a_hi;
                *a_lo = lo;
                *a_hi = hi;
                changed
            }
            (Self::Tuple(xs), Self::Tuple(ys)) if xs.len() == ys.len() => {
                let mut changed = false;
                for (x, y) in xs.iter_mut().zip(ys) {
                    changed |= x.union(y);
                }
                changed
            }
            (Self::Record(fs), Self::Record(gs))
                if fs.len() == gs.len() && fs.keys().eq(gs.keys()) =>
            {
                let mut changed = false;
                for (x, y) in fs.values_mut().zip(gs.values()) {
                    changed |= x.union(y);
                }
                changed
            }
            (Self::Unsupported, _) => false,
            (slot, _) => {
                *slot = Self::Unsupported;
                true
            }
        }
    }

    pub(in crate::pipeline::lower) fn from_val_info(sort: &Sort, info: &ValInfo) -> Self {
        match (sort, info) {
            (Sort::Bool, _) => Self::Bool,
            (Sort::Str | Sort::Model | Sort::Symbol, ValInfo::Atom(subset)) => {
                Self::Atom(subset.clone())
            }
            (Sort::Str | Sort::Model | Sort::Symbol, _) => Self::Atom(None),
            (Sort::Int, ValInfo::Int { min, max }) => Self::Int {
                min: *min,
                max: *max,
            },
            (Sort::Int, _) => Self::Unsupported,
            (Sort::Tuple(ss), ValInfo::Tuple(vs)) if ss.len() == vs.len() => Self::Tuple(
                ss.iter()
                    .zip(vs)
                    .map(|(s, v)| Self::from_val_info(s, v))
                    .collect(),
            ),
            (Sort::Tuple(ss), _) => Self::Tuple(
                ss.iter()
                    .map(|s| Self::from_val_info(s, &ValInfo::Unknown))
                    .collect(),
            ),
            (Sort::Record(fs), ValInfo::Record(vs)) if fs.len() == vs.len() => {
                let mut map = BTreeMap::new();
                for (name, s) in fs {
                    let v = vs.get(name).unwrap_or(&ValInfo::Unknown);
                    map.insert(name.clone(), Self::from_val_info(s, v));
                }
                Self::Record(map)
            }
            (Sort::Record(fs), _) => Self::Record(
                fs.iter()
                    .map(|(name, s)| (name.clone(), Self::from_val_info(s, &ValInfo::Unknown)))
                    .collect(),
            ),
            _ => Self::Unsupported,
        }
    }

    fn build_packed(&self, sort: &Sort, u: &Universes) -> Option<PackedElem> {
        let elem = match (self, sort) {
            (Self::Bool, Sort::Bool) => PackedElem::Bool,
            (Self::Atom(subset), Sort::Str | Sort::Model | Sort::Symbol) => {
                let kind = match sort {
                    Sort::Str => Kind::Str,
                    Sort::Model => Kind::Model,
                    Sort::Symbol => Kind::Symbol,
                    Sort::Bottom
                    | Sort::Bool
                    | Sort::Int
                    | Sort::Set(_)
                    | Sort::Seq(_)
                    | Sort::Tuple(_)
                    | Sort::Record(_)
                    | Sort::Variants(_)
                    | Sort::Function { .. }
                    | Sort::Dynamic => return None,
                };
                let all = u.values(kind);
                let enum_elem = subset
                    .as_ref()
                    .filter(|vals| !vals.is_empty() && vals.len() <= 16)
                    .and_then(|vals| {
                        let mut ranks: Vec<u32> = vals
                            .iter()
                            .map(|v| {
                                all.iter()
                                    .position(|x| x == v)
                                    .and_then(|p| u32::try_from(p).ok())
                            })
                            .collect::<Option<_>>()?;
                        ranks.sort_unstable();
                        ranks.dedup();
                        if ranks.len() >= all.len() || !ranks.iter().all(|&r| r < 64) {
                            return None;
                        }
                        let bits = bits_for_count(ranks.len())?;
                        let rank_mask = ranks.iter().fold(0u64, |acc, &r| acc | (1u64 << r));
                        Some(PackedElem::Enum {
                            kind,
                            bits,
                            ranks,
                            rank_mask,
                        })
                    });
                match enum_elem {
                    Some(pe) => pe,
                    None => {
                        let count = all.len();
                        let bits = bits_for_count(count)?;
                        PackedElem::Atom {
                            kind,
                            bits,
                            count: u32::try_from(count).ok()?,
                        }
                    }
                }
            }
            (Self::Int { min, max }, Sort::Int) => {
                let bits = bits_for_span(*min, *max)?;
                PackedElem::Int {
                    min: *min,
                    max: *max,
                    bits,
                }
            }
            (Self::Tuple(bs), Sort::Tuple(ss)) if bs.len() == ss.len() && !ss.is_empty() => {
                let mut parts = Vec::with_capacity(bs.len());
                let mut off = 0u32;
                for (b, s) in bs.iter().zip(ss) {
                    let pe = b.build_packed(s, u)?;
                    let w = pe.bits();
                    parts.push((off, pe));
                    off = off.checked_add(w)?;
                }
                if off > 32 {
                    return None;
                }
                PackedElem::Tuple(parts)
            }
            (Self::Record(bs), Sort::Record(ss))
                if bs.len() == ss.len() && !ss.is_empty() && bs.keys().eq(ss.keys()) =>
            {
                let mut parts = Vec::with_capacity(bs.len());
                let mut off = 0u32;
                for (b, s) in bs.values().zip(ss.values()) {
                    let pe = b.build_packed(s, u)?;
                    let w = pe.bits();
                    parts.push((off, pe));
                    off = off.checked_add(w)?;
                }
                if off > 32 {
                    return None;
                }
                PackedElem::Record(parts)
            }
            _ => return None,
        };
        (elem.bits() <= 32).then_some(elem)
    }
}

/// Whether `sort` holds a value that `SYMMETRY` may permute (`Model`, `Symbol`, or `Dynamic`)
fn holds_sym_sort(sort: &Sort) -> bool {
    match sort {
        Sort::Model | Sort::Symbol | Sort::Dynamic => true,
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str => false,
        Sort::Set(e) | Sort::Seq(e) => holds_sym_sort(e),
        Sort::Tuple(xs) => xs.iter().any(holds_sym_sort),
        Sort::Record(fs) => fs.values().any(holds_sym_sort),
        Sort::Variants(rows) => rows.iter().any(|fs| fs.values().any(holds_sym_sort)),
        Sort::Function { dom, range } => holds_sym_sort(dom) || holds_sym_sort(range),
    }
}

/// Collects sequence and set sorts nested anywhere inside `sort`
pub(in crate::pipeline::lower) fn collection_sorts(sort: &Sort, out: &mut Vec<Sort>) {
    match sort {
        Sort::Seq(e) | Sort::Set(e) => {
            if !out.contains(sort) {
                out.push(sort.clone());
            }
            collection_sorts(e, out);
        }
        Sort::Tuple(xs) => xs.iter().for_each(|x| collection_sorts(x, out)),
        Sort::Record(fs) => fs.values().for_each(|x| collection_sorts(x, out)),
        Sort::Variants(rows) => rows
            .iter()
            .flat_map(|fs| fs.values())
            .for_each(|x| collection_sorts(x, out)),
        Sort::Function { dom, range } => {
            collection_sorts(dom, out);
            collection_sorts(range, out);
        }
        Sort::Bottom
        | Sort::Bool
        | Sort::Int
        | Sort::Str
        | Sort::Symbol
        | Sort::Model
        | Sort::Dynamic => {}
    }
}

impl Universes {
    /// Assigns compact bit-packed representations to every eligible sequence sort
    pub(in crate::pipeline::lower) fn build_seq_packs(
        &mut self,
        program: &CoreProgram,
        layout: &LayoutPlan,
        static_sorts: &[Sort],
        symmetry: Option<&Group>,
    ) {
        let mut all = Vec::new();
        for sort in program
            .temps
            .iter()
            .chain(
                layout
                    .schema
                    .vars
                    .iter()
                    .chain(layout.view.iter().flat_map(|v| &v.vars))
                    .map(|v| &v.sort),
            )
            .chain(static_sorts)
            .chain(self.rooms.sequences())
        {
            collection_sorts(sort, &mut all);
        }
        for sort in all {
            let Sort::Seq(ref elem) = sort else {
                continue;
            };
            let cap = self.rooms.seq_cap(&sort);
            if cap == 0 {
                continue;
            }
            // keep sequences holding permutable model atoms unpacked so symmetry needs no change
            if symmetry.is_some() && holds_sym_sort(elem) {
                continue;
            }
            let Some(bounds) = self
                .rooms
                .bounds(&sort)
                .cloned()
                .or_else(|| ElemBounds::default_for_sort(elem))
            else {
                continue;
            };
            let Some(pe) = bounds.build_packed(elem, self) else {
                continue;
            };
            let Some(pack) = SeqPack::new(cap, pe) else {
                continue;
            };
            let id = PackId(u32::try_from(self.packed_seqs.len()).unwrap_or(u32::MAX));
            self.packed_seqs.push(pack);
            self.seq_packs.insert(sort, id);
        }
    }

    /// Descriptor of the bit-packed sequence representation `id`
    pub fn seq_pack(&self, id: PackId) -> &SeqPack {
        &self.packed_seqs[id.0 as usize]
    }

    /// Capacity and storage form for a sequence of sort `sort`
    pub fn seq_spec_of(&self, sort: &Sort) -> SeqSpec {
        // a sequence of nothing holds no element, so its padding joins any other form
        if matches!(sort, Sort::Seq(elem) if **elem == Sort::Bottom) {
            return SeqSpec::unpacked(0);
        }
        let cap = self.rooms.seq_cap(sort);
        match self.seq_packs.get(sort).copied() {
            Some(id) => SeqSpec::packed(cap, id),
            None => SeqSpec::unpacked(cap),
        }
    }
}
