//! The storage of each variable, checked against the register form it loads into

use warpspec_lir::build::BuildResult;
use warpspec_lir::build::state::Leaf;
use warpspec_sema::hir::VarId;
use warpspec_value::canon::CanonValue;

use super::super::rep::{Keys, Kind, Rep, Universes};
use super::super::stop::{LR, bug};
use super::coding::{EnumValues, bit, key_positions, konst};
use super::write::all_fit;
use super::{Field, Length, table};
use crate::pipeline::control::Polling;
use crate::pipeline::schema::{Placement, length_width};
use crate::pipeline::types::{DeclineReason, DeclineRule, Slots, VarRepr, Width};

pub(super) fn limit(var: VarId, why: impl Into<String>) -> DeclineReason {
    DeclineReason::LayoutLimit {
        var: Some(var),
        why: why.into(),
    }
}

pub(super) struct Fields<'a> {
    pub(super) control: Polling<'a>,
    pub(super) var: VarId,
    pub(super) words: u64,
    pub(super) placement: &'a Placement,
    pub(super) next: u64,
    pub(super) remaining_leaves: usize,
    pub(super) remaining_nodes: usize,
}

impl Fields<'_> {
    pub(super) fn leaf(&mut self, expected: Width) -> LR<Option<Leaf>> {
        self.remaining_leaves = self.remaining_leaves.checked_sub(1).ok_or_else(|| {
            limit(
                self.var,
                "too many scalar leaves to unroll in a packed state",
            )
        })?;
        let Some(pos) = self.placement.get(self.next) else {
            return bug("missing scalar position");
        };
        self.next = self
            .next
            .checked_add(1)
            .ok_or_else(|| limit(self.var, "scalar position overflow"))?;
        if pos.width() != expected {
            return bug(format!(
                "scalar position width {} disagrees with expected width {}",
                pos.width().bits(),
                expected.bits()
            ));
        }
        if pos.width().bits() == 0 {
            return Ok(None);
        }
        match Leaf::new(self.words, pos.word(), pos.offset(), pos.width().bits()) {
            Ok(l) => Ok(Some(l)),
            Err(e) => bug(format!("invalid scalar position: {e}")),
        }
    }

    /// The leaves of `count` bits, 64 to a leaf
    fn bits(&mut self, count: u32) -> LR<Vec<Leaf>> {
        let mut leaves = Vec::new();
        let mut left = count;
        loop {
            let width = left.min(64);
            leaves.extend(self.leaf(Width::new(width))?);
            left -= width;
            if left == 0 {
                return Ok(leaves);
            }
        }
    }

    fn charge_node(&mut self) -> LR<()> {
        self.control.tick()?;
        self.remaining_nodes = self.remaining_nodes.checked_sub(1).ok_or_else(|| {
            limit(
                self.var,
                "too many element slots to unroll in a packed state",
            )
        })?;
        Ok(())
    }

    fn check_budget(&self, count: usize) -> LR<()> {
        if count > self.remaining_nodes {
            return Err(limit(
                self.var,
                "too many element slots to unroll in a packed state",
            )
            .into());
        }
        Ok(())
    }

    pub(super) fn elements(&mut self, elem: &VarRepr, count: u32) -> LR<Vec<Field>> {
        // fail before iterating when the unrolled container alone exceeds the remaining budget
        let n = usize::try_from(count).map_err(|_| {
            limit(
                self.var,
                "too many element slots to unroll in a packed state",
            )
        })?;
        self.check_budget(n)?;
        (0..count).map(|_| self.field(elem)).collect()
    }

    /// The fields of `count` slots, each of its own form where the layout gives it one
    fn slots(&mut self, slots: &Slots<VarRepr>, count: usize) -> LR<Vec<Field>> {
        self.check_budget(count)?;
        match slots.own() {
            Some(own) if own.len() != count => bug(format!(
                "the layout of variable {} has {} forms for {count} slots",
                self.var.index(),
                own.len()
            )),
            Some(own) => own.iter().map(|slot| self.field(slot)).collect(),
            None => (0..count).map(|_| self.field(slots)).collect(),
        }
    }

    pub(super) fn field(&mut self, r: &VarRepr) -> LR<Field> {
        // lowering unrolls every field node, even when a singleton element takes no state bits
        self.charge_node()?;
        Ok(match r {
            VarRepr::Bool => match self.leaf(Width::new(1))? {
                Some(l) => Field::Bool(l),
                None => return bug("a boolean without a bit"),
            },
            VarRepr::Int { min, max, bits } => {
                if min > max
                    || (bits.bits() < 64
                        && i128::from(*max) - i128::from(*min) >= 1i128 << bits.bits())
                {
                    return bug(format!(
                        "the layout of variable {} has invalid integer bounds {min}..={max} for {} bits",
                        self.var.index(),
                        bits.bits()
                    ));
                }
                Field::Int {
                    leaf: self.leaf(*bits)?,
                    min: *min,
                    max: *max,
                }
            }
            VarRepr::Enum { values, bits } => {
                let Some(values) = EnumValues::new(values) else {
                    return bug(format!(
                        "the layout of variable {} enumerates no value or one value twice",
                        self.var.index()
                    ));
                };
                if bits.bits() < 64 && values.len() as u64 > 1u64 << bits.bits() {
                    return bug(format!(
                        "the layout of variable {} enumerates more values than its bits index",
                        self.var.index()
                    ));
                }
                Field::Enum {
                    leaf: self.leaf(*bits)?,
                    values,
                }
            }
            VarRepr::BitSet { universe, bits } => {
                if universe.len() as u64 > u64::from(bits.bits()) {
                    return bug(format!(
                        "the layout of variable {} gives a bit set fewer bits than members",
                        self.var.index()
                    ));
                }
                if !distinct(universe) {
                    return bug(format!(
                        "the layout of variable {} gives a bit set one member twice",
                        self.var.index()
                    ));
                }
                Field::BitSet {
                    leaves: self.bits(bits.bits())?,
                    universe: universe.clone(),
                }
            }
            VarRepr::Tuple(xs) => {
                self.check_budget(xs.len())?;
                Field::Tuple(xs.iter().map(|x| self.field(x)).collect::<LR<_>>()?)
            }
            VarRepr::Record(fs) => {
                let names: Vec<&String> = fs.iter().map(|(n, _)| n).collect();
                if !distinct(&names) {
                    return bug(format!(
                        "the layout of variable {} gives a record one field twice",
                        self.var.index()
                    ));
                }
                self.check_budget(fs.len())?;
                Field::Record(
                    fs.iter()
                        .map(|(n, x)| Ok((n.clone(), self.field(x)?)))
                        .collect::<LR<_>>()?,
                )
            }
            VarRepr::Function { keys, range } => {
                if !distinct(keys) {
                    return bug(format!(
                        "the layout of variable {} gives a function one key twice",
                        self.var.index()
                    ));
                }
                Field::Fun {
                    keys: keys.clone(),
                    range: table::Slots::new(self.slots(range, keys.len())?),
                }
            }
            VarRepr::Map { universe, range } => {
                if !distinct(universe) {
                    return bug(format!(
                        "the layout of variable {} gives a function one key twice",
                        self.var.index()
                    ));
                }
                self.check_budget(universe.len())?;
                let bits = u32::try_from(universe.len())
                    .map_err(|_| limit(self.var, "too many keys to unroll in a packed state"))?;
                Field::Map {
                    present: self.bits(bits)?,
                    universe: universe.clone(),
                    range: self.elements(range, bits)?,
                }
            }
            VarRepr::Seq {
                max_len,
                fixed,
                elem,
                ..
            } => {
                let width = length_width(*max_len, *fixed, Some(self.var))?;
                Field::Seq {
                    len: match self.leaf(width)? {
                        Some(leaf) => Length::Stored(leaf),
                        None => Length::Fixed(*max_len),
                    },
                    elems: table::Slots::new(self.slots(elem, *max_len as usize)?),
                }
            }
            VarRepr::SparseSet { cap, elem } => {
                let count_width = Width::try_bits_for_count(u64::from(*cap) + 1, Some(self.var))?;
                Field::Sparse {
                    count: self.leaf(count_width)?,
                    elems: table::Slots::new(self.elements(elem, *cap)?),
                }
            }
            VarRepr::Interned => {
                let Some(l) = self.leaf(Width::new(32))? else {
                    return bug("a handle without bits");
                };
                Field::Handle(l)
            }
        })
    }
}

/// Checks that a function in a register has a place for each of `keys`
fn keyed(u: &Universes, k: Keys, keys: &[CanonValue]) -> LR<()> {
    match keys.iter().all(|key| u.key_index(k, key).is_some()) {
        true => Ok(()),
        false => bug("a function layout over keys of another kind than its sort's"),
    }
}

/// Whether no two of `xs` are equal
pub(super) fn distinct<T: PartialEq>(xs: &[T]) -> bool {
    xs.iter().enumerate().all(|(i, x)| !xs[..i].contains(x))
}

impl Field {
    /// Whether the register form `rep` holds every value the packed form does: false only for
    /// a sequence with more slots than the register holds, a capacity the plan may exceed; a
    /// form that disagrees with the sort's shape is a broken layout contract
    pub(super) fn fits_rep(&self, rep: &Rep, u: &Universes) -> LR<bool> {
        match (self, rep) {
            (Field::Handle(_), r) if *r != Rep::Handle => {
                Err(DeclineRule::IncompatibleRegisterForm
                    .with_detail("interned storage for a packed register")
                    .into())
            }
            (Field::Handle(_), Rep::Handle)
            | (Field::Bool(_), Rep::Bool)
            | (Field::Int { .. }, Rep::Int) => Ok(true),
            (Field::Enum { values, .. }, Rep::Handle) if values.len() >= 4 => {
                let handles = values
                    .all()
                    .map(|v| u.handle(v))
                    .collect::<BuildResult<Vec<_>>>()?;
                let Some(seed) = &u.seed else {
                    return bug("enumerated handles without an arena");
                };
                values
                    .handles
                    .get_or_init(|| seed.borrow_mut().enum_table(handles));
                Ok(true)
            }
            (Field::Enum { values, .. }, r) => {
                for v in values.all() {
                    if r.konst(v, u)?.is_none() {
                        return bug(format!("an enum value {v} its sort's form cannot hold"));
                    }
                }
                Ok(true)
            }
            (Field::BitSet { universe, .. }, Rep::Set(_) | Rep::Mask(_)) => {
                for v in universe {
                    bit(rep, u, v)?;
                }
                Ok(true)
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) => {
                if fs.len() != rs.len() {
                    return bug("a tuple layout of another length than its sort");
                }
                all_fit(fs.iter().zip(rs), u)
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                if fs.len() != rs.len() {
                    return bug("a record layout of other fields than its sort");
                }
                let mut pairs = Vec::with_capacity(rs.len());
                for (n, r) in rs {
                    let Some((_, f)) = fs.iter().find(|(m, _)| m == n) else {
                        return bug(format!("a record layout with no field {n}"));
                    };
                    pairs.push((f, r));
                }
                all_fit(pairs, u)
            }
            (Field::Fun { keys, range }, Rep::Fun(k, r)) => {
                keyed(u, *k, keys)?;
                range.index(r, key_positions(u, *k, keys)?.into_iter(), u);
                all_fit(range.iter().map(|f| (f, &**r)), u)
            }
            (
                Field::Map {
                    universe, range, ..
                },
                Rep::Fun(k, r),
            ) => {
                keyed(u, *k, universe)?;
                all_fit(range.iter().map(|f| (f, &**r)), u)
            }
            (Field::BitSet { universe, .. }, Rep::Members(e, cap)) => {
                if universe.len() > *cap as usize {
                    return Ok(false);
                }
                for x in universe {
                    konst(e, x, u)?;
                }
                Ok(true)
            }
            (Field::Sparse { elems, .. }, Rep::Members(e, cap)) => {
                if elems.len() > *cap as usize {
                    return Ok(false);
                }
                elems.index(e, 0..elems.len(), u);
                all_fit(elems.iter().map(|f| (f, &**e)), u)
            }
            (Field::Seq { elems, .. }, Rep::Seq(e, spec)) => {
                if elems.len() > spec.cap as usize {
                    return Ok(false);
                }
                // a packed register takes whole words of the state
                if spec.pack.is_none() {
                    elems.index(e, 0..elems.len(), u);
                }
                all_fit(elems.iter().map(|f| (f, &**e)), u)
            }
            (
                Field::Bool(_)
                | Field::Handle(_)
                | Field::Int { .. }
                | Field::BitSet { .. }
                | Field::Tuple(_)
                | Field::Record(_)
                | Field::Fun { .. }
                | Field::Map { .. }
                | Field::Seq { .. }
                | Field::Sparse { .. },
                _,
            ) => bug("a layout whose form disagrees with its sort"),
        }
    }
}

/// The register form of a scalar of kind `k`
pub fn scalar_rep(k: Kind) -> Rep {
    match k {
        Kind::Bool => Rep::Bool,
        Kind::Int => Rep::Int,
        Kind::Str | Kind::Model | Kind::Symbol => Rep::Atom(k),
    }
}
