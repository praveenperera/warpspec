//! Orbit keys for bounded symmetry groups acting directly on packed fields

use std::collections::HashMap;

use super::super::state::Length;
use super::sorted::same_encoding;
use super::{CANON, Field, Group, Lowering, ModuleBuilder, Tree, V, u64v, words_ty};
use warpspec_lir::build::state::{Leaf, read as read_leaf, write as write_leaf};
use warpspec_lir::build::{BlockBuilder, BuildResult, StagedLocal};
use warpspec_lir::ir::Pass;
use warpspec_value::canon::CanonValue;

/// Maximum state width in 64-bit words for unrolled packed canonicalization
const MAX_WORDS: u64 = 16;

/// Maximum non-identity group members for branchless single-word packed canonicalization
/// (covers up to S5 = 120 permutations when the total work budget permits)
const MAX_MEMBERS_SINGLE_WORD: usize = 120;

/// Maximum non-identity group members for multi-word packed canonicalization
/// (covers S4 = 24, S3xS3 = 36, and S4xS2 = 48 permutations)
const MAX_MEMBERS_MULTI_WORD: usize = 48;

/// Maximum movement operations recorded for a single permutation member
const MAX_MEMBER_MOVES: usize = 256;

/// Maximum grouped `(from_leaf, to_leaf, shift)` bit moves for one `Field::BitSet`
const MAX_BITSET_MOVES: usize = 64;

/// Maximum total estimated LIR work units across all unrolled permutations so `canon` stays
/// well within the module node budget and codegen weight limits
const MAX_TOTAL_UNITS: usize = 2_048;

/// Non-identity group size up to which sequence-renaming loops are governed only by
/// `MAX_TOTAL_UNITS`, preserving direct packed moves for small symmetry groups
const BASE_MAX_MEMBERS: usize = 8;

/// Maximum unrolled sequence-renaming loops when scaling past `BASE_MAX_MEMBERS`
const MAX_LARGE_GROUP_SEQ_LOOPS: usize = 32;

/// Bit mask for a packed leaf of `width` bits (`1..=64`)
fn leaf_mask(width: u32) -> u64 {
    if width >= 64 {
        u64::MAX
    } else {
        (1u64 << width) - 1
    }
}

/// Whether every pair of `values` has a defined TLC comparison order
fn totally_ordered(values: &[CanonValue], tree: &Tree) -> bool {
    // `Tree::cmp` succeeds iff the two values' sorts join, so one representative per
    // distinct sort decides pairwise comparability in O(n + k^2)
    let mut reps: Vec<&CanonValue> = Vec::new();
    for v in values {
        if !reps.iter().any(|r| r.sort() == v.sort()) {
            reps.push(v);
        }
    }
    for (i, a) in reps.iter().enumerate() {
        for b in &reps[i..] {
            if tree.cmp(a, b).is_err() {
                return false;
            }
        }
    }
    true
}

/// The packed codes of an enumeration's images, indexed by the original code
#[derive(Clone, Copy)]
struct Rename {
    bits: u64,
    width: u32,
}

impl Rename {
    fn apply(self, code: V) -> BuildResult<V> {
        let shift = code.wrapping_mul(u64v(self.width.into()))?;
        u64v(self.bits)
            .shift_right(shift)?
            .bit_and(u64v(leaf_mask(self.width)))
    }
}

/// How one permutation acts on an enumeration's codes
#[derive(Clone, Copy)]
enum EnumRename {
    Identity,
    Table(Rename),
}

/// The fragments of a packed payload of at most one word, split only on word boundaries
struct Payload(Vec<Leaf>);

impl Payload {
    fn of(elems: &[Field]) -> Option<Self> {
        let mut parts: Vec<Leaf> = Vec::new();
        let mut bits = 0;
        for field in elems {
            let Field::Enum {
                leaf: Some(leaf), ..
            } = field
            else {
                return None;
            };
            if !same_encoding(field, &elems[0]) {
                return None;
            }
            bits += leaf.width();
            if bits > 64 {
                return None;
            }
            if let Some(prev) = parts.last_mut()
                && prev.word() == leaf.word()
                && prev.off() + prev.width() == leaf.off()
            {
                *prev = Leaf::new(
                    prev.state_words(),
                    prev.word(),
                    prev.off(),
                    prev.width() + leaf.width(),
                )
                .ok()?;
            } else {
                parts.push(*leaf);
            }
        }
        Some(Self(parts))
    }
}

/// A group of bits copied from one source leaf into a destination leaf at a fixed bit shift
/// (left when `shift > 0`, right when `shift < 0`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct BitMove {
    from: Leaf,
    shift: i32,
    mask: u64,
}

/// All bit moves that assemble one destination leaf of a packed bit set
struct BitDest {
    dest: Leaf,
    moves: Vec<BitMove>,
}

enum Movement {
    Bits {
        dests: Vec<BitDest>,
    },
    Scalar {
        from: Leaf,
        to: Leaf,
        rename: Option<Rename>,
    },
    Sequence {
        len: Length,
        from: Payload,
        to: Payload,
        rename: Option<Rename>,
    },
}

/// Caches extracted source leaves across all unrolled permutations in `canon`
struct SourceReads {
    src: V,
    cached: HashMap<Leaf, V>,
}

impl SourceReads {
    fn new(src: V) -> Self {
        Self {
            src,
            cached: HashMap::new(),
        }
    }

    fn read(&mut self, b: &mut BlockBuilder<'_, '_>, leaf: Leaf) -> BuildResult<V> {
        if let Some(val) = self.cached.get(&leaf) {
            return Ok(val.clone());
        }
        let val = b.share("leaf", read_leaf(self.src.clone(), leaf)?)?;
        self.cached.insert(leaf, val.clone());
        Ok(val)
    }
}

impl Movement {
    fn work(&self) -> usize {
        match self {
            Self::Bits { dests } => dests
                .iter()
                .map(|d| d.moves.len().saturating_add(1))
                .fold(0usize, usize::saturating_add),
            Self::Scalar { rename: None, .. } => 1,
            Self::Scalar {
                rename: Some(_), ..
            } => 2,
            Self::Sequence {
                from, to, rename, ..
            } => from
                .0
                .len()
                .saturating_add(to.0.len())
                .saturating_add(if rename.is_some() { 8 } else { 1 }),
        }
    }

    fn has_seq_loop(&self) -> bool {
        matches!(
            self,
            Self::Sequence {
                rename: Some(_),
                ..
            }
        )
    }

    fn emit(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        reads: &mut SourceReads,
        dst: &StagedLocal,
    ) -> BuildResult<()> {
        match self {
            Self::Bits { dests } => {
                for dest in dests {
                    let mut acc: Option<V> = None;
                    for m in &dest.moves {
                        let raw = reads.read(b, m.from)?;
                        let masked = if m.mask == leaf_mask(m.from.width()) {
                            raw
                        } else {
                            raw.bit_and(u64v(m.mask))?
                        };
                        let part = match m.shift.unsigned_abs() {
                            0 => masked,
                            n if m.shift > 0 => masked.shift_left(V::u32(n))?,
                            n => masked.shift_right(V::u32(n))?,
                        };
                        acc = Some(match acc {
                            None => part,
                            Some(prev) => prev.bit_or(part)?,
                        });
                    }
                    write_leaf(b, dst.place(), dest.dest, acc.unwrap_or_else(|| u64v(0)))?;
                }
                Ok(())
            }
            Self::Scalar { from, to, rename } => {
                let code = reads.read(b, *from)?;
                let image = match rename {
                    Some(table) => table.apply(code)?,
                    None => code,
                };
                write_leaf(b, dst.place(), *to, image)
            }
            Self::Sequence {
                len,
                from,
                to,
                rename,
            } => {
                let mut bits = u64v(0);
                let mut offset = 0;
                for &part in &from.0 {
                    let chunk = reads.read(b, part)?;
                    let shifted = if offset == 0 {
                        chunk
                    } else {
                        chunk.shift_left(V::u32(offset))?
                    };
                    bits = if offset == 0 {
                        shifted
                    } else {
                        bits.bit_or(shifted)?
                    };
                    offset += part.width();
                }
                let result = match rename {
                    Some(rename) => {
                        let bits = b.share("payload", bits)?;
                        let len_val = match len {
                            Length::Stored(leaf) => reads.read(b, *leaf)?,
                            Length::Fixed(n) => u64v((*n).into()),
                        };
                        let renamed = b.let_val("renamed", u64v(0))?;
                        // inactive slots must stay zero even if the permutation moves code zero
                        b.for_range_val("pos", u64v(0), len_val, |b, i| {
                            let at = i.wrapping_mul(u64v(rename.width.into()))?;
                            let code = bits
                                .clone()
                                .shift_right(at.clone())?
                                .bit_and(u64v(leaf_mask(rename.width)))?;
                            let element = rename.apply(code)?.shift_left(at)?;
                            b.assign_local(&renamed, renamed.get().bit_or(element)?)
                        })?;
                        renamed.get()
                    }
                    None => b.share("payload", bits)?,
                };
                let mut offset = 0;
                for &part in &to.0 {
                    let chunk = if offset == 0 {
                        result.clone()
                    } else {
                        result.clone().shift_right(V::u32(offset))?
                    };
                    write_leaf(b, dst.place(), part, chunk)?;
                    offset += part.width();
                }
                Ok(())
            }
        }
    }
}

/// Caches group permutation tables and comparability checks across all members and fields
struct TableCache<'a> {
    group: &'a Group,
    tree: &'a Tree,
    slices: HashMap<&'a [CanonValue], Option<Vec<u32>>>,
    ordered: HashMap<&'a [CanonValue], bool>,
    enums: HashMap<Vec<CanonValue>, Option<Vec<u32>>>,
}

impl<'a> TableCache<'a> {
    fn new(group: &'a Group, tree: &'a Tree) -> Self {
        Self {
            group,
            tree,
            slices: HashMap::new(),
            ordered: HashMap::new(),
            enums: HashMap::new(),
        }
    }

    fn slice_ordered(&mut self, values: &'a [CanonValue]) -> bool {
        let tree = self.tree;
        *self
            .ordered
            .entry(values)
            .or_insert_with(|| totally_ordered(values, tree))
    }

    fn slice_row(&mut self, values: &'a [CanonValue], member: usize) -> Option<&[u32]> {
        if values.is_empty() {
            return Some(&[]);
        }
        let group = self.group;
        let tree = self.tree;
        let table = self
            .slices
            .entry(values)
            .or_insert_with(|| group.whole_table(values, tree).ok())
            .as_deref()?;
        table.chunks_exact(values.len()).nth(member)
    }

    fn enum_row(&mut self, values: Vec<CanonValue>, member: usize) -> Option<&[u32]> {
        let len = values.len();
        if len == 0 {
            return Some(&[]);
        }
        let group = self.group;
        let tree = self.tree;
        let table = self
            .enums
            .entry(values)
            .or_insert_with_key(|vs| {
                if !totally_ordered(vs, tree) {
                    return None;
                }
                group.whole_table(vs, tree).ok()
            })
            .as_deref()?;
        table.chunks_exact(len).nth(member)
    }
}

struct Permutation<'a, 'c> {
    cache: &'c mut TableCache<'a>,
    member: usize,
    moves: Vec<Movement>,
}

impl<'a> Permutation<'a, '_> {
    fn rename(&mut self, field: &Field) -> Option<EnumRename> {
        let Field::Enum {
            leaf: Some(leaf),
            values,
        } = field
        else {
            return None;
        };
        let values: Vec<_> = values.all().cloned().collect();
        let row = self.cache.enum_row(values, self.member)?;
        if row.iter().enumerate().all(|(i, &code)| code as usize == i) {
            return Some(EnumRename::Identity);
        }
        let width = leaf.width();
        if width > 4 || row.len() > (64 / width as usize) {
            return None;
        }
        let limit = 1u64 << width;
        if row.iter().any(|&code| u64::from(code) >= limit) {
            return None;
        }
        let bits = row
            .iter()
            .rev()
            .fold(0u64, |bits, &code| (bits << width) | u64::from(code));
        Some(EnumRename::Table(Rename { bits, width }))
    }

    fn add_bitset(
        &mut self,
        leaves: &[Leaf],
        dests: &[Leaf],
        universe: &'a [CanonValue],
    ) -> Option<()> {
        if universe.is_empty() {
            return Some(());
        }
        if !self.cache.slice_ordered(universe) {
            return None;
        }
        let row = self.cache.slice_row(universe, self.member)?;
        if row.len() != universe.len() {
            return None;
        }
        let mut by_dest: Vec<Vec<BitMove>> = vec![Vec::new(); dests.len()];
        let mut written = vec![0u64; dests.len()];
        let mut bit_ops = 0usize;
        for (i, &j_u32) in row.iter().enumerate() {
            let j = j_u32 as usize;
            if j >= universe.len() {
                return None;
            }
            let (from_w, from_bit) = (i / 64, i % 64);
            let (to_w, to_bit) = (j / 64, j % 64);
            let from = *leaves.get(from_w)?;
            let to = *dests.get(to_w)?;
            if from_bit >= from.width() as usize || to_bit >= to.width() as usize {
                return None;
            }
            let dst_bit = 1u64 << to_bit;
            if written[to_w] & dst_bit != 0 {
                return None;
            }
            written[to_w] |= dst_bit;
            let shift = to_bit as i32 - from_bit as i32;
            let src_bit = 1u64 << from_bit;
            let list = &mut by_dest[to_w];
            if let Some(m) = list.iter_mut().find(|m| m.from == from && m.shift == shift) {
                m.mask |= src_bit;
            } else {
                bit_ops += 1;
                if bit_ops > MAX_BITSET_MOVES {
                    return None;
                }
                list.push(BitMove {
                    from,
                    shift,
                    mask: src_bit,
                });
            }
        }
        let mut active = Vec::new();
        for (dw, (dest, moves)) in dests.iter().zip(by_dest).enumerate() {
            let start = dw * 64;
            if start >= universe.len() {
                // trailing leaf beyond universe holds no bits (always zero in valid states)
                continue;
            }
            let end = (start + 64).min(universe.len());
            let unchanged =
                leaves.get(dw) == Some(dest) && (start..end).all(|k| row[k] as usize == k);
            if !unchanged {
                active.push(BitDest { dest: *dest, moves });
            }
        }
        if !active.is_empty() {
            self.moves.push(Movement::Bits { dests: active });
        }
        Some(())
    }

    fn add(&mut self, from: &'a Field, to: &'a Field) -> Option<()> {
        if self.moves.len() >= MAX_MEMBER_MOVES {
            return None;
        }
        match (from, to) {
            (
                Field::Fun { keys, range },
                Field::Fun {
                    keys: other,
                    range: dest,
                },
            ) if keys == other && range.len() == keys.len() && dest.len() == keys.len() => {
                if keys.is_empty() {
                    return Some(());
                }
                let row: Vec<u32> = self.cache.slice_row(keys, self.member)?.to_vec();
                if row.len() != keys.len() {
                    return None;
                }
                let mut seen = vec![false; keys.len()];
                for (field, j) in range.iter().zip(row) {
                    let j = j as usize;
                    if j >= dest.len() || std::mem::replace(&mut seen[j], true) {
                        return None;
                    }
                    self.add(field, dest.get(j)?)?;
                }
            }
            (Field::Record(xs), Field::Record(ys))
                if xs.len() == ys.len() && xs.iter().zip(ys).all(|((a, _), (b, _))| a == b) =>
            {
                for ((_, x), (_, y)) in xs.iter().zip(ys) {
                    self.add(x, y)?;
                }
            }
            (Field::Tuple(xs), Field::Tuple(ys)) if xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys) {
                    self.add(x, y)?;
                }
            }
            (
                Field::Seq { len, elems: xs },
                Field::Seq {
                    len: out,
                    elems: ys,
                },
            ) => {
                let (xs, ys) = (xs.as_slice(), ys.as_slice());
                if xs.len() != ys.len() || !same_encoding(xs.first()?, ys.first()?) {
                    return None;
                }
                let from_payload = Payload::of(xs)?;
                let to_payload = Payload::of(ys)?;
                let rename = match self.rename(&xs[0])? {
                    EnumRename::Identity => None,
                    EnumRename::Table(table) => Some(table),
                };
                match (*len, *out) {
                    (Length::Stored(from), Length::Stored(to)) if from != to => {
                        self.moves.push(Movement::Scalar {
                            from,
                            to,
                            rename: None,
                        });
                    }
                    (Length::Stored(_), Length::Stored(_)) => {}
                    (Length::Fixed(a), Length::Fixed(b)) if a == b => {}
                    (Length::Stored(_) | Length::Fixed(_), _) => return None,
                }
                if rename.is_some() || from_payload.0 != to_payload.0 {
                    self.moves.push(Movement::Sequence {
                        len: *len,
                        from: from_payload,
                        to: to_payload,
                        rename,
                    });
                }
            }
            (
                Field::BitSet { leaves, universe },
                Field::BitSet {
                    leaves: dests,
                    universe: other,
                },
            ) if universe == other => {
                self.add_bitset(leaves, dests, universe)?;
            }
            _ if same_encoding(from, to) => {
                let Some(src) = single_scalar_leaf(from)? else {
                    return Some(());
                };
                let dest = single_scalar_leaf(to)??;
                let rename = match from {
                    Field::Enum { .. } => match self.rename(from)? {
                        EnumRename::Identity => None,
                        EnumRename::Table(table) => Some(table),
                    },
                    _ => None,
                };
                if src != dest || rename.is_some() {
                    self.moves.push(Movement::Scalar {
                        from: src,
                        to: dest,
                        rename,
                    });
                }
            }
            _ => return None,
        }
        Some(())
    }
}

/// Without a VIEW only equality of orbit keys is observable. Use the least packed
/// word vector when every moved leaf has a total order, a closed code or bit permutation,
/// and fits within the unrolled code-size budget
pub(super) fn emit(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    group: &Group,
    moving: &[usize],
    words: u64,
) -> Option<BuildResult<()>> {
    let max_members = if words == 1 {
        MAX_MEMBERS_SINGLE_WORD
    } else {
        MAX_MEMBERS_MULTI_WORD
    };
    let whole_len = group.whole_len()?;
    if l.view.is_some() || moving.is_empty() || whole_len > max_members || words > MAX_WORDS {
        return None;
    }
    let mut cache = TableCache::new(group, l.tree);
    let mut plans = Vec::with_capacity(whole_len);
    let mut total_units = 0usize;
    let mut total_seq_loops = 0usize;
    for member in 0..whole_len {
        let mut plan = Permutation {
            cache: &mut cache,
            member,
            moves: Vec::new(),
        };
        for &i in moving {
            plan.add(&l.fields[i], &l.fields[i])?;
        }
        if plan.moves.is_empty() {
            continue;
        }
        let member_units = plan
            .moves
            .iter()
            .map(Movement::work)
            .fold(words as usize + 1, usize::saturating_add);
        total_units = total_units.saturating_add(member_units);
        let member_loops = plan.moves.iter().filter(|m| m.has_seq_loop()).count();
        total_seq_loops = total_seq_loops.saturating_add(member_loops);
        if total_units > MAX_TOTAL_UNITS
            || (whole_len > BASE_MAX_MEMBERS && total_seq_loops > MAX_LARGE_GROUP_SEQ_LOOPS)
        {
            return None;
        }
        plans.push(plan.moves);
    }
    Some(out.func(CANON, words_ty(words), false, |f| {
        let s = f.param("s", words_ty(words), Pass::Ref)?;
        let mut b = f.body();
        if plans.is_empty() {
            return b.ret(s.get());
        }
        let best = b.let_val("least", s.get())?;
        let candidate = b.let_val("candidate", s.get())?;
        let mut reads = SourceReads::new(s.get());
        for (idx, moves) in plans.into_iter().enumerate() {
            if idx > 0 {
                b.assign_local(&candidate, s.get())?;
            }
            for op in moves {
                op.emit(&mut b, &mut reads, &candidate)?;
            }
            if words == 1 {
                let cand = b.share("cand", candidate.get().index(u64v(0))?)?;
                let cur = b.share("cur", best.get().index(u64v(0))?)?;
                let min = V::select(cand.clone().lt(cur.clone())?, cand, cur)?;
                b.assign(best.place().index(u64v(0))?, min)?;
            } else {
                let last = words - 1;
                let mut less = candidate
                    .get()
                    .index(u64v(last))?
                    .lt(best.get().index(u64v(last))?)?;
                for i in (0..last).rev() {
                    let x = b.share("cx", candidate.get().index(u64v(i))?)?;
                    let y = b.share("cy", best.get().index(u64v(i))?)?;
                    less = x.clone().lt(y.clone())?.or(x.eq(y)?.and(less)?)?;
                }
                b.if_then(less, |b| b.assign_local(&best, candidate.get()))?;
            }
        }
        b.ret(best.get())
    }))
}

/// The scalar leaf holding a field when it packs into a single word slice whose raw code
/// uniquely identifies its value, or `Some(None)` when the field has a single possible value
fn single_scalar_leaf(field: &Field) -> Option<Option<Leaf>> {
    match field {
        Field::Bool(leaf) => Some(Some(*leaf)),
        Field::Int { leaf, .. } | Field::Enum { leaf, .. } => Some(*leaf),
        Field::Handle(_)
        | Field::BitSet { .. }
        | Field::Tuple(_)
        | Field::Record(_)
        | Field::Fun { .. }
        | Field::Map { .. }
        | Field::Seq { .. }
        | Field::Sparse { .. } => None,
    }
}

#[cfg(test)]
mod tests {
    use warpspec_value::canon::{NameTable, Tree};

    use super::{leaf_mask, totally_ordered};

    #[test]
    fn leaf_mask_handles_full_and_partial_widths() {
        assert_eq!(leaf_mask(1), 1);
        assert_eq!(leaf_mask(3), 0b111);
        assert_eq!(leaf_mask(63), (1u64 << 63) - 1);
        assert_eq!(leaf_mask(64), u64::MAX);
    }

    #[test]
    fn totally_ordered_rejects_incomparable_sorts() {
        let names = NameTable::new(["A_1", "A_2", "B_1", "u", "a"]);
        let tree = Tree::new(names);
        let a1 = tree.model(tree.names().get("A_1").unwrap()).unwrap();
        let a2 = tree.model(tree.names().get("A_2").unwrap()).unwrap();
        let b1 = tree.model(tree.names().get("B_1").unwrap()).unwrap();
        let u = tree.model(tree.names().get("u").unwrap()).unwrap();
        let one = tree.int(1);
        let s = tree.str(tree.names().get("a").unwrap()).unwrap();

        assert!(totally_ordered(&[a1.clone(), a2.clone(), u.clone()], &tree));
        assert!(!totally_ordered(&[a1, u.clone(), b1], &tree));
        assert!(!totally_ordered(&[one, u, s], &tree));
    }
}
