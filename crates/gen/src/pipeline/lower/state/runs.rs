//! Sequences whose elements lie side by side, copied word by word

use warpspec_lir::build::state::Leaf;

use super::super::rep::{PackedElem, Rep, SeqPack, Universes};
use super::Field;
use super::coding::Coding;

/// One contiguous slice of bits shared by a state `Field::Seq` and one `SeqPack` data word
pub(super) struct SeqRun {
    pub(super) state_leaf: Leaf,
    pub(super) pack_word: usize,
    pub(super) pack_off: u32,
    pub(super) width: u32,
}

/// A `Field::Seq` whose elements have the codes of a `SeqPack`, as slices to copy
pub(super) struct SeqRuns {
    pub(super) runs: Vec<SeqRun>,
    /// Whether the state has every element the pack can hold, so only the length may not fit
    pub(super) covers: bool,
}

/// Collects contiguous bit-identical leaf runs of `field` matching `pe` at `(pack_word, pack_off)`
fn collect_packed_leaves(
    field: &Field,
    rep: &Rep,
    pe: &PackedElem,
    u: &Universes,
    pack_word: usize,
    pack_off: u32,
    found: &mut SeqRuns,
) -> bool {
    let SeqRuns { runs, covers } = found;
    let push_leaf = |l: Leaf, expected_bits: u32, runs: &mut Vec<SeqRun>| -> bool {
        if l.width() != expected_bits || pack_off.checked_add(expected_bits).is_none_or(|e| e > 64)
        {
            return false;
        }
        if let Some(last) = runs.last_mut()
            && last.state_leaf.word() == l.word()
            && last.state_leaf.off() + last.width == l.off()
            && last.pack_word == pack_word
            && last.pack_off + last.width == pack_off
            && last.width + expected_bits <= 64
        {
            let Ok(merged) = Leaf::new(
                l.state_words(),
                l.word(),
                last.state_leaf.off(),
                last.width + expected_bits,
            ) else {
                return false;
            };
            last.width += expected_bits;
            last.state_leaf = merged;
        } else {
            runs.push(SeqRun {
                state_leaf: l,
                pack_word,
                pack_off,
                width: expected_bits,
            });
        }
        true
    };
    match (field, rep, pe) {
        (Field::Bool(l), Rep::Bool, PackedElem::Bool) => push_leaf(*l, 1, runs),
        (
            Field::Int { leaf, min, max },
            Rep::Int,
            PackedElem::Int {
                min: pmin,
                max: pmax,
                bits,
            },
        ) => {
            // the codes count from the least value, so a shorter range has the same ones
            if min != pmin || max > pmax {
                return false;
            }
            *covers &= max == pmax;
            match (*bits, leaf) {
                (0, None) => true,
                (b, Some(l)) if b > 0 => push_leaf(*l, b, runs),
                _ => false,
            }
        }
        (Field::Enum { leaf, values }, Rep::Atom(k), PackedElem::Atom { kind, bits, count }) => {
            if k != kind || values.len() != *count as usize {
                return false;
            }
            let Some(Coding::Consecutive { first: 0, last }) = Coding::of(values, rep, u) else {
                return false;
            };
            if last + 1 != i64::from(*count) {
                return false;
            }
            match (*bits, leaf) {
                (0, None) => true,
                (b, Some(l)) if b > 0 => push_leaf(*l, b, runs),
                _ => false,
            }
        }
        (
            Field::Enum { leaf, values },
            Rep::Atom(k),
            PackedElem::Enum {
                kind, bits, ranks, ..
            },
        ) => {
            if k != kind || values.len() != ranks.len() {
                return false;
            }
            let all = u.values(*kind);
            if !values
                .all()
                .zip(ranks)
                .all(|(val, &r)| all.get(r as usize) == Some(val))
            {
                return false;
            }
            match (*bits, leaf) {
                (0, None) => true,
                (b, Some(l)) if b > 0 => push_leaf(*l, b, runs),
                _ => false,
            }
        }
        (Field::Tuple(fs), Rep::Tuple(rs), PackedElem::Tuple(parts))
            if fs.len() == rs.len() && rs.len() == parts.len() =>
        {
            fs.iter().zip(rs).zip(parts).all(|((f, r), (off, sub))| {
                collect_packed_leaves(f, r, sub, u, pack_word, pack_off + *off, found)
            })
        }
        (Field::Record(fs), Rep::Record(rs), PackedElem::Record(parts))
            if fs.len() == rs.len() && rs.len() == parts.len() =>
        {
            rs.iter().zip(parts).all(|((name, r), (off, sub))| {
                let Some((_, f)) = fs.iter().find(|(m, _)| m == name) else {
                    return false;
                };
                collect_packed_leaves(f, r, sub, u, pack_word, pack_off + *off, found)
            })
        }
        _ => false,
    }
}

/// Groups contiguous bit-identical `Field::Seq` leaves into word-slice runs for `pack`, or `None`
pub(super) fn packed_seq_runs(
    elems: &[Field],
    elem_rep: &Rep,
    pack: &SeqPack,
    u: &Universes,
) -> Option<SeqRuns> {
    if elems.len() > pack.cap as usize {
        return None;
    }
    let mut found = SeqRuns {
        runs: Vec::new(),
        covers: true,
    };
    for (j, f) in elems.iter().enumerate() {
        let pw = j / pack.per_word as usize;
        let po = (j % pack.per_word as usize) as u32 * pack.elem_bits;
        if !collect_packed_leaves(f, elem_rep, &pack.elem, u, pw, po, &mut found) {
            return None;
        }
    }
    Some(found)
}
