//! Where each packed leaf of a stored value sits
//!
//! [`Placement::of`] puts leaves in the order the lowering reads them, one that would span two
//! words starting on the next. [`Placement::first_fit`] puts the leaves of a whole state wherever
//! a word has room. There is no other way to a placement, so a value's span is always that of
//! its leaves

use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use warpspec_sema::hir::VarId;

use super::repr::{HANDLE_BITS, WORD_BITS, length_width, limit};
use super::sort::{Slots, VarRepr, Width};
use crate::pipeline::admission::DeclineReason;

/// One scalar position, including zero-bit constants that occupy no storage
///
/// A zero-width position consumes no bits and its `word()` may equal the state's
/// word count when it sits on an exact 64-bit boundary; consumers that index into
/// state words must skip zero-width positions or map them to word 0
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Position {
    word: u64,
    offset: u32,
    width: Width,
}

impl Position {
    /// Zero-based state word
    pub fn word(self) -> u64 {
        self.word
    }

    /// Low bit within the word
    pub fn offset(self) -> u32 {
        self.offset
    }

    /// Stored bits, zero for a constant
    pub fn width(self) -> Width {
        self.width
    }
}

/// Ordered leaf positions with repeated runs stored as a prefix and one cycle
#[derive(Clone)]
pub struct Placement {
    start: u64,
    end: u64,
    leaves: u64,
    word_shift: u64,
    parts: Arc<Parts>,
}

impl Eq for Placement {}

impl std::fmt::Debug for Placement {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Placement")
            .field("start", &self.start)
            .field("end", &self.end)
            .field("leaves", &self.leaves)
            .field("word_shift", &self.word_shift)
            .finish_non_exhaustive()
    }
}

impl PartialEq for Placement {
    fn eq(&self, other: &Self) -> bool {
        let mut seen = HashSet::new();
        placement_eq(self, other, &mut seen)
    }
}

fn placement_eq(
    a: &Placement,
    b: &Placement,
    seen: &mut HashSet<(*const Parts, *const Parts)>,
) -> bool {
    if a.start != b.start || a.end != b.end || a.leaves != b.leaves || a.word_shift != b.word_shift
    {
        return false;
    }
    if Arc::ptr_eq(&a.parts, &b.parts) {
        return true;
    }
    if !seen.insert((Arc::as_ptr(&a.parts), Arc::as_ptr(&b.parts))) {
        return true;
    }
    match (a.parts.as_ref(), b.parts.as_ref()) {
        (Parts::Scalar(x), Parts::Scalar(y)) => x == y,
        (Parts::Listed(xs), Parts::Listed(ys)) => xs == ys,
        (Parts::Group(xs), Parts::Group(ys)) => {
            xs.len() == ys.len() && xs.iter().zip(ys).all(|(x, y)| placement_eq(x, y, seen))
        }
        (
            Parts::Run {
                samples: xs,
                cycle_start: cs_a,
                stride_words: sw_a,
            },
            Parts::Run {
                samples: ys,
                cycle_start: cs_b,
                stride_words: sw_b,
            },
        ) => {
            cs_a == cs_b
                && sw_a == sw_b
                && xs.len() == ys.len()
                && xs.iter().zip(ys).all(|(x, y)| placement_eq(x, y, seen))
        }
        _ => false,
    }
}

#[derive(Clone)]
enum Parts {
    Scalar(Position),
    Group(Vec<Placement>),
    /// Leaves anywhere in the state, in the order the lowering reads them
    Listed(Vec<Position>),
    Run {
        samples: Vec<Placement>,
        cycle_start: usize,
        stride_words: u64,
    },
}

impl Placement {
    /// The place of a value stored as `r` from bit `start`
    pub fn of(r: &VarRepr, start: Width, var: Option<VarId>) -> Result<Self, DeclineReason> {
        let placed = place(r, u64::from(start.bits()), var)?;
        match u32::try_from(placed.end) {
            Ok(_) => Ok(placed),
            Err(_) => Err(DeclineReason::LayoutLimit {
                var,
                why: format!(
                    "a layout of {} bits is wider than a 32-bit width holds",
                    placed.end
                ),
            }),
        }
    }

    /// The places of the values stored as `reprs` with each leaf in the first word that has room
    /// for it, the widest leaves first. None where that takes `most` words or more, or where the
    /// values have more leaves than a state is loaded from
    pub(super) fn first_fit(
        reprs: &[&VarRepr],
        most: u64,
    ) -> Result<Option<Vec<Self>>, DeclineReason> {
        const MOST_LEAVES: u64 = warpspec_abi::MAX_WORDS as u64 * WORD_BITS;
        let in_order = (reprs.iter())
            .map(|r| place(r, 0, None))
            .collect::<Result<Vec<_>, _>>()?;
        let leaves = (in_order.iter()).fold(0u64, |n, p| n.saturating_add(p.leaves));
        if leaves > MOST_LEAVES {
            return Ok(None);
        }
        let mut placed: Vec<Vec<Position>> = Vec::with_capacity(reprs.len());
        for p in &in_order {
            let mut found = Vec::new();
            p.each(0, &mut |at| found.push(at));
            placed.push(found);
        }
        let mut widest: Vec<(usize, usize)> = (placed.iter().enumerate())
            .flat_map(|(v, leaves)| (0..leaves.len()).map(move |l| (v, l)))
            .filter(|&(v, l)| placed[v][l].width != Width::ZERO)
            .collect();
        widest.sort_by_key(|&(v, l)| std::cmp::Reverse(placed[v][l].width));
        let mut used: Vec<u32> = Vec::new();
        for (v, l) in widest {
            let bits = placed[v][l].width.bits();
            let word = (used.iter())
                .position(|u| u64::from(u + bits) <= WORD_BITS)
                .unwrap_or(used.len());
            if word as u64 + 1 >= most {
                return Ok(None);
            }
            if word == used.len() {
                used.push(0);
            }
            placed[v][l].word = word as u64;
            placed[v][l].offset = used[word];
            used[word] += bits;
        }
        Ok(Some(placed.into_iter().map(Self::listed).collect()))
    }

    /// The value whose leaves are at `leaves`. A leaf of no bits stays in the first word
    fn listed(mut leaves: Vec<Position>) -> Self {
        let start = |p: &Position| p.word * WORD_BITS + u64::from(p.offset);
        for leaf in leaves.iter_mut().filter(|p| p.width == Width::ZERO) {
            (leaf.word, leaf.offset) = (0, 0);
        }
        let stored = || leaves.iter().filter(|p| p.width != Width::ZERO);
        Self {
            start: stored().map(start).min().unwrap_or(0),
            end: (stored().map(|p| start(p) + u64::from(p.width.bits())))
                .max()
                .unwrap_or(0),
            leaves: leaves.len() as u64,
            word_shift: 0,
            parts: Arc::new(Parts::Listed(leaves)),
        }
    }

    /// Calls `f` on the place of each leaf in order, `shift` words on
    pub(crate) fn each(&self, shift: u64, f: &mut impl FnMut(Position)) {
        let shift = shift + self.word_shift;
        let on = |pos: &Position, shift: u64| Position {
            word: pos.word + shift,
            ..*pos
        };
        match self.parts.as_ref() {
            Parts::Scalar(pos) => f(on(pos, shift)),
            Parts::Listed(all) => all.iter().for_each(|pos| f(on(pos, shift))),
            Parts::Group(parts) => parts.iter().for_each(|p| p.each(shift, f)),
            Parts::Run {
                samples,
                cycle_start,
                stride_words,
            } => {
                let Some(per) = samples.first().map(|s| s.leaves).filter(|&n| n > 0) else {
                    return;
                };
                for element in 0..self.leaves / per {
                    let element = element as usize;
                    let (sample, cycles) = match element.checked_sub(samples.len()) {
                        None => (element, 0),
                        Some(_) => {
                            let period = samples.len() - cycle_start;
                            let past = element - cycle_start;
                            (cycle_start + past % period, (past / period) as u64)
                        }
                    };
                    samples[sample].each(shift + cycles * stride_words, f);
                }
            }
        }
    }

    /// First bit reserved for the placed value, before any alignment padding
    pub fn start(&self) -> u64 {
        self.start
    }

    /// First bit after the placed value, including all padding
    pub fn end(&self) -> u64 {
        self.end
    }

    /// Number of scalar positions, including lengths and constants
    pub fn len(&self) -> u64 {
        self.leaves
    }

    /// Whether this value has no scalar positions
    pub fn is_empty(&self) -> bool {
        self.leaves == 0
    }

    /// The bits it takes, with the padding between its parts
    pub(super) fn width(&self) -> Width {
        match self.parts.as_ref() {
            Parts::Listed(all) => Width::new(all.iter().map(|p| p.width.bits()).sum()),
            Parts::Scalar(_) | Parts::Group(_) | Parts::Run { .. } => bits(self.end - self.start),
        }
    }

    /// [`Self::start`] as a checked width
    pub(super) fn first(&self) -> Width {
        bits(self.start)
    }

    /// [`Self::end`] as a checked width
    pub(super) fn last(&self) -> Width {
        bits(self.end)
    }

    /// Look up a scalar without expanding the preceding repetitions
    pub fn get(&self, mut index: u64) -> Option<Position> {
        if index >= self.leaves {
            return None;
        }
        let mut pos = match self.parts.as_ref() {
            Parts::Scalar(pos) => *pos,
            Parts::Listed(all) => *all.get(usize::try_from(index).ok()?)?,
            Parts::Group(parts) => {
                let mut found = None;
                for part in parts {
                    if index < part.leaves {
                        found = part.get(index);
                        break;
                    }
                    index -= part.leaves;
                }
                found?
            }
            Parts::Run {
                samples,
                cycle_start,
                stride_words,
            } => {
                let per = samples.first()?.leaves;
                let element = usize::try_from(index / per).ok()?;
                let local = index % per;
                if element < samples.len() {
                    samples[element].get(local)?
                } else {
                    let period = samples.len() - cycle_start;
                    let relative = element - cycle_start;
                    let cycles = u64::try_from(relative / period).ok()?;
                    let mut pos = samples[cycle_start + relative % period].get(local)?;
                    pos.word = pos.word.checked_add(cycles.checked_mul(*stride_words)?)?;
                    pos
                }
            }
        };
        pos.word = pos.word.checked_add(self.word_shift)?;
        Some(pos)
    }
}

/// A bit position of a whole placement, which [`Placement::of`] found to fit
fn bits(at: u64) -> Width {
    Width::new(u32::try_from(at).expect("a placement ends within a 32-bit width"))
}

type PlaceMemo = HashMap<(*const VarRepr, u64), Placement>;

fn place(r: &VarRepr, at: u64, var: Option<VarId>) -> Result<Placement, DeclineReason> {
    let mut memo = PlaceMemo::new();
    place_memo(r, at, var, &mut memo)
}

fn shift_placement(
    inner: &Placement,
    word_shift: u64,
    var: Option<VarId>,
) -> Result<Placement, DeclineReason> {
    let bit_shift = word_shift
        .checked_mul(WORD_BITS)
        .ok_or_else(|| limit(var))?;
    let start = inner
        .start
        .checked_add(bit_shift)
        .ok_or_else(|| limit(var))?;
    let end = inner.end.checked_add(bit_shift).ok_or_else(|| limit(var))?;
    let total_shift = inner
        .word_shift
        .checked_add(word_shift)
        .ok_or_else(|| limit(var))?;
    Ok(Placement {
        start,
        end,
        leaves: inner.leaves,
        word_shift: total_shift,
        parts: Arc::clone(&inner.parts),
    })
}

/// Share each `(node, bit_in_word)` placement across nested repeated runs so memory stays linear in `r`
fn place_memo(
    r: &VarRepr,
    at: u64,
    var: Option<VarId>,
    memo: &mut PlaceMemo,
) -> Result<Placement, DeclineReason> {
    let base_word = at / WORD_BITS;
    let rem = at % WORD_BITS;
    let key = (std::ptr::from_ref(r), rem);
    if let Some(cached) = memo.get(&key) {
        return shift_placement(cached, base_word, var);
    }
    let placed = place_at_word_offset(r, rem, var, memo)?;
    let shifted = shift_placement(&placed, base_word, var)?;
    memo.insert(key, placed);
    Ok(shifted)
}

fn place_at_word_offset(
    r: &VarRepr,
    at: u64,
    var: Option<VarId>,
    memo: &mut PlaceMemo,
) -> Result<Placement, DeclineReason> {
    let leaf = |width: Width| {
        let bits = u64::from(width.bits());
        if bits > WORD_BITS {
            return Err(DeclineReason::LayoutLimit {
                var,
                why: format!("a {bits}-bit part is wider than a state word"),
            });
        }
        let leaf_start = if at % WORD_BITS + bits > WORD_BITS {
            at.checked_next_multiple_of(WORD_BITS)
                .ok_or_else(|| limit(var))?
        } else {
            at
        };
        Ok(Placement {
            start: at,
            end: leaf_start.checked_add(bits).ok_or_else(|| limit(var))?,
            leaves: 1,
            word_shift: 0,
            parts: Arc::new(Parts::Scalar(Position {
                word: leaf_start / WORD_BITS,
                offset: u32::try_from(leaf_start % WORD_BITS).map_err(|_| limit(var))?,
                width,
            })),
        })
    };
    let group = |parts: Vec<Placement>| {
        let leaves = parts
            .iter()
            .try_fold(0u64, |n, p| n.checked_add(p.leaves))
            .ok_or_else(|| limit(var))?;
        Ok(Placement {
            start: at,
            end: parts.last().map_or(at, Placement::end),
            leaves,
            word_shift: 0,
            parts: Arc::new(Parts::Group(parts)),
        })
    };
    // one bit for each of a list of values
    let mask = |bits: u32| {
        let bits = u64::from(bits);
        if bits <= WORD_BITS {
            return leaf(Width::new(u32::try_from(bits).map_err(|_| limit(var))?));
        }
        // a wide mask has one leaf per word of members, each on a word of its own
        let first = at
            .checked_next_multiple_of(WORD_BITS)
            .ok_or_else(|| limit(var))?;
        let mut words = Vec::new();
        for word in 0..bits.div_ceil(WORD_BITS) {
            let width = (bits - word * WORD_BITS).min(WORD_BITS);
            let width = Width::new(u32::try_from(width).map_err(|_| limit(var))?);
            let start = first + word * WORD_BITS;
            words.push(Placement {
                start,
                end: start + u64::from(width.bits()),
                leaves: 1,
                word_shift: 0,
                parts: Arc::new(Parts::Scalar(Position {
                    word: start / WORD_BITS,
                    offset: 0,
                    width,
                })),
            });
        }
        group(words)
    };
    let mut slots = |slots: &Slots<VarRepr>, n: u32, at: u64| match slots.own() {
        Some(own) => {
            let parts = place_parts(own, at, var, memo)?;
            let end = parts.last().map_or(at, Placement::end);
            let leaves = (parts.iter())
                .try_fold(0u64, |n, p| n.checked_add(p.leaves))
                .ok_or_else(|| limit(var))?;
            Ok(Placement {
                start: at,
                end,
                leaves,
                word_shift: 0,
                parts: Arc::new(Parts::Group(parts)),
            })
        }
        None => repeat(slots, n, at, var, memo),
    };
    match r {
        VarRepr::Bool => leaf(Width::new(1)),
        VarRepr::Int { bits, .. } | VarRepr::Enum { bits, .. } => leaf(*bits),
        VarRepr::BitSet { bits, .. } => mask(bits.bits()),
        VarRepr::Interned => leaf(Width::new(HANDLE_BITS)),
        VarRepr::Tuple(xs) => group(place_parts(xs, at, var, memo)?),
        VarRepr::Record(fs) => group(place_parts(fs.iter().map(|(_, x)| x), at, var, memo)?),
        VarRepr::Function { keys, range } => slots(
            range,
            u32::try_from(keys.len()).map_err(|_| limit(var))?,
            at,
        ),
        VarRepr::Map { universe, range } => {
            let n = u32::try_from(universe.len()).map_err(|_| limit(var))?;
            let present = mask(n)?;
            let run = repeat(range, n, present.end, var, memo)?;
            group(vec![present, run])
        }
        VarRepr::Seq {
            max_len: n,
            fixed,
            elem,
            ..
        } => {
            let length = leaf(length_width(*n, *fixed, var)?)?;
            let run = slots(elem, *n, length.end)?;
            group(vec![length, run])
        }
        VarRepr::SparseSet { cap: n, elem } => {
            let length = leaf(Width::try_bits_for_count(u64::from(*n) + 1, var)?)?;
            let run = repeat(elem, *n, length.end, var, memo)?;
            group(vec![length, run])
        }
    }
}

fn place_parts<'a>(
    parts: impl IntoIterator<Item = &'a VarRepr>,
    mut at: u64,
    var: Option<VarId>,
    memo: &mut PlaceMemo,
) -> Result<Vec<Placement>, DeclineReason> {
    parts
        .into_iter()
        .map(|part| {
            let placed = place_memo(part, at, var, memo)?;
            at = placed.end;
            Ok(placed)
        })
        .collect()
}

/// A repeated start within a word fixes all later positions up to a whole-word shift
fn repeat(
    elem: &VarRepr,
    n: u32,
    from: u64,
    var: Option<VarId>,
    memo: &mut PlaceMemo,
) -> Result<Placement, DeclineReason> {
    let mut seen = [None; WORD_BITS as usize];
    let mut samples: Vec<Placement> = Vec::new();
    let mut end = from;
    let mut cycle_start = 0;
    let mut stride_words = 0;
    let count = usize::try_from(n).map_err(|_| limit(var))?;
    while samples.len() < count {
        let slot = &mut seen[usize::try_from(end % WORD_BITS).map_err(|_| limit(var))?];
        if let Some((first, start)) = *slot {
            cycle_start = first;
            let stride = end - start;
            stride_words = stride / WORD_BITS;
            let period = samples.len() - first;
            let remaining = count - samples.len();
            let cycles = u64::try_from(remaining / period).map_err(|_| limit(var))?;
            let tail = remaining % period;
            let extra = if tail == 0 {
                0
            } else {
                samples[first + tail - 1].end - start
            };
            end = cycles
                .checked_mul(stride)
                .and_then(|d| end.checked_add(d))
                .and_then(|e| e.checked_add(extra))
                .ok_or_else(|| limit(var))?;
            break;
        }
        *slot = Some((samples.len(), end));
        let sample = place_memo(elem, end, var, memo)?;
        end = sample.end;
        samples.push(sample);
    }
    let leaves = samples
        .first()
        .map_or(0, Placement::len)
        .checked_mul(u64::from(n))
        .ok_or_else(|| limit(var))?;
    Ok(Placement {
        start: from,
        end,
        leaves,
        word_shift: 0,
        parts: Arc::new(Parts::Run {
            samples,
            cycle_start,
            stride_words,
        }),
    })
}

#[cfg(test)]
mod tests {
    use super::{Placement, place};
    use crate::pipeline::schema::{VarRepr, Width};

    /// The words of 1, 32 and 32 bits are two in either order, so nothing moves for them. Two
    /// of 40 bits and two of 24 take three words in order, and two where each fills a word
    #[test]
    fn a_leaf_moves_only_where_that_saves_a_word() {
        let int = |bits: u32| VarRepr::Int {
            min: 0,
            max: (1i64 << bits) - 1,
            bits: Width::new(bits),
        };
        let fit = |widths: &[u32], most| {
            let reprs: Vec<_> = widths.iter().map(|w| int(*w)).collect();
            Placement::first_fit(&reprs.iter().collect::<Vec<_>>(), most).unwrap()
        };
        assert_eq!(fit(&[1, 32, 32], 2), None);
        let placed = fit(&[40, 40, 24, 24], 3).expect("two words hold them");
        let starts: Vec<_> = placed.iter().map(Placement::start).collect();
        assert_eq!(starts, [0, 64, 40, 104]);
    }

    /// Placement one element at a time, the rule `place` must agree with
    fn naive(r: &VarRepr, at: u64, out: &mut Vec<(u64, u64)>) -> u64 {
        let mut leaf = |at: u64, bits: u64| {
            let start = if at % 64 + bits > 64 {
                at.next_multiple_of(64)
            } else {
                at
            };
            out.push((start, bits));
            start + bits
        };
        match r {
            VarRepr::Bool => leaf(at, 1),
            VarRepr::Int { bits, .. } => leaf(at, u64::from(bits.bits())),
            VarRepr::Tuple(parts) => parts.iter().fold(at, |end, p| naive(p, end, out)),
            VarRepr::SparseSet { cap, elem } => {
                let count = u64::from(32 - cap.leading_zeros());
                (0..*cap).fold(leaf(at, count), |end, _| naive(elem, end, out))
            }
            _ => unreachable!("only the shapes these tests build"),
        }
    }

    fn int(bits: u32) -> VarRepr {
        let max = if bits < 63 {
            (1i64 << bits) - 1
        } else {
            i64::MAX
        };
        VarRepr::Int {
            min: 0,
            max,
            bits: Width::new(bits),
        }
    }

    #[test]
    fn repeated_elements_place_as_one_at_a_time() {
        let shapes = [
            int(3),
            int(0),
            int(64),
            VarRepr::Tuple(vec![int(5), VarRepr::Bool, int(17)]),
            VarRepr::SparseSet {
                cap: 3,
                elem: Box::new(int(7)),
            },
        ];
        for elem in &shapes {
            for cap in [0, 1, 2, 20, 21, 22, 63, 64, 65, 1000, 4097] {
                for at in [0, 5, 63, 64, 130] {
                    let set = VarRepr::SparseSet {
                        cap,
                        elem: Box::new(elem.clone()),
                    };
                    let mut expected = Vec::new();
                    let end = naive(&set, at, &mut expected);
                    let plan = place(&set, at, None).unwrap();
                    assert_eq!(plan.end(), end, "{elem:?} x {cap} from {at}");
                    assert_eq!(plan.len(), u64::try_from(expected.len()).unwrap());
                    for (i, want) in (0..).zip(expected) {
                        let p = plan.get(i).unwrap();
                        assert_eq!(
                            (
                                p.word() * 64 + u64::from(p.offset()),
                                u64::from(p.width().bits())
                            ),
                            want,
                            "{elem:?} x {cap} from {at} at leaf {i}"
                        );
                    }
                }
            }
        }
    }

    #[test]
    fn huge_runs_place_without_walking_every_element() {
        // a 32-bit count fills bits 0..32, then 3-bit elements: 10 fill the first word to
        // bit 62 and every later word holds 21, the last word holding the rest
        let set = VarRepr::SparseSet {
            cap: u32::MAX,
            elem: Box::new(int(3)),
        };
        let rest = u64::from(u32::MAX) - 10;
        let whole = rest / 21;
        let tail = rest % 21;
        let end = 64 + whole * 64 + tail * 3;
        assert_eq!(place(&set, 0, None).unwrap().end(), end);
        // a run nested in a run multiplies past what the placement counts in
        let nested = VarRepr::SparseSet {
            cap: u32::MAX,
            elem: Box::new(VarRepr::SparseSet {
                cap: u32::MAX,
                elem: Box::new(int(64)),
            }),
        };
        assert!(place(&nested, 0, None).is_err());
    }
}
