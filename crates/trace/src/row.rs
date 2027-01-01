//! The one boundary between what a backend emitted and what a search may read.
//!
//! A backend appends to an [`Expansion`] (its display pass) or returns physical [`Build`]s (its
//! ordered pass). Either can hold builds past the first one that ends the search, whose keys
//! and codes may be another state's or nothing at all. This module alone decides where a row
//! ends, and a search reads only what it hands on:
//!
//! - [`Batch`] gives one [`ParentRow`] at a time. The next parent opens only once
//!   [`ParentRow::finish`] returned [`RowEnd::Complete`]
//! - [`OrderedRow`] is a prefix of a parent's builds that includes the one that ended it
//!
//! A trapped state has no key to look up. A state that fails a named invariant has one and is
//! admitted first, even where evaluating that invariant overflowed.

use crate::search::{Build, Candidate, Row};

mod replay;

pub(crate) use replay::Replay;

/// Whether an invariant `code` names no invariant, which marks a state whose fingerprint or
/// invariants trapped ([`Candidate::Trapped`])
pub const fn trapped(code: u32) -> bool {
    code == warpspec_abi::INV_OVERFLOW
}

/// Producer columns for [`crate::Expand`]. Consumers take ownership through
/// [`Expansion::rows`] before reading successors.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct States {
    /// `words` words per state, back to back
    pub words: Vec<u64>,
    /// Each state's key: its 64-bit fingerprint, or its 128-bit one where the model keys on
    /// 128 bits, never cut to 64
    pub fingerprints: Vec<u128>,
    /// Each state's invariant code: 0, or the code of the first invariant that fails. A state
    /// whose code is [`trapped`] has no key, whatever `fingerprints` holds for it
    pub codes: Vec<u32>,
}

impl States {
    pub fn len(&self) -> usize {
        self.fingerprints.len()
    }

    pub fn is_empty(&self) -> bool {
        self.fingerprints.is_empty()
    }
}

/// A successor the CONSTRAINT or ACTION_CONSTRAINT prunes that fails an invariant, which TLC
/// checks though it never explores it
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PrunedKid {
    /// Its parent, by index into the run
    pub parent: u32,
    /// The slot that built it, or `NO_SLOT` from a backend that names slots only along a path
    /// once it is found
    pub slot: u32,
    /// The invariant code it fails with
    pub code: u32,
    /// How many kept successors of `parent` Next emitted before this pruned successor, so
    /// kept successor `j` (0-based within `parent`) precedes this pruned successor iff
    /// `j < after_kids`
    pub after_kids: u32,
    /// The slot's family cursor before the build, which builds it again from the parent;
    /// empty where `slot` is `NO_SLOT`
    pub it: Vec<u64>,
}

/// A build outside the encoding. Within one slot the backend cannot order it against the
/// slot's other builds
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Overflow {
    /// The slot that builds it first, or `NO_SLOT` from a backend that names slots only along
    /// a path once it is found
    pub slot: u32,
    /// The overflow site its failed check left, when the backend reads it
    pub site: Option<u64>,
}

impl Overflow {
    /// The one rule for an overflow against any other event of its parent: it ends the row
    /// before an event only where its slot is known to build earlier. An event of the same
    /// slot, a trapped key included, comes first
    const fn ends_before(self, slot: u32) -> bool {
        self.slot < slot
    }

    const fn is_placed(self) -> bool {
        self.slot != warpspec_abi::NO_SLOT
    }
}

/// The successors of the first `done` states of a run, as a backend produced them. Only the
/// producer methods build one. Its columns can run past the first stop, so they are private and a
/// search reads the [`Batch`] that [`Self::rows`] makes of it, parent by parent up to that stop.
///
/// ```compile_fail,E0451
/// let batch = warpspec_trace::Expansion {
///     done: 1,
///     ..warpspec_trace::Expansion::default()
/// };
/// ```
/// ```compile_fail,E0616
/// fn bypass(batch: &warpspec_trace::Expansion) {
///     let _ = batch.kids.fingerprints[0];
/// }
/// ```
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Expansion {
    /// How many states of the run, from its first, this expanded: at least one, and fewer
    /// than all only when their successors would not fit in the backend's memory at once
    pub(crate) done: usize,
    /// The first expanded state, by index into the run, from which Next generates nothing
    dead: Option<usize>,
    /// The first expanded state, by index into the run, one of whose successors holds a value
    /// outside the encoding, a sequence a pruned successor cuts short included
    over: Option<(usize, Overflow)>,
    /// The pruned successors that fail an invariant, grouped by parent in the run's order
    /// and in the order Next emits them within a parent
    pruned: Vec<PrunedKid>,
    /// Every successor the CONSTRAINT keeps, grouped by parent in the run's order and in the
    /// order Next emits them within a parent
    kids: States,
    /// Each kid's parent, by index into the run
    parents: Vec<u32>,
    /// The slot that built each kid, or `NO_SLOT` from a backend that names slots only along
    /// a path once it is found
    slots: Vec<u32>,
}

/// How the parents of a whole emitted batch ended
pub(crate) struct Ends {
    pub(crate) done: usize,
    pub(crate) dead: Option<usize>,
    pub(crate) over: Option<(usize, Overflow)>,
}

impl PrunedKid {
    /// One from a producer that recovers physical slots and cursors only along a found path
    pub fn unplaced(parent: u32, after_kids: u32, code: u32) -> Self {
        Self {
            parent,
            slot: warpspec_abi::NO_SLOT,
            code,
            after_kids,
            it: Vec::new(),
        }
    }
}

impl States {
    pub fn push(&mut self, state: &[u64], key: u128, code: u32) {
        self.words.extend_from_slice(state);
        self.fingerprints.push(key);
        self.codes.push(code);
    }

    pub fn fits(&self, count: usize, width: usize) -> bool {
        self.len() == count
            && self.codes.len() == count
            && count.checked_mul(width) == Some(self.words.len())
    }

    fn state(&self, i: usize, width: usize) -> &[u64] {
        &self.words[i * width..(i + 1) * width]
    }

    /// Init may be stored in a different order from enumeration.
    pub fn initial(&self, i: usize, width: usize) -> Option<Candidate> {
        (i < self.len() && self.fits(self.len(), width)).then(|| {
            Candidate::evaluated(self.state(i, width).to_vec(), self.codes[i], || {
                self.fingerprints[i]
            })
        })
    }

    pub(crate) fn roots<'a>(
        &'a self,
        width: usize,
        positions: &[u32],
        pruned: &'a [u32],
    ) -> Result<impl Iterator<Item = Root<'a>> + use<'a>, &'static str> {
        if !self.fits(self.len(), width) {
            return Err("invalid Init states");
        }
        let mut order: Vec<_> = (0..self.len() + pruned.len()).collect();
        if !positions.is_empty() {
            if positions.len() != order.len() {
                return Err("invalid Init positions");
            }
            order.sort_by_key(|&i| positions[i]);
        }
        let mut order = order.into_iter();
        Ok(std::iter::from_fn(move || {
            let i = order.next()?;
            Some(if i >= self.len() {
                let j = i - self.len();
                Root::Pruned(j, pruned[j])
            } else if trapped(self.codes[i]) {
                order = Vec::new().into_iter();
                Root::Trapped
            } else {
                Root::Kept(i, self.kept(i, width))
            })
        }))
    }

    fn kept(&self, i: usize, width: usize) -> Kept<'_> {
        Kept {
            state: self.state(i, width),
            key: self.fingerprints[i],
            code: self.codes[i],
        }
    }
}

pub(crate) enum Root<'a> {
    Kept(usize, Kept<'a>),
    Pruned(usize, u32),
    Trapped,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Kept<'a> {
    pub state: &'a [u64],
    pub key: u128,
    pub code: u32,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Event<'a> {
    Kept { slot: u32, kid: Kept<'a> },
    Pruned(&'a PrunedKid),
}

/// The stop a row ends at, with nothing of the batch after it readable
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cut {
    Trapped,
    Overflow(Overflow),
}

/// Host display searches can report both deadlock and an unpositioned failure.
/// These are independent goals, settled only after all events of that parent.
#[derive(Debug, PartialEq, Eq)]
pub enum RowEnd {
    Complete {
        dead: bool,
        overflow: Option<Overflow>,
    },
    Cut(Cut),
}

/// The unread parents of a single backend expansion.
///
/// ```compile_fail,E0616
/// fn bypass(batch: &warpspec_trace::row::Batch) {
///     let _ = batch.raw.dead;
/// }
/// ```
pub struct Batch {
    raw: Expansion,
    width: usize,
    next: Option<usize>,
    kept: usize,
    pruned: usize,
}

impl Expansion {
    pub fn push_kept(&mut self, parent: u32, slot: u32, state: &[u64], key: u128, code: u32) {
        self.kids.push(state, key, code);
        self.parents.push(parent);
        self.slots.push(slot);
    }

    pub fn push_pruned(&mut self, pruned: PrunedKid) {
        self.pruned.push(pruned);
    }

    /// Records how `parent` ended, the parents before it finished already. Only the batch's
    /// first deadlock and first overflow count
    pub fn finish_parent(&mut self, parent: usize, dead: bool, overflow: Option<Overflow>) {
        self.done = parent + 1;
        if dead {
            self.dead.get_or_insert(parent);
        }
        if let Some(overflow) = overflow {
            self.over.get_or_insert((parent, overflow));
        }
    }

    /// How many kept successors a producer appended, those past the first stop included
    pub fn kept_len(&self) -> usize {
        self.kids.len()
    }

    pub(crate) fn overflowed(&self) -> bool {
        self.over.is_some()
    }

    /// A batch whose columns a backend emitted whole, cut at its first trapped key
    pub(crate) fn emitted(
        kids: States,
        parents: Vec<u32>,
        slots: Vec<u32>,
        pruned: Vec<PrunedKid>,
        Ends { done, dead, over }: Ends,
    ) -> Self {
        Self {
            done,
            dead,
            over,
            pruned,
            kids,
            parents,
            slots,
        }
        .through_trap()
    }

    /// Worker chunks use parent numbers relative to the whole batch.
    pub fn join(mut chunks: impl Iterator<Item = (bool, Self)>) -> Self {
        let Some((mut stopped, mut batch)) = chunks.next() else {
            return Self::default();
        };
        while !stopped {
            let Some((last, chunk)) = chunks.next() else {
                break;
            };
            batch.append(chunk);
            stopped = last;
        }
        batch
    }

    fn append(&mut self, chunk: Self) {
        self.done = chunk.done;
        self.dead = self.dead.or(chunk.dead);
        self.over = self.over.or(chunk.over);
        self.pruned.extend(chunk.pruned);
        self.kids.words.extend(chunk.kids.words);
        self.kids.fingerprints.extend(chunk.kids.fingerprints);
        self.kids.codes.extend(chunk.kids.codes);
        self.parents.extend(chunk.parents);
        self.slots.extend(chunk.slots);
    }

    /// Cuts the batch at its first trapped key, so nothing counted over it, such as the
    /// recovery bounds, covers what a search may not read
    fn through_trap(mut self) -> Self {
        if let Some(k) = self.kids.codes.iter().position(|&c| trapped(c)) {
            let parent = self.parents[k] as usize;
            self.done = parent + 1;
            self.dead = self.dead.filter(|&i| i < parent);
            self.over = self.over.filter(|&(i, over)| {
                i < parent || (i == parent && over.ends_before(self.slots[k]))
            });
            let first = self.parents.partition_point(|&i| (i as usize) < parent);
            self.pruned.truncate(self.pruned.partition_point(|p| {
                (p.parent as usize) < parent
                    || (p.parent as usize == parent && p.after_kids as usize <= k - first)
            }));
            let n = k + 1;
            let width = self.kids.words.len() / self.kids.len();
            self.kids.words.truncate(n * width);
            self.kids.codes.truncate(n);
            self.kids.fingerprints.truncate(n);
            self.parents.truncate(n);
            self.slots.truncate(n);
        }
        self
    }

    pub fn rows(self, width: usize, requested: usize) -> Result<Batch, &'static str> {
        let n = self.kids.len();
        if !(1..=requested).contains(&self.done)
            || width == 0
            || !self.kids.fits(n, width)
            || self.parents.len() != n
            || self.slots.len() != n
            || self.dead.is_some_and(|i| i >= self.done)
            || self.over.is_some_and(|(i, _)| i >= self.done)
        {
            return Err("invalid expansion");
        }
        Ok(Batch {
            raw: self,
            width,
            next: Some(0),
            kept: 0,
            pruned: 0,
        })
    }
}

impl Batch {
    /// Taking a row suspends the batch until the row is exhausted and finished.
    pub fn next_row(&mut self) -> Option<ParentRow<'_>> {
        let parent = self.next.take()?;
        Some(ParentRow {
            parent,
            first: self.kept,
            batch: self,
            end: None,
        })
    }
}

/// A single-use cursor. Dropping it early leaves all later parents inaccessible.
///
/// ```compile_fail,E0616
/// fn bypass(row: warpspec_trace::row::ParentRow<'_>) {
///     let _ = row.batch.raw.kids.fingerprints[0];
/// }
/// ```
/// ```compile_fail,E0608
/// fn index(mut row: warpspec_trace::row::ParentRow<'_>) {
///     let _ = row.events()[1];
/// }
/// ```
pub struct ParentRow<'a> {
    batch: &'a mut Batch,
    parent: usize,
    first: usize,
    end: Option<RowEnd>,
}

impl ParentRow<'_> {
    pub fn parent(&self) -> usize {
        self.parent
    }

    /// Merge failed prunes with kept states at their exact emission positions.
    pub fn events(&mut self) -> impl Iterator<Item = Event<'_>> {
        let Batch {
            raw,
            width,
            kept,
            pruned,
            ..
        } = &mut *self.batch;
        let raw = &*raw;
        let width = *width;
        let parent = self.parent;
        let first = self.first;
        let end = &mut self.end;
        let overflow = raw.over.filter(|&(i, _)| i == parent).map(|(_, over)| over);
        std::iter::from_fn(move || {
            if end.is_some() {
                return None;
            }
            let k = *kept;
            if let Some(p) = raw.pruned.get(*pruned)
                && p.parent as usize == parent
                && p.after_kids as usize == k - first
            {
                if let Some(over) = overflow
                    && over.ends_before(p.slot)
                {
                    *end = Some(RowEnd::Cut(Cut::Overflow(over)));
                    return None;
                }
                *pruned += 1;
                return Some(Event::Pruned(p));
            }
            if raw.parents.get(k).is_some_and(|&p| p as usize == parent) {
                let slot = raw.slots[k];
                if let Some(over) = overflow
                    && over.ends_before(slot)
                {
                    *end = Some(RowEnd::Cut(Cut::Overflow(over)));
                    return None;
                }
                if trapped(raw.kids.codes[k]) {
                    *end = Some(RowEnd::Cut(Cut::Trapped));
                    return None;
                }
                *kept += 1;
                return Some(Event::Kept {
                    slot,
                    kid: raw.kids.kept(k, width),
                });
            }
            *end = Some(match overflow {
                Some(over) if over.is_placed() => RowEnd::Cut(Cut::Overflow(over)),
                _ => RowEnd::Complete {
                    dead: raw.dead == Some(parent),
                    overflow,
                },
            });
            None
        })
    }

    #[must_use = "the parent may have trapped"]
    pub fn finish(self) -> Result<RowEnd, &'static str> {
        let end = self.end.ok_or("unfinished trace row")?;
        if matches!(end, RowEnd::Complete { .. }) {
            let b = self.batch;
            let next = self.parent + 1;
            if let Some(&p) = b.raw.parents.get(b.kept)
                && ((p as usize) < next || p as usize >= b.raw.done)
            {
                return Err("successors out of parent order");
            }
            if let Some(p) = b.raw.pruned.get(b.pruned)
                && ((p.parent as usize) < next || p.parent as usize >= b.raw.done)
            {
                return Err("invalid pruned position");
            }
            b.next = (next < b.raw.done).then_some(next);
        }
        Ok(end)
    }
}

impl Candidate {
    /// A trap's fingerprint column is unspecified and must never be read.
    pub fn evaluated(state: Vec<u64>, code: u32, key: impl FnOnce() -> u128) -> Self {
        if trapped(code) {
            Self::Trapped(state)
        } else {
            Self::Kept {
                state,
                key: key(),
                code,
            }
        }
    }

    fn checked(self) -> Self {
        match self {
            Self::Kept { state, code, key } => Self::evaluated(state, code, || key),
            other => other,
        }
    }
}

impl Build {
    /// Stops independent of discovery. A failed check on a kept or pruned state
    /// still needs the search's admission and check policy.
    pub fn ends_row(&self) -> bool {
        match self.result {
            Candidate::Overflow { .. }
            | Candidate::Fault { .. }
            | Candidate::BeforeInsertion { .. }
            | Candidate::Trapped(_)
            | Candidate::Incomplete(_) => true,
            Candidate::Kept { code, .. } => trapped(code),
            Candidate::Intermediate | Candidate::Pruned { .. } => false,
        }
    }
}

/// Decode through the first unconditional stop. The terminal build belongs
/// to the ordered witness and contributes to its generation counts.
pub fn decode_ordered<E>(
    records: std::ops::Range<usize>,
    mut read: impl FnMut(usize, Option<&Build>) -> Result<Build, E>,
) -> Result<Row, E> {
    let mut row = Vec::with_capacity(records.len());
    for at in records {
        let mut build = read(at, row.last())?;
        build.result = build.result.checked();
        let stop = build.ends_row();
        row.push(build);
        if stop {
            break;
        }
    }
    Ok(row)
}

/// Validated prefix of an ordered backend's physical builds. A replay may
/// stop earlier upon admission. The witness includes the final failed build.
pub struct OrderedRow {
    row: Row,
    dead: bool,
}

impl OrderedRow {
    pub fn dead(&self) -> bool {
        self.dead
    }
    pub fn trapped(&self) -> bool {
        self.row
            .last()
            .is_some_and(|b| matches!(b.result, Candidate::Trapped(_)))
    }
    pub fn checked(&self) -> &[Build] {
        &self.row
    }
    pub fn into_builds(self) -> Row {
        self.row
    }
}

/// Ordered adapters can supply speculative suffixes, including after an
/// unkeyed failure. Discard them before checking copies or looking up keys.
pub fn ordered_rows(rows: Vec<Row>, check_deadlock: bool) -> impl Iterator<Item = OrderedRow> {
    let mut rows = rows.into_iter();
    std::iter::from_fn(move || {
        let mut row = rows.next()?;
        let dead = check_deadlock && row.is_empty();
        if let Some(at) = row.iter().position(Build::ends_row) {
            row.truncate(at + 1);
            let last = &mut row[at].result;
            if let Candidate::Kept { state, .. } = last {
                *last = Candidate::Trapped(std::mem::take(state));
            }
            rows = Vec::new().into_iter();
        } else if dead {
            rows = Vec::new().into_iter();
        }
        Some(OrderedRow { row, dead })
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::search::RecoveryCounts;
    use crate::twopass::{Counted, Emitted, NO_SITE, NO_SLOT};
    use warpspec_abi::INV_OVERFLOW;

    #[test]
    fn a_trap_has_no_lookup_and_hides_even_a_colliding_key() {
        let mut reads = Vec::new();
        for trap in 0..=4 {
            reads.clear();
            let row = decode_ordered(0..4, |at, _| {
                assert!(at <= trap);
                let code = if at == trap { INV_OVERFLOW } else { 0 };
                let result = Candidate::evaluated(vec![at as u64], code, || {
                    reads.push(at);
                    17
                });
                Ok::<_, ()>(Build {
                    slot: at as u32,
                    copy: 0,
                    cursor: vec![],
                    result,
                })
            })
            .unwrap();
            assert_eq!(reads, (0..trap).collect::<Vec<_>>());
            assert_eq!(row.len(), (trap + 1).min(4));
            if trap < 4 {
                assert_eq!(row[trap].result, Candidate::Trapped(vec![trap as u64]));
            }
        }
    }

    #[test]
    fn finishing_early_cannot_release_a_later_parent() {
        let mut raw = Expansion::default();
        raw.push_kept(0, 0, &[4], 4, 0);
        raw.push_kept(0, 1, &[5], 4, INV_OVERFLOW);
        raw.finish_parent(0, false, None);
        raw.finish_parent(1, true, None);
        let mut batch = raw.rows(1, 2).unwrap();
        let mut row = batch.next_row().unwrap();
        assert!(matches!(
            row.events().next(),
            Some(Event::Kept { slot: 0, .. })
        ));
        assert!(row.finish().is_err());
        assert!(batch.next_row().is_none());
    }

    #[test]
    fn two_pass_recovery_uses_only_the_emitted_prefix() {
        let c = Counted::new(
            vec![2, 0, 1],
            vec![2, 0, 9],
            vec![NO_SLOT, NO_SLOT, 2],
            vec![NO_SITE, NO_SITE, 7],
            vec![0; 3],
        )
        .unwrap();
        let offsets = c.offsets(8, 12, 1024);
        let mut e = Emitted {
            slots: vec![0, 1, 0],
            ..Emitted::default()
        };
        e.kids.push(&[3], 3, 0);
        e.kids.push(&[4], 3, INV_OVERFLOW);
        e.kids.push(&[5], 5, 1);
        let raw = c.expansion(&offsets, true, 1, e);
        let mut recovery = RecoveryCounts::default();
        c.record_recovery(&raw, &mut recovery);
        assert_eq!(
            recovery,
            RecoveryCounts {
                maximum: 2,
                pruned: false,
                failed: false
            }
        );
        let mut batch = raw.rows(1, 3).unwrap();
        let mut row = batch.next_row().unwrap();
        assert_eq!(
            row.events().collect::<Vec<_>>(),
            [Event::Kept {
                slot: 0,
                kid: Kept {
                    state: &[3],
                    key: 3,
                    code: 0
                }
            }]
        );
        assert_eq!(row.finish(), Ok(RowEnd::Cut(Cut::Trapped)));
        assert!(batch.next_row().is_none());
    }

    #[test]
    fn only_an_earlier_slot_can_establish_overflow_before_a_trap() {
        for trap in 0..=3 {
            let over = Overflow {
                slot: 1,
                site: Some(9),
            };
            let mut raw = Expansion::default();
            for slot in 0..4 {
                let code = if slot == trap { INV_OVERFLOW } else { 1 };
                raw.push_kept(0, slot, &[4], 4, code);
            }
            raw.finish_parent(0, false, Some(over));
            raw.finish_parent(1, true, None);
            let mut batch = raw.rows(1, 2).unwrap();
            let mut row = batch.next_row().unwrap();
            assert_eq!(row.events().count(), trap.min(2) as usize);
            let cut = if trap <= 1 {
                Cut::Trapped
            } else {
                Cut::Overflow(over)
            };
            assert_eq!(row.finish(), Ok(RowEnd::Cut(cut)));
            assert!(batch.next_row().is_none());
        }
    }
}
