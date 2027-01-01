//! The host side of a GPU expansion in two passes, shared by the Metal and CUDA tracers: a
//! count pass gives each state's kept successors, what `successors` returns, its first
//! overflowing slot and its failed pruned successors; the host turns the counts into offsets;
//! an emit pass writes each state's successors and pruned records at its offsets. The
//! successors therefore come back grouped by parent in the run's order and in Next's order
//! within a parent, the order the CPU runner expands a level in

use std::fmt;

use crate::row::{Ends, Overflow};
use crate::search::{Build, Expansion, PrunedKid, RecoveryCounts, Row, States};

/// The slot a count pass writes for a state none of whose builds overflows
pub const NO_SLOT: u32 = warpspec_abi::NO_SLOT;

/// Where a count pass's counts of kept successors and failed pruned ones stop, so a state with
/// more than fit in a u32 never wraps to a smaller count the emit pass would write past
pub const SATURATED: u32 = warpspec_abi::SATURATED;

/// The site a count pass writes for a state that overflows nowhere, or whose backend does
/// not read the site
pub const NO_SITE: u64 = warpspec_abi::NO_SITE;

/// What the count pass found for each state of a run, with no count saturated
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Counted {
    /// Kept successors, each copy counted
    kids: Vec<u32>,
    /// What `successors` returns, 0 for a deadlock
    generated: Vec<u32>,
    /// The first slot whose build overflows, or [`NO_SLOT`]
    over: Vec<u32>,
    /// The overflow site the failed check of that slot left, or [`NO_SITE`]
    site: Vec<u64>,
    /// Pruned successors failing an invariant, one per build
    pruned: Vec<u32>,
}

/// A state of the run whose kept successors or failed pruned ones reached [`SATURATED`], more
/// than an expansion lays out
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Saturated {
    /// The state, by index into the run
    pub state: usize,
}

impl fmt::Display for Saturated {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "state {} of a trace expansion has {SATURATED} or more successors to lay out, more than a trace expansion holds",
            self.state
        )
    }
}

impl std::error::Error for Saturated {}

/// Boundaries of complete emission streams in one device buffer, including empty rows
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OrderedOffsets {
    ends: Vec<usize>,
}

impl OrderedOffsets {
    /// Longest nonempty parent prefix fitting the record budget, always taking one parent
    /// A single parent can exceed the byte budget. Devices must allocate buffers for its full row
    pub fn new(counts: &[u32], budget: usize) -> Result<Self, Saturated> {
        let mut ends = Vec::new();
        let mut total = 0usize;
        for (state, &count) in counts.iter().enumerate() {
            if count == SATURATED {
                return Err(Saturated { state });
            }
            total = total
                .checked_add(count as usize)
                .ok_or(Saturated { state })?;
            if state != 0 && total > budget {
                break;
            }
            ends.push(total);
        }
        Ok(Self { ends })
    }

    /// Exclusive record offsets, one per expanded parent
    pub fn ends(&self) -> &[usize] {
        &self.ends
    }

    /// Each expanded parent's first record, where the device starts writing its row
    pub fn starts(&self) -> Vec<u64> {
        std::iter::once(0)
            .chain(self.ends.iter().map(|&end| end as u64))
            .take(self.ends.len())
            .collect()
    }

    /// Number of records the device must write
    pub fn total(&self) -> usize {
        self.ends.last().copied().unwrap_or(0)
    }

    /// Split a flat emission buffer without regrouping by slot or disposition
    pub fn rows(&self, builds: Vec<Build>) -> Result<Vec<Row>, &'static str> {
        if builds.len() != self.total() {
            return Err("ordered emit length differs from count");
        }
        let mut builds = builds.into_iter();
        let mut start = 0;
        Ok(self
            .ends
            .iter()
            .map(|&end| {
                let row = builds.by_ref().take(end - start).collect();
                start = end;
                row
            })
            .collect())
    }
}

/// Where the emit pass writes each state's output, for the run's first `done` states
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Offsets {
    pub done: usize,
    /// Each state's first kept successor
    pub kids: Vec<u64>,
    /// Each state's first pruned record
    pub pruned: Vec<u64>,
    pub total_kids: usize,
    pub total_pruned: usize,
}

/// What the emit pass wrote, `Offsets::total_kids` successors and `Offsets::total_pruned`
/// pruned records long
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Emitted {
    pub kids: States,
    pub slots: Vec<u32>,
    pub pruned_codes: Vec<u32>,
    pub pruned_slots: Vec<u32>,
    /// Kept successors emitted for the same parent before each pruned record
    pub pruned_after: Vec<u32>,
    /// `cursor_words` words per pruned record
    pub pruned_its: Vec<u64>,
}

impl Counted {
    /// The counts the count pass wrote, one per state of the run in each vector, refused when
    /// a state's kept successors or failed pruned ones saturated
    pub fn new(
        kids: Vec<u32>,
        generated: Vec<u32>,
        over: Vec<u32>,
        site: Vec<u64>,
        pruned: Vec<u32>,
    ) -> Result<Self, Saturated> {
        let n = kids.len();
        assert!(
            generated.len() == n && over.len() == n && site.len() == n && pruned.len() == n,
            "a count pass writes each count for every state"
        );
        if let Some(state) = kids
            .iter()
            .zip(&pruned)
            .position(|(&k, &p)| k == SATURATED || p == SATURATED)
        {
            return Err(Saturated { state });
        }
        Ok(Self {
            kids,
            generated,
            over,
            site,
            pruned,
        })
    }

    /// The offsets of the longest prefix of the run whose successors and pruned records fit
    /// in `budget` bytes, at `kid_bytes` a successor and `pruned_bytes` a pruned record, and
    /// at least its first state
    pub fn offsets(&self, kid_bytes: u64, pruned_bytes: u64, budget: u64) -> Offsets {
        let mut kids = Vec::with_capacity(self.kids.len());
        let mut pruned = Vec::with_capacity(self.kids.len());
        let (mut total, mut ptotal) = (0u64, 0u64);
        for (&c, &p) in self.kids.iter().zip(&self.pruned) {
            let (more, pmore) = (total + u64::from(c), ptotal + u64::from(p));
            if !kids.is_empty()
                && more
                    .checked_mul(kid_bytes)
                    .and_then(|k| k.checked_add(pmore.checked_mul(pruned_bytes)?))
                    .is_none_or(|bytes| bytes > budget)
            {
                break;
            }
            kids.push(total);
            pruned.push(ptotal);
            total = more;
            ptotal = pmore;
        }
        Offsets {
            done: kids.len(),
            kids,
            pruned,
            total_kids: usize::try_from(total).expect("successors that fit in memory"),
            total_pruned: usize::try_from(ptotal).expect("pruned records that fit in memory"),
        }
    }

    /// Only parents actually emitted through the first failed key contribute
    /// to bounds. A count pass can cover much more than the emit budget.
    pub fn record_recovery(&self, out: &Expansion, recovery: &mut RecoveryCounts) {
        for i in 0..out.done {
            recovery.record(self.generated[i], self.kids[i], false);
        }
        recovery.failed |= out.overflowed();
    }

    /// The expansion of the run's first `o.done` states from what the emit pass wrote; a state
    /// whose `successors` returns 0 is dead only when the model checks deadlock
    pub fn expansion(
        &self,
        o: &Offsets,
        check_deadlock: bool,
        cursor_words: usize,
        e: Emitted,
    ) -> Expansion {
        let done = o.done;
        let dead = if check_deadlock {
            self.generated[..done].iter().position(|&g| g == 0)
        } else {
            None
        };
        let over = self.over[..done]
            .iter()
            .enumerate()
            .find(|&(_, &k)| k != NO_SLOT)
            .map(|(i, &slot)| {
                let site = Some(self.site[i]).filter(|&s| s != NO_SITE);
                (i, Overflow { slot, site })
            });
        let parents = self.kids[..done]
            .iter()
            .enumerate()
            .flat_map(|(i, &c)| std::iter::repeat_n(i as u32, c as usize))
            .collect();
        let cw = cursor_words.max(1);
        let pruned = self.pruned[..done]
            .iter()
            .enumerate()
            .flat_map(|(i, &c)| std::iter::repeat_n(i as u32, c as usize))
            .enumerate()
            .map(|(p, parent)| PrunedKid {
                parent,
                slot: e.pruned_slots[p],
                code: e.pruned_codes[p],
                after_kids: e.pruned_after[p],
                it: e.pruned_its[p * cw..(p + 1) * cw].to_vec(),
            })
            .collect();
        Expansion::emitted(e.kids, parents, e.slots, pruned, Ends { done, dead, over })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::row::{Cut, Event, RowEnd};

    #[derive(Debug, PartialEq, Eq)]
    enum Read {
        Kept(u32, u64),
        Pruned(u32, u32, Vec<u64>),
    }

    /// Every row of a three-parent expansion of one-word states, as a search reads it
    fn read(x: Expansion) -> Vec<(Vec<Read>, RowEnd)> {
        let mut batch = x.rows(1, 3).unwrap();
        let mut rows = Vec::new();
        while let Some(mut row) = batch.next_row() {
            let events = row
                .events()
                .map(|event| match event {
                    Event::Kept { slot, kid } => Read::Kept(slot, kid.state[0]),
                    Event::Pruned(p) => Read::Pruned(p.code, p.after_kids, p.it.clone()),
                })
                .collect();
            rows.push((events, row.finish().unwrap()));
        }
        rows
    }

    /// A state whose kept successors or failed pruned ones reached the saturated count is
    /// refused before the host lays anything out, wherever it is in the run
    #[test]
    fn refuses_a_saturated_count() {
        let ok = Counted::new(
            vec![2, u32::MAX - 1],
            vec![2, 9],
            vec![NO_SLOT; 2],
            vec![NO_SITE; 2],
            vec![0, 1],
        );
        assert_eq!(
            ok.map(|c| c.offsets(8, 8, 1 << 40).total_kids),
            Ok(u32::MAX as usize + 1)
        );
        let kids = Counted::new(
            vec![1, SATURATED],
            vec![1, 1],
            vec![NO_SLOT; 2],
            vec![NO_SITE; 2],
            vec![0, 0],
        );
        assert_eq!(kids, Err(Saturated { state: 1 }));
        let pruned = Counted::new(
            vec![0, 0],
            vec![1, 1],
            vec![NO_SLOT; 2],
            vec![NO_SITE; 2],
            vec![SATURATED, 0],
        );
        assert_eq!(pruned, Err(Saturated { state: 0 }));
    }

    #[test]
    fn byte_overflow_cannot_admit_another_parent() {
        let counts = Counted::new(
            vec![0, 0],
            vec![1, 1],
            vec![NO_SLOT; 2],
            vec![NO_SITE; 2],
            vec![1, 1],
        )
        .unwrap();
        assert_eq!(counts.offsets(8, 1 << 63, u64::MAX).done, 1);
    }

    #[test]
    fn lays_out_a_prefix_and_groups_by_parent() {
        let c = Counted {
            kids: vec![2, 0, 3],
            generated: vec![2, 0, 4],
            over: vec![NO_SLOT, NO_SLOT, 1],
            site: vec![NO_SITE, NO_SITE, 4],
            pruned: vec![1, 0, 2],
        };
        // two kids fit at 8 bytes each in 20 bytes; the second state adds none, the third
        // would pass the budget
        let o = c.offsets(8, 0, 20);
        assert_eq!(
            o,
            Offsets {
                done: 2,
                kids: vec![0, 2],
                pruned: vec![0, 1],
                total_kids: 2,
                total_pruned: 1,
            }
        );
        // the first state always goes, however many kids it has
        assert_eq!(c.offsets(8, 0, 0).done, 1);
        // the third state's pruned records pass a budget its successors alone fit in
        assert_eq!(c.offsets(1, 8, 20).done, 2);
        let all = c.offsets(8, 8, 1 << 20);
        assert_eq!((all.done, all.total_kids, all.total_pruned), (3, 5, 3));
        let e = Emitted {
            kids: States {
                words: vec![10, 11, 30, 31, 32],
                fingerprints: vec![10, 11, 30, 31, 32],
                codes: vec![0; 5],
            },
            slots: vec![0, 1, 0, 0, 1],
            pruned_codes: vec![1, 2, 3],
            pruned_slots: vec![1, 0, 1],
            pruned_after: vec![1, 0, 2],
            pruned_its: vec![5, 6, 7, 8, 9, 10],
        };
        let x = c.expansion(&all, true, 2, e);
        let over = Overflow {
            slot: 1,
            site: Some(4),
        };
        let failed = |code, after_kids, it: [u64; 2]| Read::Pruned(code, after_kids, it.to_vec());
        assert_eq!(
            read(x),
            vec![
                (
                    vec![Read::Kept(0, 10), failed(1, 1, [5, 6]), Read::Kept(1, 11)],
                    RowEnd::Complete {
                        dead: false,
                        overflow: None
                    }
                ),
                (
                    vec![],
                    RowEnd::Complete {
                        dead: true,
                        overflow: None
                    }
                ),
                (
                    vec![
                        failed(2, 0, [7, 8]),
                        Read::Kept(0, 30),
                        Read::Kept(0, 31),
                        failed(3, 2, [9, 10]),
                        Read::Kept(1, 32),
                    ],
                    RowEnd::Cut(Cut::Overflow(over))
                ),
            ]
        );
        let quiet = c.expansion(
            &all,
            false,
            2,
            Emitted {
                kids: States {
                    words: vec![0; 5],
                    fingerprints: vec![0; 5],
                    codes: vec![0; 5],
                },
                slots: vec![0; 5],
                pruned_codes: vec![0; 3],
                pruned_slots: vec![0; 3],
                pruned_after: vec![0; 3],
                pruned_its: vec![0; 6],
            },
        );
        assert_eq!(
            read(quiet)[1],
            (
                vec![],
                RowEnd::Complete {
                    dead: false,
                    overflow: None
                }
            )
        );
    }
}

#[cfg(kani)]
#[path = "kani_offsets.rs"]
mod kani_offsets;
