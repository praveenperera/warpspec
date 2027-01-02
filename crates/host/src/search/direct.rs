//! One thread's way through rows with nothing to coordinate: it finds states in TLC's order
//! anyway, so it keeps each at once, and takes a suspect row's states back

use std::ops::Range;

use super::frontier::Discovered;
use super::lineage::Lineage;
use super::orbits::{raises, scratch};
use super::pool::Pool;
use super::span::{Checks, Counts, End, Settled};
use super::visited::{Entered, Entry, IndexStop, Visited};
use crate::check_order::eval_action_props;
use crate::generated::{GenSink, Spec};

/// New states a row is given room for before one shows that it makes more
const WIDEST: u64 = 64;

pub(super) struct Direct<P: Spec> {
    parents: Vec<P::St>,
    /// The row's new states beside their kept-successor ordinals, and where their keys went
    row: Vec<(P::St, u64)>,
    entries: Vec<Entry>,
    bits: Vec<u64>,
}

impl<P: Spec> Direct<P> {
    pub(super) fn new() -> Self {
        let bits = scratch::<P>();
        Self { parents: Vec::new(), row: Vec::new(), entries: Vec::new(), bits }
    }

    /// Settles `rows` up to the first that may fail, that the store has no room for or, where
    /// the model is `lent` what it reads of the run, that asks for more
    pub(super) fn settle(
        &mut self,
        pool: &mut Pool<'_, '_>,
        states: &mut Discovered<P>,
        visited: &mut Visited,
        lineage: &mut Lineage,
        rows: Range<usize>,
        lent: bool,
        checks: Checks,
    ) -> Result<Settled<P::St>, IndexStop> {
        let room = visited.room(states.len());
        let mut counts = Counts::default();
        let mut last_before = Counts::default();
        let mut widest = WIDEST;
        let mut at = rows.start;
        while at < rows.end {
            let ids = at..states.piece(at).min(rows.end);
            states.read(ids.clone(), &mut self.parents)?;
            for (id, parent) in ids.clone().zip(&self.parents) {
                loop {
                    visited.reserve(Some(pool), widest)?;
                    if !visited.enters() {
                        // reserving moved the visited store to files; hand off to the caller
                        return Ok(Settled { rows: id - rows.start, counts, last_before, end: End::Suspect });
                    }
                    self.row.clear();
                    self.entries.clear();
<<<<<<< HEAD
                    let raised = checks.orbits && raises::<P>(parent, parent, &mut self.bits);
||||||| 3e86a7b80
=======
                    if lent {
                        crate::rt::expand_begin();
                    }
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
                    let mut sink = Sink::<P> {
                        visited,
                        parent,
                        row: &mut self.row,
                        entries: &mut self.entries,
                        bits: &mut self.bits,
                        checks,
                        generated: 0,
                        kept: 0,
                        suspect: raised,
                        no_room: false,
                    };
                    let n = P::successors(parent, false, &mut sink);
                    let (generated, kept, no_room) = (sink.generated, sink.kept, sink.no_room);
                    let suspect = sink.suspect || (lent && crate::rt::refused());
                    let inserted = self.row.len() as u64;
                    if no_room && !suspect && inserted <= room.row && counts.inserted + inserted <= room.states {
                        visited.leave(&self.entries);
                        let mut grown = widest.saturating_mul(2).max(inserted.saturating_mul(2)).max(1);
                        if room.states < u64::MAX {
                            grown = grown.min(room.states.saturating_sub(counts.inserted).saturating_add(1));
                        }
                        if room.row < u64::MAX {
                            grown = grown.min(room.row.saturating_add(1));
                        }
                        if grown > widest && visited.needs_reserve(grown) {
                            widest = grown;
                            continue;
                        }
                        return Ok(Settled { rows: id - rows.start, counts, last_before, end: End::Suspect });
                    }
                    if suspect
                        || no_room
                        || (checks.deadlock && (n == 0 || generated == 0))
                        || inserted > room.row
                        || counts.inserted + inserted > room.states
                    {
                        visited.leave(&self.entries);
                        return Ok(Settled { rows: id - rows.start, counts, last_before, end: End::Suspect });
                    }
                    widest = widest.max(2 * inserted);
                    last_before = counts;
                    counts.add(Counts { generated, kept, inserted });
                    for &(state, kept_ord) in &self.row {
                        states.push(&state)?;
                        lineage.push(id as u64, kept_ord)?;
                    }
                    break;
                }
            }
            at = ids.end;
        }
        Ok(Settled { rows: rows.len(), counts, last_before, end: End::Clean })
    }
}

struct Sink<'a, P: Spec> {
    visited: &'a mut Visited,
    parent: &'a P::St,
    row: &'a mut Vec<(P::St, u64)>,
    entries: &'a mut Vec<Entry>,
    bits: &'a mut Vec<u64>,
    checks: Checks,
    generated: u64,
    kept: u64,
    suspect: bool,
    no_room: bool,
}

impl<P: Spec> GenSink<P::St> for Sink<'_, P> {
    #[inline(always)]
    fn generated(&mut self) {
        self.generated += 1;
    }

    #[inline(always)]
    fn emit(&mut self, s: &P::St) {
        let kept_ord = self.kept;
        self.kept += 1;
        if self.suspect || self.no_room {
            return;
        }
        match self.visited.enter::<P>(s) {
            Entered::Repeat => {}
            Entered::New(entry) => {
                self.entries.push(entry);
                self.row.push((*s, kept_ord));
                self.suspect = P::invariants_hold(s) != 0;
            }
            Entered::NoRoom => self.no_room = true,
        }
        if self.checks.actions && eval_action_props::<P>(self.parent, s, self.bits).is_some() {
            self.suspect = true;
        }
        if self.checks.orbits && raises::<P>(self.parent, s, self.bits) {
            self.suspect = true;
        }
    }

    fn overflow(&mut self) {
        self.suspect = true;
    }

    fn pruned(&mut self, _: u32) {
        self.suspect = true;
    }
}
