//! One thread's way through rows with nothing to coordinate: it finds states in TLC's order
//! anyway, so it keeps each at once, and takes a suspect row's states back

use std::ops::Range;

use super::frontier::{Discovered, SPACING};
use super::pool::Pool;
use super::span::{Checks, Counts, End, Marks, Settled};
use super::visited::{Entered, Entry, IndexStop, Visited};
use crate::check_order::eval_action_props;
use crate::generated::{GenSink, Spec};

/// New states a row is given room for before one shows that it makes more
const WIDEST: u64 = 64;

pub(super) struct Direct<P: Spec> {
    parents: Vec<P::St>,
    /// The row's new states and where their keys went
    row: Vec<P::St>,
    entries: Vec<Entry>,
    bits: Vec<u64>,
}

impl<P: Spec> Direct<P> {
    pub(super) fn new() -> Self {
        let bits = vec![0; P::meta().live.step_atoms.div_ceil(64).max(1)];
        Self { parents: Vec::new(), row: Vec::new(), entries: Vec::new(), bits }
    }

    /// Settles `rows` up to the first that may fail or that the store has no room for
    pub(super) fn settle(
        &mut self,
        pool: &mut Pool<'_>,
        states: &mut Discovered<P>,
        visited: &mut Visited,
        rows: Range<usize>,
        checks: Checks,
        mark: Marks<'_>,
    ) -> Result<Settled<P::St>, IndexStop> {
        let room = visited.room(states.len());
        let mut counts = Counts::default();
        let mut widest = WIDEST;
        let mut last = 0;
        let mut at = rows.start;
        while at < rows.end {
            let ids = at..states.piece(at).min(rows.end);
            states.read(ids.clone(), &mut self.parents)?;
            for (id, parent) in ids.clone().zip(&self.parents) {
                visited.reserve::<P>(Some(pool), states, widest)?;
                self.row.clear();
                self.entries.clear();
                let mut sink = Sink::<P> {
                    visited,
                    parent,
                    row: &mut self.row,
                    entries: &mut self.entries,
                    bits: &mut self.bits,
                    checks,
                    generated: 0,
                    kept: 0,
                    suspect: false,
                };
                let n = P::successors(parent, false, &mut sink);
                let (generated, kept, suspect) = (sink.generated, sink.kept, sink.suspect);
                let inserted = self.row.len() as u64;
                if suspect
                    || (checks.deadlock && (n == 0 || generated == 0))
                    || inserted > room.row
                    || counts.inserted + inserted > room.states
                {
                    visited.leave(&self.entries);
                    return Ok(Settled { rows: id - rows.start, counts, last, end: End::Suspect });
                }
                if id % SPACING == 0 {
                    mark(id as u64, counts);
                }
                widest = widest.max(2 * inserted);
                last = generated;
                counts.add(Counts { generated, kept, inserted });
                for state in &self.row {
                    states.push(state)?;
                }
            }
            at = ids.end;
        }
        Ok(Settled { rows: rows.len(), counts, last, end: End::Clean })
    }
}

struct Sink<'a, P: Spec> {
    visited: &'a mut Visited,
    parent: &'a P::St,
    row: &'a mut Vec<P::St>,
    entries: &'a mut Vec<Entry>,
    bits: &'a mut Vec<u64>,
    checks: Checks,
    generated: u64,
    kept: u64,
    suspect: bool,
}

impl<P: Spec> GenSink<P::St> for Sink<'_, P> {
    #[inline(always)]
    fn generated(&mut self) {
        self.generated += 1;
    }

    #[inline(always)]
    fn emit(&mut self, s: &P::St) {
        self.kept += 1;
        if self.suspect {
            return;
        }
        match self.visited.enter::<P>(s) {
            Entered::Repeat => {}
            Entered::New(entry) => {
                self.entries.push(entry);
                self.row.push(*s);
                self.suspect = P::invariants_hold(s) != 0;
            }
            Entered::NoRoom => self.suspect = true,
        }
        if self.checks.actions && eval_action_props::<P>(self.parent, s, self.bits).is_some() {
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
