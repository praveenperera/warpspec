//! What TLC's state queue does to the values its states hold (`DiskStateQueue`)
//!
//! TLC queues each state it keeps in pages ([`warpspec_abi::state_queue`]). Once a page is full
//! and another state comes, a thread of its own writes the page to disk, which converts every
//! function in it, for each state and definition that shares the function. Only a VIEW leaves one
//! unconverted that long. TLC expands such a state from what it reads back, where every lazy set
//! is listed

use warpspec_abi::state_queue::{PAGE_STATES, page_can_have_filled};
use warpspec_tlc_value::order;

use crate::check::witness::Evidence;
use crate::error::{Fault, R};
use crate::fingerprint::State;
use crate::list::List;
use crate::value::{self, Undecided, Value};

use super::search::Search;

/// The pages of TLC's queue, by the kept states in them
#[derive(Default)]
pub(super) struct StateQueue {
    /// The page TLC adds states to
    filling: Vec<u32>,
    /// The page the writer may still be writing
    writing: Vec<u32>,
    /// How many pages on disk TLC has not read back
    unread: usize,
    /// How many states are left of the page TLC takes states from
    taking: u64,
    /// Whether TLC read that page back from disk
    read_back: bool,
    /// Whether a state queued so far holds a value that changes once TLC reads it back
    holds_lazy: bool,
}

/// How TLC holds the state it takes
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Taken {
    /// The object it queued
    Queued,
    /// A copy read back from the page on disk
    ReadBack,
}

/// What a step of the queue tells of the page its writer was given last
enum Written {
    /// The writer has converted what these states hold
    Done(Vec<u32>),
    Unknown,
}

impl StateQueue {
    /// Adds a state, giving the page that now goes to the writer, before which TLC waits for
    /// the page before it
    fn add(&mut self, id: u32) -> Option<Vec<u32>> {
        let before = page_can_have_filled(self.filling.len() as u64 + 1).then(|| {
            self.unread += 1;
            std::mem::replace(&mut self.writing, std::mem::take(&mut self.filling))
        });
        self.filling.push(id);
        before
    }

    /// Takes the next state
    fn take(&mut self) -> (Written, Taken) {
        let mut written = Written::Unknown;
        if self.taking == 0 {
            // TLC waits for the writer unless a page it wrote earlier comes first
            if self.unread <= 2 {
                written = Written::Done(std::mem::take(&mut self.writing));
            }
            (self.taking, self.read_back) = match self.unread.checked_sub(1) {
                Some(left) => {
                    self.unread = left;
                    (PAGE_STATES, true)
                }
                None => (std::mem::take(&mut self.filling).len() as u64, false),
            };
        }
        self.taking = self.taking.saturating_sub(1);
        let taken = match self.read_back {
            true => Taken::ReadBack,
            false => Taken::Queued,
        };
        (written, taken)
    }

    /// Whether the state TLC expands can differ from the one it queued, which a worker that
    /// expands it ahead of its turn cannot tell
    pub(super) fn can_change_states(&self) -> bool {
        self.holds_lazy
    }
}

impl<'p, E: Evidence> Search<'_, 'p, E> {
    /// Queues kept state `id`
    pub(super) fn enqueued(&mut self, id: u32) -> R<()> {
        let Some(queue) = &mut self.queue else {
            return Ok(());
        };
        queue.holds_lazy = queue.holds_lazy
            || (self.nodes[id as usize].state.iter()).any(value::changes_when_read_back);
        let before = queue.add(id);
        // only a VIEW leaves a function or set of a queued state for the writer to convert
        if let Some(before) = before.filter(|_| self.prog.plan.view.is_some()) {
            self.written(before)?;
            for &id in &self.queue.as_ref().expect("the queue just read").writing {
                for v in self.nodes[id as usize].state.iter() {
                    if value::holds_filter_closure(v) {
                        return Err(Fault::unsupported(
                            "a stored filter VIEW omits whose listing may fail or have effects, \
                             which TLC lists as its state queue writes it to disk",
                        ));
                    }
                    for function in value::lazy_functions(v) {
                        self.m.leave_undecided(function, Undecided::QueueWriter);
                    }
                }
            }
        }
        Ok(())
    }

    /// Takes the next state to expand, node `id`, from the queue, which holds from now on what
    /// TLC read back
    pub(super) fn dequeued(&mut self, id: u32) -> R<()> {
        let Some(queue) = &mut self.queue else {
            return Ok(());
        };
        let (written, taken) = queue.take();
        let changes = queue.can_change_states();
        if let Written::Done(page) = written
            && self.prog.plan.view.is_some()
        {
            self.written(page)?;
        }
        match taken {
            Taken::ReadBack if changes => self.read_back(id),
            Taken::ReadBack | Taken::Queued => Ok(()),
        }
    }

    /// Replaces the values of node `id` by what TLC reads back, which equal and hash as they do
    fn read_back(&mut self, id: u32) -> R<()> {
        let (budget, gate) = (self.m.budget(), &self.m.limits.memory);
        let state = &self.nodes[id as usize].state;
        let mut changed = false;
        let values = state.iter().map(|v| {
            let read = order::read_back(v, budget)?;
            changed |= read.is_some();
            Ok(read.unwrap_or_else(|| v.clone()))
        });
        let read: List<Value> = List::from(values.collect::<R<Vec<_>>>()?);
        if changed {
            self.nodes[id as usize].state = self.pool.state(State::Built(&read), budget, gate)?;
        }
        Ok(())
    }

    /// Converts what the writer has converted in the states of `page`
    fn written(&self, page: Vec<u32>) -> R<()> {
        for id in page {
            for v in self.nodes[id as usize].state.iter() {
                for function in value::lazy_functions(v) {
                    self.m.convert_queued(function)?;
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_page_is_written_before_the_next_one_and_before_tlc_reads_it() {
        const PAGE: u32 = PAGE_STATES as u32;
        let mut queue = StateQueue::default();
        let page = |from: u32| (from..from + PAGE).collect::<Vec<_>>();
        assert!((0..PAGE).all(|id| queue.add(id).is_none()));
        // the state past a full page sends the page off
        assert_eq!(queue.add(PAGE), Some(Vec::new()));
        assert_eq!(queue.writing, page(0));
        for id in PAGE + 1..2 * PAGE {
            assert!(queue.add(id).is_none());
        }
        assert_eq!(queue.add(2 * PAGE), Some(page(0)));
        assert_eq!(queue.writing, page(PAGE));
        // TLC reads the first page back, for which it waits for the last one
        assert!(
            matches!(queue.take(), (Written::Done(last), Taken::ReadBack) if last == page(PAGE))
        );
        let unknown = (1..PAGE).all(|_| {
            let (written, taken) = queue.take();
            matches!(written, Written::Unknown) && taken == Taken::ReadBack
        });
        assert!(unknown);
        assert_eq!((queue.unread, queue.taking), (1, 0));
        assert!((0..PAGE).all(|_| queue.take().1 == Taken::ReadBack));
        // what never left memory comes last
        assert!(matches!(queue.take(), (Written::Done(none), Taken::Queued) if none.is_empty()));
        assert_eq!((queue.unread, queue.taking, queue.filling.len()), (0, 0, 0));
    }
}
