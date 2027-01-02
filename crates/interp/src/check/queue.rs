//! When TLC's state queue converts the functions its states hold (`DiskStateQueue`)
//!
//! TLC queues each state it keeps in pages. Once a page is full and another state comes, a
//! thread of its own writes the page to disk, which converts every function in it, for each
//! state and definition that shares the function. Only a VIEW leaves one unconverted that long

use crate::check::witness::Evidence;
use crate::error::R;
use crate::value::{self, Undecided};

use super::search::Search;

/// The states a page holds (`DiskStateQueue.BufSize`)
const PAGE: usize = 8192;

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
    taking: usize,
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
        let full = self.filling.len() == PAGE;
        let before = full.then(|| {
            self.unread += 1;
            std::mem::replace(&mut self.writing, std::mem::take(&mut self.filling))
        });
        self.filling.push(id);
        before
    }

    /// Takes the next state
    fn take(&mut self) -> Written {
        let mut written = Written::Unknown;
        if self.taking == 0 {
            // TLC waits for the writer unless a page it wrote earlier comes first
            if self.unread <= 2 {
                written = Written::Done(std::mem::take(&mut self.writing));
            }
            self.taking = match self.unread.checked_sub(1) {
                Some(left) => {
                    self.unread = left;
                    PAGE
                }
                None => std::mem::take(&mut self.filling).len(),
            };
        }
        self.taking = self.taking.saturating_sub(1);
        written
    }
}

impl<'p, E: Evidence> Search<'_, 'p, E> {
    /// Queues kept state `id`
    pub(super) fn enqueued(&mut self, id: u32) -> R<()> {
        let Some(queue) = &mut self.queue else {
            return Ok(());
        };
        if let Some(before) = queue.add(id) {
            self.written(before)?;
            for &id in &self.queue.as_ref().expect("the queue just read").writing {
                for v in self.nodes[id as usize].state.iter() {
                    for function in value::lazy_functions(v) {
                        self.m.leave_undecided(function, Undecided::QueueWriter);
                    }
                }
            }
        }
        Ok(())
    }

    /// Takes the next state to expand from the queue
    pub(super) fn dequeued(&mut self) -> R<()> {
        match self.queue.as_mut().map(StateQueue::take) {
            Some(Written::Done(page)) => self.written(page),
            Some(Written::Unknown) | None => Ok(()),
        }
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
        let mut queue = StateQueue::default();
        let page = |from: u32| (from..from + PAGE as u32).collect::<Vec<_>>();
        assert!((0..PAGE as u32).all(|id| queue.add(id).is_none()));
        // the state past a full page sends the page off
        assert_eq!(queue.add(PAGE as u32), Some(Vec::new()));
        assert_eq!(queue.writing, page(0));
        for id in PAGE as u32 + 1..2 * PAGE as u32 {
            assert!(queue.add(id).is_none());
        }
        assert_eq!(queue.add(2 * PAGE as u32), Some(page(0)));
        assert_eq!(queue.writing, page(PAGE as u32));
        // TLC reads the first page back, for which it waits for the last one
        assert!(matches!(queue.take(), Written::Done(last) if last == page(PAGE as u32)));
        assert!((1..PAGE).all(|_| matches!(queue.take(), Written::Unknown)));
        assert_eq!((queue.unread, queue.taking), (1, 0));
        assert!((0..PAGE).all(|_| matches!(queue.take(), Written::Unknown | Written::Done(_))));
        // what never left memory comes last
        assert!(matches!(queue.take(), Written::Done(none) if none.is_empty()));
        assert_eq!((queue.unread, queue.taking, queue.filling.len()), (0, 0, 0));
    }
}
