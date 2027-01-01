//! The results of one job, by item, and the one way a worker gives each
//!
//! Workers claim a job's items in order through its [`Board`]. A claimed item is a [`Claim`],
//! which giving its result consumes, so no item has two results. A result may end the job: no
//! item after the first such one is wanted, and [`Board::into_results`] gives the results up to
//! it alone. A claim dropped without a result leaves its item [`Item::Claimed`], which
//! [`Board::into_results`] reports as [`Unfinished`] rather than as a shorter job

use std::ops::Range;
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::error::Fault;

/// Where one item of a job stands
enum Item<Room, T> {
    /// No worker took it. The one that does writes its result in this room
    Waiting(Room),
    /// A worker took it and has given no result
    Claimed,
    Done(T),
}

/// The items of a job, by place, each with room for a worker to write its result in
pub(super) struct Board<Room, T> {
    /// The first item no worker has asked for
    next: AtomicUsize,
    /// The last item the coordinator wants: the earliest whose result ends the job
    last: AtomicUsize,
    items: Vec<Mutex<Item<Room, T>>>,
}

/// The right to give the result of one item, which no other worker has
#[must_use = "a claimed item with no result makes the whole job unfinished"]
pub(super) struct Claim<'b, Room, T> {
    board: &'b Board<Room, T>,
    at: usize,
}

/// An item the coordinator wants has no result, though every worker left the job
#[derive(Debug, PartialEq, Eq)]
pub(super) struct Unfinished {
    pub(super) item: usize,
}

impl From<Unfinished> for Fault {
    fn from(Unfinished { item }: Unfinished) -> Self {
        Fault::Internal(format!("no worker finished item {item} of a parallel job"))
    }
}

/// What the workers made of a job
pub(super) struct Results<Room, T> {
    /// The results in item order, up to the first that ended the job or that no worker gave
    pub(super) done: Vec<T>,
    /// The rooms no worker took
    pub(super) unused: Vec<Room>,
    /// The first item wanted that has no result
    pub(super) missing: Option<Unfinished>,
}

impl<Room, T> Results<Room, T> {
    /// Every result the coordinator wants
    pub(super) fn whole(self) -> Result<(Vec<T>, Vec<Room>), Unfinished> {
        match self.missing {
            Some(unfinished) => Err(unfinished),
            None => Ok((self.done, self.unused)),
        }
    }
}

impl<Room, T> Board<Room, T> {
    pub(super) fn new(rooms: impl IntoIterator<Item = Room>) -> Self {
        Self {
            next: AtomicUsize::new(0),
            last: AtomicUsize::new(usize::MAX),
            items: rooms
                .into_iter()
                .map(|room| Mutex::new(Item::Waiting(room)))
                .collect(),
        }
    }

    pub(super) fn len(&self) -> usize {
        self.items.len()
    }

    /// The next `most` items for one worker to go through, or None once all are taken
    pub(super) fn batch(&self, most: usize) -> Option<Range<usize>> {
        let start = self.next.fetch_add(most, Ordering::Relaxed);
        (start < self.len()).then(|| start..(start + most).min(self.len()))
    }

    /// Whether no earlier item ended the job
    pub(super) fn wants(&self, at: usize) -> bool {
        at <= self.last.load(Ordering::Relaxed)
    }

    /// Takes item `at` of a [`Self::batch`] of this worker's with the room for its result, or
    /// None where an earlier item ended the job, as it then did for every later one
    pub(super) fn claim(&self, at: usize) -> Option<(Claim<'_, Room, T>, Room)> {
        if !self.wants(at) {
            return None;
        }
        let mut item = self.items[at].lock().expect("result slot");
        match std::mem::replace(&mut *item, Item::Claimed) {
            Item::Waiting(room) => Some((Claim { board: self, at }, room)),
            Item::Claimed | Item::Done(_) => unreachable!("a batch goes to one worker"),
        }
    }

    pub(super) fn into_results(self) -> Results<Room, T> {
        let last = self.last.into_inner();
        let mut results = Results {
            done: Vec::new(),
            unused: Vec::new(),
            missing: None,
        };
        for (item, slot) in self.items.into_iter().enumerate() {
            let wanted = item <= last && results.missing.is_none();
            match slot.into_inner().expect("result slot") {
                Item::Done(result) if wanted => results.done.push(result),
                // a worker may finish an item while an earlier one ends the job
                Item::Done(_) => {}
                Item::Claimed => {
                    if wanted {
                        results.missing = Some(Unfinished { item });
                    }
                }
                Item::Waiting(room) => {
                    results.unused.push(room);
                    if wanted {
                        results.missing = Some(Unfinished { item });
                    }
                }
            }
        }
        results
    }
}

impl<Room, T> Claim<'_, Room, T> {
    /// Gives a result that the items after it follow
    pub(super) fn give(self, result: T) {
        *self.board.items[self.at].lock().expect("result slot") = Item::Done(result);
    }

    /// Gives a result that ends the job, so no later item is wanted
    pub(super) fn give_last(self, result: T) {
        self.board.last.fetch_min(self.at, Ordering::Relaxed);
        self.give(result);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn claimed<'b>(board: &'b Board<u8, char>, at: usize) -> Claim<'b, u8, char> {
        board.claim(at).expect("a wanted item").0
    }

    #[test]
    fn results_end_at_the_first_that_ends_the_job() {
        let board = Board::<u8, char>::new([10, 11, 12, 13]);
        assert_eq!(board.batch(3), Some(0..3));
        assert_eq!(board.batch(3), Some(3..4));
        assert_eq!(board.batch(3), None);

        let (second, room) = board.claim(1).unwrap();
        assert_eq!(room, 11);
        // a later item finished before the end was known is not a result of the job
        claimed(&board, 2).give('c');
        second.give_last('b');
        assert!(board.claim(3).is_none());
        // an earlier item still is, and may end the job sooner
        claimed(&board, 0).give('a');

        let (done, unused) = board.into_results().whole().unwrap();
        assert_eq!(done, ['a', 'b']);
        assert_eq!(unused, [13]);
    }

    #[test]
    fn an_item_with_no_result_is_reported_rather_than_read_as_the_end() {
        let board = Board::<u8, char>::new([0, 1, 2]);
        claimed(&board, 0).give('a');
        drop(claimed(&board, 1));
        claimed(&board, 2).give_last('c');
        let results = board.into_results();
        assert_eq!(results.done, ['a']);
        assert_eq!(results.whole().unwrap_err(), Unfinished { item: 1 });

        let untaken = Board::<u8, char>::new([0, 1]);
        claimed(&untaken, 1).give('b');
        let results = untaken.into_results();
        assert_eq!(results.unused, [0]);
        assert_eq!(results.missing, Some(Unfinished { item: 0 }));
    }
}
