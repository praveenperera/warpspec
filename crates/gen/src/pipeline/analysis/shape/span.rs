//! Integer ranges, each end known or open

use std::hash::Hash;

/// An integer range, each side none where nothing bounds it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Span {
    pub lo: Option<i64>,
    pub hi: Option<i64>,
}

impl Span {
    pub const OPEN: Span = Span { lo: None, hi: None };

    pub fn new(lo: i64, hi: i64) -> Self {
        Span {
            lo: Some(lo),
            hi: Some(hi),
        }
    }

    /// The one integer of the range, where it holds no other
    pub(super) fn one(self) -> Option<i64> {
        self.lo.filter(|_| self.lo == self.hi)
    }

    /// This range within the values TLC's integers have, a side past them left open
    pub(super) fn admitted(self) -> Self {
        let kept = |x: Option<i64>| x.filter(|&x| i32::try_from(x).is_ok());
        Span {
            lo: kept(self.lo),
            hi: kept(self.hi),
        }
    }

    pub(super) fn join(self, o: Span) -> Span {
        Span {
            lo: self.lo.zip(o.lo).map(|(a, b)| a.min(b)),
            hi: self.hi.zip(o.hi).map(|(a, b)| a.max(b)),
        }
    }

    /// Joins both spans while preserving finite endpoints when one side is open, so pre-widen
    /// observed bounds are not erased by an open round
    pub(super) fn cover(self, o: Span) -> Span {
        Span {
            lo: match (self.lo, o.lo) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
            hi: match (self.hi, o.hi) {
                (Some(a), Some(b)) => Some(a.max(b)),
                (a, b) => a.or(b),
            },
        }
    }

    pub fn meet(self, o: Span) -> Option<Span> {
        let lo = match (self.lo, o.lo) {
            (Some(a), Some(b)) => Some(a.max(b)),
            (a, b) => a.or(b),
        };
        let hi = match (self.hi, o.hi) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        match (lo, hi) {
            (Some(l), Some(h)) if l > h => None,
            _ => Some(Span { lo, hi }),
        }
    }
}
