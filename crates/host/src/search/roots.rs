//! The initial states a search met, by their places in Init's order
//!
//! Init may list millions of states, all still in `Spec::init()`. A run of consecutive new
//! ones is one entry here, and only a stop that reports them copies their words

use color_eyre::eyre::{Result, eyre};
use warpspec_abi::wire::claim::{Admission, Candidate};

use crate::generated::Spec;

/// A run of distinct initial states at consecutive occurrences and consecutive places in
/// `Spec::init()`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Run {
    /// Discovery ID of its first state
    id: u64,
    /// Zero-based Init occurrence of its first state
    ordinal: u64,
    /// Index of its first state in `Spec::init()`
    init_index: u32,
}

/// The distinct initial states, numbered in discovery order
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(super) struct RootRuns {
    runs: Vec<Run>,
    len: u64,
}

/// One distinct initial state
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Root {
    /// Zero-based Init occurrence
    pub(super) ordinal: u64,
    /// Index into `Spec::init()`
    pub(super) init_index: u32,
}

impl RootRuns {
    pub(super) fn len(&self) -> u64 {
        self.len
    }

    pub(super) fn get(&self, id: u64) -> Option<Root> {
        if id >= self.len {
            return None;
        }
        let run = self.runs[self.runs.partition_point(|run| run.id <= id) - 1];
        let past = id - run.id;
        Some(Root { ordinal: run.ordinal + past, init_index: run.init_index + past as u32 })
    }

    pub(super) fn last(&self) -> Option<Root> {
        self.get(self.len.checked_sub(1)?)
    }

    pub(super) fn iter(&self) -> impl Iterator<Item = Root> + '_ {
        (0..self.len).filter_map(|id| self.get(id))
    }

    pub(super) fn push(&mut self, root: Root) {
        let follows = self.last().is_some_and(|last| {
            last.ordinal.checked_add(1) == Some(root.ordinal) && last.init_index.checked_add(1) == Some(root.init_index)
        });
        if !follows {
            self.runs.push(Run { id: self.len, ordinal: root.ordinal, init_index: root.init_index });
        }
        self.len += 1;
    }
}

/// How Init's occurrences from one place on were admitted
#[derive(Clone, Debug)]
enum Met {
    /// Kept new states, the first at `init_index` in `Spec::init()` and the rest following it
    New { init_index: u32 },
    /// Kept states equal to discovery `discovery`
    Seen { init_index: u32, discovery: u64 },
    /// Passing pruned states the model's tables omit
    Omitted,
    /// A state `Spec::init()` does not hold
    Unkeyed(Box<Candidate>),
}

/// Every Init occurrence a search checked, in Init's order
#[derive(Debug, Default)]
pub(super) struct Occurrences {
    /// Each with the occurrence it starts at, which the next one's start or `len` ends
    met: Vec<(u64, Met)>,
    len: u64,
    kept: u64,
}

impl Occurrences {
    pub(super) fn len(&self) -> u64 {
        self.len
    }

    /// Occurrences the constraints kept
    pub(super) fn kept(&self) -> u64 {
        self.kept
    }

    pub(super) fn push_new(&mut self, init_index: u32) {
        let follows = matches!(self.met.last(), Some((at, Met::New { init_index: first }))
            if u64::from(*first) + (self.len - at) == u64::from(init_index));
        if !follows {
            self.met.push((self.len, Met::New { init_index }));
        }
        self.len += 1;
        self.kept += 1;
    }

    pub(super) fn push_seen(&mut self, init_index: u32, discovery: u64) {
        self.met.push((self.len, Met::Seen { init_index, discovery }));
        self.len += 1;
        self.kept += 1;
    }

    pub(super) fn push_unkeyed(&mut self, state: Vec<u64>, admission: Admission) {
        debug_assert!(!admission.kept());
        self.met.push((self.len, Met::Unkeyed(Box::new(Candidate { state, admission }))));
        self.len += 1;
    }

    /// Fills the places up to `ordinal` with omitted pruned states
    pub(super) fn omit_to(&mut self, ordinal: u64) {
        if ordinal > self.len {
            self.met.push((self.len, Met::Omitted));
            self.len = ordinal;
        }
    }

    /// The occurrences as a claim lists them
    pub(super) fn into_candidates<P: Spec>(self) -> Result<Vec<Candidate>> {
        let init = P::init();
        let words = |init_index: u64| -> Result<Vec<u64>> {
            let state = init.get(usize::try_from(init_index)?).ok_or_else(|| eyre!("missing Init state index"))?;
            Ok(state.as_ref()[..P::words()].to_vec())
        };
        let mut out = Vec::with_capacity(usize::try_from(self.len)?);
        let mut met = self.met.into_iter().peekable();
        while let Some((start, how)) = met.next() {
            let end = met.peek().map_or(self.len, |&(next, _)| next);
            match how {
                Met::New { init_index } => {
                    for past in 0..end - start {
                        out.push(Candidate { state: words(u64::from(init_index) + past)?, admission: Admission::New });
                    }
                }
                Met::Seen { init_index, discovery } => {
                    out.push(Candidate { state: words(init_index.into())?, admission: Admission::Seen { discovery } });
                }
                Met::Omitted => {
                    let placeholder = Candidate { state: vec![0; P::words()], admission: Admission::Pruned };
                    out.resize(usize::try_from(end)?, placeholder);
                }
                Met::Unkeyed(candidate) => out.push(*candidate),
            }
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runs_give_back_each_root_they_took() {
        let roots = [(0, 0), (1, 1), (2, 2), (5, 3), (6, 4), (7, 9), (8, 10)]
            .map(|(ordinal, init_index)| Root { ordinal, init_index });
        let mut runs = RootRuns::default();
        assert_eq!(runs.last(), None);
        for root in roots {
            runs.push(root);
        }
        assert_eq!(runs.runs.len(), 3);
        assert_eq!(runs.len(), 7);
        assert_eq!(runs.iter().collect::<Vec<_>>(), roots);
        assert_eq!(runs.last(), Some(roots[6]));
        assert_eq!(runs.get(7), None);
    }

    #[test]
    fn consecutive_new_states_share_one_entry() {
        let mut met = Occurrences::default();
        for init_index in 0..1000 {
            met.push_new(init_index);
        }
        assert_eq!(met.met.len(), 1);
        met.push_seen(1000, 3);
        met.push_new(1001);
        met.omit_to(1004);
        met.omit_to(1004);
        met.push_new(1002);
        met.push_unkeyed(vec![7], Admission::Pruned);
        assert_eq!((met.len(), met.kept(), met.met.len()), (1006, 1003, 6));
    }
}
