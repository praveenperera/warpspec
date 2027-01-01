//! The states a search discovered, numbered in the order TLC's one worker finds them
//!
//! A breadth-first search expands them in the order it found them, so they are its queue as
//! well, and a stop reads the states of its evidence back from them. In memory they are packed
//! blocks, which workers decode whole. A search that spills keeps them as they are in pages,
//! of which only the newest stay in memory

use std::cell::RefCell;
use std::collections::VecDeque;
use std::ops::Range;

use color_eyre::eyre::{Result, ensure};
use warpspec_store::packed::{Block, Packer};
use warpspec_store::spill::{Config, Pages};

use crate::generated::Spec;

/// States a block holds at most: the piece of work a worker takes
pub(crate) const BLOCK: usize = 256;
/// States an unfinished block may hold when a level starts without being ended. Reading them
/// again costs less than a block of a few states takes
const LOOSE: usize = 16;

/// States packed in blocks of at most [`BLOCK`], `W` words each. The padding words of a
/// driver's wider state pack to nothing
pub(crate) struct Packed {
    /// The block being filled; finished blocks move out into `blocks` on seal
    pending: Packer,
    /// Finished blocks still live
    blocks: VecDeque<Block>,
    /// First discovery ID in each block of `blocks`
    first: VecDeque<usize>,
    /// First discovery ID still readable (earlier levels were dropped)
    dropped: usize,
    /// Total discoveries through the finished blocks (including dropped)
    ended: usize,
    /// Total discoveries ever pushed (including dropped)
    len: usize,
    /// Bytes held in live finished blocks
    bytes: u64,
}

impl Packed {
    fn from_offset(width: usize, offset: usize) -> Self {
        Self {
            pending: Packer::new(width),
            blocks: VecDeque::new(),
            first: VecDeque::new(),
            dropped: offset,
            ended: offset,
            len: offset,
            bytes: 0,
        }
    }

    fn push(&mut self, words: &[u64]) {
        self.pending.push(words);
        self.len += 1;
        if self.len - self.ended == BLOCK {
            self.end_block();
        }
    }

    fn end_block(&mut self) {
        if self.len > self.ended {
            self.pending.seal();
            for block in self.pending.blocks.drain(..) {
                if block.n == 0 {
                    continue;
                }
                self.first.push_back(self.ended);
                self.ended += block.n as usize;
                self.bytes = self.bytes.saturating_add(block.bytes());
                self.blocks.push_back(block);
            }
            self.pending.bytes = 0;
            debug_assert_eq!(self.ended, self.len);
        }
    }

    fn append(&mut self, blocks: Vec<Block>) -> Result<()> {
        self.end_block();
        for block in blocks {
            ensure!(block.n as usize <= BLOCK, "packed frontier block of {} states exceeds {BLOCK}", block.n);
            if block.n == 0 {
                continue;
            }
            self.first.push_back(self.ended);
            self.ended += block.n as usize;
            self.bytes = self.bytes.saturating_add(block.bytes());
            self.blocks.push_back(block);
        }
        self.len = self.ended;
        Ok(())
    }

    /// Drops finished blocks whose states are all strictly before `id`
    fn drop_before(&mut self, id: usize) {
        let id = id.min(self.len);
        if id <= self.dropped {
            return;
        }
        self.dropped = id;
        while let Some(block) = self.blocks.front() {
            let end = self.first[0] + block.n as usize;
            if end <= id {
                let old = self.blocks.pop_front().expect("front block");
                self.first.pop_front();
                self.bytes = self.bytes.saturating_sub(old.bytes());
            } else {
                break;
            }
        }
    }

    /// The live finished block that holds state `id`, None for the one being filled
    fn block_of(&self, id: usize) -> Option<usize> {
        if id >= self.ended || self.first.is_empty() {
            return None;
        }
        let pos = self.first.partition_point(|&f| f <= id);
        pos.checked_sub(1)
    }

    /// Full raw range of finished block `b`
    fn raw_block(&self, b: usize) -> Range<usize> {
        self.first[b]..self.first.get(b + 1).copied().unwrap_or(self.ended)
    }

    /// The live states of the block that holds state `id`
    pub(crate) fn block(&self, id: usize) -> Range<usize> {
        let raw = match self.block_of(id) {
            Some(b) => self.raw_block(b),
            None => self.ended..self.len,
        };
        raw.start.max(self.dropped)..raw.end
    }

    /// Reads states `ids` into `out` across one or more blocks
    pub(crate) fn read<P: Spec>(&self, ids: Range<usize>, out: &mut Vec<P::St>) -> Result<()> {
        out.clear();
        ensure!(
            ids.start >= self.dropped && ids.end <= self.len,
            "states {ids:?} outside live frontier {}..{}",
            self.dropped,
            self.len
        );
        if ids.is_empty() {
            return Ok(());
        }
        let mut stack = [0u64; 16];
        let mut heap = Vec::new();
        let buf: &mut [u64] = if P::W <= stack.len() {
            &mut stack[..P::W]
        } else {
            heap.resize(P::W, 0);
            &mut heap
        };
        let mut cur = ids.start;
        while cur < ids.end {
            match self.block_of(cur) {
                Some(b) => {
                    let whole = self.raw_block(b);
                    let sub = cur..whole.end.min(ids.end);
                    let mut at = whole.start;
                    self.blocks[b].each(P::W, buf, |w| {
                        if sub.contains(&at) {
                            out.push(P::load(w));
                        }
                        at += 1;
                    });
                    cur = sub.end;
                }
                None => {
                    let whole = self.ended..self.len;
                    let sub = cur..whole.end.min(ids.end);
                    let mut at = whole.start;
                    self.pending.each_from((self.pending.blocks.len(), 0), buf, |w| {
                        if sub.contains(&at) {
                            out.push(P::load(w));
                        }
                        at += 1;
                    });
                    cur = sub.end;
                }
            }
        }
        ensure!(out.len() == ids.len(), "states {ids:?} read {} states", out.len());
        Ok(())
    }

    #[cfg(test)]
    pub(crate) fn live_bytes(&self) -> u64 {
        self.bytes
    }
}

enum Kept {
    Packed(Packed),
    Paged {
        pages: Pages,
        /// First discovery stored in `pages` (nonzero after checkpoint resume)
        offset: usize,
        /// First discovery still readable
        dropped: usize,
    },
}

impl Kept {
    /// Frees the blocks or pages that hold only states before `id`. A spilled page freed in
    /// memory is never written out
    fn drop_before(&mut self, id: usize) -> Result<()> {
        match self {
            Self::Packed(packed) => packed.drop_before(id),
            Self::Paged { pages, offset, dropped } => {
                let len = *offset + pages.len() as usize;
                *dropped = (*dropped).max(id.min(len));
                pages.release_before((*dropped - *offset) as u64)?;
            }
        }
        Ok(())
    }
}

/// The discovered states
pub(crate) struct Discovered<P: Spec> {
    kept: Kept,
    /// The block read last, for evidence, which mostly reads the next state
    read: RefCell<(Range<usize>, Vec<P::St>)>,
}

impl<P: Spec> Discovered<P> {
    pub(crate) fn new(spill: Option<&Config>) -> Result<Self> {
        Self::from_offset(0, spill)
    }

    /// A frontier starting at discovery `offset` (for checkpoint recovery without earlier levels)
    pub(crate) fn from_offset(offset: usize, spill: Option<&Config>) -> Result<Self> {
        let kept = match spill {
            None => Kept::Packed(Packed::from_offset(P::W, offset)),
            Some(_) => Kept::Paged { pages: Pages::new(P::words(), spill)?, offset, dropped: offset },
        };
        Ok(Self { kept, read: RefCell::new((0..0, Vec::new())) })
    }

    pub(crate) fn len(&self) -> usize {
        match &self.kept {
            Kept::Packed(packed) => packed.len,
            Kept::Paged { pages, offset, .. } => offset + pages.len() as usize,
        }
    }

    pub(crate) fn dropped(&self) -> usize {
        match &self.kept {
            Kept::Packed(packed) => packed.dropped,
            Kept::Paged { dropped, .. } => *dropped,
        }
    }

    /// Drops all stored state blocks and spill files when the frontier is no longer needed.
    /// The states stay counted, as [dropped](Self::drop_before) ones no read finds
    pub(crate) fn release(&mut self) {
        self.kept = Kept::Packed(Packed::from_offset(P::W, self.len()));
        let mut read = self.read.borrow_mut();
        read.0 = 0..0;
        read.1 = Vec::new();
    }

    /// Frees the memory of the states before `id`, the expanded levels, which are not read
    /// again. A block or page that holds a later state too stays whole
    pub(crate) fn drop_before(&mut self, id: usize) -> Result<()> {
        let mut read = self.read.borrow_mut();
        if read.0.start < id {
            read.0 = 0..0;
            read.1.clear();
        }
        drop(read);
        self.kept.drop_before(id)
    }

    pub(crate) fn push(&mut self, state: &P::St) -> Result<()> {
        match &mut self.kept {
            Kept::Packed(packed) => {
                packed.push(state.as_ref());
                Ok(())
            }
            Kept::Paged { pages, .. } => pages.push(&state.as_ref()[..P::words()]),
        }
    }

    /// Appends blocks workers packed, in order
    pub(crate) fn append(&mut self, blocks: Vec<Block>) -> Result<()> {
        let pages = match &mut self.kept {
            Kept::Packed(packed) => return packed.append(blocks),
            Kept::Paged { pages, .. } => pages,
        };
        let mut state = vec![0; P::W];
        let mut pushed = Ok(());
        for block in blocks {
            block.each(P::W, &mut state, |w| {
                if pushed.is_ok() {
                    pushed = pages.push(&w[..P::words()]);
                }
            });
        }
        pushed
    }

    /// Ends the block being filled at a level boundary. When `seal_all` is true, always seals
    /// so every block of the finished level can be dropped cleanly
    pub(crate) fn start_level(&mut self, seal_all: bool) {
        if let Kept::Packed(packed) = &mut self.kept
            && (seal_all || packed.len - packed.ended >= LOOSE)
        {
            packed.end_block();
        }
    }

    /// The states as workers read them, None for ones in pages, which one thread reads at a time
    pub(crate) fn packed(&self) -> Option<&Packed> {
        match &self.kept {
            Kept::Packed(packed) => Some(packed),
            Kept::Paged { .. } => None,
        }
    }

    /// Where the piece of work that starts at state `id` ends at the latest
    pub(crate) fn piece(&self, id: usize) -> usize {
        match &self.kept {
            Kept::Packed(packed) => packed.block(id).end,
            Kept::Paged { .. } => (id + 1).next_multiple_of(BLOCK),
        }
    }

    /// Reads states `ids` into `out`, which one [piece](Self::piece) holds where they are packed
    pub(crate) fn read(&self, ids: Range<usize>, out: &mut Vec<P::St>) -> Result<()> {
        if let Kept::Packed(packed) = &self.kept {
            return packed.read::<P>(ids, out);
        }
        out.clear();
        for id in ids {
            out.push(self.get(id)?);
        }
        Ok(())
    }

    fn with<T>(&self, id: usize, f: impl FnOnce(&P::St) -> T) -> Result<T> {
        ensure!(id >= self.dropped() && id < self.len(), "state {id} outside {}..{}", self.dropped(), self.len());
        let packed = match &self.kept {
            Kept::Packed(packed) => packed,
            Kept::Paged { pages, offset, .. } => {
                return pages.with((id - *offset) as u64, |words| {
                    if words.len() == P::W {
                        return f(&P::load(words));
                    }
                    let mut padded = vec![0; P::W];
                    padded[..words.len()].copy_from_slice(words);
                    f(&P::load(&padded))
                });
            }
        };
        let mut read = self.read.borrow_mut();
        let (held, states) = &mut *read;
        if !held.contains(&id) {
            let ids = packed.block(id);
            *held = 0..0;
            packed.read::<P>(ids.clone(), states)?;
            *held = ids;
        }
        Ok(f(&states[id - held.start]))
    }

    pub(crate) fn get(&self, id: usize) -> Result<P::St> {
        self.with(id, |s| *s)
    }

    /// The model's own words of state `id`
    pub(crate) fn words(&self, id: usize) -> Result<Vec<u64>> {
        self.with(id, |s| s.as_ref()[..P::words()].to_vec())
    }

    /// Discoveries `ids` in order
    pub(crate) fn range(&self, ids: Range<usize>) -> impl Iterator<Item = Result<P::St>> + '_ {
        ids.map(|id| self.get(id))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_append_rejects_blocks_larger_than_block_limit() {
        let mut packer = Packer::new(1);
        for i in 0..=BLOCK as u64 {
            packer.push(&[i]);
        }
        packer.seal();
        let oversized = std::mem::take(&mut packer.blocks);
        assert_eq!(oversized.len(), 1);
        assert_eq!(oversized[0].n as usize, BLOCK + 1);

        let mut packed = Packed::from_offset(1, 0);
        let err = packed.append(oversized).unwrap_err();
        assert!(err.to_string().contains("exceeds"), "{err:#}");

        let mut exact = Packer::new(1);
        for i in 0..BLOCK as u64 {
            exact.push(&[i]);
        }
        exact.seal();
        let blocks = std::mem::take(&mut exact.blocks);
        assert_eq!(blocks.len(), 1);
        packed.append(blocks).unwrap();
        assert_eq!(packed.len, BLOCK);
        assert_eq!(packed.block(0), 0..BLOCK);
    }

    #[test]
    fn drop_before_frees_expanded_blocks_and_refuses_dropped_reads() {
        let mut packed = Packed::from_offset(1, 0);
        for i in 0..(BLOCK * 3 + 10) as u64 {
            packed.push(&[i]);
        }
        let initial_bytes = packed.live_bytes();
        assert!(initial_bytes > 0);
        assert_eq!(packed.blocks.len(), 3);

        // drop past the first two full blocks and 5 states into the third
        packed.drop_before(BLOCK * 2 + 5);
        assert_eq!(packed.blocks.len(), 1);
        assert!(packed.live_bytes() < initial_bytes);
        assert_eq!(packed.block(BLOCK * 2 + 5), (BLOCK * 2 + 5)..(BLOCK * 3));
        assert_eq!(packed.block(BLOCK * 3), (BLOCK * 3)..(BLOCK * 3 + 10));

        // drop all sealed blocks, leaving only pending states
        packed.drop_before(BLOCK * 3);
        assert!(packed.blocks.is_empty());
        assert_eq!(packed.live_bytes(), 0);
        assert_eq!(packed.block(BLOCK * 3), (BLOCK * 3)..(BLOCK * 3 + 10));
    }

    #[cfg(warpspec_repo_models)]
    #[test]
    fn a_released_frontier_counts_its_states_and_reads_none() {
        type P = crate::generated::trace_diehard::Params;
        let dir = std::env::temp_dir().join(format!("warpspec-released-{}", std::process::id()));
        let cfg = Config { dir: dir.clone(), ram: 1 << 18 };
        for spill in [None, Some(&cfg)] {
            let mut states = Discovered::<P>::from_offset(5, spill).unwrap();
            for _ in 0..3 {
                states.push(&P::load(&[0; P::W])).unwrap();
            }
            assert_eq!(states.words(7).unwrap(), vec![0; P::words()]);
            states.release();
            assert_eq!((states.len(), states.dropped()), (8, 8));
            assert!(states.get(7).is_err());
        }
        let _ = std::fs::remove_dir(&dir);
    }

    #[test]
    fn dropping_expanded_levels_keeps_a_paged_frontier_within_its_memory() {
        let dir = std::env::temp_dir().join(format!("warpspec-frontier-{}", std::process::id()));
        // 64 pages of 256 two-word states, for 400 pages of states
        let cfg = Config { dir: dir.clone(), ram: 1 << 18 };
        let (offset, level, states) = (1000, 4000, 102_400);
        let filed = |drops: bool| {
            let pages = Pages::new(2, Some(&cfg)).unwrap();
            let mut kept = Kept::Paged { pages, offset, dropped: offset };
            for id in offset..offset + states {
                if let Kept::Paged { pages, .. } = &mut kept {
                    pages.push(&[id as u64, !(id as u64)]).unwrap();
                }
                if drops && id.is_multiple_of(level) {
                    kept.drop_before(id.saturating_sub(level)).unwrap();
                }
            }
            let Kept::Paged { pages, dropped, .. } = &kept else {
                panic!("a spilled frontier is paged");
            };
            assert_eq!(pages.len() as usize, states);
            for id in *dropped..offset + states {
                let words = pages.with((id - offset) as u64, |w| [w[0], w[1]]).unwrap();
                assert_eq!(words, [id as u64, !(id as u64)]);
            }
            assert_eq!(pages.with(0, |_| ()).is_err(), drops);
            (pages.filed_bytes(), *dropped)
        };
        assert_eq!(filed(true), (0, 96_000));
        assert_eq!(filed(false), ((400 - 60) * 4096, offset));
        std::fs::remove_dir(&dir).unwrap();
    }
}
