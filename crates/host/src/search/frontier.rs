//! The states a search discovered, numbered in the order TLC's one worker finds them
//!
//! A breadth-first search expands them in the order it found them, so they are its queue as
//! well, and a stop reads the states of its evidence back from them. In memory they are packed
//! blocks, which workers decode whole. A search that spills keeps them as they are in pages,
//! of which only the newest stay in memory

use std::cell::RefCell;
use std::ops::Range;

use color_eyre::eyre::{Result, ensure};
use warpspec_store::packed::{Block, Packer};
use warpspec_store::spill::{Config, Pages};

use crate::generated::Spec;

/// States a block holds at most: the piece of work a worker takes
pub(crate) const BLOCK: usize = 256;
/// Rows between two counts a search notes as it goes, at least a block, so that a block holds
/// one of them at most
pub(crate) const SPACING: usize = 256;
/// States an unfinished block may hold when a level starts without being ended. Reading them
/// again costs less than a block of a few states takes
const LOOSE: usize = 16;

/// States packed in blocks of at most [`BLOCK`], `W` words each. The padding words of a
/// driver's wider state pack to nothing
pub(crate) struct Packed {
    /// The finished blocks, and the one being filled
    packer: Packer,
    /// States before each finished block
    first: Vec<usize>,
    /// States in the finished blocks
    ended: usize,
    len: usize,
}

impl Packed {
    fn new(width: usize) -> Self {
        Self { packer: Packer::new(width), first: Vec::new(), ended: 0, len: 0 }
    }

    fn push(&mut self, words: &[u64]) {
        self.packer.push(words);
        self.len += 1;
        if self.len - self.ended == BLOCK {
            self.end_block();
        }
    }

    fn end_block(&mut self) {
        if self.len > self.ended {
            self.packer.seal();
            self.first.push(self.ended);
            self.ended = self.len;
        }
    }

    fn append(&mut self, blocks: Vec<Block>) -> Result<()> {
        self.end_block();
        for block in blocks {
            ensure!(block.n as usize <= BLOCK, "packed frontier block of {} states exceeds {BLOCK}", block.n);
            if block.n == 0 {
                continue;
            }
            self.first.push(self.ended);
            self.ended += block.n as usize;
            self.packer.bytes = self.packer.bytes.saturating_add(block.bytes());
            self.packer.blocks.push(block);
        }
        self.len = self.ended;
        Ok(())
    }

    /// The finished block that holds state `id`, None for the one being filled
    fn block_of(&self, id: usize) -> Option<usize> {
        (id < self.ended).then(|| self.first.partition_point(|&f| f <= id) - 1)
    }

    /// The states of the block that holds state `id`
    pub(crate) fn block(&self, id: usize) -> Range<usize> {
        match self.block_of(id) {
            Some(b) => self.first[b]..self.first.get(b + 1).copied().unwrap_or(self.ended),
            None => self.ended..self.len,
        }
    }

    /// Reads states `ids`, which one block holds, into `out`
    pub(crate) fn read<P: Spec>(&self, ids: Range<usize>, out: &mut Vec<P::St>) -> Result<()> {
        out.clear();
        let whole = self.block(ids.start);
        let mut at = whole.start;
        let mut buf = vec![0; P::W];
        let mut take = |w: &[u64]| {
            if ids.contains(&at) {
                out.push(P::load(w));
            }
            at += 1;
        };
        match self.block_of(ids.start) {
            Some(b) => self.packer.blocks[b].each(P::W, &mut buf, &mut take),
            None => self.packer.each_from((self.packer.blocks.len(), 0), &mut buf, &mut take),
        }
        ensure!(out.len() == ids.len(), "states {ids:?} are not of the block {whole:?}");
        Ok(())
    }
}

enum Kept {
    Packed(Packed),
    Paged(Pages),
}

/// The discovered states
pub(crate) struct Discovered<P: Spec> {
    kept: Kept,
    /// The block read last, for evidence, which mostly reads the next state
    read: RefCell<(Range<usize>, Vec<P::St>)>,
}

impl<P: Spec> Discovered<P> {
    pub(crate) fn new(spill: Option<&Config>) -> Result<Self> {
        let kept = match spill {
            None => Kept::Packed(Packed::new(P::W)),
            Some(_) => Kept::Paged(Pages::new(P::words(), spill)?),
        };
        Ok(Self { kept, read: RefCell::new((0..0, Vec::new())) })
    }

    pub(crate) fn len(&self) -> usize {
        match &self.kept {
            Kept::Packed(packed) => packed.len,
            Kept::Paged(pages) => pages.len() as usize,
        }
    }

    pub(crate) fn push(&mut self, state: &P::St) -> Result<()> {
        match &mut self.kept {
            Kept::Packed(packed) => {
                packed.push(state.as_ref());
                Ok(())
            }
            Kept::Paged(pages) => pages.push(&state.as_ref()[..P::words()]),
        }
    }

    /// Appends blocks workers packed, in order
    pub(crate) fn append(&mut self, blocks: Vec<Block>) -> Result<()> {
        let pages = match &mut self.kept {
            Kept::Packed(packed) => return packed.append(blocks),
            Kept::Paged(pages) => pages,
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

    /// Ends the block being filled where reading the next level would decode much of the last
    pub(crate) fn start_level(&mut self) {
        if let Kept::Packed(packed) = &mut self.kept
            && packed.len - packed.ended >= LOOSE
        {
            packed.end_block();
        }
    }

    /// The states as workers read them, None for ones in pages, which one thread reads at a time
    pub(crate) fn packed(&self) -> Option<&Packed> {
        match &self.kept {
            Kept::Packed(packed) => Some(packed),
            Kept::Paged(_) => None,
        }
    }

    /// Where the piece of work that starts at state `id` ends at the latest
    pub(crate) fn piece(&self, id: usize) -> usize {
        match &self.kept {
            Kept::Packed(packed) => packed.block(id).end,
            Kept::Paged(_) => (id + 1).next_multiple_of(BLOCK),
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
        ensure!(id < self.len(), "state {id} of {}", self.len());
        let packed = match &self.kept {
            Kept::Packed(packed) => packed,
            Kept::Paged(pages) => {
                return pages.with(id as u64, |words| {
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

        let mut packed = Packed::new(1);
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
}
