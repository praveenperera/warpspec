//! A search frontier, packed. A level's states are kept in blocks of up to `BLOCK` states,
//! each encoded on its own: every state is XORed with the state before it in the block (the
//! first with zero), and the result is stored as a mask of its nonzero words, then for each
//! nonzero word a mask of its nonzero bytes and those bytes. States a worker emits one after
//! another are mostly successors of one state, so they differ in a few bytes, and the padding
//! words a dynamic model's state carries are always zero. A block is the unit work is handed
//! out in, and it is freed once it has been expanded, so a level takes memory only for the
//! states not yet expanded.
//!
//! Encoding and decoding take a few bit operations a word, far below the cost of expanding a
//! state, and the states come back bit for bit as they went in.
//!
//! The plain CPU search keeps its levels this way. The file is shared by path, as
//! model/cset.rs is, and uses nothing outside std.

use std::sync::Mutex;

/// States a block holds at most
pub(crate) const BLOCK: usize = 1024;

/// Up to `BLOCK` states of `w` words each, packed
#[derive(Default)]
pub(crate) struct Block {
    pub n: u32,
    pub data: Box<[u8]>,
}

impl Block {
    pub fn bytes(&self) -> u64 {
        self.data.len() as u64
    }

    /// Calls `f` with each state's words in order; `buf` holds one state of `w` words
    #[inline]
    pub fn each(&self, w: usize, buf: &mut [u64], mut f: impl FnMut(&[u64])) {
        debug_assert_eq!(buf.len(), w);
        buf.fill(0);
        let mut at = 0usize;
        let d = &self.data[..];
        for _ in 0..self.n {
            for g in 0..w.div_ceil(64) {
                let mut hdr = u64::from_le_bytes(d[at..at + 8].try_into().unwrap());
                at += 8;
                while hdr != 0 {
                    let i = g * 64 + hdr.trailing_zeros() as usize;
                    hdr &= hdr - 1;
                    let m = d[at];
                    at += 1;
                    let mut x = 0u64;
                    let mut bm = m;
                    while bm != 0 {
                        let b = bm.trailing_zeros();
                        bm &= bm - 1;
                        x |= (d[at] as u64) << (8 * b);
                        at += 1;
                    }
                    buf[i] ^= x;
                }
            }
            f(buf);
        }
        debug_assert_eq!(at, d.len());
    }
}

/// Packs states into blocks as a worker emits them
pub(crate) struct Packer {
    w: usize,
    prev: Vec<u64>,
    scratch: Vec<u8>,
    n: u32,
    pub blocks: Vec<Block>,
    /// Bytes of the finished blocks
    pub bytes: u64,
}

impl Packer {
    pub fn new(w: usize) -> Self {
        Self { w, prev: vec![0; w], scratch: Vec::new(), n: 0, blocks: Vec::new(), bytes: 0 }
    }

    #[inline]
    pub fn push(&mut self, s: &[u64]) {
        debug_assert_eq!(s.len(), self.w);
        let out = &mut self.scratch;
        for g in 0..self.w.div_ceil(64) {
            let h = out.len();
            out.extend_from_slice(&[0u8; 8]);
            let mut hdr = 0u64;
            let lo = g * 64;
            for i in lo..(lo + 64).min(self.w) {
                let x = s[i] ^ self.prev[i];
                if x == 0 {
                    continue;
                }
                hdr |= 1u64 << (i - lo);
                let m_at = out.len();
                out.push(0);
                let mut m = 0u8;
                for b in 0..8 {
                    let byte = (x >> (8 * b)) as u8;
                    if byte != 0 {
                        m |= 1u8 << b;
                        out.push(byte);
                    }
                }
                out[m_at] = m;
            }
            out[h..h + 8].copy_from_slice(&hdr.to_le_bytes());
        }
        self.prev.copy_from_slice(s);
        self.n += 1;
        if self.n as usize == BLOCK {
            self.seal();
        }
    }

    /// Bytes packed so far, the block being built included
    pub fn held(&self) -> u64 {
        self.bytes + self.scratch.len() as u64
    }

    /// Ends the block being built, if it holds a state
    pub fn seal(&mut self) {
        if self.n == 0 {
            return;
        }
        let data: Box<[u8]> = self.scratch.as_slice().into();
        self.bytes += data.len() as u64;
        self.blocks.push(Block { n: self.n, data });
        self.scratch.clear();
        self.prev.fill(0);
        self.n = 0;
    }

    /// The finished blocks and their bytes, the block being built sealed first
    pub fn finish(mut self) -> (Vec<Block>, u64) {
        self.seal();
        (self.blocks, self.bytes)
    }
}

/// A level's blocks, each taken out by the worker that expands it
pub(crate) struct Level {
    pub blocks: Vec<Mutex<Block>>,
    /// States in the level
    pub width: u64,
}

impl Level {
    pub fn new(blocks: Vec<Block>) -> Self {
        let width = blocks.iter().map(|b| b.n as u64).sum();
        Self { blocks: blocks.into_iter().map(Mutex::new).collect(), width }
    }

    /// The level of `states`, `w` words each, packed in order
    pub fn of<St: AsRef<[u64]>>(w: usize, states: impl IntoIterator<Item = St>) -> Self {
        let mut p = Packer::new(w);
        for s in states {
            p.push(s.as_ref());
        }
        Self::new(p.finish().0)
    }

    /// Block `k`, leaving an empty block in its place
    pub fn take(&self, k: usize) -> Block {
        std::mem::take(&mut *self.blocks[k].lock().unwrap_or_else(|e| e.into_inner()))
    }

    /// Puts `states`, `w` words each and at most `BLOCK` of them, back as block `k`: the part
    /// of it a worker that stopped partway through left unexpanded
    pub fn put_back<St: AsRef<[u64]>>(&self, k: usize, w: usize, states: &[St]) {
        debug_assert!(states.len() <= BLOCK);
        let mut p = Packer::new(w);
        for s in states {
            p.push(s.as_ref());
        }
        let b = p.finish().0.pop().unwrap_or_default();
        *self.blocks[k].lock().unwrap_or_else(|e| e.into_inner()) = b;
    }

    /// Bytes of the blocks from `from` on, the ones not yet expanded
    pub fn bytes_from(&self, from: usize) -> u64 {
        self.blocks[from.min(self.blocks.len())..].iter().map(|b| b.lock().unwrap_or_else(|e| e.into_inner()).bytes()).sum()
    }

    /// States in the blocks from `from` on, the ones not yet expanded
    pub fn states_from(&self, from: usize) -> u64 {
        self.blocks[from.min(self.blocks.len())..].iter().map(|b| b.lock().unwrap_or_else(|e| e.into_inner()).n as u64).sum()
    }

    /// The blocks from `from` on, the ones not yet expanded
    pub fn into_rest(self, from: usize) -> Vec<Block> {
        self.blocks.into_iter().skip(from).map(|m| m.into_inner().unwrap_or_else(|e| e.into_inner())).collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn roundtrip(w: usize, states: &[Vec<u64>]) {
        let lv = Level::of(w, states.iter());
        assert_eq!(lv.width, states.len() as u64);
        let mut got = Vec::new();
        let mut buf = vec![0u64; w];
        for k in 0..lv.blocks.len() {
            lv.take(k).each(w, &mut buf, |s| got.push(s.to_vec()));
        }
        assert_eq!(got, states);
    }

    #[test]
    fn packs_and_unpacks_bit_for_bit() {
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        let mut rnd = || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        for &w in &[1usize, 2, 7, 24, 48, 63, 64, 65, 130] {
            let mut states = Vec::new();
            let mut s = vec![0u64; w];
            for i in 0..(3 * BLOCK + 17) {
                // mostly small changes, some whole-word noise, an occasional fresh state
                match i % 11 {
                    0 => s.iter_mut().for_each(|v| *v = rnd()),
                    1 => s.iter_mut().for_each(|v| *v = 0),
                    _ => {
                        let j = (rnd() as usize) % w;
                        s[j] ^= 1 << (rnd() % 64);
                        if rnd() % 3 == 0 {
                            s[(j + 1) % w] = rnd() & 0xff00_00ff_0000_ff00;
                        }
                    }
                }
                states.push(s.clone());
            }
            roundtrip(w, &states);
        }
        roundtrip(5, &[]);
        roundtrip(5, &[vec![u64::MAX; 5]]);
    }

    #[test]
    fn a_block_put_back_holds_the_states_left() {
        let w = 3;
        let states: Vec<Vec<u64>> = (0..(2 * BLOCK + 9) as u64).map(|i| vec![i, i / 7, 0]).collect();
        let lv = Level::of(w, states.iter());
        assert_eq!(lv.states_from(0), states.len() as u64);
        let mut buf = vec![0u64; w];
        let mut first = Vec::new();
        lv.take(0).each(w, &mut buf, |s| first.push(s.to_vec()));
        assert_eq!((lv.states_from(0), lv.bytes_from(0) == lv.bytes_from(1)), (states.len() as u64 - BLOCK as u64, true));
        // a worker that stopped after 100 states of the block puts the rest back
        lv.put_back(0, w, &first[100..]);
        assert_eq!(lv.states_from(0), states.len() as u64 - 100);
        let mut got = Vec::new();
        for b in lv.into_rest(0) {
            b.each(w, &mut buf, |s| got.push(s.to_vec()));
        }
        assert_eq!(got, states[100..]);
    }
}
