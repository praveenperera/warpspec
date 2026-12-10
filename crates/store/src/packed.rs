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
//! The plain CPU search keeps its levels this way, as `Level`s of blocks, and the spill tier
//! (`crate::spill`) its frontier chunks, each one buffer of blocks (`Packer::into_bytes`) in
//! host memory or in a file.

use std::sync::{
    Mutex,
    atomic::{AtomicU64, Ordering},
};

/// States a block holds at most
pub const BLOCK: usize = 1024;

/// Bytes a block's header takes in a buffer of blocks (`Packer::into_bytes`): its state count
/// and its length in bytes, each a little-endian u32
pub const HEADER: usize = 8;

/// Up to `BLOCK` states of `w` words each, packed
#[derive(Default)]
pub struct Block {
    pub n: u32,
    pub data: Box<[u8]>,
}

impl Block {
    pub fn bytes(&self) -> u64 {
        self.data.len() as u64
    }

    /// Calls `f` with each state's words in order; `buf` holds one state of `w` words
    #[inline]
    pub fn each(&self, w: usize, buf: &mut [u64], f: impl FnMut(&[u64])) {
        let at = decode(&self.data, self.n, w, buf, f);
        debug_assert_eq!(at, self.data.len());
    }
}

/// Bytes needed for the word-change bitmask of a group of `group_words` (1..=64) words
#[inline(always)]
const fn hdr_bytes(group_words: usize) -> usize {
    group_words.div_ceil(8)
}

/// Calls `f` with each of the `n` states `d` packs, `w` words each, in order, `buf` holding one
/// state; the bytes of `d` they took
#[inline]
fn decode(d: &[u8], n: u32, w: usize, buf: &mut [u64], mut f: impl FnMut(&[u64])) -> usize {
    debug_assert_eq!(buf.len(), w);
    buf.fill(0);
    let mut at = 0usize;
    if w == 1 {
        for _ in 0..n {
            let mut bm = d[at];
            at += 1;
            let mut x = 0u64;
            while bm != 0 {
                let b = bm.trailing_zeros();
                bm &= bm - 1;
                x |= (d[at] as u64) << (8 * b);
                at += 1;
            }
            buf[0] ^= x;
            f(buf);
        }
        return at;
    }
    for _ in 0..n {
        for g in 0..w.div_ceil(64) {
            let lo = g * 64;
            let hb = hdr_bytes((lo + 64).min(w) - lo);
            let mut raw = [0u8; 8];
            raw[..hb].copy_from_slice(&d[at..at + hb]);
            let mut hdr = u64::from_le_bytes(raw);
            at += hb;
            while hdr != 0 {
                let i = lo + hdr.trailing_zeros() as usize;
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
    at
}

/// Calls `f` with each state of a buffer of blocks `Packer::into_bytes` made, `w` words each,
/// in order, `buf` holding one state
pub fn each_in(bytes: &[u8], w: usize, buf: &mut [u64], mut f: impl FnMut(&[u64])) {
    let mut at = 0;
    while at < bytes.len() {
        let n = u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap());
        let len = u32::from_le_bytes(bytes[at + 4..at + HEADER].try_into().unwrap()) as usize;
        at += HEADER;
        let used = decode(&bytes[at..at + len], n, w, buf, &mut f);
        debug_assert_eq!(used, len);
        at += len;
    }
}

/// Packs states into blocks as a worker emits them
pub struct Packer {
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
        if self.w == 1 {
            let x = s[0] ^ self.prev[0];
            let m_at = out.len();
            out.push(0);
            if x != 0 {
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
            self.prev[0] = s[0];
        } else {
            for g in 0..self.w.div_ceil(64) {
                let lo = g * 64;
                let hi = (lo + 64).min(self.w);
                let hb = hdr_bytes(hi - lo);
                let h = out.len();
                out.extend_from_slice(&[0u8; 8][..hb]);
                let mut hdr = 0u64;
                for i in lo..hi {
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
                out[h..h + hb].copy_from_slice(&hdr.to_le_bytes()[..hb]);
            }
            self.prev.copy_from_slice(s);
        }
        self.n += 1;
        if self.n as usize == BLOCK {
            self.seal();
        }
    }

    /// Bytes packed so far, the block being built included
    pub fn held(&self) -> u64 {
        self.bytes.saturating_add(self.scratch.len() as u64)
    }

    /// Ends the block being built, if it holds a state
    pub fn seal(&mut self) {
        if self.n == 0 {
            return;
        }
        let data: Box<[u8]> = self.scratch.as_slice().into();
        self.bytes = self.bytes.saturating_add(data.len() as u64);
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

    /// Calls `f` with each state packed so far, in order, `buf` holding one state
    pub fn each(&self, buf: &mut [u64], mut f: impl FnMut(&[u64])) {
        for b in &self.blocks {
            b.each(self.w, buf, &mut f);
        }
        decode(&self.scratch, self.n, self.w, buf, f);
    }

    /// Cursor naming the states packed so far, for [`Self::each_from`]
    pub fn mark(&self) -> (usize, u32) {
        (self.blocks.len(), self.n)
    }

    /// Calls `f` with each state packed since `mark`, in order, `buf` holding one state
    pub fn each_from(&self, (b0, n0): (usize, u32), buf: &mut [u64], mut f: impl FnMut(&[u64])) {
        if b0 < self.blocks.len() {
            let mut skip = n0;
            self.blocks[b0].each(self.w, buf, |s| {
                if skip > 0 {
                    skip -= 1;
                } else {
                    f(s);
                }
            });
            for b in &self.blocks[b0 + 1..] {
                b.each(self.w, buf, &mut f);
            }
            decode(&self.scratch, self.n, self.w, buf, f);
        } else if b0 == self.blocks.len() {
            let mut skip = n0;
            decode(&self.scratch, self.n, self.w, buf, |s| {
                if skip > 0 {
                    skip -= 1;
                } else {
                    f(s);
                }
            });
        }
    }

    /// Every state packed, as one buffer of blocks that `each_in` reads: each block's header
    /// (`HEADER`) and then its bytes. Each block is freed once copied in
    pub fn into_bytes(mut self) -> Vec<u8> {
        self.seal();
        let cap = usize::try_from(self.bytes)
            .ok()
            .and_then(|b| HEADER.checked_mul(self.blocks.len()).and_then(|h| b.checked_add(h)))
            .expect("packed chunk length exceeds addressable memory");
        let mut out = Vec::with_capacity(cap);
        for b in self.blocks {
            let len = u32::try_from(b.data.len()).expect("packed block length exceeds u32::MAX");
            out.extend_from_slice(&b.n.to_le_bytes());
            out.extend_from_slice(&len.to_le_bytes());
            out.extend_from_slice(&b.data);
        }
        out
    }
}

/// A level's blocks, each taken out by the worker that expands it
pub struct Level {
    pub blocks: Vec<Mutex<Block>>,
    /// States in the level
    pub width: u64,
    /// Running total of bytes held across all blocks still present in the level
    live_bytes: AtomicU64,
}

impl Level {
    pub fn new(blocks: Vec<Block>) -> Self {
        let width = blocks.iter().map(|b| u64::from(b.n)).sum();
        let bytes = blocks.iter().map(Block::bytes).fold(0u64, u64::saturating_add);
        Self {
            blocks: blocks.into_iter().map(Mutex::new).collect(),
            width,
            live_bytes: AtomicU64::new(bytes),
        }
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
        let old = std::mem::take(&mut *self.blocks[k].lock().unwrap_or_else(|e| e.into_inner()));
        self.live_bytes.fetch_sub(old.bytes(), Ordering::AcqRel);
        old
    }

    /// States currently held in block `k`
    pub fn block_states(&self, k: usize) -> u32 {
        self.blocks[k].lock().unwrap_or_else(|e| e.into_inner()).n
    }

    /// Packed bytes currently held in block `k`
    pub fn block_bytes(&self, k: usize) -> u64 {
        self.blocks[k].lock().unwrap_or_else(|e| e.into_inner()).bytes()
    }

    /// Total packed bytes currently held across all blocks in the level (O(1))
    pub fn live_bytes(&self) -> u64 {
        self.live_bytes.load(Ordering::Acquire)
    }

    /// Calls `f` with each state's words of block `k` without removing the block from the level
    pub fn each_block(&self, k: usize, w: usize, buf: &mut [u64], f: impl FnMut(&[u64])) {
        let block = self.blocks[k].lock().unwrap_or_else(|e| e.into_inner());
        block.each(w, buf, f);
    }

    /// Puts `states`, `w` words each and at most `BLOCK` of them, back as block `k`: the part
    /// of it a worker that stopped partway through left unexpanded
    pub fn put_back<St: AsRef<[u64]>>(&self, k: usize, w: usize, states: &[St]) {
        assert!(states.len() <= BLOCK, "put_back takes at most {BLOCK} states, got {}", states.len());
        let mut p = Packer::new(w);
        for s in states {
            p.push(s.as_ref());
        }
        let b = p.finish().0.pop().unwrap_or_default();
        let new_bytes = b.bytes();
        let mut guard = self.blocks[k].lock().unwrap_or_else(|e| e.into_inner());
        let old_bytes = guard.bytes();
        *guard = b;
        if new_bytes >= old_bytes {
            self.live_bytes.fetch_add(new_bytes - old_bytes, Ordering::AcqRel);
        } else {
            self.live_bytes.fetch_sub(old_bytes - new_bytes, Ordering::AcqRel);
        }
    }

    /// Bytes of the blocks from `from` on, the ones not yet expanded
    pub fn bytes_from(&self, from: usize) -> u64 {
        self.blocks[from.min(self.blocks.len())..]
            .iter()
            .map(|b| b.lock().unwrap_or_else(|e| e.into_inner()).bytes())
            .fold(0u64, u64::saturating_add)
    }

    /// States in the blocks from `from` on, the ones not yet expanded
    pub fn states_from(&self, from: usize) -> u64 {
        self.blocks[from.min(self.blocks.len())..]
            .iter()
            .map(|b| u64::from(b.lock().unwrap_or_else(|e| e.into_inner()).n))
            .fold(0u64, u64::saturating_add)
    }

    /// The blocks from `from` on, the ones not yet expanded
    pub fn into_rest(self, from: usize) -> Vec<Block> {
        self.blocks
            .into_iter()
            .skip(from)
            .map(|m| m.into_inner().unwrap_or_else(|e| e.into_inner()))
            .collect()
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
        for &w in &[1usize, 2, 7, 8, 9, 16, 17, 24, 48, 63, 64, 65, 130] {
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
        // exact BLOCK boundary and BLOCK + 1
        let exact: Vec<Vec<u64>> = (0..BLOCK as u64).map(|i| vec![i, i ^ 0x55aa]).collect();
        roundtrip(2, &exact);
        let over: Vec<Vec<u64>> = (0..(BLOCK + 1) as u64).map(|i| vec![i, i ^ 0x55aa]).collect();
        roundtrip(2, &over);
        // narrow 1-word states pack strictly smaller than raw 8-byte storage on typical deltas
        let narrow: Vec<Vec<u64>> = (0..(2 * BLOCK) as u64).map(|i| vec![(i / 4) << 16 | (i & 0xff)]).collect();
        let lv = Level::of(1, narrow.iter());
        assert!(lv.bytes_from(0) < (narrow.len() as u64) * 4, "1-word states packed to {} bytes for {} states", lv.bytes_from(0), narrow.len());
    }

    #[test]
    fn a_block_put_back_holds_the_states_left() {
        let w = 3;
        let states: Vec<Vec<u64>> = (0..(2 * BLOCK + 9) as u64).map(|i| vec![i, i / 7, 0]).collect();
        let lv = Level::of(w, states.iter());
        assert_eq!(lv.states_from(0), states.len() as u64);
        let mut buf = vec![0u64; w];
        let mut first = Vec::new();
        lv.each_block(0, w, &mut buf, |s| first.push(s.to_vec()));
        assert_eq!(first, states[..BLOCK]);
        assert_eq!(lv.states_from(0), states.len() as u64);
        assert_eq!(lv.live_bytes(), lv.bytes_from(0));
        first.clear();
        lv.take(0).each(w, &mut buf, |s| first.push(s.to_vec()));
        assert_eq!((lv.states_from(0), lv.bytes_from(0) == lv.bytes_from(1)), (states.len() as u64 - BLOCK as u64, true));
        assert_eq!(lv.live_bytes(), lv.bytes_from(0));
        // a worker that stopped after 100 states of the block puts the rest back
        lv.put_back(0, w, &first[100..]);
        assert_eq!(lv.states_from(0), states.len() as u64 - 100);
        assert_eq!(lv.live_bytes(), lv.bytes_from(0));
        // replacing an already-occupied block updates live_bytes cleanly in both directions
        lv.put_back(0, w, &first[500..]);
        assert_eq!(lv.live_bytes(), lv.bytes_from(0));
        lv.put_back(0, w, &first[100..]);
        assert_eq!(lv.live_bytes(), lv.bytes_from(0));
        let mut got = Vec::new();
        for b in lv.into_rest(0) {
            b.each(w, &mut buf, |s| got.push(s.to_vec()));
        }
        assert_eq!(got, states[100..]);
    }

    #[test]
    fn a_buffer_of_blocks_and_a_packer_so_far_give_back_their_states() {
        for &w in &[1usize, 3, 64, 65] {
            let states: Vec<Vec<u64>> = (0..(2 * BLOCK + 5) as u64).map(|i| (0..w as u64).map(|j| (i / 3) ^ (j << 40) ^ (i * j)).collect()).collect();
            let mut p = Packer::new(w);
            let mut buf = vec![0u64; w];
            for (k, s) in states.iter().enumerate() {
                p.push(s);
                if k % 700 == 0 {
                    // what has been packed so far, the block being built included
                    let mut got = Vec::new();
                    p.each(&mut buf, |x| got.push(x.to_vec()));
                    assert_eq!(got, states[..=k]);
                }
            }

            let bytes = p.into_bytes();
            let mut got = Vec::new();
            each_in(&bytes, w, &mut buf, |x| got.push(x.to_vec()));
            assert_eq!(got, states);
        }

        let mut got = 0;
        each_in(&Packer::new(4).into_bytes(), 4, &mut [0; 4], |_| got += 1);
        assert_eq!(got, 0);
    }

    #[test]
    fn each_from_yields_only_states_packed_after_mark() {
        let w = 2;
        let states: Vec<Vec<u64>> = (0..(2 * BLOCK + 13) as u64).map(|i| vec![i, i.wrapping_mul(31)]).collect();
        let mut p = Packer::new(w);
        let mut buf = vec![0u64; w];
        let mut marks = Vec::new();
        for (i, s) in states.iter().enumerate() {
            if matches!(i, 0 | 5 | 1023 | 1024 | 1025 | 2048) {
                marks.push((i, p.mark()));
            }
            p.push(s);
            if matches!(i, 10 | 1023 | 1024 | 2050) {
                for &(start, m) in &marks {
                    let mut got = Vec::new();
                    p.each_from(m, &mut buf, |x| got.push(x.to_vec()));
                    assert_eq!(got, states[start..=i], "start={start} i={i}");
                }
            }
        }
        for &(start, m) in &marks {
            let mut got = Vec::new();
            p.each_from(m, &mut buf, |x| got.push(x.to_vec()));
            assert_eq!(got, states[start..], "start={start} end");
        }
    }
}
