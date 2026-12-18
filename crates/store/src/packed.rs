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
//!
//! A block may also be spooled (`Block::spool`): its bytes written to a `Spool` the search
//! provides, a file, so that a level too big for memory can wait on disk. It is read back as it
//! is taken to be expanded, and the spool may then give the disk space back.
//!
//! A packer may also compress each block as it seals it, with a `Codec` the search provides
//! (zstd, for the plain search once it moves to the compact set): a block keeps the codec
//! and its unpacked length, and is unpacked wherever its states are read. A block may be packed
//! again with a denser codec (`repack_tail`), as the frontier nears what memory it may take.
//! A codec writes into a buffer it is given, which the packer (or the thread, to unpack) keeps
//! from block to block, so a block takes one allocation of exactly its packed bytes: buffers
//! allocated for each block and freed, or shrunk to the bytes kept, leave holes between the
//! blocks that live on, which the allocator keeps resident (on MCNotifyBig, 28 GiB of a
//! 208 GiB run) and the memory budget cannot see.
//!
//! A packer may also reorder each block's states (`Packer::sorted`), for a search that keeps no
//! order within a level: it packs the block both as its states came and sorted, and keeps the
//! smaller. Sorted, consecutive states share their leading words; as they came, they are mostly
//! successors of one state. Which packs smaller depends on the model, and on the block: on the
//! Realm barrier models' frontiers zstd packs every block of MCNotify's smaller sorted (by a
//! quarter), about two thirds of MCDeepSwitch's and a fifth of MCGiven2's (where sorting every
//! block would cost a tenth more).

use std::cell::Cell;
use std::sync::{
    Arc, Mutex,
    atomic::{AtomicU64, Ordering},
};

/// Where blocks wait once the frontier leaves memory, a file the search provides
pub trait Spool: Send + Sync {
    /// Appends `data`, returning where it starts
    fn put(&self, data: &[u8]) -> std::io::Result<u64>;
    /// The `len` bytes at `at`
    fn get(&self, at: u64, len: usize) -> std::io::Result<Vec<u8>>;
    /// Gives back the space of the `len` bytes at `at`, which are not read again
    fn release(&self, at: u64, len: usize);
}

/// States a block holds at most
pub const BLOCK: usize = 1024;

/// A compressor for sealed blocks, the search's: `pack` puts a block's bytes, packed, in `out`,
/// and `unpack` puts in `out` the `len` bytes they packed or fails the search. Each replaces what
/// `out` held, and may grow it, which the caller keeps for the next block
pub struct Codec {
    pub pack: Box<Pack>,
    pub unpack: Box<Unpack>,
}

/// A codec's `pack`: a block's bytes in, packed into `out`
pub type Pack = dyn Fn(&[u8], &mut Vec<u8>) + Send + Sync;
/// A codec's `unpack`: packed bytes and the length they unpack to in, unpacked into `out`
pub type Unpack = dyn Fn(&[u8], usize, &mut Vec<u8>) + Send + Sync;

impl Codec {
    /// A codec that lives as long as the process does, as the blocks it packs refer to it
    pub fn leak(pack: impl Fn(&[u8], &mut Vec<u8>) + Send + Sync + 'static, unpack: impl Fn(&[u8], usize, &mut Vec<u8>) + Send + Sync + 'static) -> &'static Codec {
        Box::leak(Box::new(Codec { pack: Box::new(pack), unpack: Box::new(unpack) }))
    }
}

thread_local! {
    /// The buffer a thread unpacks blocks into, and the one it packs blocks again into
    static UNPACKED: Cell<Vec<u8>> = const { Cell::new(Vec::new()) };
    static REPACKED: Cell<Vec<u8>> = const { Cell::new(Vec::new()) };
}

/// Bytes a block's header takes in a buffer of blocks (`Packer::into_bytes`): its state count
/// and its length in bytes, each a little-endian u32
pub const HEADER: usize = 8;

/// Up to `BLOCK` states of `w` words each, packed
#[derive(Default)]
pub struct Block {
    pub n: u32,
    pub data: Box<[u8]>,
    /// Where the bytes are once spooled, `data` then empty
    spooled: Option<(Arc<dyn Spool>, u64, u32)>,
    /// The codec that packed the bytes, and their length unpacked
    z: Option<(&'static Codec, u32)>,
}

impl Block {
    /// Bytes the block holds in memory, none once spooled
    pub fn bytes(&self) -> u64 {
        self.data.len() as u64
    }

    /// Bytes the block holds in its spool
    pub fn spooled_bytes(&self) -> u64 {
        self.spooled.as_ref().map_or(0, |s| u64::from(s.2))
    }

    /// The block with its bytes written to `sp` and freed from memory; one already spooled
    /// stays where it is
    pub fn spool(self, sp: &Arc<dyn Spool>) -> std::io::Result<Block> {
        if self.spooled.is_some() || self.data.is_empty() {
            return Ok(self);
        }
        let len = u32::try_from(self.data.len()).expect("packed block length exceeds u32::MAX");
        let at = sp.put(&self.data)?;
        Ok(Block { n: self.n, data: Box::default(), spooled: Some((Arc::clone(sp), at, len)), z: self.z })
    }

    /// The block with its bytes in memory, read back from its spool if they are there. A
    /// spool that cannot be read fails the search, since its states would be lost
    pub fn loaded(self) -> Block {
        match self.spooled {
            None => self,
            Some((sp, at, len)) => {
                let data = sp.get(at, len as usize).unwrap_or_else(|e| panic!("checker error: reading {len} bytes of the frontier back from its spool file failed: {e}"));
                // the block now holds its bytes, so the spool's copy is not read again
                sp.release(at, len as usize);
                Block { n: self.n, data: data.into(), spooled: None, z: self.z }
            }
        }
    }

    /// Calls `f` with each state's words in order; `buf` holds one state of `w` words. A
    /// spooled block is read into memory for the call and stays spooled, its space held until
    /// the block is loaded or the spool closes
    #[inline]
    pub fn each(&self, w: usize, buf: &mut [u64], f: impl FnMut(&[u64])) {
        let read;
        let stored: &[u8] = match &self.spooled {
            Some((sp, at, len)) => {
                read = sp.get(*at, *len as usize).unwrap_or_else(|e| panic!("checker error: reading {len} bytes of the frontier back from its spool file failed: {e}"));
                &read
            }
            None => &self.data,
        };
        match self.z {
            Some((c, len)) => {
                // taken out of the thread's keeping for the call, so a call within `f` takes
                // a buffer of its own
                let mut raw = UNPACKED.take();
                (c.unpack)(stored, len as usize, &mut raw);
                let at = decode(&raw, self.n, w, buf, f);
                debug_assert_eq!(at, raw.len());
                UNPACKED.set(raw);
            }
            None => {
                let at = decode(stored, self.n, w, buf, f);
                debug_assert_eq!(at, stored.len());
            }
        }
    }

    /// The block's bytes as `decode` reads them, unpacked
    fn raw(&self) -> std::borrow::Cow<'_, [u8]> {
        debug_assert!(self.spooled.is_none());
        match self.z {
            Some((c, len)) => {
                let mut raw = Vec::new();
                (c.unpack)(&self.data, len as usize, &mut raw);
                std::borrow::Cow::Owned(raw)
            }
            None => std::borrow::Cow::Borrowed(&self.data),
        }
    }

    /// The block's bytes unpacked, for a codec's dictionary to learn from; none once spooled
    pub fn raw_bytes(&self) -> Option<Vec<u8>> {
        (self.spooled.is_none() && !self.data.is_empty()).then(|| self.raw().into_owned())
    }

    /// The block packed with `codec` instead, where that makes it smaller; a spooled block, or
    /// one `codec` packed already, stays as it is
    pub fn repacked(self, codec: &'static Codec) -> Block {
        if self.spooled.is_some() || self.data.is_empty() || self.z.is_some_and(|(c, _)| std::ptr::eq(c, codec)) {
            return self;
        }
        // unpacked and packed again in buffers the thread keeps, so the new block is the only
        // allocation: one freed just before it would leave a tail beside it
        let (mut raw, mut packed) = (UNPACKED.take(), REPACKED.take());
        let src: &[u8] = match self.z {
            Some((c, len)) => {
                (c.unpack)(&self.data, len as usize, &mut raw);
                &raw
            }
            None => &self.data,
        };
        (codec.pack)(src, &mut packed);
        let len = src.len() as u32;
        let block = if packed.len() < self.data.len() { Block { n: self.n, data: packed.as_slice().into(), spooled: None, z: Some((codec, len)) } } else { self };
        UNPACKED.set(raw);
        REPACKED.set(packed);
        block
    }
}

/// Packs `blocks` again with `codec`, in their order over `threads` threads, until the bytes
/// they give back reach `want` or every one is packed; the bytes given back by the first `split`
/// blocks and by the rest. Each thread takes the next block until then, so the threads, and the
/// codec's contexts they keep, last the whole repack, and at most a block a thread is packed
/// past `want`
pub fn repack_tail(blocks: &mut [&mut Block], split: usize, want: u64, codec: &'static Codec, threads: usize) -> (u64, u64) {
    use std::sync::atomic::AtomicUsize;
    let (head, tail, next) = (AtomicU64::new(0), AtomicU64::new(0), AtomicUsize::new(0));
    let cells: Vec<Mutex<&mut Block>> = blocks.iter_mut().map(|b| Mutex::new(&mut **b)).collect();
    std::thread::scope(|sc| {
        for _ in 0..threads.clamp(1, cells.len().max(1)) {
            sc.spawn(|| {
                while head.load(Ordering::Relaxed) + tail.load(Ordering::Relaxed) < want {
                    let k = next.fetch_add(1, Ordering::Relaxed);
                    let Some(cell) = cells.get(k) else { break };
                    let mut b = cell.lock().unwrap_or_else(|e| e.into_inner());
                    let before = b.bytes();
                    **b = std::mem::take(&mut **b).repacked(codec);
                    let saved = before - b.bytes();
                    if k < split { head.fetch_add(saved, Ordering::Relaxed) } else { tail.fetch_add(saved, Ordering::Relaxed) };
                }
            });
        }
    });
    (head.into_inner(), tail.into_inner())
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
    /// The codec each block is packed with as it is sealed, if any
    codec: Option<&'static Codec>,
    /// Whether each block may be packed sorted, and the states of the block being built, kept
    /// as they are until it is packed
    sort: bool,
    raw: Vec<u64>,
    /// The block being sealed, packed as its states came and sorted, and the sorted order: kept
    /// from block to block, so a sealed block allocates only the bytes it keeps
    came: Vec<u8>,
    sorted: Vec<u8>,
    order: Vec<u32>,
}

impl Packer {
    pub fn new(w: usize) -> Self {
        Self::with(w, None)
    }

    /// A packer that compresses each block it seals with `codec`, where that makes it smaller
    pub fn with(w: usize, codec: Option<&'static Codec>) -> Self {
        Self { w, prev: vec![0; w], scratch: Vec::new(), n: 0, blocks: Vec::new(), bytes: 0, codec, sort: false, raw: Vec::new(), came: Vec::new(), sorted: Vec::new(), order: Vec::new() }
    }

    /// This packer, packing each block both as its states came and sorted, and keeping the
    /// smaller: the states may come back in another order within each block, but each block
    /// holds the states pushed while it was being built
    pub fn sorted(mut self) -> Self {
        self.sort = true;
        self
    }

    #[inline]
    pub fn push(&mut self, s: &[u64]) {
        debug_assert_eq!(s.len(), self.w);
        if self.sort {
            self.raw.extend_from_slice(s);
        } else {
            self.encode(s);
        }
        self.n += 1;
        if self.n as usize == BLOCK {
            self.seal();
        }
    }

    /// Packs `s` after the state before it in the block being built
    #[inline]
    fn encode(&mut self, s: &[u64]) {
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
    }

    /// Bytes packed so far, the block being built included, as it is held until it is packed
    pub fn held(&self) -> u64 {
        self.bytes.saturating_add(self.scratch.len() as u64).saturating_add(self.raw.len() as u64 * 8)
    }

    /// Ends the block being built, if it holds a state
    pub fn seal(&mut self) {
        if self.n == 0 {
            return;
        }
        let (data, z): (Box<[u8]>, _) = if self.sort {
            let w = self.w;
            let raw = std::mem::take(&mut self.raw);
            for r in raw.chunks_exact(w) {
                self.encode(r);
            }
            let came = pack_into(self.codec, &self.scratch, &mut self.came);
            self.scratch.clear();
            self.prev.fill(0);
            let row = |k: u32| &raw[k as usize * w..][..w];
            self.order.clear();
            self.order.extend(0..self.n);
            self.order.sort_unstable_by(|&a, &b| row(a).cmp(row(b)));
            let order = std::mem::take(&mut self.order);
            for &k in &order {
                self.encode(row(k));
            }
            self.order = order;
            let sorted = pack_into(self.codec, &self.scratch, &mut self.sorted);
            self.raw = raw;
            self.raw.clear();
            if self.sorted.len() < self.came.len() { (self.sorted.as_slice().into(), sorted) } else { (self.came.as_slice().into(), came) }
        } else if self.codec.is_some() {
            let z = pack_into(self.codec, &self.scratch, &mut self.came);
            (self.came.as_slice().into(), z)
        } else {
            (self.scratch.as_slice().into(), None)
        };
        self.bytes = self.bytes.saturating_add(data.len() as u64);
        self.blocks.push(Block { n: self.n, data, spooled: None, z });
        self.scratch.clear();
        self.prev.fill(0);
        self.n = 0;
    }

    /// The finished blocks and their bytes, the block being built sealed first
    pub fn finish(mut self) -> (Vec<Block>, u64) {
        self.seal();
        (self.blocks, self.bytes)
    }

    /// Calls `f` with each state packed so far, in order (a sorting packer's sealed blocks in
    /// the order each was packed in), `buf` holding one state
    pub fn each(&self, buf: &mut [u64], mut f: impl FnMut(&[u64])) {
        for b in &self.blocks {
            b.each(self.w, buf, &mut f);
        }
        self.each_building(buf, f);
    }

    /// Calls `f` with each state of the block being built, as pushed
    fn each_building(&self, buf: &mut [u64], f: impl FnMut(&[u64])) {
        if self.sort {
            self.raw.chunks_exact(self.w).for_each(f);
        } else {
            decode(&self.scratch, self.n, self.w, buf, f);
        }
    }

    /// Cursor naming the states packed so far, for [`Self::each_from`]
    pub fn mark(&self) -> (usize, u32) {
        (self.blocks.len(), self.n)
    }

    /// Calls `f` with each state packed since `mark`, in order, `buf` holding one state. Only a
    /// packer that keeps its order can say which states came after a mark in a sealed block
    pub fn each_from(&self, (b0, n0): (usize, u32), buf: &mut [u64], mut f: impl FnMut(&[u64])) {
        assert!(!self.sort, "checker error: a sorting packer cannot list the states pushed since a mark");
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
    /// (`HEADER`) and then its bytes, unpacked if a codec packed them. Each block is freed once
    /// copied in
    pub fn into_bytes(mut self) -> Vec<u8> {
        self.seal();
        let cap = usize::try_from(self.bytes)
            .ok()
            .and_then(|b| HEADER.checked_mul(self.blocks.len()).and_then(|h| b.checked_add(h)))
            .expect("packed chunk length exceeds addressable memory");
        let mut out = Vec::with_capacity(cap);
        for b in self.blocks {
            // a block a codec packed goes in unpacked, as `each_in` reads it
            let raw = b.raw();
            let len = u32::try_from(raw.len()).expect("packed block length exceeds u32::MAX");
            out.extend_from_slice(&b.n.to_le_bytes());
            out.extend_from_slice(&len.to_le_bytes());
            out.extend_from_slice(&raw);
        }
        out
    }
}

/// `scratch`, a block as it is packed so far, in `out`: compressed with `codec` where that makes
/// it smaller, and then the codec and the unpacked length, or else as it is
fn pack_into(codec: Option<&'static Codec>, scratch: &[u8], out: &mut Vec<u8>) -> Option<(&'static Codec, u32)> {
    if let Some(c) = codec {
        (c.pack)(scratch, out);
        if out.len() < scratch.len() {
            return Some((c, scratch.len() as u32));
        }
    }
    out.clear();
    out.extend_from_slice(scratch);
    None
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

    /// Block `k` in memory, leaving an empty block in its place
    pub fn take(&self, k: usize) -> Block {
        self.take_held(k).0
    }

    /// Block `k` in memory, leaving an empty block in its place, and the bytes it held in
    /// memory in the level: none for a block read back from its spool, which `live_bytes` did
    /// not count
    pub fn take_held(&self, k: usize) -> (Block, u64) {
        let old = std::mem::take(&mut *self.blocks[k].lock().unwrap_or_else(|e| e.into_inner()));
        let held = old.bytes();
        self.live_bytes.fetch_sub(held, Ordering::AcqRel);
        (old.loaded(), held)
    }

    /// Writes blocks to `sp`, freeing their memory, from the last back to block `from`, until
    /// at least `want` bytes are written or none is left; the bytes written
    pub fn spool_tail(&mut self, from: usize, want: u64, sp: &Arc<dyn Spool>) -> std::io::Result<u64> {
        let mut n = 0u64;
        for m in self.blocks.iter_mut().skip(from).rev() {
            if n >= want {
                break;
            }
            let b = m.get_mut().unwrap_or_else(|e| e.into_inner());
            let bytes = b.bytes();
            *b = std::mem::take(b).spool(sp)?;
            n = n.saturating_add(bytes);
            *self.live_bytes.get_mut() = self.live_bytes.get_mut().saturating_sub(bytes);
        }
        Ok(n)
    }

    /// Bytes of the blocks from `from` on that wait in a spool
    pub fn spooled_from(&self, from: usize) -> u64 {
        self.blocks[from.min(self.blocks.len())..]
            .iter()
            .map(|b| b.lock().unwrap_or_else(|e| e.into_inner()).spooled_bytes())
            .fold(0u64, u64::saturating_add)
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

    /// The blocks from `from` on, the ones not yet expanded, to pack again; `recount` then
    /// counts the bytes they hold
    pub fn blocks_from_mut(&mut self, from: usize) -> impl DoubleEndedIterator<Item = &mut Block> {
        let at = from.min(self.blocks.len());
        self.blocks[at..].iter_mut().map(|m| m.get_mut().unwrap_or_else(|e| e.into_inner()))
    }

    /// Counts anew the bytes the level's blocks hold in memory (`live_bytes`), once some were
    /// packed again in place
    pub fn recount(&mut self) {
        let bytes = self.blocks.iter_mut().map(|m| m.get_mut().unwrap_or_else(|e| e.into_inner()).bytes()).fold(0u64, u64::saturating_add);
        *self.live_bytes.get_mut() = bytes;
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

    /// A spool in memory that checks no extent is read once released, or released twice
    #[derive(Default)]
    struct MemSpool(Mutex<Spooled>);

    /// The bytes put in a `MemSpool`, end to end, and the extents released
    type Spooled = (Vec<u8>, Vec<(u64, usize)>);

    impl Spool for MemSpool {
        fn put(&self, data: &[u8]) -> std::io::Result<u64> {
            let mut g = self.0.lock().unwrap();
            let at = g.0.len() as u64;
            g.0.extend_from_slice(data);
            Ok(at)
        }

        fn get(&self, at: u64, len: usize) -> std::io::Result<Vec<u8>> {
            let g = self.0.lock().unwrap();
            assert!(!g.1.contains(&(at, len)), "extent read after its release");
            Ok(g.0[at as usize..at as usize + len].to_vec())
        }

        fn release(&self, at: u64, len: usize) {
            let mut g = self.0.lock().unwrap();
            assert!(!g.1.contains(&(at, len)), "extent released twice");
            g.1.push((at, len));
        }
    }

    #[test]
    fn spooled_blocks_come_back_bit_for_bit_and_free_their_memory() {
        let w = 24;
        let states: Vec<Vec<u64>> = (0..(3 * BLOCK + 5) as u64).map(|i| (0..w as u64).map(|j| (i / 3) ^ (j << 40) ^ (i * j)).collect()).collect();
        let mut lv = Level::of(w, states.iter());
        let before = lv.bytes_from(0);
        assert_eq!(lv.live_bytes(), before);
        let sp: Arc<dyn Spool> = Arc::new(MemSpool::default());
        // the first block stays, the rest go to the spool, and the level's bytes in memory
        // fall by what they held
        let first = lv.blocks[0].lock().unwrap().bytes();
        assert_eq!(lv.spool_tail(1, u64::MAX, &sp).unwrap(), before - first);
        assert_eq!(lv.bytes_from(0), first);
        assert_eq!(lv.live_bytes(), first);
        assert_eq!(lv.spooled_from(0), before - first);
        // spooling twice writes nothing more
        assert_eq!(lv.spool_tail(1, u64::MAX, &sp).unwrap(), 0);
        let mut buf = vec![0u64; w];
        // a spooled block read in place is still there to read again
        let mut twice = Vec::new();
        for _ in 0..2 {
            lv.each_block(1, w, &mut buf, |s| twice.push(s.to_vec()));
        }
        assert_eq!(twice[..BLOCK], twice[BLOCK..]);
        assert_eq!(twice[..BLOCK], states[BLOCK..2 * BLOCK]);
        let mut got = Vec::new();
        for k in 0..lv.blocks.len() {
            // a block taken back from the spool held no bytes in the level's count
            let (b, held) = lv.take_held(k);
            assert_eq!(held, if k == 0 { first } else { 0 }, "block {k}");
            assert!(b.bytes() > 0 && b.spooled_bytes() == 0, "block {k}");
            b.each(w, &mut buf, |s| got.push(s.to_vec()));
        }
        assert_eq!(got, states);
        assert_eq!(lv.live_bytes(), 0);
    }

    #[test]
    fn spooling_a_level_stops_once_it_has_written_what_was_asked() {
        let w = 8;
        let states: Vec<Vec<u64>> = (0..(6 * BLOCK) as u64).map(|i| (0..w as u64).map(|j| i.wrapping_mul(0x9e37_79b9) ^ j).collect()).collect();
        let mut lv = Level::of(w, states.iter());
        let sp: Arc<dyn Spool> = Arc::new(MemSpool::default());
        let last = lv.blocks[5].lock().unwrap().bytes();
        // the last block is enough, and the blocks before `from` never go
        assert_eq!(lv.spool_tail(2, 1, &sp).unwrap(), last);
        assert_eq!(lv.spooled_from(0), last);
        assert_eq!(lv.spool_tail(4, u64::MAX, &sp).unwrap(), lv.blocks[4].lock().unwrap().spooled_bytes());
        assert_eq!(lv.spooled_from(0), lv.spooled_from(4));
    }

    /// A zero-run codec, so a test sees that every read unpacks: a run of up to 255 zero bytes
    /// becomes a zero and its length, and any other byte stays itself
    fn rle_pack(b: &[u8], v: &mut Vec<u8>) {
        rle_upto(b, v, 255);
    }

    /// The zero-run codec with runs of at most `most` zeros
    fn rle_upto(b: &[u8], v: &mut Vec<u8>, most: usize) {
        v.clear();
        let mut i = 0;
        while i < b.len() {
            if b[i] != 0 {
                v.push(b[i]);
                i += 1;
                continue;
            }
            let mut j = i + 1;
            while j < b.len() && b[j] == 0 && j - i < most {
                j += 1;
            }
            v.push(0);
            v.push((j - i) as u8);
            i = j;
        }
    }

    fn rle_unpack(z: &[u8], len: usize, v: &mut Vec<u8>) {
        v.clear();
        let mut i = 0;
        while i < z.len() {
            if z[i] != 0 {
                v.push(z[i]);
                i += 1;
            } else {
                v.extend(std::iter::repeat_n(0, z[i + 1] as usize));
                i += 2;
            }
        }
        assert_eq!(v.len(), len);
    }

    /// The zero-run codec, made once
    fn rle() -> &'static Codec {
        static C: std::sync::OnceLock<&'static Codec> = std::sync::OnceLock::new();
        C.get_or_init(|| Codec::leak(rle_pack, rle_unpack))
    }

    /// A weaker codec in another format, which `rle` packs smaller: runs of at most 3 zeros,
    /// every byte then XORed with 0x5a, so its blocks unpack only through it
    fn short() -> &'static Codec {
        static C: std::sync::OnceLock<&'static Codec> = std::sync::OnceLock::new();
        C.get_or_init(|| {
            Codec::leak(
                |b, v| {
                    rle_upto(b, v, 3);
                    v.iter_mut().for_each(|x| *x ^= 0x5a);
                },
                |z, len, v| rle_unpack(&z.iter().map(|x| x ^ 0x5a).collect::<Vec<u8>>(), len, v),
            )
        })
    }

    #[test]
    fn blocks_a_codec_packs_come_back_bit_for_bit_spooled_or_not() {
        let w = 8;
        // states that repeat five times each, so most states pack to a zero mask, the codec's
        // runs, whatever the mask's width
        let states: Vec<Vec<u64>> = (0..(3 * BLOCK + 9) as u64).map(|i| (0..w as u64).map(|j| (i / 5) ^ (j << 33)).collect()).collect();
        let mut p = Packer::with(w, Some(rle()));
        let mut plain = Packer::new(w);
        for s in &states {
            p.push(s);
            plain.push(s);
        }
        let mut buf = vec![0u64; w];
        // the packer so far, its buffer of blocks and its level
        let mut got = Vec::new();
        p.each(&mut buf, |s| got.push(s.to_vec()));
        assert_eq!(got, states);
        let (blocks, bytes) = p.finish();
        let (_, plain_bytes) = plain.finish();
        assert!(bytes < plain_bytes, "{bytes} {plain_bytes}");
        assert!(blocks.iter().all(|b| b.z.is_some()));
        let mut lv = Level::new(blocks);
        assert_eq!(lv.live_bytes(), bytes);
        let sp: Arc<dyn Spool> = Arc::new(MemSpool::default());
        lv.spool_tail(2, u64::MAX, &sp).unwrap();
        let mut got = Vec::new();
        for k in 0..lv.blocks.len() {
            lv.take(k).each(w, &mut buf, |s| got.push(s.to_vec()));
        }
        assert_eq!(got, states);

        let mut p = Packer::with(w, Some(rle()));
        for s in &states {
            p.push(s);
        }
        let mut got = Vec::new();
        each_in(&p.into_bytes(), w, &mut buf, |s| got.push(s.to_vec()));
        assert_eq!(got, states);
    }

    #[test]
    fn a_sorting_packer_keeps_each_blocks_states_in_the_order_that_packs_smaller() {
        let w = 6;
        let mut buf = vec![0u64; w];
        // pushed in an order sorting improves on: states that differ in their leading words
        let scattered: Vec<Vec<u64>> = (0..(2 * BLOCK + 300) as u64).map(|i| vec![(i * 7919) % 13, (i * 104_729) % 1000, i % 3, 0, i / 7, 42]).collect();
        // and in an order sorting spoils: four successors of each state, which differ from it
        // in their first word only, where sorting puts each next to another state's
        let mix = |x: u64| x.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 7;
        let families: Vec<Vec<u64>> = (0..(2 * BLOCK + 300) as u64).map(|i| vec![i % 4, mix(i / 4), mix(i / 4 + 1), mix(i / 4 + 2), mix(i / 4 + 3), 7]).collect();
        for (states, sorts) in [(&scattered, true), (&families, false)] {
            let mut p = Packer::with(w, None).sorted();
            let mut plain = Packer::new(w);
            for (k, s) in states.iter().enumerate() {
                p.push(s);
                plain.push(s);
                if k == BLOCK + 10 {
                    // the block being built comes back as pushed, before it is packed
                    let mut got = Vec::new();
                    p.each(&mut buf, |x| got.push(x.to_vec()));
                    assert_eq!(got.len(), k + 1);
                    assert_eq!(got[BLOCK..], states[BLOCK..=k]);
                }
            }
            let (blocks, bytes) = p.finish();
            let (_, plain_bytes) = plain.finish();
            if sorts {
                assert!(bytes < plain_bytes, "{bytes} {plain_bytes}");
            } else {
                assert_eq!(bytes, plain_bytes);
            }
            for (k, b) in blocks.iter().enumerate() {
                let mut got = Vec::new();
                b.each(w, &mut buf, |x| got.push(x.to_vec()));
                let mut want = states[k * BLOCK..((k + 1) * BLOCK).min(states.len())].to_vec();
                if sorts {
                    want.sort();
                }
                assert_eq!(got, want, "block {k}, sorted {sorts}");
            }
        }
    }

    #[test]
    fn repacking_gives_back_bytes_from_the_tail_and_keeps_every_state() {
        let w = 8;
        let states: Vec<Vec<u64>> = (0..(6 * BLOCK) as u64).map(|i| (0..w as u64).map(|j| (i / 5) ^ (j << 33)).collect()).collect();
        let mut blocks = Level::of(w, states.iter()).into_rest(0);
        let before: u64 = blocks.iter().map(Block::bytes).sum();
        // a spooled block stays as it is
        let sp: Arc<dyn Spool> = Arc::new(MemSpool::default());
        blocks[0] = std::mem::take(&mut blocks[0]).spool(&sp).unwrap();
        let mut refs: Vec<&mut Block> = blocks.iter_mut().rev().collect();
        // a little wanted, on one thread: the first block only, the last block of the level
        let (head, tail) = repack_tail(&mut refs, 2, 1, rle(), 1);
        assert!(head > 0 && tail == 0, "{head} {tail}");
        assert!(blocks[5].z.is_some() && blocks[4].z.is_none());
        let mut refs: Vec<&mut Block> = blocks.iter_mut().rev().collect();
        let (h2, t2) = repack_tail(&mut refs, 2, u64::MAX, rle(), 3);
        assert!(h2 > 0 && t2 > 0, "{h2} {t2}");
        assert!(blocks[1..].iter().all(|b| b.z.is_some()) && blocks[0].z.is_none());
        let mut refs: Vec<&mut Block> = blocks.iter_mut().rev().collect();
        assert_eq!(repack_tail(&mut refs, 2, u64::MAX, rle(), 2), (0, 0), "blocks packed already give nothing back");
        let after: u64 = blocks.iter().map(Block::bytes).sum();
        assert!(after < before);
        let mut got = Vec::new();
        let mut buf = vec![0u64; w];
        for b in blocks {
            b.loaded().each(w, &mut buf, |x| got.push(x.to_vec()));
        }
        assert_eq!(got, states);

        // a level's blocks packed again in place, and counted anew
        let mut lv = Level::of(w, states.iter());
        let all = lv.live_bytes();
        let mut refs: Vec<&mut Block> = lv.blocks_from_mut(3).rev().collect();
        let (_, saved) = repack_tail(&mut refs, 0, u64::MAX, rle(), 2);
        lv.recount();
        assert_eq!(lv.live_bytes(), all - saved);
        assert_eq!(lv.live_bytes(), lv.bytes_from(0));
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

    #[test]
    fn a_block_one_codec_packed_repacks_through_another_and_keeps_every_state() {
        // wide states that change in their first word only, every fifth state, so every block
        // holds long runs of zero bytes, whatever the width of its masks
        let w = 64;
        let states: Vec<Vec<u64>> = (0..(5 * BLOCK + 17) as u64).map(|i| (0..w as u64).map(|j| if j == 0 { i / 5 } else { 0 }).collect()).collect();
        let is = |b: &Block, c: &'static Codec| b.z.is_some_and(|(z, _)| std::ptr::eq(z, c));
        let mut buf = vec![0u64; w];
        let decode = |blocks: &[Block], buf: &mut [u64]| {
            let mut got = Vec::new();
            for b in blocks {
                b.each(w, buf, |x| got.push(x.to_vec()));
            }
            got
        };
        for threads in [1, 3] {
            let mut p = Packer::with(w, Some(short()));
            for s in &states {
                p.push(s);
            }
            let (mut blocks, _) = p.finish();
            assert!(blocks.iter().all(|b| is(b, short())));
            let sp: Arc<dyn Spool> = Arc::new(MemSpool::default());
            blocks[0] = std::mem::take(&mut blocks[0]).spool(&sp).unwrap();
            let before: u64 = blocks.iter().map(Block::bytes).sum();
            let mut refs: Vec<&mut Block> = blocks.iter_mut().rev().collect();
            let (head, tail) = repack_tail(&mut refs, 3, u64::MAX, rle(), threads);
            assert!(head > 0 && tail > 0, "{head} {tail}");
            assert_eq!(before - blocks.iter().map(Block::bytes).sum::<u64>(), head + tail);
            // the spooled block stays as it was; every other one is now the denser codec's
            assert!(blocks[1..].iter().all(|b| is(b, rle())), "threads {threads}");
            assert_eq!(decode(&blocks, &mut buf), states, "threads {threads}");
            // back to the weaker codec gives nothing, and leaves each block as it is
            let mut refs: Vec<&mut Block> = blocks.iter_mut().rev().collect();
            assert_eq!(repack_tail(&mut refs, 3, u64::MAX, short(), threads), (0, 0));
            assert!(blocks[1..].iter().all(|b| is(b, rle())));
            assert_eq!(decode(&blocks, &mut buf), states, "threads {threads}");
        }
    }
}
