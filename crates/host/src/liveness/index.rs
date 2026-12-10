//! The map from a node's fingerprint to its id that the level loop builds the graph with. In
//! memory it is one hash map; once the run spills, the map holds at most `cap` entries and
//! moves them, sorted, to a run in a file when full. Runs merge while the newer is at least
//! half the older, so there are O(log n) of them. A chunk's successors that the map lacks are
//! looked up in the runs at once, sorted, reading only the blocks that may hold them

use std::fs::File;
use std::marker::PhantomData;

use color_eyre::eyre::Result;
use warpspec_store::fp::FpKey;

use super::store::{Mem, read_elems, write_elems};

/// The map from a node's key to its id, hashed as it is
pub(super) type FpMap<K> = crate::trace::FpMap<K, u32>;

pub(super) use crate::trace::FpSet;

/// Records a block of a run holds: (key, id) records, `K::WORDS + 1` words each
const BLOCK: usize = 4096;

/// Words a record of a run keyed on `K` takes: the key's words, then the id
const fn record<K: FpKey>() -> usize {
    K::WORDS + 1
}

/// A sorted run of (key, id) records in a file, with the first key of each block
struct Run<K> {
    file: File,
    /// Records, not words
    len: usize,
    fences: Vec<K>,
}

impl<K: FpKey> Run<K> {
    /// Reads block `b`'s records, flat, into `buf`
    fn block(&self, b: usize, buf: &mut Vec<u64>) -> Result<()> {
        let at = b * BLOCK;
        buf.resize(BLOCK.min(self.len - at) * record::<K>(), 0);
        read_elems(&self.file, buf, at * record::<K>())
    }
}

/// The key of record `i` of a block read flat
#[inline]
fn key_at<K: FpKey>(buf: &[u64], i: usize) -> K {
    K::get(&buf[i * record::<K>()..i * record::<K>() + K::WORDS])
}

/// The id of record `i` of a block read flat
#[inline]
fn id_at<K: FpKey>(buf: &[u64], i: usize) -> u32 {
    buf[i * record::<K>() + K::WORDS] as u32
}

/// Writes a run block by block
struct RunWriter<K> {
    file: File,
    len: usize,
    fences: Vec<K>,
    buf: Vec<u64>,
}

impl<K: FpKey> RunWriter<K> {
    fn new(mem: &Mem) -> Result<Self> {
        Ok(Self { file: mem.file()?, len: 0, fences: Vec::new(), buf: Vec::with_capacity(BLOCK * record::<K>()) })
    }

    fn push(&mut self, key: K, id: u32) -> Result<()> {
        if self.len.is_multiple_of(BLOCK) {
            self.fences.push(key);
        }
        let at = self.buf.len();
        self.buf.resize(at + record::<K>(), 0);
        key.put(&mut self.buf[at..at + K::WORDS]);
        self.buf[at + K::WORDS] = u64::from(id);
        self.len += 1;
        if self.buf.len() == BLOCK * record::<K>() {
            write_elems(&self.file, &self.buf, (self.len - BLOCK) * record::<K>())?;
            self.buf.clear();
        }

        Ok(())
    }

    fn finish(self) -> Result<Run<K>> {
        let held = self.buf.len() / record::<K>();
        write_elems(&self.file, &self.buf, (self.len - held) * record::<K>())?;
        Ok(Run { file: self.file, len: self.len, fences: self.fences })
    }
}

pub(super) struct Index<K> {
    ram: FpMap<K>,
    runs: Vec<Run<K>>,
    /// Entries the map may hold once the run spills
    cap: usize,
    _key: PhantomData<K>,
}

impl<K: FpKey> Index<K> {
    pub fn new() -> Self {
        Self { ram: FpMap::default(), runs: Vec::new(), cap: usize::MAX, _key: PhantomData }
    }

    #[inline]
    pub fn get_ram(&self, fp: K) -> Option<u32> {
        self.ram.get(&fp).copied()
    }

    #[inline]
    pub fn contains_ram(&self, fp: K) -> bool {
        self.ram.contains_key(&fp)
    }

    #[inline]
    pub fn insert(&mut self, fp: K, id: u32) {
        self.ram.insert(fp, id);
    }

    pub fn has_runs(&self) -> bool {
        !self.runs.is_empty()
    }

    /// Bytes the map takes, its control bytes included
    pub fn ram_bytes(&self) -> usize {
        Self::table_bytes(self.ram.capacity())
    }

    fn table_bytes(cap: usize) -> usize {
        if cap == 0 {
            return 0;
        }
        // hashbrown keeps 7/8 of its buckets in use, and a control byte per bucket
        (cap * 8 / 7 + 1).next_power_of_two() * (size_of::<(K, u32)>() + 1)
    }

    /// Bytes the map would take with room for `more` entries, both tables counted while it
    /// grows
    pub fn bytes_with(&self, more: usize) -> usize {
        let now = self.ram_bytes();
        if self.ram.len() + more <= self.ram.capacity() { now } else { now + Self::table_bytes(self.ram.len() + more) }
    }

    /// Caps the map at what `bytes` holds, the sorted run it moves to while full included
    pub fn set_cap(&mut self, bytes: usize) {
        self.cap = (bytes / (size_of::<(K, u32)>() * 2 + 2 + record::<K>() * 8)).max(16);
    }

    /// Moves the map to a run first when `more` entries would take it past its cap
    pub fn make_room(&mut self, more: usize, mem: &Mem) -> Result<()> {
        if self.cap != usize::MAX && self.ram.len() + more > self.cap && !self.ram.is_empty() {
            self.flush(mem)?;
        }

        Ok(())
    }

    /// Moves the map's entries to a sorted run, then merges runs while the newer is at least
    /// half the older
    pub fn flush(&mut self, mem: &Mem) -> Result<()> {
        let mut entries: Vec<(K, u32)> = self.ram.drain().collect();
        self.ram = FpMap::default();
        entries.sort_unstable_by_key(|r| r.0);
        let mut w = RunWriter::new(mem)?;
        for (key, id) in entries {
            w.push(key, id)?;
        }
        let run = w.finish()?;
        mem.count(run.len * record::<K>() * 8);
        self.runs.push(run);
        while self.runs.len() >= 2 && self.runs[self.runs.len() - 1].len * 2 >= self.runs[self.runs.len() - 2].len {
            let b = self.runs.pop().expect("two runs");
            let a = self.runs.pop().expect("two runs");
            let run = merge(&a, &b, mem)?;
            mem.count(run.len * record::<K>() * 8);
            self.runs.push(run);
        }

        Ok(())
    }

    /// Whether a run holds `fp`, reading the one block of each run that may
    pub fn in_runs(&self, fp: K) -> Result<bool> {
        let mut found = FpMap::default();
        self.resolve(&[fp], &mut found)?;
        Ok(!found.is_empty())
    }

    /// Adds to `out` the id of each of `fps`, sorted and without repeats, that a run holds
    pub fn resolve(&self, fps: &[K], out: &mut FpMap<K>) -> Result<()> {
        let mut buf = Vec::new();
        for run in &self.runs {
            let mut loaded = usize::MAX;
            for &fp in fps {
                // the last block whose first key is at most fp
                let b = run.fences.partition_point(|&f| f <= fp);
                if b == 0 {
                    continue;
                }
                if b - 1 != loaded {
                    loaded = b - 1;
                    run.block(loaded, &mut buf)?;
                }
                let n = buf.len() / record::<K>();
                let (mut lo, mut hi) = (0, n);
                while lo < hi {
                    let mid = (lo + hi) / 2;
                    if key_at::<K>(&buf, mid) < fp {
                        lo = mid + 1;
                    } else {
                        hi = mid;
                    }
                }
                if lo < n && key_at::<K>(&buf, lo) == fp {
                    out.insert(fp, id_at::<K>(&buf, lo));
                }
            }
        }

        Ok(())
    }
}

/// The union of two runs, which share no key
fn merge<K: FpKey>(a: &Run<K>, b: &Run<K>, mem: &Mem) -> Result<Run<K>> {
    let mut w = RunWriter::new(mem)?;
    let (mut ba, mut bb) = (Vec::new(), Vec::new());
    let (mut i, mut j) = (0, 0);
    let (mut ia, mut ib) = (0, 0);
    if a.len > 0 {
        a.block(0, &mut ba)?;
    }
    if b.len > 0 {
        b.block(0, &mut bb)?;
    }
    let held = |buf: &Vec<u64>| buf.len() / record::<K>();
    while i < a.len || j < b.len {
        let take_a = j == b.len || (i < a.len && key_at::<K>(&ba, ia) < key_at::<K>(&bb, ib));
        if take_a {
            w.push(key_at::<K>(&ba, ia), id_at::<K>(&ba, ia))?;
            (i, ia) = (i + 1, ia + 1);
            if ia == held(&ba) && i < a.len {
                a.block(i / BLOCK, &mut ba)?;
                ia = 0;
            }
        } else {
            w.push(key_at::<K>(&bb, ib), id_at::<K>(&bb, ib))?;
            (j, ib) = (j + 1, ib + 1);
            if ib == held(&bb) && j < b.len {
                b.block(j / BLOCK, &mut bb)?;
                ib = 0;
            }
        }
    }

    w.finish()
}

#[cfg(test)]
mod tests {
    use warpspec_store::fp::Fp128;

    use super::super::store::LiveSpill;
    use super::*;

    /// Fills an index keyed on `K` with `key(id)` for spread ids, flushed in batches of 16 to
    /// 40 so runs merge, and checks the runs find every id and nothing else
    fn runs_find_what_the_map_moved_to_them_at<K: FpKey>(tag: &str, key: impl Fn(u64) -> K) {
        let root = std::env::temp_dir().join(format!("warpspec-live-index-test-{tag}-{}", std::process::id()));
        let mem = Mem::new(&LiveSpill { dir: root.clone(), ram: 0 });
        mem.start_spilling();
        let mut ix = Index::<K>::new();
        ix.set_cap(0);
        let mut id = 0u32;
        for batch in 0..300u64 {
            for _ in 0..(16 + batch % 25) {
                ix.insert(key(u64::from(id)), id);
                id += 1;
            }
            ix.flush(&mem).unwrap();
        }
        assert!(ix.runs.len() < 20, "{} runs", ix.runs.len());
        let mut want: Vec<K> = (0..u64::from(id)).map(&key).collect();
        // keys no run holds
        want.extend((0..1000u64).map(|i| key(i + 1_000_000)));
        want.sort_unstable();
        let mut out = FpMap::default();
        ix.resolve(&want, &mut out).unwrap();
        assert_eq!(out.len(), id as usize);
        for i in 0..id {
            assert_eq!(out[&key(u64::from(i))], i);
        }
        drop(ix);
        drop(mem);
        std::fs::remove_dir(&root).unwrap();
    }

    #[test]
    fn runs_find_what_the_map_moved_to_them() {
        // fingerprints spread over the whole range
        let fp = |i: u64| i.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        runs_find_what_the_map_moved_to_them_at::<u64>("64", fp);
        // 128-bit keys whose low words collide in pairs, which only the high word tells apart
        runs_find_what_the_map_moved_to_them_at::<Fp128>("128", |i| Fp128 { lo: fp(i / 2) | 1, hi: fp(i ^ 0x5555) | 1 });
    }
}
