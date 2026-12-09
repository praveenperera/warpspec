//! The map from a node's fingerprint to its id that the level loop builds the graph with. In
//! memory it is one hash map; once the run spills, the map holds at most `cap` entries and
//! moves them, sorted, to a run in a file when full. Runs merge while the newer is at least
//! half the older, so there are O(log n) of them. A chunk's successors that the map lacks are
//! looked up in the runs at once, sorted, reading only the blocks that may hold them

use std::collections::HashMap;
use std::fs::File;
use std::hash::{BuildHasherDefault, Hasher};

use color_eyre::eyre::Result;

use super::store::{Mem, read_elems, write_elems};

/// Fingerprints are hashes already, so the map uses them as they are
#[derive(Default)]
pub(super) struct FpHasher(u64);

impl Hasher for FpHasher {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0 << 8) ^ u64::from(b);
        }
    }

    fn write_u64(&mut self, x: u64) {
        self.0 = x;
    }
}

pub(super) type FpMap = HashMap<u64, u32, BuildHasherDefault<FpHasher>>;

/// A set of fingerprints, hashed as they are
pub(super) type FpSet = std::collections::HashSet<u64, BuildHasherDefault<FpHasher>>;

/// Records a block of a run holds: (fingerprint, id) pairs, 64 KiB
const BLOCK: usize = 4096;

/// A sorted run of (fingerprint, id) pairs in a file, with the first fingerprint of each block
struct Run {
    file: File,
    len: usize,
    fences: Vec<u64>,
}

impl Run {
    fn block(&self, b: usize, buf: &mut Vec<[u64; 2]>) -> Result<()> {
        let at = b * BLOCK;
        buf.resize(BLOCK.min(self.len - at), [0; 2]);
        read_elems(&self.file, buf, at)
    }
}

/// Writes a run block by block
struct RunWriter {
    file: File,
    len: usize,
    fences: Vec<u64>,
    buf: Vec<[u64; 2]>,
}

impl RunWriter {
    fn new(mem: &Mem) -> Result<Self> {
        Ok(Self { file: mem.file()?, len: 0, fences: Vec::new(), buf: Vec::with_capacity(BLOCK) })
    }

    fn push(&mut self, r: [u64; 2]) -> Result<()> {
        if self.len.is_multiple_of(BLOCK) {
            self.fences.push(r[0]);
        }
        self.buf.push(r);
        self.len += 1;
        if self.buf.len() == BLOCK {
            write_elems(&self.file, &self.buf, self.len - BLOCK)?;
            self.buf.clear();
        }

        Ok(())
    }

    fn finish(self) -> Result<Run> {
        write_elems(&self.file, &self.buf, self.len - self.buf.len())?;
        Ok(Run { file: self.file, len: self.len, fences: self.fences })
    }
}

pub(super) struct Index {
    ram: FpMap,
    runs: Vec<Run>,
    /// Entries the map may hold once the run spills
    cap: usize,
}

impl Index {
    pub fn new() -> Self {
        Self { ram: FpMap::default(), runs: Vec::new(), cap: usize::MAX }
    }

    #[inline]
    pub fn get_ram(&self, fp: u64) -> Option<u32> {
        self.ram.get(&fp).copied()
    }

    #[inline]
    pub fn contains_ram(&self, fp: u64) -> bool {
        self.ram.contains_key(&fp)
    }

    #[inline]
    pub fn insert(&mut self, fp: u64, id: u32) {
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
        (cap * 8 / 7 + 1).next_power_of_two() * (size_of::<(u64, u32)>() + 1)
    }

    /// Bytes the map would take with room for `more` entries, both tables counted while it
    /// grows
    pub fn bytes_with(&self, more: usize) -> usize {
        let now = self.ram_bytes();
        if self.ram.len() + more <= self.ram.capacity() { now } else { now + Self::table_bytes(self.ram.len() + more) }
    }

    /// Caps the map at what `bytes` holds, the sorted run it moves to while full included
    pub fn set_cap(&mut self, bytes: usize) {
        self.cap = (bytes / (size_of::<(u64, u32)>() * 2 + 2 + size_of::<[u64; 2]>())).max(16);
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
        let mut entries: Vec<[u64; 2]> = self.ram.drain().map(|(fp, id)| [fp, u64::from(id)]).collect();
        self.ram = FpMap::default();
        entries.sort_unstable_by_key(|r| r[0]);
        let mut w = RunWriter::new(mem)?;
        for r in entries {
            w.push(r)?;
        }
        let run = w.finish()?;
        mem.count(run.len * size_of::<[u64; 2]>());
        self.runs.push(run);
        while self.runs.len() >= 2 && self.runs[self.runs.len() - 1].len * 2 >= self.runs[self.runs.len() - 2].len {
            let b = self.runs.pop().expect("two runs");
            let a = self.runs.pop().expect("two runs");
            let run = merge(&a, &b, mem)?;
            mem.count(run.len * size_of::<[u64; 2]>());
            self.runs.push(run);
        }

        Ok(())
    }

    /// Whether a run holds `fp`, reading the one block of each run that may
    pub fn in_runs(&self, fp: u64) -> Result<bool> {
        let mut found = FpMap::default();
        self.resolve(&[fp], &mut found)?;
        Ok(!found.is_empty())
    }

    /// Adds to `out` the id of each of `fps`, sorted and without repeats, that a run holds
    pub fn resolve(&self, fps: &[u64], out: &mut FpMap) -> Result<()> {
        let mut buf = Vec::new();
        for run in &self.runs {
            let mut loaded = usize::MAX;
            for &fp in fps {
                // the last block whose first fingerprint is at most fp
                let b = run.fences.partition_point(|&f| f <= fp);
                if b == 0 {
                    continue;
                }
                if b - 1 != loaded {
                    loaded = b - 1;
                    run.block(loaded, &mut buf)?;
                }
                if let Ok(i) = buf.binary_search_by_key(&fp, |r| r[0]) {
                    out.insert(fp, buf[i][1] as u32);
                }
            }
        }

        Ok(())
    }
}

/// The union of two runs, which share no fingerprint
fn merge(a: &Run, b: &Run, mem: &Mem) -> Result<Run> {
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
    while i < a.len || j < b.len {
        let take_a = j == b.len || (i < a.len && ba[ia][0] < bb[ib][0]);
        if take_a {
            w.push(ba[ia])?;
            (i, ia) = (i + 1, ia + 1);
            if ia == ba.len() && i < a.len {
                a.block(i / BLOCK, &mut ba)?;
                ia = 0;
            }
        } else {
            w.push(bb[ib])?;
            (j, ib) = (j + 1, ib + 1);
            if ib == bb.len() && j < b.len {
                b.block(j / BLOCK, &mut bb)?;
                ib = 0;
            }
        }
    }

    w.finish()
}

#[cfg(test)]
mod tests {
    use super::super::store::LiveSpill;
    use super::*;

    #[test]
    fn runs_find_what_the_map_moved_to_them() {
        let root = std::env::temp_dir().join(format!("warpspec-live-index-test-{}", std::process::id()));
        let mem = Mem::new(&LiveSpill { dir: root.clone(), ram: 0 });
        mem.start_spilling();
        let mut ix = Index::new();
        ix.set_cap(0);
        // fingerprints spread over the whole range, flushed in batches of 16 to 40 so runs merge
        let fp = |i: u64| i.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let mut id = 0u32;
        for batch in 0..300u64 {
            for _ in 0..(16 + batch % 25) {
                ix.insert(fp(u64::from(id)), id);
                id += 1;
            }
            ix.flush(&mem).unwrap();
        }
        assert!(ix.runs.len() < 20, "{} runs", ix.runs.len());
        let mut want: Vec<u64> = (0..u64::from(id)).map(fp).collect();
        // fingerprints no run holds
        want.extend((0..1000u64).map(|i| fp(i + 1_000_000)));
        want.sort_unstable();
        let mut out = FpMap::default();
        ix.resolve(&want, &mut out).unwrap();
        assert_eq!(out.len(), id as usize);
        for i in 0..id {
            assert_eq!(out[&fp(u64::from(i))], i);
        }
        drop(ix);
        drop(mem);
        std::fs::remove_dir(&root).unwrap();
    }
}
