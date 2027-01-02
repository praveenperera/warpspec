//! Compact lineage log for rebuilding traces without retaining expanded BFS levels
//!
//! Each non-root discovery records its parent row as a non-negative delta from the previous
//! discovery's parent (BFS expands parents in non-decreasing order) and its zero-based ordinal
//! among that parent's kept successors. Entries pack into varint-compressed blocks of
//! [`BLOCK_ENTRIES`] discoveries, stored in memory or backed by [`Pages`] when spilling

use std::collections::HashMap;

use color_eyre::eyre::{Result, bail, ensure, eyre};
use warpspec_abi::check_order::CheckMode;
use warpspec_abi::walk::EmissionCounter;
use warpspec_abi::wire::RowInputs;
use warpspec_abi::wire::claim::{Occurrence, PathStep};
use warpspec_store::spill::{Config, Pages};

use super::roots::{Root, RootRuns};
use super::row::{ACTIONS_OUT_OF_ORDER, check_ordered_walk, occurrence, violations};
use super::visited::Visited;
use crate::check_order::eval_action_props;
use crate::checkpoint::{Loaded, Out};
use crate::generated::{BuildOutcome, Spec};

/// Discoveries per compressed block
const BLOCK_ENTRIES: u16 = 1024;
/// Maximum parent delta that fits in the 1-byte fast code
const FAST_DELTA: u64 = 3;
/// Maximum kept-successor ordinal that fits in the 1-byte fast code
const FAST_KEPT: u64 = 31;
/// High bit marking a multi-byte LEB128 entry
const EXTENDED: u8 = 0x80;

/// Index entry for one sealed block of [`BLOCK_ENTRIES`] non-root discoveries
#[derive(Clone, Copy, Debug)]
struct BlockIndex {
    first_parent: u64,
    /// Byte offset in `Bytes::Ram`, or word offset in `Bytes::Paged`
    offset: u64,
    byte_len: u32,
    count: u16,
}

enum Bytes {
    Ram(Vec<u8>),
    /// Spill directory configuration opened lazily when the first block is sealed
    PendingSpill(Config),
    Paged(Box<Pages>),
}

impl Bytes {
    fn new(spill: Option<&Config>) -> Result<Self> {
        match spill {
            None => Ok(Self::Ram(Vec::new())),
            Some(cfg) => Ok(Self::PendingSpill(cfg.clone())),
        }
    }

    fn append(&mut self, data: &[u8]) -> Result<u64> {
        if let Self::PendingSpill(cfg) = self {
            *self = Self::Paged(Box::new(Pages::new(1, Some(cfg))?));
        }
        match self {
            Self::Ram(buf) => {
                let offset = buf.len() as u64;
                buf.extend_from_slice(data);
                Ok(offset)
            }
            Self::PendingSpill(_) => unreachable!("PendingSpill transitioned above"),
            Self::Paged(pages) => {
                let offset = pages.len();
                let (chunks, rem) = data.as_chunks::<8>();
                for &chunk in chunks {
                    pages.push(&[u64::from_le_bytes(chunk)])?;
                }
                if !rem.is_empty() {
                    let mut tail = [0u8; 8];
                    tail[..rem.len()].copy_from_slice(rem);
                    pages.push(&[u64::from_le_bytes(tail)])?;
                }
                Ok(offset)
            }
        }
    }

    fn read(&self, offset: u64, byte_len: u32, out: &mut Vec<u8>) -> Result<()> {
        out.clear();
        let len = byte_len as usize;
        match self {
            Self::Ram(buf) => {
                let start = usize::try_from(offset)?;
                let end = start.checked_add(len).ok_or_else(|| eyre!("lineage block offset overflow"))?;
                ensure!(end <= buf.len(), "lineage block {start}..{end} out of bounds ({})", buf.len());
                out.extend_from_slice(&buf[start..end]);
                Ok(())
            }
            Self::PendingSpill(_) => bail!("lineage block read before any spilled block was written"),
            Self::Paged(pages) => {
                let words = len.div_ceil(8);
                out.reserve(words * 8);
                for i in 0..words {
                    pages.with(offset + i as u64, |w| out.extend_from_slice(&w[0].to_le_bytes()))?;
                }
                out.truncate(len);
                Ok(())
            }
        }
    }
}

/// Parent-row and kept-ordinal log for every discovery of a breadth-first search
pub(crate) struct Lineage {
    roots: RootRuns,
    blocks: Vec<BlockIndex>,
    bytes: Bytes,
    cur: Vec<u8>,
    cur_first_parent: u64,
    cur_count: u16,
    non_roots: u64,
    last_parent: u64,
}

/// Root-to-target discovery chain recovered from [`Lineage`]
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LineagePath {
    /// Zero-based Init occurrence of the root
    pub(crate) root: u64,
    /// Index of the root in `Spec::init()`
    pub(crate) init_index: u32,
    /// Discovery ID of the root
    pub(crate) root_id: u64,
    /// `(kept_ordinal, discovery_id)` for each step from the root to the target
    pub(crate) steps: Vec<(u64, u64)>,
}

impl LineagePath {
    /// What each row of the path started from, the last one's too
    pub(crate) fn inputs<P: Spec>(&self, lineage: &Lineage) -> Result<Vec<RowInputs>> {
        let ids = std::iter::once(self.root_id).chain(self.steps.iter().map(|&(_, id)| id));
        let next = self.steps.iter().map(|&(_, id)| Some(id)).chain([None]);
        row_inputs::<P>(lineage, &ids.zip(next).collect::<Vec<_>>())
    }
}

/// Concrete states and occurrences reconstructed by [`replay`]
pub(crate) struct Stem<P: Spec> {
    pub(crate) root: u64,
    pub(crate) root_state: Vec<u64>,
    pub(crate) steps: Vec<PathStep>,
    pub(crate) end: P::St,
}

pub(crate) fn push_uleb(buf: &mut Vec<u8>, mut value: u64) {
    loop {
        let mut byte = (value & 0x7f) as u8;
        value >>= 7;
        if value != 0 {
            byte |= 0x80;
        }
        buf.push(byte);
        if value == 0 {
            break;
        }
    }
}

pub(crate) fn read_uleb(bytes: &[u8], pos: &mut usize) -> Result<u64> {
    let mut value = 0u64;
    let mut shift = 0u32;
    loop {
        let &byte = bytes.get(*pos).ok_or_else(|| eyre!("truncated varint in lineage block"))?;
        *pos += 1;
        let low = u64::from(byte & 0x7f);
        if shift >= 64 || (shift == 63 && low > 1) {
            bail!("overflowing varint in lineage block");
        }
        value |= low << shift;
        if byte & 0x80 == 0 {
            return Ok(value);
        }
        shift += 7;
    }
}

fn encode_entry(buf: &mut Vec<u8>, delta: u64, kept: u64) {
    if delta <= FAST_DELTA && kept <= FAST_KEPT {
        buf.push(((delta as u8) << 5) | (kept as u8));
    } else {
        buf.push(EXTENDED);
        push_uleb(buf, delta);
        push_uleb(buf, kept);
    }
}

fn decode_entry(bytes: &[u8], pos: &mut usize) -> Result<(u64, u64)> {
    let &tag = bytes.get(*pos).ok_or_else(|| eyre!("truncated lineage entry"))?;
    *pos += 1;
    if tag & EXTENDED == 0 {
        let delta = u64::from((tag >> 5) & 0x03);
        let kept = u64::from(tag & 0x1f);
        Ok((delta, kept))
    } else {
        ensure!(tag == EXTENDED, "invalid extended lineage tag {tag:#x}");
        let delta = read_uleb(bytes, pos)?;
        let kept = read_uleb(bytes, pos)?;
        Ok((delta, kept))
    }
}

/// Decodes entry `want` (0-indexed) from a block starting at `first_parent`
fn decode_at(bytes: &[u8], first_parent: u64, count: u16, want: u16) -> Result<(u64, u64)> {
    ensure!(want < count, "lineage slot {want} out of block count {count}");
    let mut pos = 0usize;
    let mut parent = first_parent;
    for i in 0..=want {
        let (delta, kept) = decode_entry(bytes, &mut pos)?;
        if i == 0 {
            ensure!(delta == 0, "lineage block first delta must be 0, got {delta}");
        } else {
            parent = parent.checked_add(delta).ok_or_else(|| eyre!("lineage parent overflow"))?;
        }
        if i == want {
            return Ok((parent, kept));
        }
    }
    unreachable!("loop always returns at i == want")
}

impl Lineage {
    pub(crate) fn new(spill: Option<&Config>) -> Result<Self> {
        Ok(Self {
            roots: RootRuns::default(),
            blocks: Vec::new(),
            bytes: Bytes::new(spill)?,
            cur: Vec::with_capacity(BLOCK_ENTRIES as usize * 2),
            cur_first_parent: 0,
            cur_count: 0,
            non_roots: 0,
            last_parent: 0,
        })
    }

    /// Total discoveries recorded (roots plus non-roots)
    pub(crate) fn len(&self) -> u64 {
        self.roots.len() + self.non_roots
    }

    /// Drops all stored roots, blocks, and spill files when the lineage log is no longer needed
    pub(crate) fn release(&mut self) {
        self.roots = RootRuns::default();
        self.blocks = Vec::new();
        self.bytes = Bytes::Ram(Vec::new());
        self.cur = Vec::new();
        self.cur_count = 0;
        self.non_roots = 0;
    }

    /// Distinct initial-state roots recorded
    pub(crate) fn roots(&self) -> u64 {
        self.roots.len()
    }

    /// Zero-based Init occurrence of root discovery `id`, or None if `id` is not a root
    pub(crate) fn root_ordinal(&self, id: u64) -> Option<u64> {
        self.roots.get(id).map(|r| r.ordinal)
    }

    /// Index into `Spec::init()` of root discovery `id`, or None if `id` is not a root
    pub(crate) fn root_init_index(&self, id: u64) -> Option<u32> {
        self.roots.get(id).map(|r| r.init_index)
    }

    /// Parent discovery and kept-successor ordinal of `id`, or None if `id` is a root
    pub(crate) fn step_of(&self, id: u64, scratch: &mut Vec<u8>) -> Result<Option<(u64, u64)>> {
        ensure!(id < self.len(), "lineage discovery {id} out of range 0..{}", self.len());
        if id < self.roots.len() {
            Ok(None)
        } else {
            self.entry(id, scratch).map(Some)
        }
    }

    /// Records a distinct initial-state discovery before any non-root discovery
    pub(crate) fn push_root(&mut self, ordinal: u64, init_index: u32) -> Result<()> {
        ensure!(self.non_roots == 0, "cannot push root after non-root discoveries");
        if let Some(prev) = self.roots.last() {
            ensure!(ordinal > prev.ordinal, "out-of-order root ordinal {ordinal} after {}", prev.ordinal);
        }
        self.roots.push(Root { ordinal, init_index });
        Ok(())
    }

    /// Records the next non-root discovery, found from `parent` at kept-successor ordinal `kept`
    pub(crate) fn push(&mut self, parent: u64, kept: u64) -> Result<()> {
        let next_id = self.len();
        ensure!(parent < next_id, "lineage parent {parent} is not earlier than discovery {next_id}");
        if self.non_roots > 0 {
            ensure!(parent >= self.last_parent, "non-monotonic lineage parent {parent} < {}", self.last_parent);
        }
        let delta = if self.cur_count == 0 {
            self.cur_first_parent = parent;
            0
        } else {
            parent - self.last_parent
        };
        encode_entry(&mut self.cur, delta, kept);
        self.cur_count += 1;
        self.non_roots += 1;
        self.last_parent = parent;
        if self.cur_count == BLOCK_ENTRIES {
            self.seal_cur()?;
        }
        Ok(())
    }

    fn seal_cur(&mut self) -> Result<()> {
        if self.cur_count == 0 {
            return Ok(());
        }
        let offset = self.bytes.append(&self.cur)?;
        let byte_len = u32::try_from(self.cur.len())?;
        self.blocks.push(BlockIndex {
            first_parent: self.cur_first_parent,
            offset,
            byte_len,
            count: self.cur_count,
        });
        self.cur.clear();
        self.cur_count = 0;
        self.cur_first_parent = 0;
        Ok(())
    }

    /// Looks up `(parent, kept_ordinal)` for non-root discovery `id`
    fn entry(&self, id: u64, scratch: &mut Vec<u8>) -> Result<(u64, u64)> {
        let roots = self.roots.len();
        ensure!(id >= roots && id < self.len(), "non-root discovery {id} out of range {roots}..{}", self.len());
        let rel = id - roots;
        let block_idx = usize::try_from(rel / u64::from(BLOCK_ENTRIES))?;
        let slot = (rel % u64::from(BLOCK_ENTRIES)) as u16;
        if block_idx == self.blocks.len() {
            decode_at(&self.cur, self.cur_first_parent, self.cur_count, slot)
        } else {
            let meta = self.blocks[block_idx];
            self.bytes.read(meta.offset, meta.byte_len, scratch)?;
            decode_at(scratch, meta.first_parent, meta.count, slot)
        }
    }

    /// The kept-successor ordinals of the discoveries the row that found `id` made before it
    fn found_before(&self, id: u64) -> Result<Vec<u64>> {
        let mut scratch = Vec::new();
        let Some((parent, _)) = self.step_of(id, &mut scratch)? else { return Ok(Vec::new()) };
        let mut earlier = Vec::new();
        for id in (self.roots.len()..id).rev() {
            match self.entry(id, &mut scratch)? {
                (found_by, kept) if found_by == parent => earlier.push(kept),
                _ => break,
            }
        }
        earlier.reverse();
        Ok(earlier)
    }

    /// Recovers the root-to-`id` chain of kept-successor ordinals with no depth ceiling
    pub(crate) fn path(&self, id: u64) -> Result<LineagePath> {
        ensure!(id < self.len(), "lineage discovery {id} out of range 0..{}", self.len());
        let roots = self.roots.len();
        let mut steps = Vec::new();
        let mut scratch = Vec::new();
        let mut cur = id;
        while cur >= roots {
            let (parent, kept) = self.entry(cur, &mut scratch)?;
            ensure!(parent < cur, "cyclic lineage: parent {parent} >= discovery {cur}");
            steps.push((kept, cur));
            cur = parent;
        }
        steps.reverse();
        let root = self.roots.get(cur).ok_or_else(|| eyre!("missing lineage root {cur}"))?;
        Ok(LineagePath { root: root.ordinal, init_index: root.init_index, root_id: cur, steps })
    }

    /// Serializes the lineage log into a checkpoint stream of little-endian 64-bit words
    pub(crate) fn save(&self, out: &mut Out) -> Result<()> {
        out.put(&[self.roots.len()])?;
        for r in self.roots.iter() {
            out.put(&[r.ordinal, u64::from(r.init_index)])?;
        }
        let total_blocks = self.blocks.len() as u64 + u64::from(self.cur_count > 0);
        out.put(&[self.non_roots, total_blocks])?;
        let mut scratch = Vec::new();
        for meta in &self.blocks {
            self.bytes.read(meta.offset, meta.byte_len, &mut scratch)?;
            write_block(out, meta.first_parent, meta.count, &scratch)?;
        }
        if self.cur_count > 0 {
            write_block(out, self.cur_first_parent, self.cur_count, &self.cur)?;
        }
        Ok(())
    }

    /// Restores and validates a checkpointed lineage log, preserving the fixed-block invariant
    pub(crate) fn load(loaded: &Loaded, spill: Option<&Config>) -> Result<Self> {
        let mut words = Vec::new();
        loaded.read_lineage(|chunk| {
            words.extend_from_slice(chunk);
            Ok(())
        })?;
        Self::from_words(&words, spill)
    }

    fn from_words(words: &[u64], spill: Option<&Config>) -> Result<Self> {
        let mut pos = 0usize;
        let next = |pos: &mut usize| -> Result<u64> {
            let &w = words.get(*pos).ok_or_else(|| eyre!("truncated checkpoint lineage"))?;
            *pos += 1;
            Ok(w)
        };
        let root_count = next(&mut pos)?;
        let mut lineage = Self::new(spill)?;
        for _ in 0..root_count {
            let ordinal = next(&mut pos)?;
            let init_index = u32::try_from(next(&mut pos)?)?;
            lineage.push_root(ordinal, init_index)?;
        }
        let expected_non_roots = next(&mut pos)?;
        let total_blocks = usize::try_from(next(&mut pos)?)?;
        let mut decoded = 0u64;
        let mut last_parent = 0u64;
        for b in 0..total_blocks {
            let first_parent = next(&mut pos)?;
            let meta = next(&mut pos)?;
            let count = u16::try_from(meta >> 32)?;
            let byte_len = meta as u32;
            ensure!(count > 0 && count <= BLOCK_ENTRIES, "invalid checkpoint lineage block count {count}");
            ensure!(
                b + 1 == total_blocks || count == BLOCK_ENTRIES,
                "non-final checkpoint lineage block has {count} entries, expected {BLOCK_ENTRIES}"
            );
            let word_len = (byte_len as usize).div_ceil(8);
            let end = pos.checked_add(word_len).ok_or_else(|| eyre!("checkpoint lineage block overflow"))?;
            ensure!(end <= words.len(), "truncated checkpoint lineage block data");
            let mut raw = Vec::with_capacity(word_len * 8);
            for &w in &words[pos..end] {
                raw.extend_from_slice(&w.to_le_bytes());
            }
            pos = end;
            raw.truncate(byte_len as usize);

            // validate every entry and recover `last_parent` before admitting the block
            let mut bp = 0usize;
            let mut parent = first_parent;
            for i in 0..count {
                let (delta, _kept) = decode_entry(&raw, &mut bp)?;
                if i == 0 {
                    ensure!(delta == 0, "checkpoint lineage block starts with nonzero delta {delta}");
                    if decoded > 0 {
                        ensure!(parent >= last_parent, "non-monotonic checkpoint lineage parent {parent} < {last_parent}");
                    }
                } else {
                    parent = parent.checked_add(delta).ok_or_else(|| eyre!("checkpoint lineage parent overflow"))?;
                }
                let discovery = root_count + decoded;
                ensure!(parent < discovery, "checkpoint lineage parent {parent} >= discovery {discovery}");
                last_parent = parent;
                decoded += 1;
            }
            ensure!(bp == raw.len(), "trailing bytes in checkpoint lineage block");

            if count == BLOCK_ENTRIES {
                let offset = lineage.bytes.append(&raw)?;
                lineage.blocks.push(BlockIndex { first_parent, offset, byte_len, count });
            } else {
                lineage.cur = raw;
                lineage.cur_first_parent = first_parent;
                lineage.cur_count = count;
            }
        }
        ensure!(pos == words.len(), "trailing words in checkpoint lineage");
        ensure!(decoded == expected_non_roots, "checkpoint lineage entry count {decoded} differs from {expected_non_roots}");
        lineage.non_roots = decoded;
        lineage.last_parent = last_parent;
        Ok(lineage)
    }

    #[cfg(test)]
    fn byte_len(&self) -> usize {
        match &self.bytes {
            Bytes::Ram(buf) => buf.len() + self.cur.len(),
            Bytes::PendingSpill(_) => self.cur.len(),
            Bytes::Paged(_) => self.blocks.iter().map(|b| b.byte_len as usize).sum::<usize>() + self.cur.len(),
        }
    }
}

fn write_block(out: &mut Out, first_parent: u64, count: u16, bytes: &[u8]) -> Result<()> {
    let byte_len = u32::try_from(bytes.len())?;
    out.put(&[first_parent, (u64::from(count) << 32) | u64::from(byte_len)])?;
    let (chunks, rem) = bytes.as_chunks::<8>();
    for &chunk in chunks {
        out.put(&[u64::from_le_bytes(chunk)])?;
    }
    if !rem.is_empty() {
        let mut tail = [0u8; 8];
        tail[..rem.len()].copy_from_slice(rem);
        out.put(&[u64::from_le_bytes(tail)])?;
    }
    Ok(())
}

/// `f` as a rehearsal of the row of `level` that started from `inputs`, which a model that
/// reads nothing of the run has none of
pub(crate) fn rehearse_row<T>(inputs: Option<&RowInputs>, level: u64, f: impl FnOnce() -> T) -> T {
    match inputs {
        Some(inputs) => crate::rt::rehearse_row(inputs.registers.iter().copied().collect(), level, f),
        None => f(),
    }
}

/// What each of `rows` started from, in the order the search expanded them, each beside the
/// discovery the path goes on to. None for a model that reads nothing of the run
pub(crate) fn row_inputs<P: Spec>(lineage: &Lineage, rows: &[(u64, Option<u64>)]) -> Result<Vec<RowInputs>> {
    let Some(runtime) = P::meta().runtime else { return Ok(Vec::new()) };
    let ids: Vec<u64> = rows.iter().map(|&(row, _)| row).collect();
    let registers = crate::rt::registers_before(&ids);
    rows.iter()
        .zip(registers)
        .map(|(&(_, next), registers)| {
            let earlier = match next {
                Some(next) if runtime.one_worker => lineage.found_before(next)?,
                Some(_) | None => Vec::new(),
            };
            Ok(RowInputs { registers: registers.into_iter().collect(), earlier })
        })
        .collect()
}

/// [`row_inputs`] of one row
pub(crate) fn inputs_of<P: Spec>(lineage: &Lineage, row: u64, next: Option<u64>) -> Result<Option<RowInputs>> {
    Ok(row_inputs::<P>(lineage, &[(row, next)])?.pop())
}

/// Replays one step from `cur` at 1-based `level`, selecting kept successor `target_kept` and
/// verifying it against `visited` (and `expected_id` when numbered)
fn replay_step<P: Spec>(
    cur: &P::St,
    inputs: Option<&RowInputs>,
    level: u64,
    target_kept: u64,
    expected_id: u64,
    visited: &Visited,
) -> Result<(Occurrence, P::St)> {
    let meta = P::meta();
    let mut counter = EmissionCounter::default();
    let mut kept = 0u64;
    let mut built = 0u64;
    let mut found: Option<(Occurrence, P::St)> = None;
    let mut bad: Option<&'static str> = None;
    // the checks TLC makes between two successors may write what the later one reads
    let rechecked = inputs.filter(|_| meta.runtime.is_some_and(|rt| rt.one_worker));
    let mut bits = vec![0; meta.live.step_atoms.div_ceil(64).max(1)];
    let walked = rehearse_row(inputs, level, || {
        P::ordered_builds(cur, &mut |b| {
            if b.copies == 0 {
                bad = Some("malformed original build evidence");
                return true;
            }
            built = built.saturating_add(u64::from(b.copies));
            if built >= u64::from(u32::MAX) {
                bad = Some("missing original build evidence");
                return true;
            }
            let Some(action) = meta
                .tlc_action_ids
                .get(b.slot as usize)
                .copied()
                .filter(|a| *a != warpspec_abi::NO_SLOT)
            else {
                bad = Some("missing TLC action evidence");
                return true;
            };
            match b.outcome {
                BuildOutcome::Intermediate => false,
                BuildOutcome::Kept => {
                    for copy in 0..b.copies {
                        let Some(number) = counter.number(action) else {
                            bad = Some(ACTIONS_OUT_OF_ORDER);
                            return true;
                        };
                        if kept == target_kept {
                            found = Some((occurrence(action, number, &b, copy), *b.state));
                            return true;
                        }
                        if let Some(inputs) = rechecked {
                            let passes = !inputs.earlier.contains(&kept)
                                || violations::<P>(CheckMode::Bfs, false, b.state).is_ok_and(|failed| failed.is_empty());
                            if !passes || eval_action_props::<P>(cur, b.state, &mut bits).is_some() {
                                bad = Some("a replayed row fails a check it passed");
                                return true;
                            }
                        }
                        kept += 1;
                    }
                    false
                }
                BuildOutcome::Pruned { .. } => {
                    for _ in 0..b.copies {
                        if counter.number(action).is_none() {
                            bad = Some(ACTIONS_OUT_OF_ORDER);
                            return true;
                        }
                    }
                    false
                }
                BuildOutcome::Failed { .. } | BuildOutcome::Fork => true,
            }
        })
    });
    if let Some(why) = bad {
        bail!("checker error: {why}");
    }
    if let Err(why) = check_ordered_walk(walked, built) {
        bail!("checker error: {why} during lineage replay");
    }
    let (occ, next_state) = found.ok_or_else(|| {
        eyre!("checker error: lineage replay level {level} kept ordinal {target_kept} was not produced")
    })?;
    verify_visited::<P>(visited, &next_state, expected_id, "step")?;
    Ok((occ, next_state))
}

/// Resolves discovery `id` to its concrete state and 1-based depth, reusing already-resolved
/// ancestors in `cache` so rebuilding a multi-node counterexample replays each ancestor at
/// most once (O(N) instead of O(N^2))
pub(crate) fn resolve_node<P: Spec>(
    lineage: &Lineage,
    visited: &Visited,
    id: u64,
    cache: &mut HashMap<u64, (P::St, u64)>,
) -> Result<(P::St, u64)> {
    if let Some(&hit) = cache.get(&id) {
        return Ok(hit);
    }
    let mut suffix: Vec<(u64, u64)> = Vec::new();
    let mut scratch = Vec::new();
    let mut cur = id;
    let (mut state, mut level) = loop {
        if let Some(&hit) = cache.get(&cur) {
            break hit;
        }
        match lineage.step_of(cur, &mut scratch)? {
            None => {
                let init_index = lineage
                    .root_init_index(cur)
                    .ok_or_else(|| eyre!("checker error: lineage root {cur} out of range"))?;
                let root_state = *P::init()
                    .get(init_index as usize)
                    .ok_or_else(|| eyre!("checker error: lineage root index {init_index} out of range"))?;
                verify_visited::<P>(visited, &root_state, cur, "root")?;
                cache.insert(cur, (root_state, 1));
                break (root_state, 1);
            }
            Some((parent, kept)) => {
                ensure!(parent < cur, "cyclic lineage: parent {parent} >= discovery {cur}");
                suffix.push((kept, cur));
                cur = parent;
            }
        }
    };
    for &(kept, next_id) in suffix.iter().rev() {
        let inputs = inputs_of::<P>(lineage, cur, Some(next_id))?;
        let (_, next_state) = replay_step::<P>(&state, inputs.as_ref(), level, kept, next_id, visited)?;
        level += 1;
        cache.insert(next_id, (next_state, level));
        (state, cur) = (next_state, next_id);
    }
    Ok((state, level))
}

/// Replays `path` from its concrete initial state through `Spec::ordered_builds`, checking each
/// reached state's key against `visited` (and discovery number where numbered) and the final
/// state against `expected_end` when given. A mismatch stops with a checker error. `inputs`
/// has what each row of the path started from, as [`LineagePath::inputs`] gives it
pub(crate) fn replay<P: Spec>(
    path: &LineagePath,
    inputs: &[RowInputs],
    visited: &Visited,
    expected_end: Option<&P::St>,
) -> Result<Stem<P>> {
    let root_state_val = *P::init()
        .get(path.init_index as usize)
        .ok_or_else(|| eyre!("checker error: lineage root index {} out of range", path.init_index))?;
    verify_visited::<P>(visited, &root_state_val, path.root_id, "root")?;

    let mut cur = root_state_val;
    let mut steps = Vec::with_capacity(path.steps.len());
    for (step_idx, &(target_kept, expected_id)) in path.steps.iter().enumerate() {
        let (occ, next_state) = replay_step::<P>(&cur, inputs.get(step_idx), step_idx as u64 + 1, target_kept, expected_id, visited)?;
        steps.push(PathStep { occurrence: occ, state: next_state.as_ref()[..P::words()].to_vec() });
        cur = next_state;
    }

    if let Some(expected) = expected_end {
        ensure!(
            cur.as_ref()[..P::words()] == expected.as_ref()[..P::words()],
            "checker error: replayed lineage endpoint differs from stopping state"
        );
    }

    Ok(Stem {
        root: path.root,
        root_state: root_state_val.as_ref()[..P::words()].to_vec(),
        steps,
        end: cur,
    })
}

fn verify_visited<P: Spec>(visited: &Visited, state: &P::St, expected_id: u64, what: &str) -> Result<()> {
    let key = visited.key::<P>(state);
    if visited.numbers() {
        let got = visited.find(key)?;
        ensure!(
            got == Some(expected_id),
            "checker error: replayed lineage {what} discovery {got:?} differs from expected {expected_id}"
        );
    } else {
        ensure!(
            visited.contains(key)?,
            "checker error: replayed lineage {what} key is absent from visited set"
        );
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Storage;
    use crate::generated::{GenSink, InitReplay, LiveMeta, ModelCode, Narrow, OrderedBuild, OrderedWalk, OverflowAction, SpecMeta};
    use crate::search::visited::Numbering;
    use crate::storage::Table;
    use crate::trace::PrunedChecks;

    #[test]
    fn varint_roundtrips_fast_and_extended_boundaries() {
        let cases = [
            (0u64, 0u64),
            (3, 31),
            (4, 0),
            (0, 32),
            (4, 32),
            (127, 128),
            (16_384, 1_000_000),
            (u64::MAX, 0),
            (0, u64::MAX),
            (u64::MAX, u64::MAX),
        ];
        for (delta, kept) in cases {
            let mut buf = Vec::new();
            encode_entry(&mut buf, delta, kept);
            if delta <= FAST_DELTA && kept <= FAST_KEPT {
                assert_eq!(buf.len(), 1, "({delta}, {kept}) should fit in 1 byte");
            } else {
                assert!(buf.len() >= 3, "({delta}, {kept}) should use extended encoding");
            }
            let mut pos = 0;
            assert_eq!(decode_entry(&buf, &mut pos).unwrap(), (delta, kept));
            assert_eq!(pos, buf.len());
        }
    }

    #[test]
    fn lineage_roundtrips_ram_and_spilled_pages_with_compact_footprint() {
        let dir = std::env::temp_dir().join(format!("warpspec-lineage-pages-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let spill_cfg = Config { dir: dir.clone(), ram: 4096 };
        for spill in [None, Some(&spill_cfg)] {
            let mut log = Lineage::new(spill).unwrap();
            log.push_root(0, 0).unwrap();
            log.push_root(2, 1).unwrap();
            // build a chain of 3500 discoveries spanning multiple 1024-entry blocks
            let mut expected_parents = vec![0u64, 0];
            let mut expected_kept = vec![0u64, 0];
            for i in 2..3502u64 {
                let parent = (i - 2) / 2;
                let kept = if i % 500 == 0 { 40 + (i % 17) } else { i % 4 };
                log.push(parent, kept).unwrap();
                expected_parents.push(parent);
                expected_kept.push(kept);
            }
            assert_eq!(log.len(), 3502);
            assert_eq!(log.roots(), 2);
            assert!(log.byte_len() < 4000, "expected ~1 byte/state, got {} bytes for 3500 entries", log.byte_len());

            // verify path reconstruction for root and deep nodes
            let root_path = log.path(1).unwrap();
            assert_eq!(root_path, LineagePath { root: 2, init_index: 1, root_id: 1, steps: vec![] });

            for target in [2u64, 1025, 1026, 2049, 3501] {
                let path = log.path(target).unwrap();
                let mut cur = target;
                let mut want = Vec::new();
                while cur >= 2 {
                    want.push((expected_kept[cur as usize], cur));
                    cur = expected_parents[cur as usize];
                }
                want.reverse();
                assert_eq!(path.root_id, cur);
                assert_eq!(path.steps, want);
            }

            // reject non-monotonic parent
            let last_parent = expected_parents[3501];
            assert!(log.push(last_parent - 1, 0).is_err());
        }
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn lineage_save_and_load_preserve_partial_tail_and_subsequent_pushes() {
        let mut log = Lineage::new(None).unwrap();
        log.push_root(1, 0).unwrap();
        // 1500 entries = 1 full 1024-entry block + 476-entry partial tail
        for id in 1..=1500u64 {
            log.push(id - 1, id % 5).unwrap();
        }
        let words = {
            let mut buf = Vec::new();
            buf.push(log.roots.len());
            for r in log.roots.iter() {
                buf.push(r.ordinal);
                buf.push(u64::from(r.init_index));
            }
            buf.push(log.non_roots);
            buf.push(log.blocks.len() as u64 + u64::from(log.cur_count > 0));
            let mut scratch = Vec::new();
            let append_raw = |buf: &mut Vec<u64>, first_parent: u64, count: u16, bytes: &[u8]| {
                buf.push(first_parent);
                buf.push((u64::from(count) << 32) | bytes.len() as u64);
                for chunk in bytes.chunks(8) {
                    let mut arr = [0u8; 8];
                    arr[..chunk.len()].copy_from_slice(chunk);
                    buf.push(u64::from_le_bytes(arr));
                }
            };
            for meta in &log.blocks {
                log.bytes.read(meta.offset, meta.byte_len, &mut scratch).unwrap();
                append_raw(&mut buf, meta.first_parent, meta.count, &scratch);
            }
            if log.cur_count > 0 {
                append_raw(&mut buf, log.cur_first_parent, log.cur_count, &log.cur);
            }
            buf
        };

        let mut restored = Lineage::from_words(&words, None).unwrap();
        assert_eq!(restored.len(), 1501);
        assert_eq!(restored.cur_count, 476);
        assert_eq!(restored.blocks.len(), 1);
        // push past the next 1024 boundary after restore
        for id in 1501..=2200u64 {
            restored.push(id - 1, id % 5).unwrap();
        }
        assert_eq!(restored.blocks.len(), 2);
        let deep = restored.path(2200).unwrap();
        assert_eq!(deep.steps.len(), 2200);
        assert_eq!(deep.root, 1);
        assert_eq!(deep.steps[1499], (1500 % 5, 1500));
        assert_eq!(deep.steps[2199], (2200 % 5, 2200));
    }

    /// Simple chain 0 -> 1 -> 2 -> ... -> 1500 to test replay and key-mismatch errors
    struct DeepChain;

    impl Spec for DeepChain {
        const W: usize = 1;
        type St = [u64; 1];
        type Fp = u64;

        fn meta() -> &'static SpecMeta {
            static META: SpecMeta = SpecMeta {
                name: "deep_chain",
                code: ModelCode::Generated(b"deep_chain"),
                check_deadlock: false,
                symmetry: false,
                init_generated: 1,
                init_error: None,
                view: false,
                invariant_names: &[],
                inv_one_code: true,
                var_names: &["x"],
                slot_names: &["Inc"],
                tlc_action_ids: &[0],
                init_pruned: &[],
                init_replay: InitReplay::Indexed(&[]),
                pruned_checks: false,
                dense_key_bits: 0,
                live: LiveMeta {
                    on: false,
                    state_atoms: 0,
                    step_atoms: 0,
                    atom_names: &[],
                    fair: &[],
                    init: &[],
                    action: &[],
                    checks: &[],
                    tableau: None,
                    solutions: &[],
                    safety_sinks: &[],
                },
                intern: None,
                runtime: None,
                labels_each_copy: true,
            };
            &META
        }

        fn init() -> &'static [Self::St] {
            static INIT: [[u64; 1]; 1] = [[0]];
            &INIT
        }

        fn load(w: &[u64]) -> Self::St {
            [w[0]]
        }

        fn successors<K: GenSink<Self::St>>(s: &Self::St, _: bool, sink: &mut K) -> u32 {
            if s[0] < 1500 {
                sink.generated();
                sink.emit(&[s[0] + 1]);
                1
            } else {
                0
            }
        }

        fn invariants_hold(_: &Self::St) -> u32 {
            0
        }

        fn fingerprint(s: &Self::St) -> u64 {
            (s[0] + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15)
        }

        fn fingerprint_hi(s: &Self::St) -> u64 {
            Self::fingerprint(s).rotate_left(17)
        }

        fn fp(s: &Self::St) -> u64 {
            Self::fingerprint(s)
        }

        fn narrow<V: Narrow<Self>>(v: V) -> Option<V::Out> {
            Some(v.run())
        }

        fn slot_of(fp: u64, cap: u64) -> u64 {
            fp % cap
        }

        fn live_state(_: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_step(_: &Self::St, _: &Self::St, _: bool, _: &mut [u64]) -> u32 {
            0
        }

        fn live_tableau(_: &Self::St, _: &mut [u64]) -> u32 {
            0
        }

        fn live_init(_: &Self::St, _: &mut [u64]) -> Option<u32> {
            None
        }

        fn step_fault(_: &Self::St, _: &Self::St) -> u32 {
            0
        }

        fn atom_fault(_: &Self::St, _: &Self::St, _: u32) -> u32 {
            0
        }

        fn decode_var(s: &Self::St, _: usize) -> Result<crate::trace::Val> {
            Ok(crate::trace::Val::Int(s[0] as i64))
        }

        fn fmt_var(s: &Self::St, _: usize, out: &mut String) -> Result<()> {
            out.push_str(&s[0].to_string());
            Ok(())
        }

        fn traced_successors(_: &Self::St, _: &mut dyn FnMut(u32, &Self::St)) {}

        fn ordered_builds(s: &Self::St, visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool) -> OrderedWalk {
            DEEP_CHAIN_CALLS.with(|c| c.set(c.get() + 1));
            if s[0] < 1500 {
                let next = [s[0] + 1];
                let _ = visit(OrderedBuild { slot: 0, copies: 1, cursor: &[0], outcome: BuildOutcome::Kept, state: &next });
                OrderedWalk::Walked(1)
            } else {
                OrderedWalk::Walked(0)
            }
        }

        fn traced_pruned(_: &Self::St, _: &mut dyn FnMut(u32, u32, &[u64])) {}

        fn decode_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn decode_init_pruned_var(_: usize, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }

        fn fmt_pruned_var(_: &Self::St, _: u32, _: &[u64], _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn fmt_init_pruned_var(_: usize, _: usize, _: &mut String) -> Result<()> {
            unreachable!()
        }

        fn overflow_action(_: &Self::St, _: PrunedChecks) -> Option<OverflowAction> {
            None
        }

        fn decode_overflow_var(_: &Self::St, _: PrunedChecks, _: usize) -> Result<crate::trace::Val> {
            unreachable!()
        }
    }

    thread_local! {
        static DEEP_CHAIN_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    }

    #[test]
    fn replay_recovers_deep_chain_and_rejects_key_mismatch() {
        let storage = Storage { table: Table::Exact, ..Default::default() }.resolve().unwrap();
        let mut visited = Visited::new::<DeepChain>(&storage, Numbering::KeysAlone).unwrap();
        let mut log = Lineage::new(None).unwrap();
        visited.admit::<DeepChain>(0, &[0]).unwrap();
        log.push_root(0, 0).unwrap();
        for x in 1..=1200u64 {
            visited.admit::<DeepChain>(x, &[x]).unwrap();
            log.push(x - 1, 0).unwrap();
        }
        let path = log.path(1200).unwrap();
        let stem = replay::<DeepChain>(&path, &[], &visited, Some(&[1200])).unwrap();
        assert_eq!(stem.root, 0);
        assert_eq!(stem.root_state, vec![0]);
        assert_eq!(stem.steps.len(), 1200);
        assert_eq!(stem.end, [1200]);

        // wrong expected endpoint fails as a checker error
        let err = replay::<DeepChain>(&path, &[], &visited, Some(&[999])).err().unwrap();
        assert!(err.to_string().contains("differs from stopping state"), "{err:#}");

        // missing key in visited set fails as a checker error
        let mut partial = Visited::new::<DeepChain>(&storage, Numbering::KeysAlone).unwrap();
        partial.admit::<DeepChain>(0, &[0]).unwrap();
        let err = replay::<DeepChain>(&path, &[], &partial, None).err().unwrap();
        assert!(err.to_string().contains("absent from visited set"), "{err:#}");
    }

    #[test]
    fn temporal_counterexample_rebuild_from_lineage_is_linear() {
        use super::super::evidence::{finite_path_from_lineage, lasso_from_lineage};
        use crate::liveness::claim::Cycle;

        const N: u32 = 600;
        let storage = Storage { table: Table::Exact, ..Default::default() }.resolve().unwrap();
        let mut visited = Visited::new::<DeepChain>(&storage, Numbering::Numbered).unwrap();
        let mut log = Lineage::new(None).unwrap();
        visited.admit::<DeepChain>(0, &[0]).unwrap();
        log.push_root(0, 0).unwrap();
        for x in 1..=u64::from(N) {
            visited.admit::<DeepChain>(x, &[x]).unwrap();
            log.push(x - 1, 0).unwrap();
        }

        // finite temporal path over 0..=600: O(N) lineage resolution + O(N) edge lookup = 2*N calls
        let ids: Vec<u32> = (0..=N).collect();
        DEEP_CHAIN_CALLS.with(|c| c.set(0));
        let path = finite_path_from_lineage::<DeepChain>(&log, &visited, &ids).unwrap();
        let calls = DEEP_CHAIN_CALLS.with(std::cell::Cell::get);
        assert_eq!(path.steps.len(), N as usize);
        assert_eq!(path.steps.last().unwrap().state, vec![u64::from(N)]);
        assert_eq!(calls, 2 * N as usize, "expected linear O(N) replay, got {calls} calls");

        // lasso stem 0..=600 closing by stutter on node 600: O(N) calls (quadratic would be >180k)
        let cycle = Cycle {
            check: 0,
            nodes: (0..=N).map(|id| (id, 0)).collect(),
            close: N as usize,
            witnesses: vec![],
            followed: None,
        };
        DEEP_CHAIN_CALLS.with(|c| c.set(0));
        let lasso = lasso_from_lineage::<DeepChain>(&log, &visited, "Live", &cycle).unwrap();
        let calls = DEEP_CHAIN_CALLS.with(std::cell::Cell::get);
        assert_eq!(lasso.nodes.len(), N as usize + 1);
        assert_eq!(lasso.close_to, u64::from(N));
        assert_eq!(calls, 2 * N as usize, "expected linear O(N) lasso replay, got {calls} calls");
    }
}
