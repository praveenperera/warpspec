use std::collections::HashSet;
use std::fs::{self, OpenOptions};
use std::io::{Seek, SeekFrom, Write};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use warpspec_host::ranked::{
    Graph, ParentStream, RankedFault, RankedOutcome, SearchPlan, StreamError, Symmetry, Verdict,
};

struct Log(PathBuf);

impl Log {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        Self(std::env::temp_dir().join(format!(
            "ranked-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        )))
    }
}

impl Drop for Log {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

type State = [u64; 2];

fn state(id: u64) -> State {
    [u64::MAX, id]
}

struct Model {
    roots: Vec<u64>,
    edges: Vec<(u64, u64)>,
    rank: [i64; 10],
    canon: [u64; 10],
    bad: Vec<u64>,
    pruned: Vec<u64>,
}

fn diamond() -> Model {
    Model {
        roots: vec![1],
        edges: vec![
            (1, 2),
            (1, 3),
            (2, 4),
            (2, 5),
            (3, 4),
            (3, 5),
            (4, 6),
            (4, 7),
            (5, 7),
            (5, 6),
            (6, 8),
            (7, 8),
            (8, 9),
        ],
        rank: [-1, 0, 1, 1, 2, 2, 3, 3, 4, 5],
        canon: std::array::from_fn(|i| i as u64),
        bad: vec![],
        pruned: vec![],
    }
}

impl Graph<2> for Model {
    fn roots(&self) -> impl Iterator<Item = State> {
        self.roots.iter().copied().map(state)
    }

    fn successors(&self, parent: &State) -> impl Iterator<Item = State> {
        self.edges.iter().filter(move |(p, _)| *p == parent[1]).map(|&(_, x)| state(x))
    }

    fn rank(&self, x: &State) -> Option<i64> {
        Some(self.rank[x[1] as usize])
    }

    fn keep(&self, _: Option<&State>, x: &State) -> bool {
        !self.pruned.contains(&x[1])
    }

    fn invariant(&self, x: &State) -> bool {
        !self.bad.contains(&x[1])
    }
}

impl Symmetry<2> for Model {
    fn canonical(&self, x: &State) -> State {
        state(self.canon[x[1] as usize])
    }

    fn lift(&self, _: &State, x: &State) -> State {
        state([0, 1, 3, 2, 5, 4, 7, 6, 8, 9][x[1] as usize])
    }
}

impl Model {
    fn run(&self) -> RankedOutcome<2> {
        let plan = if self.canon == std::array::from_fn(|i| i as u64) {
            SearchPlan::Exact
        } else {
            SearchPlan::Symmetry(self)
        };
        plan.run(self, &Log::new().0)
    }

    fn reference(&self) -> RankedOutcome<2> {
        let mut seen = HashSet::new();
        let mut generated = 0;
        let mut depth = 0u32;
        let mut paths = vec![Vec::new()];
        loop {
            let mut failure = None;
            let mut next = Vec::new();
            for path in paths {
                let raw = match path.last() {
                    None => self.roots.clone(),
                    Some(p) => self.edges.iter().filter(|(a, _)| a == p).map(|&(_, b)| b).collect(),
                };
                for x in raw {
                    generated += 1;
                    let mut child = path.clone();
                    child.push(x);
                    if self.bad.contains(&x) && failure.is_none() {
                        failure = Some(child.iter().copied().map(state).collect());
                    }
                    if !self.pruned.contains(&x) && seen.insert(self.canon[x as usize]) {
                        next.push(child);
                    }
                }
            }
            if failure.is_some() || next.is_empty() {
                return RankedOutcome::Complete {
                    depth: if failure.is_none() { depth.saturating_sub(1) } else { depth },
                    verdict: failure.map_or(Verdict::Safe, Verdict::Violation),
                    generated,
                    distinct: seen.len() as u64,
                };
            }
            depth += 1;
            paths = next;
        }
    }

    fn parity(&self, generated: u64, distinct: u64, depth: u32, trace: &[u64]) {
        let outcome = self.run();
        assert_eq!(outcome, self.reference());
        assert_eq!(
            outcome,
            RankedOutcome::Complete {
                generated,
                distinct,
                depth,
                verdict: if trace.is_empty() {
                    Verdict::Safe
                } else {
                    Verdict::Violation(trace.iter().copied().map(state).collect())
                },
            }
        );
    }
}

#[test]
fn ordered_merges_counts_and_first_failure() {
    let mut g = diamond();
    g.parity(14, 9, 5, &[]);
    g.bad = vec![9];
    g.parity(14, 9, 5, &[1, 2, 4, 6, 8, 9]);
    g.roots = vec![2, 3];
    g.bad.clear();
    g.parity(13, 8, 4, &[]);
    g.roots = vec![3, 2, 3];
    g.edges.insert(0, (3, 5));
    g.bad = vec![4, 5];
    g.parity(8, 4, 1, &[3, 5]);
    g.roots.clear();
    g.parity(0, 0, 0, &[]);
}

#[test]
fn symmetry_preserves_concrete_edges() {
    let mut g = diamond();
    g.canon = [0, 1, 2, 2, 4, 4, 6, 6, 8, 9];
    g.parity(9, 6, 5, &[]);
    g.edges.retain(|e| ![(2, 4), (3, 5)].contains(e));
    g.bad.push(9);
    g.parity(8, 6, 5, &[1, 2, 5, 7, 8, 9]);
    g.edges.retain(|e| *e != (5, 7));
    assert_eq!(g.run(), RankedOutcome::Stopped(RankedFault::InvalidWitness));
}

#[test]
fn pruned_failures_include_the_raw_last_edge() {
    let mut g = diamond();
    g.bad.push(9);
    g.pruned.push(9);
    g.rank[9] = -100;
    g.parity(14, 8, 5, &[1, 2, 4, 6, 8, 9]);
    g.roots = vec![9, 1];
    g.parity(2, 1, 0, &[9]);
    g.bad.clear();
    g.parity(15, 8, 4, &[]);
}

#[test]
fn rank_faults_suppress_pending_violations() {
    use RankedFault::{MixedInitialRank, RankMismatch, RankOverflow, SymmetryRankMismatch};
    let mut g = diamond();
    g.roots.push(2);
    g.bad.push(1);
    assert_eq!(g.run(), RankedOutcome::Stopped(MixedInitialRank));
    g.roots.pop();
    g.bad = vec![2];
    g.edges.push((1, 4));
    assert_eq!(g.run(), RankedOutcome::Stopped(RankMismatch));
    g.edges.pop();
    g.canon[3] = 2;
    g.rank[3] = 2;
    assert_eq!(g.run(), RankedOutcome::Stopped(RankMismatch));
    g.rank[3] = 1;
    g.canon[3] = 1;
    assert_eq!(g.run(), RankedOutcome::Stopped(SymmetryRankMismatch));
    g.canon[1] = 2;
    assert_eq!(g.run(), RankedOutcome::Stopped(SymmetryRankMismatch));
    let mut g = diamond();
    g.rank[1] = i64::MAX;
    assert_eq!(g.run(), RankedOutcome::Stopped(RankOverflow));
    g.edges.clear();
    g.parity(1, 1, 0, &[]);
}

struct Ladder<'a> {
    log: &'a Log,
    damage: Option<StreamError>,
}

impl Graph<2> for Ladder<'_> {
    fn roots(&self) -> impl Iterator<Item = State> {
        [state(0), state(1)].into_iter()
    }

    fn successors(&self, parent: &State) -> impl Iterator<Item = State> {
        let depth = parent[1] / 2;
        if parent[1].is_multiple_of(2) {
            let bytes = 16 + (depth + 1) * 2 * 72;
            assert_eq!(fs::metadata(&self.log.0).unwrap().len(), bytes);
            if depth == 11
                && let Some(damage) = self.damage
            {
                let mut file = OpenOptions::new().write(true).open(&self.log.0).unwrap();
                if damage == StreamError::Truncated {
                    file.set_len(bytes - 1).unwrap();
                } else {
                    file.seek(SeekFrom::Start(16 + 72 * 6 + 56)).unwrap();
                    file.write_all(&[0]).unwrap();
                }
            }
        }
        [state(2 * depth + 2), state(2 * depth + 3)].into_iter()
    }

    fn invariant(&self, x: &State) -> bool {
        x[1] != 24
    }

    fn rank(&self, x: &State) -> Option<i64> {
        Some((x[1] / 2) as i64 - 7)
    }
}

#[test]
fn direct_reads_across_sealed_layers() {
    let log = Log::new();
    let graph = Ladder { log: &log, damage: None };
    let trace: Vec<_> = (0..=24).step_by(2).map(state).collect();
    assert_eq!(
        SearchPlan::Exact.run(&graph, &log.0),
        RankedOutcome::Complete {
            verdict: Verdict::Violation(trace.clone()),
            generated: 50,
            distinct: 26,
            depth: 12,
        }
    );
    let mut reader = ParentStream::<2>::open(&log.0).unwrap();
    assert_eq!(reader.len(), 26);
    let parent = reader.offset(22).unwrap();
    assert_eq!(reader.recover_path(parent).unwrap(), trace[..12]);
    assert_eq!(reader.reads(), 12);
    assert_eq!(reader.recover_path(reader.offset(24).unwrap()).unwrap(), trace);
    assert_eq!(reader.reads(), 13);
    assert_eq!(reader.recover_path(parent + 1), Err(StreamError::Offset));
    assert_eq!(reader.recover_path(u64::MAX), Err(StreamError::Offset));
    assert!(matches!(ParentStream::<1>::open(&log.0), Err(StreamError::Manifest)));
}

#[test]
fn damaged_stream_suppresses_the_answer() {
    for error in [StreamError::Truncated, StreamError::Manifest] {
        let log = Log::new();
        let graph = Ladder { log: &log, damage: Some(error) };
        assert_eq!(
            SearchPlan::Exact.run(&graph, &log.0),
            RankedOutcome::Stopped(RankedFault::ParentStream(error))
        );
    }
}

fn checksum(bytes: &[u8]) -> u64 {
    let mut crc = 0;
    for &x in bytes {
        crc ^= u64::from(x) << 56;
        for _ in 0..8 {
            let high = crc >> 63;
            crc = (crc << 1) ^ (high * 0x42f0_e1eb_a9ea_3693);
        }
    }
    crc
}

#[test]
fn record_validation_rejects_even_resealed_invalid_links() {
    let log = Log::new();
    assert_eq!(SearchPlan::Exact.run(&diamond(), &log.0), diamond().reference());
    let original = fs::read(&log.0).unwrap();
    assert_eq!(original.len(), 16 + 9 * 72 + 16);
    let leaf = 16 + 8 * 72;
    for (field, value, error) in [
        (24, leaf as u64, StreamError::Offset),
        (24, 17, StreamError::Offset),
        (16, 0, StreamError::Offset),
        (8, 1, StreamError::Offset),
        (0, (2 << 32) | 3, StreamError::Depth),
        (40, 10, StreamError::Rank),
        (56, 0, StreamError::Checksum),
    ] {
        let mut bytes = original.clone();
        let record = &mut bytes[leaf..leaf + 72];
        record[field..field + 8].copy_from_slice(&value.to_le_bytes());
        if error != StreamError::Checksum {
            let crc = checksum(&[&record[..48], &record[56..]].concat());
            record[48..56].copy_from_slice(&crc.to_le_bytes());
        }
        let end = bytes.len() - 8;
        let digest = checksum(&bytes[..end]);
        bytes[end..].copy_from_slice(&digest.to_le_bytes());
        fs::write(&log.0, bytes).unwrap();
        let mut reader = ParentStream::<2>::open(&log.0).unwrap();
        assert_eq!(reader.recover_path(leaf as u64), Err(error));
    }
    fs::write(&log.0, &original).unwrap();
    let mut reader = ParentStream::<2>::open(&log.0).unwrap();
    fs::write(&log.0, &original[..original.len() - 1]).unwrap();
    assert_eq!(reader.recover_path(leaf as u64), Err(StreamError::Truncated));
    assert!(matches!(ParentStream::<2>::open(&log.0), Err(StreamError::Truncated)));
}
