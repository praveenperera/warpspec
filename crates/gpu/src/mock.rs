//! Platform-independent mock GPU devices and unit tests covering every shared orchestration
//! path in `warpspec-gpu`: plain BFS (exact, pipelined, table/frontier growth, refill on
//! `ERR_TABLE_FULL`, restart on `ERR_FRONTIER_FULL`, `SYMMETRY` seed/orbit handling,
//! `view_init_error`), device-resident `--compact`, host-chunked `--compact`, `--spill`,
//! liveness graph recording + SCC fixpoint + lasso validation, random-walk simulation, and
//! two-pass counterexample trace reconstruction.

use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::ops::Range;
use std::path::PathBuf;
use std::time::{Duration, Instant};

use eyre::{Result, bail};
use warpspec_lir::meta::{
    Check, ChecksRefusal, Fair, InitCutoff, InitItem, LiveMeta, ModelMeta, Node, Pruned, Stop,
};
use warpspec_store::cset;
use warpspec_store::spill::{Config as SpillConfig, Faults, Misses};
use warpspec_trace::search::RecoveryCounts;
use warpspec_trace::twopass::{Emitted, Offsets};
use warpspec_trace::{Expand, States, Target};

use crate::abi::{
    ERR_DEADLOCK, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL, ERR_TABLE_FULL, F_CYCLIC, HERE,
    NEED_ACCEPT, NEED_ANY_EDGE, NEED_CELL, NEED_DISABLED, NEED_TAKEN, NONE, P_ACTIVE, P_AGAIN,
    P_CHANGED, P_CUR, P_FOUND, P_HIT, P_HIT_U, P_HIT_V, P_NODES, P_ROOT, P_START, P_WORDS,
    STOP_DONE, STOP_PAUSE, WALK_DONE, WALK_FAILED, fair_bit, flag_words, inv_key,
};
use crate::bfs::{
    BfsControl, BfsDevice, BfsStats, MAX_SLOTS, Next, PlainConfig, SymCommitResult,
    SymExpandResult, first_fit, front_at, grow_at, grown_frontier, grown_slots, growth_sizes, next,
    run_plain,
};
use crate::compact::{
    CompactDevice, DeviceCompactConfig, HostCompactOutcome, run_device_compact, run_host_compact,
};
use crate::error::{Full, Limit, LiveError, SearchError};
use crate::live::{LiveDevice, RecCtl, RunParams, Sweep, SweepArgs, Verdict, run as run_live};
use crate::sim::{SimDevice, SimOptions, StepResult, Walk, run as run_sim, walkable};
use crate::spill::{SpanExpand, SpillAdapter, SpillDevice, SpillOutcome, run_spill};
use crate::trace::{TraceCounts, TraceDevice, Tracer};
use crate::{GpuDevice, distinct_init, init_pruned_stop};

// ---------------------------------------------------------------------------
// Core in-memory GpuDevice implementation
// ---------------------------------------------------------------------------

struct MockBuf {
    words: Vec<u64>,
}

struct MockGpu {
    name: String,
    limit_words: u64,
    used_words: RefCell<u64>,
}

impl MockGpu {
    fn new(limit_words: u64) -> Self {
        Self {
            name: "mock-gpu".into(),
            limit_words,
            used_words: RefCell::new(0),
        }
    }
}

impl GpuDevice for MockGpu {
    type Buffer = MockBuf;
    type Error = SearchError;

    fn name(&self) -> String {
        self.name.clone()
    }

    fn memory_bytes(&self) -> u64 {
        self.limit_words.saturating_mul(8)
    }

    fn alloc(&self, words: u64) -> Result<MockBuf, SearchError> {
        let mut used = self.used_words.borrow_mut();
        if used.saturating_add(words) > self.limit_words {
            return Err(SearchError::Capacity(format!(
                "mock GPU out of memory allocating {words} words"
            )));
        }
        *used += words;
        Ok(MockBuf {
            words: vec![0xa5a5_a5a5_a5a5_a5a5; words as usize],
        })
    }

    fn try_alloc(&self, words: u64) -> Result<Option<MockBuf>, SearchError> {
        match self.alloc(words) {
            Ok(b) => Ok(Some(b)),
            Err(SearchError::Capacity(_)) => Ok(None),
            Err(e) => Err(e),
        }
    }

    fn zero(&self, buf: &mut MockBuf) -> Result<(), SearchError> {
        buf.words.fill(0);
        Ok(())
    }

    fn upload(&self, buf: &mut MockBuf, offset: u64, data: &[u64]) -> Result<(), SearchError> {
        let start = offset as usize;
        buf.words[start..start + data.len()].copy_from_slice(data);
        Ok(())
    }

    fn download(&self, buf: &MockBuf, offset: u64, out: &mut [u64]) -> Result<(), SearchError> {
        let start = offset as usize;
        out.copy_from_slice(&buf.words[start..start + out.len()]);
        Ok(())
    }

    fn copy(&self, dst: &mut MockBuf, src: &MockBuf, words: u64) -> Result<(), SearchError> {
        let n = words as usize;
        dst.words[..n].copy_from_slice(&src.words[..n]);
        Ok(())
    }

    fn synchronize(&self) -> Result<(), SearchError> {
        Ok(())
    }
}

pub(crate) fn base_meta(init: Vec<u64>, inv_names: Vec<&str>) -> ModelMeta {
    ModelMeta {
        dropped_checks: false,
        name: "MockModel".into(),
        words: 1,
        init_generated: init.len() as u64,
        init,
        check_deadlock: true,
        invariant_names: inv_names.into_iter().map(String::from).collect(),
        inv_eval_error: 1 << 30,
        inv_overflow: 1 << 29,
        liveness: None,
        runtime: None,
        uses_intern: false,
        invariant_failed: false,
        pruned: Pruned::None,
        init_at: Vec::new(),
        tlc_action_ids: Vec::new(),
        cursor_words: 1,
        symmetry: false,
        view: false,
        view_init_error: false,
        inv_one_code: false,
        dense_key_bits: 0,
        int_bits: 64,
    }
}

// ---------------------------------------------------------------------------
// 1. Plain BFS mock + tests
// ---------------------------------------------------------------------------

type SuccFn = fn(u64) -> Vec<u64>;
type FpFn = fn(u64) -> u64;
type InvFn = fn(u64) -> u32;

struct MockBfsModel {
    succ: SuccFn,
    fp: FpFn,
    inv: InvFn,
    deadlock: bool,
    /// Simulated memory budget in words (0 = unlimited)
    mem_words: u64,
}

struct MockBfsState {
    front: [Vec<u64>; 2],
    frontier_cap: u64,
    /// Open-addressed hash table of `slots` entries (None = empty)
    table: HashSet<u64>,
    slots: u64,
    ctl: BfsControl,
    stats: BfsStats,
    /// True after `resume(refill=true)` so the retried level appends to its partial `next`
    refilling: bool,
    /// Counts how many `grow_table` calls occurred
    used_words: u64,
    /// Staging buffers for deterministic SYMMETRY span expansion
    sym_cand: Vec<u64>,
    sym_cand_fp: Vec<u64>,
    sym_cand_key: Vec<u64>,
    sym_cand_cap: u64,
}

impl MockBfsState {
    fn words_needed(slots: u64, frontier: u64) -> u64 {
        slots + 2 * frontier
    }
}

impl BfsDevice for MockBfsModel {
    type State = RefCell<MockBfsState>;
    type InFlight = ();
    type Error = SearchError;

    fn device_name(&self) -> String {
        "mock-bfs".into()
    }

    fn is_capacity_error(err: &SearchError) -> bool {
        matches!(err, SearchError::Capacity(_))
    }

    fn stopped_error(msg: String) -> SearchError {
        SearchError::Stopped(msg)
    }

    fn init_state(
        &self,
        slots: u64,
        frontier: u64,
        meta: &ModelMeta,
    ) -> Result<Self::State, SearchError> {
        let need = MockBfsState::words_needed(slots, frontier);
        if self.mem_words > 0 && need > self.mem_words {
            return Err(SearchError::Capacity("out of mock VRAM".into()));
        }
        let pruned = init_pruned_stop(meta)?;
        Ok(RefCell::new(MockBfsState {
            front: [meta.init.clone(), Vec::new()],
            frontier_cap: frontier,
            table: HashSet::new(),
            slots,
            ctl: BfsControl::default(),
            stats: BfsStats {
                err: pruned.err,
                inv: pruned.inv,
                ..BfsStats::default()
            },
            refilling: false,
            used_words: need,
            sym_cand: Vec::new(),
            sym_cand_fp: Vec::new(),
            sym_cand_key: Vec::new(),
            sym_cand_cap: frontier.max(crate::bfs::MIN_SYM_CANDS),
        }))
    }

    fn submit_batch(
        &self,
        state: &Self::State,
        first_level: u64,
        count: u64,
        n_init: u64,
        ordered: bool,
        grow_at: u64,
        front_at: u64,
    ) -> Result<(), SearchError> {
        let mut st = state.borrow_mut();
        for level in first_level..first_level + count {
            if st.ctl.stopped != 0 {
                break;
            }
            let cur_idx = (level % 2) as usize;
            let next_idx = ((level + 1) % 2) as usize;
            let cur_states: Vec<u64> = if level == 0 {
                st.front[0][..n_init as usize].to_vec()
            } else {
                st.front[cur_idx][..st.ctl.n as usize].to_vec()
            };
            st.ctl.snap_gen_all = st.stats.gen_all;
            st.ctl.snap_gen_in = st.stats.gen_in;
            if level > 0 && st.ctl.n == 0 {
                st.ctl.stopped = STOP_DONE;
                break;
            }
            // On refill of a level, `next` keeps states already added before the table filled.
            let mut next_buf = if st.refilling {
                st.refilling = false;
                std::mem::take(&mut st.front[next_idx])
            } else {
                Vec::new()
            };

            let add_state = |s: u64, st: &mut MockBfsState, next_buf: &mut Vec<u64>| {
                if st.stats.err & ERR_TABLE_FULL != 0 {
                    return;
                }
                let fp = (self.fp)(s);
                if st.table.contains(&fp) {
                    return;
                }
                if (st.table.len() as u64) >= st.slots {
                    st.stats.err |= ERR_TABLE_FULL;
                    return;
                }
                st.table.insert(fp);
                st.stats.added += 1;
                let code = (self.inv)(s);
                if code != 0 {
                    st.stats.err |= ERR_INVARIANT;
                    st.stats.inv = if st.stats.inv == 0 {
                        code
                    } else {
                        st.stats.inv.min(code)
                    };
                }
                if (next_buf.len() as u64) >= st.frontier_cap {
                    st.stats.err |= ERR_FRONTIER_FULL;
                } else {
                    next_buf.push(s);
                }
            };

            if level == 0 {
                if ordered {
                    for s in cur_states {
                        add_state(s, &mut st, &mut next_buf);
                    }
                } else {
                    // Simulate worst-case parallel GPU warp races when seeding is unordered.
                    for s in cur_states.into_iter().rev() {
                        add_state(s, &mut st, &mut next_buf);
                    }
                }
            } else {
                for s in cur_states {
                    let succs = (self.succ)(s);
                    if succs.is_empty() && self.deadlock {
                        st.stats.err |= ERR_DEADLOCK;
                    }
                    st.stats.gen_all += succs.len() as u64;
                    st.stats.gen_in += succs.len() as u64;
                    for t in succs {
                        add_state(t, &mut st, &mut next_buf);
                    }
                }
            }

            let next_len = next_buf.len() as u64;
            st.front[next_idx] = next_buf;
            if st.stats.err != 0 {
                st.ctl.stopped = STOP_DONE;
                break;
            }
            if next_len == 0 {
                st.ctl.n = 0;
                st.ctl.stopped = STOP_DONE;
                break;
            }
            st.ctl.depth = level + 1;
            st.ctl.widest = st.ctl.widest.max(next_len);
            st.ctl.n = next_len;
            if st.stats.added >= grow_at || next_len >= front_at {
                st.ctl.stopped = STOP_PAUSE;
                break;
            }
        }
        Ok(())
    }

    fn wait_batch(&self, _inflight: ()) -> Result<f64, SearchError> {
        Ok(0.001)
    }

    fn poll_stopped(&self, state: &Self::State) -> Result<bool, SearchError> {
        Ok(state.borrow().ctl.stopped != 0)
    }

    fn read_control(&self, state: &Self::State) -> Result<BfsControl, SearchError> {
        Ok(state.borrow().ctl)
    }

    fn read_stats(&self, state: &Self::State) -> Result<BfsStats, SearchError> {
        Ok(state.borrow().stats)
    }

    fn grow_table(
        &self,
        state: &mut Self::State,
        to: u64,
        added: u64,
    ) -> Result<Option<(u64, f64)>, SearchError> {
        let mut st = state.borrow_mut();
        let cur_slots = st.slots;
        let fit = first_fit(growth_sizes(cur_slots, to), |s| {
            let peak = st.used_words + s;
            if self.mem_words > 0 && peak > self.mem_words {
                Ok::<_, SearchError>(None)
            } else {
                Ok(Some(s))
            }
        })?;
        let Some((new_slots, _)) = fit else {
            return Ok(None);
        };
        assert_eq!(st.table.len() as u64, added);
        st.used_words = st.used_words - st.slots + new_slots;
        st.slots = new_slots;
        Ok(Some((new_slots, 0.001)))
    }

    fn grow_frontier(
        &self,
        state: &mut Self::State,
        to: u64,
        _cur: usize,
        _n: u64,
    ) -> Result<Option<u64>, SearchError> {
        let mut st = state.borrow_mut();
        let cur_f = st.frontier_cap;
        let fit = first_fit(growth_sizes(cur_f, to), |f| {
            let peak = st.used_words - cur_f + 2 * f;
            if self.mem_words > 0 && peak > self.mem_words {
                Ok::<_, SearchError>(None)
            } else {
                Ok(Some(f))
            }
        })?;
        let Some((new_f, _)) = fit else {
            return Ok(None);
        };
        st.used_words = st.used_words - 2 * cur_f + 2 * new_f;
        st.frontier_cap = new_f;
        st.sym_cand_cap = new_f.max(crate::bfs::MIN_SYM_CANDS);
        Ok(Some(new_f))
    }

    fn resume(
        &self,
        state: &mut Self::State,
        ctl: &BfsControl,
        refill: bool,
    ) -> Result<(), SearchError> {
        let mut st = state.borrow_mut();
        if refill {
            st.stats.gen_all = ctl.snap_gen_all;
            st.stats.gen_in = ctl.snap_gen_in;
            st.stats.err &= !ERR_TABLE_FULL;
            st.refilling = true;
        }
        st.ctl.stopped = 0;
        Ok(())
    }

    fn eval_init(&self, init: &[u64]) -> Result<(Vec<u64>, Vec<u32>), SearchError> {
        Ok((
            init.iter().map(|&s| (self.fp)(s)).collect(),
            init.iter().map(|&s| (self.inv)(s)).collect(),
        ))
    }

    fn sym_cand_cap(&self, state: &Self::State) -> u64 {
        state.borrow().sym_cand_cap
    }

    fn sym_expand_span(
        &self,
        state: &mut Self::State,
        cur: usize,
        offset: u64,
        n: u64,
    ) -> Result<SymExpandResult, SearchError> {
        let mut st = state.borrow_mut();
        st.sym_cand.clear();
        st.sym_cand_fp.clear();
        st.sym_cand_key.clear();
        let cap = st.sym_cand_cap;
        let parents: Vec<u64> = st.front[cur][offset as usize..(offset + n) as usize].to_vec();
        let mut res = SymExpandResult::default();
        // Deliberately expand parents in REVERSE order to simulate worst-case GPU warp races!
        for local_i in (0..parents.len()).rev() {
            let s = parents[local_i];
            let succs = (self.succ)(s);
            if succs.is_empty() && self.deadlock {
                res.err |= ERR_DEADLOCK;
            }
            res.gen_all += succs.len() as u64;
            res.gen_in += succs.len() as u64;
            let mut ord = 0u32;
            for t in succs {
                let fp = (self.fp)(t);
                if st.table.contains(&fp) {
                    continue;
                }
                let my_ord = ord;
                ord = ord.saturating_add(1);
                res.n_cand += 1;
                if (st.sym_cand.len() as u64) < cap {
                    st.sym_cand.push(t);
                    st.sym_cand_fp.push(fp);
                    st.sym_cand_key
                        .push(crate::symmetry::pack_key(local_i as u32, my_ord));
                } else {
                    res.err |= ERR_FRONTIER_FULL;
                }
            }
        }
        Ok(res)
    }

    fn sym_read_candidates(
        &self,
        state: &Self::State,
        n_cand: u64,
    ) -> Result<(Vec<u64>, Vec<u64>), SearchError> {
        let st = state.borrow();
        let n = n_cand as usize;
        Ok((st.sym_cand_fp[..n].to_vec(), st.sym_cand_key[..n].to_vec()))
    }

    fn sym_commit_winners(
        &self,
        state: &mut Self::State,
        next: usize,
        base_out: u64,
        winners: &[u32],
    ) -> Result<SymCommitResult, SearchError> {
        let mut st = state.borrow_mut();
        let cap = st.frontier_cap;
        let need_len = ((base_out + winners.len() as u64).min(cap)) as usize;
        if base_out == 0 {
            st.front[next].clear();
        }
        if st.front[next].len() < need_len {
            st.front[next].resize(need_len, 0);
        }
        let mut res = SymCommitResult::default();
        for (tid, &src) in winners.iter().enumerate() {
            let s = st.sym_cand[src as usize];
            let fp = st.sym_cand_fp[src as usize];
            if st.table.contains(&fp) {
                continue;
            }
            if (st.table.len() as u64) >= st.slots {
                res.err |= ERR_TABLE_FULL;
                continue;
            }
            st.table.insert(fp);
            res.added += 1;
            let c = (self.inv)(s);
            if c != 0 {
                res.err |= ERR_INVARIANT;
                res.inv = if res.inv == 0 { c } else { res.inv.min(c) };
            }
            let dst = base_out + tid as u64;
            if dst < cap {
                st.front[next][dst as usize] = s;
            } else {
                res.err |= ERR_FRONTIER_FULL;
            }
        }
        Ok(res)
    }
}

#[test]
fn core_mock_gpu_device_alloc_upload_download_copy_and_oom() {
    let gpu = MockGpu::new(16);
    let mut a = gpu.alloc(8).unwrap();
    let mut b = gpu.alloc(8).unwrap();
    assert!(gpu.try_alloc(1).unwrap().is_none());
    assert!(matches!(gpu.alloc(1), Err(SearchError::Capacity(_))));
    gpu.zero(&mut a).unwrap();
    gpu.upload(&mut a, 2, &[10, 20, 30]).unwrap();
    gpu.copy(&mut b, &a, 8).unwrap();
    let mut out = [0u64; 5];
    gpu.download(&b, 1, &mut out).unwrap();
    assert_eq!(out, [0, 10, 20, 30, 0]);
    gpu.synchronize().unwrap();
}

#[test]
fn plain_bfs_exact_and_pipelined_match_counts() {
    // Chain 0 -> 1 -> ... -> 20 with branching to 100+x
    let dev = MockBfsModel {
        succ: |s| {
            if s < 20 {
                vec![s + 1, 100 + s]
            } else {
                vec![s]
            }
        },
        fp: |s| s.wrapping_mul(0x9e37_79b9_7f4a_7c15),
        inv: |_| 0,
        deadlock: true,
        mem_words: 0,
    };
    let meta = base_meta(vec![0], vec![]);
    for (max_in_flight, log2_grows) in [(1, false), (2, true)] {
        let cfg = PlainConfig {
            slots: 16,
            max_slots: 256,
            frontier: 8,
            max_frontier: 64,
            batch: 4,
            grow_load: 0.5,
            fourfold_below: 1 << 26,
            max_in_flight,
            progress_every: Duration::ZERO,
            levels: false,
            progress: None,
            log2_grows,
            log_post_level: max_in_flight > 1,
        };
        let out = run_plain(&dev, &meta, &cfg, Instant::now()).unwrap();
        assert_eq!(out.stop, None);
        // 0..=20 (21 states) + 100..=119 (20 states) = 41 distinct states
        assert_eq!(out.totals.distinct, 41);
        assert_eq!(out.totals.init, 1);
        assert_eq!(out.totals.depth, 21);
        assert!(!out.table_grows.is_empty());
    }
}

#[test]
fn plain_bfs_table_full_refill_and_fixed_stop() {
    let dev = MockBfsModel {
        succ: |s| if s < 30 { vec![s + 1] } else { vec![s] },
        fp: |s| s + 1,
        inv: |_| 0,
        deadlock: true,
        mem_words: 0,
    };
    let meta = base_meta(vec![0], vec![]);

    // Fixed tiny table stops with ERR_TABLE_FULL
    let fixed = PlainConfig {
        slots: 8,
        max_slots: 8,
        frontier: 16,
        max_frontier: 16,
        batch: 4,
        grow_load: 2.0,
        fourfold_below: 1 << 26,
        max_in_flight: 1,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: false,
        log_post_level: false,
    };
    let out = run_plain(&dev, &meta, &fixed, Instant::now()).unwrap();
    let stop = out.stop.expect("fixed table stops on ERR_TABLE_FULL");
    assert_ne!(stop.err & ERR_TABLE_FULL, 0);

    // Growable table with proactive growth disabled (grow_load=2.0) refills on ERR_TABLE_FULL
    let refill = PlainConfig {
        max_slots: 128,
        ..fixed
    };
    let out = run_plain(&dev, &meta, &refill, Instant::now()).unwrap();
    assert_eq!(out.stop, None);
    assert_eq!(out.totals.distinct, 31);
    assert!(
        out.table_grows.iter().all(|g| g[3] == true),
        "every growth should be a forced refill: {:?}",
        out.table_grows
    );
}

#[test]
fn plain_bfs_frontier_overflow_restarts_with_larger_frontier() {
    // State 0 fans out to 20 states in level 1. With frontier=8, front_at(8, 64)=2,
    // so level 0 (n=1 < 2) does not pause, and level 1 overflows 8 -> restarts at 32!
    let dev = MockBfsModel {
        succ: |s| if s == 0 { (1..=20).collect() } else { vec![s] },
        fp: |s| s + 1,
        inv: |_| 0,
        deadlock: true,
        mem_words: 0,
    };
    let meta = base_meta(vec![0], vec![]);
    let cfg = PlainConfig {
        slots: 64,
        max_slots: 64,
        frontier: 8,
        max_frontier: 64,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        max_in_flight: 1,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: false,
        log_post_level: false,
    };
    let out = run_plain(&dev, &meta, &cfg, Instant::now()).unwrap();
    assert_eq!(out.stop, None);
    assert_eq!(out.totals.distinct, 21);
    assert_eq!(out.frontier_restarts.len(), 1);
    assert_eq!(out.frontier_restarts[0][1], 32);
    assert_eq!(out.frontier, 64);

    // With frontier=4, front_at(4, 64)=1, so level 0 proactively grows the frontier in place.
    let proactive = PlainConfig { frontier: 4, ..cfg };
    let out2 = run_plain(&dev, &meta, &proactive, Instant::now()).unwrap();
    assert_eq!(out2.stop, None);
    assert_eq!(out2.totals.distinct, 21);
    assert!(!out2.frontier_grows.is_empty());
}

#[test]
fn plain_bfs_symmetry_dedups_init_and_respects_first_representative() {
    // Under SYMMETRY, states 0 and 1 share orbit fingerprint (s >> 1 == 0).
    // State 0 passes Inv, state 1 would fail Inv (code 1), so ordered seeding keeps state 0
    // and never checks state 1, yielding init_distinct == 1 and no violation!
    let dev = MockBfsModel {
        succ: |s| vec![s],
        fp: |s| (s >> 1) + 1,
        inv: |s| if s & 1 == 1 { 1 } else { 0 },
        deadlock: true,
        mem_words: 0,
    };
    let mut meta = base_meta(vec![0, 1, 2, 3], vec!["Inv"]);
    meta.symmetry = true;
    let cfg = PlainConfig {
        slots: 16,
        max_slots: 64,
        frontier: 8,
        max_frontier: 64,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        max_in_flight: 1,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: false,
        log_post_level: false,
    };
    let out = run_plain(&dev, &meta, &cfg, Instant::now()).unwrap();
    assert_eq!(out.stop, None);
    assert_eq!(out.totals.init, 2);
    assert_eq!(out.totals.distinct, 2);
}

#[test]
fn plain_bfs_view_dup_init_selects_earliest_init_state() {
    // State encoding: (x << 4) | h, with VIEW = x so fp = (s >> 4) + 1.
    // Init has x = 0, h in 0..8 (all sharing VIEW = 0).
    // Only h = 0 reaches x = 2; h = 1..7 stop at x = 1.
    let succ = |s: u64| {
        let x = s >> 4;
        let h = s & 0xf;
        if h == 0 {
            if x < 2 {
                vec![((x + 1) << 4) | h]
            } else {
                vec![]
            }
        } else if x < 1 {
            vec![((x + 1) << 4) | h]
        } else {
            vec![]
        }
    };
    let fp = |s: u64| (s >> 4) + 1;
    let init: Vec<u64> = (0..8).collect();
    let cfg = PlainConfig {
        slots: 16,
        max_slots: 64,
        frontier: 16,
        max_frontier: 64,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        max_in_flight: 1,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: false,
        log_post_level: false,
    };

    // Case A: Inv == x < 2. Init state 0 (0, 0) wins VIEW=0 and reaches (2, 0), violating Inv;
    // Init states 1..7 stop at x = 1 and would NOT violate Inv.
    let dev_a = MockBfsModel {
        succ,
        fp,
        inv: |s| if (s >> 4) >= 2 { 1 } else { 0 },
        deadlock: false,
        mem_words: 0,
    };
    let mut meta_a = base_meta(init.clone(), vec!["Inv"]);
    meta_a.check_deadlock = false;
    meta_a.view = true;
    let out_a = run_plain(&dev_a, &meta_a, &cfg, Instant::now()).unwrap();
    assert_eq!(out_a.stop, Some(Stop::new(ERR_INVARIANT, 1)));
    assert_eq!(out_a.totals.init, 1);
    assert_eq!(out_a.totals.distinct, 3);
    assert_eq!(out_a.totals.gen_all, 10);

    // Case B: Inv == h = 0. Init state 0 (0, 0) wins VIEW=0 and passes; Init states 1..7 fail.
    let dev_b = MockBfsModel {
        succ,
        fp,
        inv: |s| if (s & 0xf) != 0 { 1 } else { 0 },
        deadlock: false,
        mem_words: 0,
    };
    let out_b = run_plain(&dev_b, &meta_a, &cfg, Instant::now()).unwrap();
    assert_eq!(out_b.stop, None);
    assert_eq!(out_b.totals.init, 1);
    assert_eq!(out_b.totals.distinct, 3);
    assert_eq!(out_b.totals.gen_all, 10);
    assert_eq!(out_b.totals.depth, 3);

    // Depth-0 Init fail: Inv == h != 0. Init state 0 (0, 0) wins and fails at depth 0;
    // Init states 1..7 would pass.
    let dev_fail0 = MockBfsModel {
        succ: |s| vec![s],
        fp,
        inv: |s| if (s & 0xf) == 0 { 1 } else { 0 },
        deadlock: false,
        mem_words: 0,
    };
    let out_fail0 = run_plain(&dev_fail0, &meta_a, &cfg, Instant::now()).unwrap();
    assert_eq!(
        out_fail0.stop,
        Some(Stop::in_init(
            ERR_INVARIANT,
            1,
            InitCutoff {
                generated: 1,
                distinct: 1,
            },
        ))
    );
    assert_eq!(out_fail0.totals.distinct, 1);
    assert_eq!(out_fail0.totals.depth, 0);
    assert_eq!(out_fail0.totals.init, 0);
}

#[test]
fn plain_bfs_view_asym_selects_earliest_parent_and_succ_ord() {
    // State encoding: (x << 8) | (y << 4) | h, with VIEW = <<x, y>> so fp = (s >> 4) + 1.
    // Level 0: (0, 0, 0).
    // Level 1: (1, y, 0) for y in 0..8.
    // Level 2: each (1, y, 0) emits (2, 0, y) then (2, 0, y + 8) — all 16 collide on <<2, 0>>.
    // Level 3: (2, 0, 0) -> (3, 0, 0); (2, 0, 1..15) stutter.
    let succ = |s: u64| {
        let x = (s >> 8) & 0xf;
        let y = (s >> 4) & 0xf;
        let h = s & 0xf;
        match x {
            0 => (0..8).map(|ny| (1 << 8) | (ny << 4)).collect(),
            1 => vec![(2 << 8) | y, (2 << 8) | (y + 8)],
            2 if h == 0 => vec![3 << 8],
            2 => vec![s],
            _ => vec![],
        }
    };
    let fp = |s: u64| (s >> 4) + 1;
    let mut meta = base_meta(vec![0], vec!["Inv"]);
    meta.check_deadlock = false;
    meta.view = true;
    let cfg = PlainConfig {
        slots: 32,
        max_slots: 128,
        frontier: 16,
        max_frontier: 64,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        max_in_flight: 1,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: false,
        log_post_level: false,
    };

    // Case A: Inv == x < 3. Earliest winner (parent=0, succ_ord=0) -> (2,0,0) advances to
    // (3,0,0) and violates Inv; all 15 later candidates would stutter and never violate.
    let dev_a = MockBfsModel {
        succ,
        fp,
        inv: |s| if ((s >> 8) & 0xf) >= 3 { 1 } else { 0 },
        deadlock: false,
        mem_words: 0,
    };
    let out_a = run_plain(&dev_a, &meta, &cfg, Instant::now()).unwrap();
    assert_eq!(out_a.stop, Some(Stop::new(ERR_INVARIANT, 1)));
    assert_eq!(out_a.totals.distinct, 11);
    assert_eq!(out_a.totals.gen_all, 26);

    // Case B: Inv == h = 0. Earliest winner (2,0,0) passes; all 15 later candidates fail Inv.
    let dev_b = MockBfsModel {
        succ,
        fp,
        inv: |s| if (s & 0xf) != 0 { 1 } else { 0 },
        deadlock: false,
        mem_words: 0,
    };
    let out_b = run_plain(&dev_b, &meta, &cfg, Instant::now()).unwrap();
    assert_eq!(out_b.stop, None);
    assert_eq!(out_b.totals.distinct, 11);
    assert_eq!(out_b.totals.gen_all, 26);
    assert_eq!(out_b.totals.depth, 4);
}

#[test]
fn plain_bfs_view_refuses_lowered_liveness() {
    let dev = MockBfsModel {
        succ: |s| vec![s],
        fp: |s| s + 1,
        inv: |_| 0,
        deadlock: false,
        mem_words: 0,
    };
    let mut meta = base_meta(vec![0], vec![]);
    meta.view = true;
    meta.liveness = Some(warpspec_lir::meta::Liveness::Lowered(
        warpspec_lir::meta::LiveMeta {
            state_atoms: 0,
            step_atoms: 0,
            atom_names: Vec::new(),
            fair: Vec::new(),
            init: Vec::new(),
            action: Vec::new(),
            checks: Vec::new(),
            solutions: Vec::new(),
            tableau_atoms: Vec::new(),
            safety_sinks: Vec::new(),
        },
    ));
    let cfg = PlainConfig {
        slots: 16,
        max_slots: 16,
        frontier: 16,
        max_frontier: 16,
        batch: 1,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        max_in_flight: 1,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: false,
        log_post_level: false,
    };
    let err = run_plain(&dev, &meta, &cfg, Instant::now()).unwrap_err();
    match err {
        SearchError::Checks(refusal) => assert_eq!(
            refusal,
            warpspec_lir::meta::ChecksRefusal::MissingLiveness(
                "the GPU liveness pass does not support PROPERTIES under VIEW".into()
            )
        ),
        other => panic!("expected MissingLiveness refusal, got {other:?}"),
    }
}

#[test]
fn plain_bfs_view_init_error_stops_after_init_even_with_growth_trigger() {
    // Next would fail Inv at depth 1, which view_init_error must never reach.
    let dev = MockBfsModel {
        succ: |_| vec![99],
        fp: |s| s + 1,
        inv: |s| if s == 99 { 1 } else { 0 },
        deadlock: true,
        mem_words: 0,
    };
    let mut meta = base_meta(vec![0, 1, 2, 3], vec!["Inv"]);
    meta.view = true;
    meta.view_init_error = true;
    let cfg = PlainConfig {
        slots: 8,
        max_slots: 32,
        frontier: 8,
        max_frontier: 32,
        batch: 4,
        grow_load: 0.25, // triggers pause after 2 states (Init has 4)
        fourfold_below: 1 << 26,
        max_in_flight: 2,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: true,
        log_post_level: true,
    };
    let out = run_plain(&dev, &meta, &cfg, Instant::now()).unwrap();
    let cut = InitCutoff {
        generated: 4,
        distinct: 4,
    };
    assert_eq!(out.stop, Some(Stop::init_view(cut)));
    assert_eq!(out.totals.distinct, 4);
}

#[test]
fn an_impossible_frontier_is_a_capacity_every_engine_lacks() {
    use crate::bfs::check_frontier;
    let refused = |sizes, limit| match check_frontier("Test", sizes, limit) {
        Err(SearchError::Capacity(why)) => why,
        other => panic!("{sizes:?}: {other:?}"),
    };
    assert_eq!(
        refused((0, 8), None),
        "the Test frontier holds at least 1 state, so it cannot start at 0 and grow to 8"
    );
    assert_eq!(
        refused((4, 32), Some(16)),
        "the Test frontier holds 1 to 16 states, so it cannot start at 4 and grow to 32"
    );
    refused((8, 4), None);
    refused((0, 0), Some(16));
    for (sizes, limit) in [((1, 1), None), ((4, 16), Some(16)), ((1, u64::MAX), None)] {
        assert!(check_frontier("Test", sizes, limit).is_ok(), "{sizes:?}");
    }
}

#[test]
fn bfs_growth_helpers_and_decision_table() {
    assert_eq!(grown_slots(1 << 22, MAX_SLOTS), 1 << 24);
    assert_eq!(grown_slots(1 << 26, MAX_SLOTS), 1 << 27);
    assert_eq!(grow_at(1 << 22, 1 << 22), u64::MAX);
    assert_eq!(front_at(1 << 20, 1 << 30), 1 << 18);
    assert_eq!(grown_frontier(1 << 20, 1 << 30), 1 << 22);
    assert_eq!(
        growth_sizes(1 << 22, 1 << 24).collect::<Vec<_>>(),
        [1 << 24, 1 << 23]
    );
    let c = BfsControl {
        n: 1 << 18,
        stopped: STOP_PAUSE,
        ..Default::default()
    };
    let st = BfsStats {
        added: 1 << 21,
        ..Default::default()
    };
    assert_eq!(
        next(&c, &st, (1 << 22, MAX_SLOTS), (1 << 20, 1 << 30), 1 << 21),
        Next::Grow {
            table: true,
            frontier: true,
        }
    );
    let full = BfsStats {
        err: ERR_TABLE_FULL,
        ..Default::default()
    };
    assert_eq!(
        next(
            &BfsControl {
                stopped: STOP_DONE,
                ..Default::default()
            },
            &full,
            (1 << 22, MAX_SLOTS),
            (1 << 20, 1 << 30),
            1 << 21,
        ),
        Next::Refill
    );
}

#[test]
fn plain_bfs_restarts_and_refills_when_table_and_frontier_overflow_beside_deadlock() {
    // Level 0: state 0 -> level 1: states 1 and 2.
    // Level 2: state 1 emits 10..=29 (overflowing initial slots=16 and frontier=8) plus state 99
    // which breaks Inv (skipped when ERR_TABLE_FULL triggers); state 2 deadlocks.
    let dev = MockBfsModel {
        succ: |s| match s {
            0 => vec![1, 2],
            1 => (10..=29).chain(std::iter::once(99)).collect(),
            2 => vec![],
            _ => vec![s],
        },
        fp: |s| s + 1,
        inv: |s| if s == 99 { 1 } else { 0 },
        deadlock: true,
        mem_words: 0,
    };
    let meta = base_meta(vec![0], vec!["Inv"]);

    // With frontier=12, front_at(12, 64)=3 > 2, so level 1 (n=2) does not proactively grow the
    // frontier and level 2 overflows BOTH slots=16 and frontier=12 beside ERR_DEADLOCK.
    let growing = PlainConfig {
        slots: 16,
        max_slots: 128,
        frontier: 12,
        max_frontier: 64,
        batch: 4,
        grow_load: 2.0,
        fourfold_below: 1 << 26,
        max_in_flight: 1,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: false,
        log_post_level: false,
    };
    let out = run_plain(&dev, &meta, &growing, Instant::now()).unwrap();
    let stop = out
        .stop
        .expect("stops once level 2 finishes with complete checks");
    assert_eq!(stop.err & ERR_TABLE_FULL, 0, "{stop:?}");
    assert_ne!(stop.err & ERR_DEADLOCK, 0, "{stop:?}");
    assert_ne!(stop.err & ERR_INVARIANT, 0, "{stop:?}");
    assert_eq!(stop.inv, 1);
    assert!(!out.frontier_restarts.is_empty());
    assert!(!out.table_grows.is_empty());

    // With fixed sizes, the stop retains both capacity bits beside ERR_DEADLOCK so the CLI
    // knows invariant checks were skipped.
    let fixed = PlainConfig {
        max_slots: 16,
        max_frontier: 12,
        ..growing
    };
    let out = run_plain(&dev, &meta, &fixed, Instant::now()).unwrap();
    let stop = out.stop.expect("fixed search stops");
    assert_ne!(stop.err & ERR_TABLE_FULL, 0, "{stop:?}");
    assert_ne!(stop.err & ERR_FRONTIER_FULL, 0, "{stop:?}");
    assert_ne!(stop.err & ERR_DEADLOCK, 0, "{stop:?}");
}

// ---------------------------------------------------------------------------
// 2. Device-resident --compact mock + tests
// ---------------------------------------------------------------------------

struct MockDeviceCompact {
    succ: SuccFn,
    fp: FpFn,
    inv: InvFn,
    set_cap: usize,
    table_cap: usize,
    cands_cap: usize,
    set: HashSet<u64>,
    table: HashSet<u64>,
    cur: Vec<u64>,
    cand: Vec<u64>,
    cand_fp: Vec<u64>,
    cand_key: Vec<u64>,
    next: Vec<u64>,
    n_cand: u64,
    stats: [u64; 5],
    fstats: [u64; 4],
    checked_calls: usize,
}

impl MockDeviceCompact {
    fn new(
        succ: SuccFn,
        fp: FpFn,
        inv: InvFn,
        set_cap: usize,
        table_cap: usize,
        cands_cap: usize,
    ) -> Self {
        Self {
            succ,
            fp,
            inv,
            set_cap,
            table_cap,
            cands_cap,
            set: HashSet::new(),
            table: HashSet::new(),
            cur: Vec::new(),
            cand: Vec::new(),
            cand_fp: Vec::new(),
            cand_key: Vec::new(),
            next: Vec::new(),
            n_cand: 0,
            stats: [0; 5],
            fstats: [0; 4],
            checked_calls: 0,
        }
    }
}

impl CompactDevice for MockDeviceCompact {
    type Error = SearchError;

    fn device_name(&self) -> String {
        "mock-compact".into()
    }

    fn stopped_error(msg: String) -> SearchError {
        SearchError::Stopped(msg)
    }

    fn seed_init(&mut self, meta: &ModelMeta) -> Result<(), SearchError> {
        self.cur = meta.init.clone();
        let p = crate::init_pruned_stats(meta)?;
        self.stats[3] = p[0];
        self.stats[4] = p[1];
        Ok(())
    }

    fn expand(&mut self, seed: bool, n: u64) -> Result<(), SearchError> {
        self.cand.clear();
        self.n_cand = 0;
        let inputs: Vec<u64> = self.cur[..n as usize].to_vec();
        let emit = |s: u64, me: &mut Self| {
            let fp = (me.fp)(s);
            if me.table.contains(&fp) {
                return;
            }
            if me.table.len() >= me.table_cap {
                me.stats[3] |= ERR_TABLE_FULL;
                return;
            }
            me.table.insert(fp);
            me.n_cand += 1;
            if me.cand.len() < me.cands_cap {
                me.cand.push(s);
            } else {
                me.stats[3] |= ERR_FRONTIER_FULL;
            }
        };
        if seed {
            for s in inputs {
                emit(s, self);
            }
        } else {
            for s in inputs {
                let succs = (self.succ)(s);
                if succs.is_empty() {
                    self.stats[3] |= ERR_DEADLOCK;
                }
                self.stats[0] += succs.len() as u64;
                self.stats[1] += succs.len() as u64;
                for t in succs {
                    emit(t, self);
                }
            }
        }
        Ok(())
    }

    fn read_expand_header(&self) -> Result<(u64, u64), SearchError> {
        Ok((self.n_cand, self.stats[3]))
    }

    fn zero_next_len(&mut self) -> Result<(), SearchError> {
        self.next.clear();
        Ok(())
    }

    fn filter(&mut self, n_cand: u64) -> Result<u64, SearchError> {
        for &s in &self.cand[..n_cand as usize] {
            if !self.set.contains(&(self.fp)(s)) {
                self.next.push(s);
                self.fstats[2] += 1;
            }
        }
        Ok(self.next.len() as u64)
    }

    fn check(&mut self, n_next: u64) -> Result<(), SearchError> {
        if n_next == 0 {
            return Ok(());
        }
        self.checked_calls += 1;
        for &s in &self.next[..n_next as usize] {
            let c = (self.inv)(s);
            if c != 0 {
                self.stats[3] |= ERR_INVARIANT;
                let k = u64::from(inv_key(c));
                self.stats[4] = self.stats[4].max(k);
            }
        }
        Ok(())
    }

    fn read_stats_pair(&self) -> Result<([u64; 5], [u64; 4]), SearchError> {
        Ok((self.stats, self.fstats))
    }

    fn vinsert(&mut self, n_next: u64) -> Result<[u64; 4], SearchError> {
        let mut lost = 0u64;
        for &s in &self.next[..n_next as usize] {
            let fp = (self.fp)(s);
            if self.set.len() < self.set_cap {
                self.set.insert(fp);
            } else {
                lost += 1;
            }
        }
        if lost > 0 {
            self.fstats[0] += lost;
            self.fstats[3] |= ERR_SET_FULL;
        }
        Ok(self.fstats)
    }

    fn zero_table(&mut self) -> Result<(), SearchError> {
        self.table.clear();
        Ok(())
    }

    fn synchronize(&self) -> Result<(), SearchError> {
        Ok(())
    }

    fn swap_frontiers(&mut self) -> Result<(), SearchError> {
        std::mem::swap(&mut self.cur, &mut self.next);
        self.n_cand = 0;
        Ok(())
    }

    fn eval_init(&self, init: &[u64]) -> Result<(Vec<u64>, Vec<u32>), SearchError> {
        Ok((
            init.iter().map(|&s| (self.fp)(s)).collect(),
            init.iter().map(|&s| (self.inv)(s)).collect(),
        ))
    }

    fn sym_seed_to_next(&mut self, n_cand: u64) -> Result<(), SearchError> {
        self.next = self.cand[..n_cand as usize].to_vec();
        Ok(())
    }

    fn sym_expand(&mut self, n: u64) -> Result<(), SearchError> {
        self.cand.clear();
        self.cand_fp.clear();
        self.cand_key.clear();
        self.n_cand = 0;
        let inputs: Vec<u64> = self.cur[..n as usize].to_vec();
        // Deliberately expand in REVERSE parent order to simulate GPU warp races.
        for parent_i in (0..inputs.len()).rev() {
            let s = inputs[parent_i];
            let succs = (self.succ)(s);
            if succs.is_empty() {
                self.stats[3] |= ERR_DEADLOCK;
            }
            self.stats[0] += succs.len() as u64;
            self.stats[1] += succs.len() as u64;
            let mut ord = 0u32;
            for t in succs {
                let fp = (self.fp)(t);
                if self.set.contains(&fp) {
                    continue;
                }
                let my_ord = ord;
                ord = ord.saturating_add(1);
                self.n_cand += 1;
                if self.cand.len() < self.cands_cap {
                    self.cand.push(t);
                    self.cand_fp.push(fp);
                    self.cand_key
                        .push(crate::symmetry::pack_key(parent_i as u32, my_ord));
                } else {
                    self.stats[3] |= ERR_FRONTIER_FULL;
                }
            }
        }
        Ok(())
    }

    fn sym_read_candidates(&self, n_cand: u64) -> Result<(Vec<u64>, Vec<u64>), SearchError> {
        let n = n_cand as usize;
        Ok((self.cand_fp[..n].to_vec(), self.cand_key[..n].to_vec()))
    }

    fn sym_gather_and_check(&mut self, winners: &[u32]) -> Result<(), SearchError> {
        self.checked_calls += 1;
        self.next.clear();
        for &src in winners {
            let s = self.cand[src as usize];
            let c = (self.inv)(s);
            if c != 0 {
                self.stats[3] |= ERR_INVARIANT;
                let k = u64::from(inv_key(c));
                self.stats[4] = self.stats[4].max(k);
            }
            self.next.push(s);
        }
        Ok(())
    }
}

#[test]
fn device_compact_counts_and_set_full_and_symmetry_skip() {
    let mut dev = MockDeviceCompact::new(
        |s| if s < 15 { vec![s + 1] } else { vec![s] },
        |s| s + 1,
        |_| 0,
        100,
        100,
        100,
    );
    let meta = base_meta(vec![0], vec![]);
    let cfg = DeviceCompactConfig {
        slots: 100,
        frontier: 100,
        cands: 100,
        buckets: cset::MIN_NB,
        levels: false,
        progress: None,
    };
    let out = run_device_compact(&mut dev, &meta, &cfg, Instant::now()).unwrap();
    assert_eq!(out.stop, None);
    assert_eq!(out.totals.distinct, 16);
    assert_eq!(out.totals.depth, 16);

    // Compact set full stops with "compact set full at depth"
    let mut full_dev = MockDeviceCompact::new(
        |s| if s < 15 { vec![s + 1] } else { vec![s] },
        |s| s + 1,
        |_| 0,
        5,
        100,
        100,
    );
    let err = run_device_compact(&mut full_dev, &meta, &cfg, Instant::now()).unwrap_err();
    assert!(
        err.to_string().contains("compact set full at depth"),
        "{err}"
    );

    // Under SYMMETRY, a candidate overflow skips gather+check so dropped-orbit copies are never checked
    let mut sym_dev = MockDeviceCompact::new(
        |s| if s == 0 { vec![1, 2, 3, 4] } else { vec![s] },
        |s| s + 1,
        |s| if s == 0 { 0 } else { 1 },
        100,
        100,
        2, // forces ERR_FRONTIER_FULL (candidate overflow) at level 1
    );
    let mut sym_meta = base_meta(vec![0], vec!["Inv"]);
    sym_meta.symmetry = true;
    let sym_cfg = DeviceCompactConfig { cands: 2, ..cfg };
    let out = run_device_compact(&mut sym_dev, &sym_meta, &sym_cfg, Instant::now()).unwrap();
    let stop = out.stop.expect("stops on ERR_FRONTIER_FULL");
    assert_eq!(stop.err, ERR_FRONTIER_FULL);
    // Only checked level 0 (init), NOT level 1 where candidates overflowed!
    assert_eq!(sym_dev.checked_calls, 1);

    // Candidate or frontier overflow beside a deadlock preserves ERR_FRONTIER_FULL in stop.err
    // (both with and without SYMMETRY), even if the device did not set ERR_FRONTIER_FULL in fstats.
    for sym in [false, true] {
        let mut dl_dev = MockDeviceCompact::new(
            |s| match s {
                0 => vec![1, 2],
                1 => vec![10, 11, 12, 99], // 4 candidates > cands/frontier=2, dropping 99 (breaks Inv)
                2 => vec![],               // deadlocks
                _ => vec![s],
            },
            |s| s + 1,
            |s| if s == 99 { 1 } else { 0 },
            100,
            100,
            2,
        );
        let mut m = base_meta(vec![0], vec!["Inv"]);
        m.symmetry = sym;
        let tight_cfg = DeviceCompactConfig {
            slots: 100,
            frontier: 2,
            cands: 2,
            buckets: cset::MIN_NB,
            levels: false,
            progress: None,
        };
        let out = run_device_compact(&mut dl_dev, &m, &tight_cfg, Instant::now()).unwrap();
        let stop = out.stop.expect("stops at level 2");
        assert_ne!(stop.err & ERR_FRONTIER_FULL, 0, "sym={sym}: {stop:?}");
        if sym {
            // Under SYMMETRY, an overflowing level skips candidate invariant checks, so
            // run_device_compact reports the capacity stop alone without a later deadlock.
            assert_eq!(stop.err & ERR_DEADLOCK, 0, "sym={sym}: {stop:?}");
            assert_eq!(stop.inv, 0, "sym={sym}: {stop:?}");
        } else {
            assert_ne!(stop.err & ERR_DEADLOCK, 0, "sym={sym}: {stop:?}");
        }
    }

    // Even if `filter` exceeds `cfg.frontier` without setting fstats[3], run_device_compact
    // still ORs ERR_FRONTIER_FULL into stop.err when another error stops the level.
    let mut over_next = MockDeviceCompact::new(
        |s| match s {
            0 => vec![1, 2],
            1 => vec![10, 11, 12, 99], // fits in cands=10, exceeds frontier=2
            2 => vec![],               // sets ERR_DEADLOCK
            _ => vec![s],
        },
        |s| s + 1,
        |s| if s == 99 { 1 } else { 0 },
        100,
        100,
        10,
    );
    let m = base_meta(vec![0], vec!["Inv"]);
    let over_cfg = DeviceCompactConfig {
        slots: 100,
        frontier: 2,
        cands: 10,
        buckets: cset::MIN_NB,
        levels: false,
        progress: None,
    };
    let out = run_device_compact(&mut over_next, &m, &over_cfg, Instant::now()).unwrap();
    let stop = out.stop.expect("stops at level 2");
    assert_ne!(stop.err & ERR_DEADLOCK, 0, "{stop:?}");
    assert_ne!(stop.err & ERR_FRONTIER_FULL, 0, "{stop:?}");
}

#[test]
fn plain_and_compact_symmetry_c2c_tie_breaking_and_asymmetric_inv() {
    // C2c-like model with reverse-order GPU parent expansion:
    // State encoding: (x << 16) | y, where x in {0=a, 1=b, 2=c, 3=d}, y in 1..=64.
    // Init: (c, 1..=64) followed by (d, 1..=64) -> 128 states.
    // Next:
    //   c -> (a, y) and Stay
    //   d -> (b, y) and Stay
    //   a -> Stay (1 succ)
    //   b -> Stay and Extra (2 succs)
    // Perms({a, b}): fp((a, y)) == fp((b, y)).
    // 1-worker TLC order keeps (a, y) for every y ->
    //   Init: 128 distinct, 128 generated
    //   Depth 1: 128*2 = 256 generated, 64 distinct ((a, y))
    //   Depth 2: 64*1 = 64 generated (if (b, y) won, it would be 128!)
    //   Total: 448 generated, 192 distinct, depth 2.
    fn c2c_succ(s: u64) -> Vec<u64> {
        let (x, y) = (s >> 16, s & 0xffff);
        match x {
            2 => vec![y, s],             // c -> (a, y), Stay
            3 => vec![(1 << 16) | y, s], // d -> (b, y), Stay
            0 => vec![s],                // a -> Stay
            1 => vec![s, s],             // b -> Stay, Extra
            _ => unreachable!(),
        }
    }
    fn c2c_fp(s: u64) -> u64 {
        let (x, y) = (s >> 16, s & 0xffff);
        let canon_x = if x == 1 { 0 } else { x };
        ((canon_x << 16) | y) + 1
    }
    // Asymmetric invariant: x != b (holds for (a, y), fails for (b, y)!).
    // Since (c, y) precedes (d, y), 1-worker TLC only visits (a, y) and NEVER fails Inv.
    fn asym_inv(s: u64) -> u32 {
        if (s >> 16) == 1 { 1 } else { 0 }
    }

    let mut init = Vec::with_capacity(128);
    for y in 1..=64u64 {
        init.push((2 << 16) | y); // (c, y)
    }
    for y in 1..=64u64 {
        init.push((3 << 16) | y); // (d, y)
    }
    let mut meta = base_meta(init, vec!["AsymInv"]);
    meta.symmetry = true;

    // 1. Plain BFS with small table + small candidate staging (triggers table growth + span halving!)
    let dev = MockBfsModel {
        succ: c2c_succ,
        fp: c2c_fp,
        inv: asym_inv,
        deadlock: true,
        mem_words: 0,
    };
    let cfg = PlainConfig {
        slots: 64,
        max_slots: 1024,
        frontier: 128,
        max_frontier: 512,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        max_in_flight: 1,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: false,
        log_post_level: false,
    };
    let out = run_plain(&dev, &meta, &cfg, Instant::now()).unwrap();
    assert_eq!(
        out.stop, None,
        "asymmetric invariant must hold when (a, y) wins"
    );
    assert_eq!(out.totals.distinct, 192);
    assert_eq!(out.totals.gen_all, 448);
    assert_eq!(out.totals.depth, 2);

    // 2. Device-resident compact BFS with reverse parent expansion
    let mut cdev = MockDeviceCompact::new(c2c_succ, c2c_fp, asym_inv, 512, 512, 512);
    let ccfg = DeviceCompactConfig {
        slots: 512,
        frontier: 512,
        cands: 512,
        buckets: cset::MIN_NB,
        levels: false,
        progress: None,
    };
    let cout = run_device_compact(&mut cdev, &meta, &ccfg, Instant::now()).unwrap();
    assert_eq!(cout.stop, None);
    assert_eq!(cout.totals.distinct, 192);
    assert_eq!(cout.totals.gen_all, 448);
    assert_eq!(cout.totals.depth, 2);

    // 3. Reversing Init order puts (d, y) before (c, y) -> (b, y) wins -> AsymInv MUST fail!
    let mut rev_init = Vec::with_capacity(128);
    for y in 1..=64u64 {
        rev_init.push((3 << 16) | y); // (d, y) first
    }
    for y in 1..=64u64 {
        rev_init.push((2 << 16) | y); // (c, y) second
    }
    let mut rev_meta = base_meta(rev_init, vec!["AsymInv"]);
    rev_meta.symmetry = true;
    let out_fail = run_plain(&dev, &rev_meta, &cfg, Instant::now()).unwrap();
    let stop = out_fail
        .stop
        .expect("when (b, y) comes first, AsymInv must fail");
    assert_eq!((stop.err, stop.inv), (ERR_INVARIANT, 1));
}

#[test]
fn device_compact_symmetry_overflow_never_reports_later_parent_deadlock() {
    // Parent 0 (state 10) emits 3 candidates in 2 orbits, with the first violating Inv;
    // Parent 1 (state 20) deadlocks. With cands = 2, raw candidates overflow before dedup:
    // the search must stop with ERR_FRONTIER_FULL (capacity), NEVER ERR_DEADLOCK!
    let mut dev = MockDeviceCompact::new(
        |s| match s {
            10 => vec![100, 101, 200],
            20 => vec![],
            _ => vec![s],
        },
        |s| match s {
            100 | 101 => 1000,
            _ => s + 1,
        },
        |s| if s == 100 { 1 } else { 0 },
        64,
        64,
        2,
    );
    let mut meta = base_meta(vec![10, 20], vec!["Inv"]);
    meta.symmetry = true;
    let cfg = DeviceCompactConfig {
        slots: 64,
        frontier: 2,
        cands: 2,
        buckets: cset::MIN_NB,
        levels: false,
        progress: None,
    };
    let out = run_device_compact(&mut dev, &meta, &cfg, Instant::now()).unwrap();
    let stop = out.stop.expect("must stop on candidate overflow");
    assert_eq!(
        stop.err, ERR_FRONTIER_FULL,
        "must not mask overflow with deadlock: {stop:?}"
    );
    assert_eq!(stop.inv, 0);
}

#[test]
fn plain_symmetry_fixed_frontier_one_handles_duplicate_orbit_from_single_parent() {
    // Fixed --frontier 1: single parent 0 emits two members (10 and 11) of the SAME new orbit.
    // The deduplicated next frontier has size 1 (fits in --frontier 1!), so it must succeed.
    let dev = MockBfsModel {
        succ: |s| if s == 0 { vec![10, 11] } else { vec![s] },
        fp: |s| if s == 0 { 1 } else { 2 },
        inv: |_| 0,
        deadlock: true,
        mem_words: 0,
    };
    let mut meta = base_meta(vec![0], vec![]);
    meta.symmetry = true;
    let cfg = PlainConfig {
        slots: 16,
        max_slots: 16,
        frontier: 1,
        max_frontier: 1,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        max_in_flight: 1,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: false,
        log_post_level: false,
    };
    let out = run_plain(&dev, &meta, &cfg, Instant::now()).unwrap();
    assert_eq!(out.stop, None);
    assert_eq!(out.totals.distinct, 2);
    assert_eq!(out.totals.gen_all, 4); // 1 init + 2 from 0 + 1 self-loop from 10
    assert_eq!(out.totals.depth, 2); // depth 1 = Init (state 0), depth 2 = state 10
}

#[test]
fn plain_symmetry_terminal_table_full_never_masks_with_later_parent_deadlock() {
    // Fixed table of 2 slots holds Init {10, 20} (2 distinct states, 0 slots left).
    // At level 1: Parent 0 (state 10) emits winner 100 (violates Inv, dropped by ERR_TABLE_FULL);
    // Parent 1 (state 20) deadlocks. Because Parent 0's winner could not be checked, the search
    // must report ERR_TABLE_FULL alone, NEVER ERR_DEADLOCK!
    let dev = MockBfsModel {
        succ: |s| match s {
            10 => vec![100],
            20 => vec![],
            _ => vec![s],
        },
        fp: |s| s + 1,
        inv: |s| if s == 100 { 1 } else { 0 },
        deadlock: true,
        mem_words: 0,
    };
    let mut meta = base_meta(vec![10, 20], vec!["Inv"]);
    meta.symmetry = true;
    let cfg = PlainConfig {
        slots: 2,
        max_slots: 2,
        frontier: 8,
        max_frontier: 8,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        max_in_flight: 1,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: false,
        log_post_level: false,
    };
    let out = run_plain(&dev, &meta, &cfg, Instant::now()).unwrap();
    let stop = out
        .stop
        .expect("fixed 2-slot table stops on ERR_TABLE_FULL");
    assert_eq!(
        stop.err, ERR_TABLE_FULL,
        "must report capacity alone, not later parent's deadlock: {stop:?}"
    );
    assert_eq!(stop.inv, 0);

    // Reverse mixed case: fixed 4-slot table holds 3 Init states (1 slot left).
    // Parent 0 (state 10) deadlocks; Parent 1 (state 20) emits 2 distinct states both violating
    // Inv (1 fits, 1 hits ERR_TABLE_FULL). Must report ERR_TABLE_FULL alone, never hiding
    // Parent 0's deadlock behind Parent 1's partial commit invariant failure!
    let dev2 = MockBfsModel {
        succ: |s| match s {
            10 => vec![],
            20 => vec![100, 101],
            _ => vec![s],
        },
        fp: |s| s + 1,
        inv: |s| if s >= 100 { 1 } else { 0 },
        deadlock: true,
        mem_words: 0,
    };
    let mut meta2 = base_meta(vec![10, 20, 30], vec!["Inv"]);
    meta2.symmetry = true;
    let cfg2 = PlainConfig {
        slots: 4,
        max_slots: 4,
        ..cfg
    };
    let out2 = run_plain(&dev2, &meta2, &cfg2, Instant::now()).unwrap();
    let stop2 = out2
        .stop
        .expect("mixed deadlock + partial commit overflow stops on capacity");
    assert_eq!(
        stop2.err, ERR_TABLE_FULL,
        "must report capacity alone, not partial-commit invariant over earlier deadlock: {stop2:?}"
    );
    assert_eq!(stop2.inv, 0);
}

// ---------------------------------------------------------------------------
// 3. Shared SpillDevice mock + host-compact & --spill tests
// ---------------------------------------------------------------------------

struct MockSpill {
    succ: fn(u64) -> Range<u64>,
    chunk_size: usize,
    cap: u64,
    level_slots: u64,
    check_deadlock: bool,
    failing_writes: bool,
    fail_expand_on_call: Option<usize>,
    room: usize,
    lose_on_overflow: Option<PathBuf>,
    nb: u64,
    hot: BTreeSet<u64>,
    level_table: HashSet<u64>,
    kept_cands: Vec<(u64, u64)>,
    checked: Vec<usize>,
    failed: bool,
    inserts: usize,
    flushes: usize,
    expand_calls: usize,
    /// Tracks a span that hit ERR_TABLE_FULL on a nonempty table and was immediately retried
    /// with the exact same words after clearing the level table.
    last_stale_full_words: Option<Vec<u64>>,
    stale_retries_seen: usize,
}

fn spill_miss(s: u64, i: u64) -> (u64, u64) {
    (s << 32 | i, (s & !0xff) << 32 | i)
}

impl MockSpill {
    fn new(succ: fn(u64) -> Range<u64>, cap: u64) -> Self {
        Self {
            succ,
            chunk_size: 256,
            cap,
            level_slots: u64::MAX / 2,
            check_deadlock: true,
            failing_writes: false,
            fail_expand_on_call: None,
            room: usize::MAX,
            lose_on_overflow: None,
            nb: 1 << 24,
            hot: BTreeSet::new(),
            level_table: HashSet::new(),
            kept_cands: Vec::new(),
            checked: Vec::new(),
            failed: false,
            inserts: 0,
            flushes: 0,
            expand_calls: 0,
            last_stale_full_words: None,
            stale_retries_seen: 0,
        }
    }
}

impl SpillDevice for MockSpill {
    type Error = eyre::Report;

    fn words(&self) -> usize {
        1
    }

    fn chunk(&self) -> usize {
        self.chunk_size
    }

    fn cands(&self) -> u64 {
        self.cap
    }

    fn level_slots(&self) -> u64 {
        self.level_slots
    }

    fn geo(&self) -> cset::Geo {
        cset::Geo::new(self.nb)
    }

    fn insert_batch_limit(&self) -> usize {
        self.cap.max(1) as usize
    }

    fn clear_level_table(&mut self) -> Result<()> {
        self.level_table.clear();
        Ok(())
    }

    fn expand_span(&mut self, words: &[u64], _seed: bool, out: &mut Misses) -> Result<SpanExpand> {
        self.expand_calls += 1;
        if self.fail_expand_on_call == Some(self.expand_calls) {
            bail!("simulated GPU device error mid-level");
        }
        if let Some(prev) = self.last_stale_full_words.take()
            && prev == words
            && self.level_table.is_empty()
        {
            self.stale_retries_seen += 1;
        }
        let had_prior_keys = !self.level_table.is_empty();
        self.kept_cands.clear();
        let mut generated = 0u64;
        let mut added = 0u64;
        let mut err = 0u64;
        for &s in words {
            let r = (self.succ)(s);
            if r.is_empty() && self.check_deadlock {
                err |= ERR_DEADLOCK;
            }
            for i in r {
                generated += 1;
                let (w, f) = spill_miss(s, i);
                if self.level_table.contains(&f) {
                    continue;
                }
                if (self.level_table.len() as u64) >= self.level_slots {
                    err |= ERR_TABLE_FULL;
                    continue;
                }
                self.level_table.insert(f);
                added += 1;
                if (self.kept_cands.len() as u64) < self.cap {
                    self.kept_cands.push((w, f));
                }
            }
        }
        if added > self.cap || err & ERR_TABLE_FULL != 0 {
            if had_prior_keys && err & ERR_TABLE_FULL != 0 {
                self.last_stale_full_words = Some(words.to_vec());
            }
            if let Some(d) = self.lose_on_overflow.take() {
                let _ = std::fs::remove_dir_all(d);
            }
            return Ok(SpanExpand {
                n_cand: added,
                gen_all: generated,
                gen_in: generated,
                added,
                err,
                inv: 0,
                misses_collected: false,
            });
        }
        for &(w, f) in &self.kept_cands {
            if !self.hot.contains(&f) {
                out.words.push(w);
                out.fps.push(f);
            }
        }
        Ok(SpanExpand {
            n_cand: added,
            gen_all: generated,
            gen_in: generated,
            added,
            err,
            inv: 0,
            misses_collected: true,
        })
    }

    fn filter_misses(&mut self, n_cand: u64, out: &mut Misses) -> Result<()> {
        for &(w, f) in self.kept_cands.iter().take(n_cand as usize) {
            if !self.hot.contains(&f) {
                out.words.push(w);
                out.fps.push(f);
            }
        }
        Ok(())
    }

    fn check_chunk(&mut self, words: &[u64]) -> Result<Faults> {
        self.checked.push(words.len());
        let mut f = Faults::default();
        for &w in words {
            let code = ((w >> 32) & 0xff) as u32;
            if code != 0 {
                f.add(Faults {
                    err: ERR_INVARIANT,
                    inv: code,
                });
            }
        }
        self.failed |= f.err != 0;
        Ok(f)
    }

    fn insert_batch(&mut self, _words: &[u64], fps: &[u64]) -> Result<u64> {
        self.inserts += 1;
        if self.failing_writes && self.failed {
            bail!("disk full");
        }
        let fit = fps.len().min(self.room.saturating_sub(self.hot.len()));
        self.hot.extend(&fps[..fit]);
        Ok((fps.len() - fit) as u64)
    }

    fn flush_hot_buckets(
        &mut self,
        _piece: u64,
        f: &mut dyn FnMut(Vec<u64>) -> Result<()>,
    ) -> Result<()> {
        self.flushes += 1;
        f(std::mem::take(&mut self.hot).into_iter().collect())
    }

    fn eval_init(&self, init: &[u64]) -> Result<(Vec<u64>, Vec<u32>)> {
        Ok((init.to_vec(), vec![0; init.len()]))
    }
}

#[test]
fn spill_and_host_compact_overflow_symmetry_and_blind_invariants() {
    const MIN_BATCH: usize = 1 << 16;

    // 1. Repeated single-state overflows drain in bounded batches under --spill
    {
        let dir = tempfile::tempdir().unwrap();
        let init: Vec<u64> = (1..=129).map(|i| i << 8).collect();
        let meta = base_meta(init, vec!["Inv"]);
        let mut adapter = SpillAdapter::new(MockSpill::new(|_| 0..4096, 1024));
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        let res = run_spill(&mut adapter, &meta, &cfg, 2, false).unwrap();
        assert!(matches!(
            res,
            SpillOutcome::SpanLimit(Limit::Span(Full::Candidates))
        ));
        assert_eq!(adapter.dev().checked.iter().sum::<usize>(), 129 * 1024);
    }

    // 2. Failed write after a level failure keeps the failure found first (blinded)
    {
        let dir = tempfile::tempdir().unwrap();
        let mut meta = base_meta(
            vec![1 << 8 | 5, 1 << 8 | 2],
            vec!["I1", "I2", "I3", "I4", "I5"],
        );
        meta.symmetry = true;
        let mut mock = MockSpill::new(|_| 0..MIN_BATCH as u64, MIN_BATCH as u64);
        mock.failing_writes = true;
        let mut adapter = SpillAdapter::new(mock);
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        let res = run_spill(&mut adapter, &meta, &cfg, 2, false).unwrap();
        let SpillOutcome::Stopped(stop) = res else {
            panic!("expected invariant stop");
        };
        assert_eq!((stop.err, stop.inv), (ERR_INVARIANT, 5));
    }

    // 3. Without --spill, a full compact set under SYMMETRY never checks a copy of a lost state
    {
        const BATCH: usize = 4 * MIN_BATCH;
        let mut meta = base_meta(vec![1 << 8, 1 << 8 | 2], vec!["I1", "I2"]);
        meta.symmetry = true;
        let mut mock = MockSpill::new(|_| 0..BATCH as u64, BATCH as u64);
        mock.room = BATCH - 1;
        let mut adapter = SpillAdapter::new(mock);
        let err = run_host_compact(&mut adapter, &meta, 2, false)
            .err()
            .expect("full set stops search");
        let Some(&Limit::SetFull { lost, .. }) = err.downcast_ref::<Limit>() else {
            panic!("expected Limit::SetFull, got {err:#}");
        };
        assert_eq!(lost, 1);
    }

    // 4. Overflow under SYMMETRY never checks a copy of a dropped successor
    {
        fn succ(s: u64) -> Range<u64> {
            if s & 0xff == 0 { 0..4 } else { 3..4 }
        }
        let dir = tempfile::tempdir().unwrap();
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        for init in [vec![1 << 8, 1 << 8 | 2], vec![1 << 8 | 2, 1 << 8]] {
            let mut meta = base_meta(init, vec!["I1", "I2"]);
            meta.symmetry = true;
            let mut a1 = SpillAdapter::new(MockSpill::new(succ, 2));
            let err = run_host_compact(&mut a1, &meta, 2, false).err().unwrap();
            assert_eq!(
                err.downcast_ref::<Limit>(),
                Some(&Limit::Span(Full::Candidates))
            );
            assert!(a1.dev().checked.is_empty());

            let mut a2 = SpillAdapter::new(MockSpill::new(succ, 2));
            let out = run_spill(&mut a2, &meta, &cfg, 2, false).unwrap();
            assert!(matches!(
                out,
                SpillOutcome::SpanLimit(Limit::Span(Full::Candidates))
            ));
            assert!(a2.dev().checked.is_empty());
        }
    }

    // 5. Stale level table hitting ERR_TABLE_FULL clears and retries the same span to completion
    {
        // chunk_size=1, level_slots=5:
        // - State 1<<8 adds 2 keys (fill=2 <= 5/2=2, so level table stays nonempty).
        // - State 2<<8 needs 4 keys (2+4=6 > 5 -> ERR_TABLE_FULL on stale table -> clears table
        //   -> retries state 2<<8 with the exact same span -> all 4 keys fit in 5 slots!).
        // Depth 1 states have s >> 32 != 0 and emit no successors (check_deadlock=false).
        fn two_then_four(s: u64) -> Range<u64> {
            match s {
                x if x == (1 << 8) => 0..2,
                x if x == (2 << 8) => 0..4,
                _ => 0..0,
            }
        }
        let dir = tempfile::tempdir().unwrap();
        let mut meta = base_meta(vec![1 << 8, 2 << 8], vec![]);
        meta.check_deadlock = false;
        let mut mock = MockSpill::new(two_then_four, 16);
        mock.chunk_size = 1;
        mock.level_slots = 5;
        mock.check_deadlock = false;
        let mut adapter = SpillAdapter::new(mock);
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        let out = run_spill(&mut adapter, &meta, &cfg, 1, false).unwrap();
        match out {
            SpillOutcome::Done { totals, .. } => {
                // Seed level emits 2 + 4 = 6 distinct states; depth 1 emits 0.
                assert_eq!(totals.distinct, 6);
            }
            _ => panic!("expected SpillOutcome::Done after stale-table retry"),
        }
        assert_eq!(adapter.dev().stale_retries_seen, 1);
    }

    // 6. A device/IO error after an intermediate fault propagates as Err, never as a spec verdict
    {
        let dir = tempfile::tempdir().unwrap();
        let meta = base_meta(vec![1 << 8 | 1, 2 << 8], vec!["Inv"]);
        let mut mock = MockSpill::new(|_| 0..MIN_BATCH as u64, MIN_BATCH as u64);
        mock.chunk_size = 1;
        // Chunk 1 drains a full batch failing invariant 1 (triggering intermediate `stops()`
        // check), then chunk 2 fails with a simulated GPU error.
        mock.fail_expand_on_call = Some(2);
        let mut adapter = SpillAdapter::new(mock);
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        let err = run_spill(&mut adapter, &meta, &cfg, 1, false)
            .err()
            .expect("GPU device error must propagate, not turn into a spec verdict");
        assert!(
            err.to_string().contains("simulated GPU device error"),
            "{err:#}"
        );
        // Reusing a consumed SpillAdapter is refused rather than silently reading stale hot keys
        let reuse = run_spill(&mut adapter, &meta, &cfg, 1, false)
            .err()
            .expect("reusing SpillAdapter must fail");
        assert!(reuse.to_string().contains("cannot be reused"), "{reuse:#}");
    }

    // 7. A deadlock found after a single-state overflow is preserved beside an earlier invariant
    //    violation so ambiguous GPU levels always route to the CPU for TLC ordering
    {
        fn inv_then_overflow_then_deadlock(s: u64) -> Range<u64> {
            match s >> 8 {
                1 => 0..1,  // emits 1 successor failing invariant 1
                2 => 0..10, // overflows cap=2
                _ => 0..0,  // deadlocks
            }
        }
        let dir = tempfile::tempdir().unwrap();
        let meta = base_meta(vec![1 << 8 | 1, 2 << 8, 3 << 8], vec!["Inv"]);
        let mut mock = MockSpill::new(inv_then_overflow_then_deadlock, 2);
        mock.chunk_size = 1;
        let mut adapter = SpillAdapter::new(mock);
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        let out = run_spill(&mut adapter, &meta, &cfg, 1, false).unwrap();
        let SpillOutcome::Stopped(stop) = out else {
            panic!("expected Stopped with both ERR_INVARIANT and ERR_DEADLOCK");
        };
        assert_ne!(stop.err & ERR_INVARIANT, 0, "{stop:?}");
        assert_ne!(stop.err & ERR_DEADLOCK, 0, "{stop:?}");
    }

    // 8. Reverse GPU order: overflow -> deadlock -> invariant failure must still report BOTH
    //    ERR_DEADLOCK and ERR_INVARIANT even though `tier::search::past_overflow` skips sifting
    //    after recording the deadlock as a late fault
    {
        fn overflow_then_deadlock_then_inv(s: u64) -> Range<u64> {
            match s >> 8 {
                1 => 0..10, // overflows cap=2
                2 => 0..0,  // deadlocks
                _ => 0..1,  // emits 1 successor failing invariant 1
            }
        }
        let dir = tempfile::tempdir().unwrap();
        let meta = base_meta(vec![1 << 8, 2 << 8, 3 << 8 | 1], vec!["Inv"]);
        let mut mock = MockSpill::new(overflow_then_deadlock_then_inv, 2);
        mock.chunk_size = 1;
        let mut adapter = SpillAdapter::new(mock);
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        let out = run_spill(&mut adapter, &meta, &cfg, 1, false).unwrap();
        let SpillOutcome::Stopped(stop) = out else {
            panic!("expected Stopped with both ERR_DEADLOCK and ERR_INVARIANT");
        };
        assert_ne!(stop.err & ERR_DEADLOCK, 0, "{stop:?}");
        assert_ne!(stop.err & ERR_INVARIANT, 0, "{stop:?}");
        assert_ne!(stop.err & ERR_FRONTIER_FULL, 0, "{stop:?}");
        assert_eq!(stop.inv, 1);
    }

    // 9. Single-state candidate or level-table overflow beside a deadlock preserves the exact
    //    capacity bit in both run_host_compact and run_spill (with and without SYMMETRY) so
    //    the CLI settles the incomplete level instead of reporting a bogus Deadlock.
    {
        fn overflow_and_deadlock(s: u64) -> Range<u64> {
            match s >> 8 {
                1 => 0..10, // overflows cap=2 or level_slots=2
                _ => 0..0,  // deadlocks
            }
        }
        let dir = tempfile::tempdir().unwrap();
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };
        for sym in [false, true] {
            for (cap, level_slots, want_bit, want_full) in [
                (2u64, 1 << 16, ERR_FRONTIER_FULL, Full::Candidates),
                (16u64, 2u64, ERR_TABLE_FULL, Full::LevelTable),
            ] {
                let mut meta = base_meta(vec![1 << 8, 2 << 8], vec!["Inv"]);
                meta.symmetry = sym;

                let mut m1 = MockSpill::new(overflow_and_deadlock, cap);
                m1.chunk_size = 1;
                m1.level_slots = level_slots;
                let mut a1 = SpillAdapter::new(m1);
                if sym {
                    // Under SYMMETRY, once an overflowing single-state span drops orbits
                    // unchecked, later parents are skipped so the capacity limit stops cleanly.
                    let err = run_host_compact(&mut a1, &meta, 1, false)
                        .err()
                        .expect("expected capacity limit for sym host compact");
                    assert_eq!(err.downcast_ref::<Limit>(), Some(&Limit::Span(want_full)));
                } else {
                    let out1 = run_host_compact(&mut a1, &meta, 1, false).unwrap();
                    let HostCompactOutcome::Stopped { stop } = out1 else {
                        panic!("expected Stopped for host compact (sym={sym}, want={want_bit})");
                    };
                    assert_ne!(stop.err & ERR_DEADLOCK, 0, "{stop:?}");
                    assert_ne!(stop.err & want_bit, 0, "{stop:?}");
                }

                let mut m2 = MockSpill::new(overflow_and_deadlock, cap);
                m2.chunk_size = 1;
                m2.level_slots = level_slots;
                let mut a2 = SpillAdapter::new(m2);
                let out2 = run_spill(&mut a2, &meta, &cfg, 1, false).unwrap();
                if sym {
                    assert!(
                        matches!(out2, SpillOutcome::SpanLimit(Limit::Span(f)) if f == want_full),
                        "expected SpanLimit({want_full:?}) for sym spill"
                    );
                } else {
                    let SpillOutcome::Stopped(stop) = out2 else {
                        panic!("expected Stopped for spill (sym={sym}, want={want_bit})");
                    };
                    assert_ne!(stop.err & ERR_DEADLOCK, 0, "{stop:?}");
                    assert_ne!(stop.err & want_bit, 0, "{stop:?}");
                }
            }
        }
    }

    // 10. Under SYMMETRY, a full compact set (Limit::SetFull) beside a deadlock never lets the
    //     deadlock mask the capacity stop in run_host_compact.
    {
        const BATCH: usize = 4 * MIN_BATCH;
        fn fill_set_then_deadlock(s: u64) -> Range<u64> {
            match s >> 8 {
                1 => 0..BATCH as u64,
                _ => 0..0,
            }
        }
        let mut meta = base_meta(vec![1 << 8, 2 << 8], vec!["Inv"]);
        meta.symmetry = true;
        let mut mock = MockSpill::new(fill_set_then_deadlock, BATCH as u64);
        mock.chunk_size = 1;
        mock.room = BATCH - 1;
        let mut adapter = SpillAdapter::new(mock);
        let err = run_host_compact(&mut adapter, &meta, 1, false)
            .err()
            .expect("expected SetFull capacity stop, not later deadlock");
        assert!(
            matches!(err.downcast_ref::<Limit>(), Some(Limit::SetFull { .. })),
            "expected Limit::SetFull, got {err:?}"
        );
    }

    // 11. Under SYMMETRY, once an overflowing single-state span drops candidates unchecked,
    //     a later parent's deadlock must NEVER mask the capacity stop in host-compact or --spill
    {
        fn overflow_then_deadlock(s: u64) -> Range<u64> {
            match s >> 8 {
                1 => 0..10, // overflows cap=2 (would fail Inv if checked)
                _ => 0..0,  // later parent deadlocks
            }
        }
        let dir = tempfile::tempdir().unwrap();
        let mut meta = base_meta(vec![1 << 8 | 1, 2 << 8], vec!["Inv"]);
        meta.symmetry = true;
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };

        let mut mock1 = MockSpill::new(overflow_then_deadlock, 2);
        mock1.chunk_size = 1;
        let mut a1 = SpillAdapter::new(mock1);
        let err = run_host_compact(&mut a1, &meta, 1, false)
            .err()
            .expect("host-compact must stop with capacity limit, not later deadlock");
        assert_eq!(
            err.downcast_ref::<Limit>(),
            Some(&Limit::Span(Full::Candidates))
        );

        let mut mock2 = MockSpill::new(overflow_then_deadlock, 2);
        mock2.chunk_size = 1;
        let mut a2 = SpillAdapter::new(mock2);
        let out = run_spill(&mut a2, &meta, &cfg, 1, false).unwrap();
        assert!(
            matches!(out, SpillOutcome::SpanLimit(Limit::Span(Full::Candidates))),
            "spill must stop with SpanLimit, not later deadlock"
        );
    }

    // 10. Under SYMMETRY, if parent A emits an unchecked invariant-violating successor,
    //     parent B deadlocks, and parent C overflows before the pending batch is checked,
    //     both host-compact and --spill must return capacity (SpanLimit) rather than
    //     reporting B's deadlock while A's violation went unchecked
    {
        fn inv_then_deadlock_then_overflow(s: u64) -> Range<u64> {
            match s >> 8 {
                1 => 0..1,  // emits 1 successor failing Inv (stays unchecked in `out`)
                2 => 0..0,  // deadlocks
                _ => 0..10, // overflows cap=2
            }
        }
        let dir = tempfile::tempdir().unwrap();
        let mut meta = base_meta(vec![1 << 8 | 1, 2 << 8, 3 << 8], vec!["Inv"]);
        meta.symmetry = true;
        let cfg = SpillConfig {
            dir: dir.path().to_path_buf(),
            ram: 0,
        };

        let mut mock1 = MockSpill::new(inv_then_deadlock_then_overflow, 2);
        mock1.chunk_size = 1;
        let mut a1 = SpillAdapter::new(mock1);
        let err = run_host_compact(&mut a1, &meta, 1, false)
            .err()
            .expect("host-compact must return capacity when unchecked misses precede deadlock");
        assert_eq!(
            err.downcast_ref::<Limit>(),
            Some(&Limit::Span(Full::Candidates))
        );

        let mut mock2 = MockSpill::new(inv_then_deadlock_then_overflow, 2);
        mock2.chunk_size = 1;
        let mut a2 = SpillAdapter::new(mock2);
        let out = run_spill(&mut a2, &meta, &cfg, 1, false).unwrap();
        assert!(
            matches!(out, SpillOutcome::SpanLimit(Limit::Span(Full::Candidates))),
            "spill must return SpanLimit, not deadlock from B while A's misses went unchecked"
        );
    }
}

// ---------------------------------------------------------------------------
// 4. Liveness mock + tests (graph recording, SCC fixpoint, fairness, lasso)
// ---------------------------------------------------------------------------

struct MockLiveModel {
    /// Graph transitions: state -> Vec<(target, step_atom_bits)>
    edges_fn: fn(u64) -> Vec<(u64, u64)>,
    /// State atom bits per state value
    sbits_fn: fn(u64) -> u64,
    /// Optional injected recording control error or act_minmax at depth 1
    inject_table_full: bool,
    inject_unordered_depth1: bool,
    // Recorded graph & product state
    live: LiveMeta,
    states: Vec<u64>,
    state_to_id: HashMap<u64, u32>,
    sbits: Vec<u64>,
    src: Vec<u32>,
    dst: Vec<u32>,
    ebits: Vec<u64>,
    ctl: RecCtl,
    init_err: Vec<u32>,
    // Product state for active check
    k: u32,
    n_acc: u32,
    fw: u32,
    chk: Option<Check>,
    reach: Vec<u32>,
    par: Vec<u32>,
    lab: Vec<u32>,
    col: Vec<u32>,
    mark: Vec<u32>,
    comp: Vec<u32>,
    flags: Vec<u32>,
    pctl: [u32; P_WORDS],
}

impl MockLiveModel {
    fn new(
        live: LiveMeta,
        init_distinct: &[&[u64]],
        edges_fn: fn(u64) -> Vec<(u64, u64)>,
        sbits_fn: fn(u64) -> u64,
    ) -> Self {
        let states: Vec<u64> = init_distinct.iter().map(|s| s[0]).collect();
        Self {
            edges_fn,
            sbits_fn,
            inject_table_full: false,
            inject_unordered_depth1: false,
            live,
            states,
            state_to_id: HashMap::new(),
            sbits: Vec::new(),
            src: Vec::new(),
            dst: Vec::new(),
            ebits: Vec::new(),
            ctl: RecCtl::default(),
            init_err: Vec::new(),
            k: 0,
            n_acc: 0,
            fw: 1,
            chk: None,
            reach: Vec::new(),
            par: Vec::new(),
            lab: Vec::new(),
            col: Vec::new(),
            mark: Vec::new(),
            comp: Vec::new(),
            flags: Vec::new(),
            pctl: [0; P_WORDS],
        }
    }

    fn state_ok(&self, q: usize, s: u32) -> bool {
        let bits = self.sbits[s as usize];
        self.chk.as_ref().unwrap().nodes[q]
            .lits
            .iter()
            .all(|&l| l & 2 != 0 || ((bits >> (l >> 2)) & 1 != 0) == (l & 1 != 0))
    }

    fn step_ok(&self, q: usize, e: usize) -> bool {
        let bits = self.ebits[e];
        self.chk.as_ref().unwrap().nodes[q]
            .lits
            .iter()
            .all(|&l| l & 2 == 0 || ((bits >> (l >> 2)) & 1 != 0) == (l & 1 != 0))
    }
}

impl LiveDevice for MockLiveModel {
    fn device_name(&self) -> String {
        "mock-live".into()
    }

    fn backend_label(&self) -> &'static str {
        "Mock"
    }

    fn slots(&self) -> u64 {
        1024
    }

    fn reset_act_mins(&mut self) -> Result<(), LiveError> {
        self.ctl.act_minmax = [(u64::MAX, 0); 3];
        Ok(())
    }

    fn seed(&mut self, n_init: u64) -> Result<(), LiveError> {
        if self.inject_table_full {
            self.ctl.err = ERR_TABLE_FULL;
            return Ok(());
        }
        self.sbits.clear();
        self.src.clear();
        self.dst.clear();
        self.ebits.clear();
        self.init_err = vec![0; (n_init as usize) * 3];
        for id in 0..n_init as usize {
            let s = self.states[id];
            self.state_to_id.insert(s, id as u32);
            self.sbits.push((self.sbits_fn)(s));
        }
        self.ctl.states = n_init;
        self.ctl.edges = 0;
        Ok(())
    }

    fn expand(&mut self, lo: u64, n: u64, _deadlock: bool) -> Result<(), LiveError> {
        if self.inject_unordered_depth1 {
            self.ctl.act_minmax[0] = (1, 3);
            return Ok(());
        }
        for sid in lo..lo + n {
            let s = self.states[sid as usize];
            for (t, ebits) in (self.edges_fn)(s) {
                self.ctl.gen_all += 1;
                self.ctl.gen_in += 1;
                let tid = match self.state_to_id.get(&t) {
                    Some(&id) => id,
                    None => {
                        let id = self.states.len() as u32;
                        self.states.push(t);
                        self.state_to_id.insert(t, id);
                        self.sbits.push((self.sbits_fn)(t));
                        id
                    }
                };
                self.src.push(sid as u32);
                self.dst.push(tid);
                self.ebits.push(ebits);
                self.ctl.edges += 1;
            }
        }
        self.ctl.states = self.states.len() as u64;
        Ok(())
    }

    fn resolve(&mut self, n: u32, _m: u32) -> Result<(), LiveError> {
        // Prepend n stuttering edges (s -> s with step bits 0) before the real edges.
        let mut src = Vec::with_capacity(n as usize + self.src.len());
        let mut dst = Vec::with_capacity(n as usize + self.dst.len());
        let mut ebits = Vec::with_capacity(n as usize + self.ebits.len());
        for s in 0..n {
            src.push(s);
            dst.push(s);
            ebits.push(0);
        }
        src.extend_from_slice(&self.src);
        dst.extend_from_slice(&self.dst);
        ebits.extend_from_slice(&self.ebits);
        self.src = src;
        self.dst = dst;
        self.ebits = ebits;
        Ok(())
    }

    fn read_rec_ctl(&self) -> Result<RecCtl, LiveError> {
        Ok(self.ctl)
    }

    fn read_init_err(&self, n_init: u64) -> Result<Cow<'_, [u32]>, LiveError> {
        Ok(Cow::Borrowed(&self.init_err[..(n_init as usize) * 3]))
    }

    fn read_init_sbits(&self, n_init: u64, _sw: usize) -> Result<Cow<'_, [u64]>, LiveError> {
        Ok(Cow::Borrowed(&self.sbits[..n_init as usize]))
    }

    fn prepare_check(&mut self, _c: usize, chk: &Check) -> Result<(), LiveError> {
        let cells = self.states.len() * chk.nodes.len();
        self.k = chk.nodes.len() as u32;
        self.n_acc = chk.accept.len() as u32;
        self.fw = flag_words(self.n_acc, self.live.fair.len() as u32);
        self.chk = Some(chk.clone());
        self.reach = vec![0; cells];
        self.par = vec![0; cells];
        self.lab = vec![0; cells];
        self.col = vec![0; cells];
        self.mark = vec![0; cells];
        self.comp = vec![0; cells];
        self.flags = vec![0; cells * self.fw as usize];
        self.pctl = [0; P_WORDS];
        self.pctl[P_FOUND] = NONE;
        Ok(())
    }

    fn clear_flags(&mut self) -> Result<(), LiveError> {
        self.flags.fill(0);
        Ok(())
    }

    fn read_pctl(&self, idx: usize) -> Result<u32, LiveError> {
        Ok(self.pctl[idx])
    }

    fn write_pctl(&mut self, idx: usize, val: u32) -> Result<(), LiveError> {
        self.pctl[idx] = val;
        Ok(())
    }

    fn run_sweeps(&mut self, _c: usize, sweeps: &[(Sweep, SweepArgs)]) -> Result<(), LiveError> {
        let chk = self.chk.clone().unwrap();
        let k = self.k;
        let fw = self.fw;
        let n_acc = self.n_acc;
        let fair = self.live.fair.clone();

        for &(sweep, a) in sweeps {
            match sweep {
                Sweep::ReachInit => {
                    for s in a.lo..a.lo + a.n {
                        for q in 0..k {
                            if chk.nodes[q as usize].init && self.state_ok(q as usize, s as u32) {
                                let cell = (s as u32 * k + q) as usize;
                                self.reach[cell] = 1;
                            }
                        }
                    }
                }
                Sweep::ReachStep => {
                    for e in a.lo as usize..(a.lo + a.n) as usize {
                        let (s, t) = (self.src[e], self.dst[e]);
                        for q in 0..k {
                            let u = (s * k + q) as usize;
                            if self.reach[u] == 0 || !self.step_ok(q as usize, e) {
                                continue;
                            }
                            for &q2 in &chk.nodes[q as usize].succ {
                                if !self.state_ok(q2 as usize, t) {
                                    continue;
                                }
                                let v = (t * k + q2) as usize;
                                if self.reach[v] == 0 {
                                    self.reach[v] = 2;
                                    self.par[v] = u as u32;
                                    self.pctl[P_CHANGED] = 1;
                                }
                            }
                        }
                    }
                }
                Sweep::LabInit => {
                    for s in a.lo..a.lo + a.n {
                        for q in 0..k {
                            let u = (s as u32 * k + q) as usize;
                            if self.reach[u] != 0 {
                                self.lab[u] = 1;
                                self.comp[u] = NONE;
                                self.pctl[P_NODES] += 1;
                            }
                        }
                    }
                }
                Sweep::TrimInit => {
                    for s in a.lo..a.lo + a.n {
                        for q in 0..k {
                            let u = (s as u32 * k + q) as usize;
                            if self.lab[u] != 0 {
                                self.mark[u] = 0;
                            }
                        }
                    }
                }
                Sweep::TrimEdge => {
                    for e in a.lo as usize..(a.lo + a.n) as usize {
                        let (s, t) = (self.src[e], self.dst[e]);
                        for q in 0..k {
                            let u = (s * k + q) as usize;
                            if self.lab[u] == 0 || !self.step_ok(q as usize, e) {
                                continue;
                            }
                            for &q2 in &chk.nodes[q as usize].succ {
                                let v = (t * k + q2) as usize;
                                if self.lab[v] == self.lab[u] && self.state_ok(q2 as usize, t) {
                                    self.mark[u] |= 1;
                                    self.mark[v] |= 2;
                                }
                            }
                        }
                    }
                }
                Sweep::TrimCell => {
                    for s in a.lo..a.lo + a.n {
                        for q in 0..k {
                            let u = (s as u32 * k + q) as usize;
                            if self.lab[u] != 0 {
                                if self.mark[u] != 3 {
                                    self.comp[u] = u as u32;
                                    self.lab[u] = 0;
                                    self.pctl[P_CHANGED] = 1;
                                } else {
                                    self.pctl[P_ACTIVE] = 1;
                                }
                            }
                        }
                    }
                }
                Sweep::ColInit => {
                    for s in a.lo..a.lo + a.n {
                        for q in 0..k {
                            let u = (s as u32 * k + q) as usize;
                            if self.lab[u] != 0 {
                                self.col[u] = u as u32;
                            }
                        }
                    }
                }
                Sweep::ColStep => {
                    for e in a.lo as usize..(a.lo + a.n) as usize {
                        let (s, t) = (self.src[e], self.dst[e]);
                        for q in 0..k {
                            let u = (s * k + q) as usize;
                            if self.lab[u] == 0 || !self.step_ok(q as usize, e) {
                                continue;
                            }
                            for &q2 in &chk.nodes[q as usize].succ {
                                let v = (t * k + q2) as usize;
                                if self.lab[v] == self.lab[u]
                                    && self.state_ok(q2 as usize, t)
                                    && self.col[u] > self.col[v]
                                {
                                    self.col[v] = self.col[u];
                                    self.pctl[P_CHANGED] = 1;
                                }
                            }
                        }
                    }
                }
                Sweep::MarkInit => {
                    for s in a.lo..a.lo + a.n {
                        for q in 0..k {
                            let u = (s as u32 * k + q) as usize;
                            self.mark[u] = u32::from(self.lab[u] != 0 && self.col[u] == u as u32);
                        }
                    }
                }
                Sweep::MarkStep => {
                    for e in a.lo as usize..(a.lo + a.n) as usize {
                        let (s, t) = (self.src[e], self.dst[e]);
                        for q in 0..k {
                            let u = (s * k + q) as usize;
                            if self.lab[u] == 0 || self.mark[u] != 0 || !self.step_ok(q as usize, e)
                            {
                                continue;
                            }
                            for &q2 in &chk.nodes[q as usize].succ {
                                let v = (t * k + q2) as usize;
                                if self.lab[v] == self.lab[u]
                                    && self.col[v] == self.col[u]
                                    && self.mark[v] != 0
                                    && self.state_ok(q2 as usize, t)
                                {
                                    self.mark[u] = 1;
                                    self.pctl[P_CHANGED] = 1;
                                }
                            }
                        }
                    }
                }
                Sweep::Settle => {
                    for s in a.lo..a.lo + a.n {
                        for q in 0..k {
                            let u = (s as u32 * k + q) as usize;
                            if self.lab[u] != 0 {
                                if self.mark[u] != 0 {
                                    self.comp[u] = self.col[u];
                                    self.lab[u] = 0;
                                } else {
                                    self.lab[u] = self.col[u] + 1;
                                    self.pctl[P_ACTIVE] = 1;
                                }
                            }
                        }
                    }
                }
                Sweep::FlagsCell => {
                    for s in a.lo..a.lo + a.n {
                        for q in 0..k {
                            let u = (s as u32 * k + q) as usize;
                            let r = self.comp[u];
                            if r == NONE {
                                continue;
                            }
                            let base = (r * fw) as usize;
                            for (i, set) in chk.accept.iter().enumerate() {
                                if set.contains(&q) {
                                    let b = crate::abi::F_ACCEPT + i as u32;
                                    self.flags[base + (b / 32) as usize] |= 1 << (b % 32);
                                }
                            }
                            let sb = self.sbits[s as usize];
                            for (j, f) in fair.iter().enumerate() {
                                let en = (sb >> f.enabled) & 1 != 0;
                                let off = if en { 0 } else { 1 };
                                let b = fair_bit(n_acc, j as u32, off);
                                self.flags[base + (b / 32) as usize] |= 1 << (b % 32);
                            }
                        }
                    }
                }
                Sweep::FlagsEdge => {
                    for e in a.lo as usize..(a.lo + a.n) as usize {
                        let (s, t) = (self.src[e], self.dst[e]);
                        let eb = self.ebits[e];
                        for q in 0..k {
                            let u = (s * k + q) as usize;
                            let r = self.comp[u];
                            if r == NONE || !self.step_ok(q as usize, e) {
                                continue;
                            }
                            for &q2 in &chk.nodes[q as usize].succ {
                                let v = (t * k + q2) as usize;
                                if self.comp[v] == r && self.state_ok(q2 as usize, t) {
                                    let base = (r * fw) as usize;
                                    self.flags[base] |= 1 << F_CYCLIC;
                                    for (j, f) in fair.iter().enumerate() {
                                        if (eb >> f.step) & 1 != 0 {
                                            let b = fair_bit(n_acc, j as u32, 2);
                                            self.flags[base + (b / 32) as usize] |= 1 << (b % 32);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                Sweep::Verdict => {
                    for s in a.lo..a.lo + a.n {
                        for q in 0..k {
                            let u = (s as u32 * k + q) as usize;
                            if self.comp[u] != u as u32 {
                                continue;
                            }
                            let base = (u as u32 * fw) as usize;
                            let snap: Vec<u32> = self.flags[base..base + fw as usize].to_vec();
                            let flag = |b: u32| (snap[(b / 32) as usize] >> (b % 32)) & 1 != 0;
                            if !flag(F_CYCLIC) {
                                continue;
                            }
                            let all_acc = (0..n_acc).all(|i| flag(crate::abi::F_ACCEPT + i));
                            if !all_acc {
                                continue;
                            }
                            let mut bad_sf = false;
                            let mut bad_wf = false;
                            for (j, f) in fair.iter().enumerate() {
                                let taken = flag(fair_bit(n_acc, j as u32, 2));
                                let en = flag(fair_bit(n_acc, j as u32, 0));
                                let dis = flag(fair_bit(n_acc, j as u32, 1));
                                if !taken {
                                    if f.strong && en {
                                        bad_sf = true;
                                        let b = fair_bit(n_acc, j as u32, 3);
                                        self.flags[base + (b / 32) as usize] |= 1 << (b % 32);
                                    } else if !f.strong && !dis {
                                        bad_wf = true;
                                    }
                                }
                            }
                            if !bad_sf && !bad_wf {
                                self.pctl[P_FOUND] = self.pctl[P_FOUND].min(u as u32);
                            } else if bad_sf {
                                self.pctl[P_AGAIN] = 1;
                            }
                        }
                    }
                }
                Sweep::Prune => {
                    for s in a.lo..a.lo + a.n {
                        for q in 0..k {
                            let u = (s as u32 * k + q) as usize;
                            let r = self.comp[u];
                            if r == NONE {
                                continue;
                            }
                            let base = (r * fw) as usize;
                            let snap: Vec<u32> = self.flags[base..base + fw as usize].to_vec();
                            let flag = |b: u32| (snap[(b / 32) as usize] >> (b % 32)) & 1 != 0;
                            let has_prune =
                                (0..fair.len() as u32).any(|j| flag(fair_bit(n_acc, j, 3)));
                            if !has_prune {
                                continue;
                            }
                            let sb = self.sbits[s as usize];
                            let drop_cell = fair.iter().enumerate().any(|(j, f)| {
                                flag(fair_bit(n_acc, j as u32, 3)) && ((sb >> f.enabled) & 1 != 0)
                            });
                            if drop_cell {
                                self.comp[u] = NONE;
                                self.lab[u] = 0;
                            } else {
                                self.lab[u] = r + 1;
                                self.comp[u] = NONE;
                                self.pctl[P_ACTIVE] = 1;
                            }
                        }
                    }
                }
                Sweep::Start => {
                    let root = self.pctl[P_ROOT];
                    for s in a.lo..a.lo + a.n {
                        for q in 0..k {
                            let u = (s as u32 * k + q) as usize;
                            if self.comp[u] == root {
                                self.pctl[P_START] = self.pctl[P_START].min(u as u32);
                            }
                        }
                    }
                }
                Sweep::SeekInit => {
                    let cur = self.pctl[P_CUR];
                    let root = self.pctl[P_ROOT];
                    for s in a.lo..a.lo + a.n {
                        for q in 0..k {
                            let u = (s as u32 * k + q) as usize;
                            self.mark[u] = if u as u32 == cur { 1 } else { 0 };
                            if u as u32 == cur && self.comp[u] == root {
                                let ok = match a.need {
                                    NEED_ACCEPT => chk.accept[a.need_x as usize].contains(&q),
                                    NEED_DISABLED => {
                                        let f = &fair[a.need_x as usize];
                                        (self.sbits[s as usize] >> f.enabled) & 1 == 0
                                    }
                                    _ => false,
                                };
                                if ok {
                                    self.pctl[P_HIT] = 1;
                                    self.pctl[P_HIT_V] = cur;
                                    self.pctl[P_HIT_U] = HERE;
                                }
                            }
                        }
                    }
                }
                Sweep::SeekStep => {
                    let root = self.pctl[P_ROOT];
                    let round = a.round as u32;
                    for e in a.lo as usize..(a.lo + a.n) as usize {
                        let (s, t) = (self.src[e], self.dst[e]);
                        let eb = self.ebits[e];
                        for q in 0..k {
                            let u = (s * k + q) as usize;
                            if self.comp[u] != root
                                || self.mark[u] != round
                                || !self.step_ok(q as usize, e)
                            {
                                continue;
                            }
                            for &q2 in &chk.nodes[q as usize].succ {
                                let v = (t * k + q2) as usize;
                                if self.comp[v] != root || !self.state_ok(q2 as usize, t) {
                                    continue;
                                }
                                let hit = match a.need {
                                    NEED_ACCEPT => chk.accept[a.need_x as usize].contains(&q2),
                                    NEED_DISABLED => {
                                        let f = &fair[a.need_x as usize];
                                        (self.sbits[t as usize] >> f.enabled) & 1 == 0
                                    }
                                    NEED_TAKEN => {
                                        let f = &fair[a.need_x as usize];
                                        (eb >> f.step) & 1 != 0
                                    }
                                    NEED_ANY_EDGE => true,
                                    NEED_CELL => v as u32 == a.need_x,
                                    _ => false,
                                };
                                if hit && self.pctl[P_HIT] == 0 {
                                    self.pctl[P_HIT] = 1;
                                    self.pctl[P_HIT_V] = v as u32;
                                    self.pctl[P_HIT_U] = u as u32;
                                }
                                if self.mark[v] == 0 {
                                    self.mark[v] = round + 1;
                                    self.col[v] = u as u32;
                                    self.pctl[P_CHANGED] = 1;
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn read_reach(&self, cell: u32) -> Result<u32, LiveError> {
        Ok(self.reach[cell as usize])
    }

    fn read_par(&self, cell: u32) -> Result<u32, LiveError> {
        Ok(self.par[cell as usize])
    }

    fn read_col(&self, cell: u32) -> Result<u32, LiveError> {
        Ok(self.col[cell as usize])
    }

    fn read_flags(&self, root: u32, fw: u32) -> Result<Vec<u32>, LiveError> {
        let base = (root * fw) as usize;
        Ok(self.flags[base..base + fw as usize].to_vec())
    }

    fn read_state_words(&self, s: u32, _w: usize) -> Result<Vec<u64>, LiveError> {
        Ok(vec![self.states[s as usize]])
    }

    fn read_state_bits(&self, s: u32, _sw: usize) -> Result<Cow<'_, [u64]>, LiveError> {
        Ok(Cow::Borrowed(std::slice::from_ref(&self.sbits[s as usize])))
    }

    fn read_step_bits(&self, e: u64, _ew: usize) -> Result<Cow<'_, [u64]>, LiveError> {
        Ok(Cow::Borrowed(std::slice::from_ref(&self.ebits[e as usize])))
    }

    fn scan_edges(
        &self,
        lo: u64,
        hi: u64,
        visit: &mut dyn FnMut(u64, u32, u32) -> Result<(), LiveError>,
    ) -> Result<(), LiveError> {
        for e in lo..hi {
            let i = e as usize;
            visit(e, self.src[i], self.dst[i])?;
        }
        Ok(())
    }
}

#[test]
fn liveness_fixpoint_weak_vs_strong_fairness_and_lasso_validation() {
    // 2-state toggle 0 <-> 1, plus target state 2 (reached from 0 via Hit action).
    // State atom 0 = "hit" (true on state 2), state atom 1 = "enabled(Hit)" (true on state 0),
    // state atom 2 = "enabled(Toggle)" (true on states 0 and 1).
    // Step atom 0 = "taken(Hit)" (true on 0 -> 2), step atom 1 = "taken(Toggle)" (true on 0 <-> 1).
    // Tableau checks ~<>(hit) == [](~hit): single initial accepting node requiring ~atom0.
    // WF(Toggle) rules out stuttering forever at 0 or 1; only the 2-state cycle 0 <-> 1 remains.
    let make_live = |strong: bool| LiveMeta {
        state_atoms: 3,
        step_atoms: 2,
        atom_names: vec![
            "hit".into(),
            "en_hit".into(),
            "en_toggle".into(),
            "step_hit".into(),
            "step_toggle".into(),
        ],
        init: vec![],
        action: vec![("ActA".into(), 0), ("ActB".into(), 0)],
        fair: vec![
            Fair {
                strong,
                enabled: 1,
                step: 0,
            },
            Fair {
                strong: false,
                enabled: 2,
                step: 1,
            },
        ],
        checks: vec![Check {
            property: "EventuallyHit".into(),
            nodes: vec![Node {
                init: true,
                // state atom 0 must be false: (0 << 2) | 0 = 0
                lits: vec![0],
                succ: vec![0],
            }],
            accept: vec![vec![0]],
        }],
        solutions: vec![],
        tableau_atoms: vec![],
        safety_sinks: vec![],
    };
    let edges = |s: u64| match s {
        0 => vec![(1, 0b10), (2, 0b01)],
        1 => vec![(0, 0b10)],
        _ => vec![(2, 0)],
    };
    let sbits = |s: u64| match s {
        0 => 0b110, // enabled(Toggle) | enabled(Hit)
        1 => 0b100, // enabled(Toggle)
        _ => 0b001, // hit
    };

    let meta = base_meta(vec![0], vec![]);
    let (init_d, kept_id) = distinct_init(&meta);

    // Weak fairness: 0 <-> 1 disables Hit at state 1, so it is a valid WF counterexample lasso!
    let live_wf = make_live(false);
    let mut dev = MockLiveModel::new(live_wf.clone(), &init_d, edges, sbits);
    let out = run_live(
        &mut dev,
        &meta,
        &live_wf,
        RunParams {
            cap_states: 3,
            cap_edges: 4,
            n_init: 1,
            kept_id: kept_id.clone(),
            deadlock: true,
            setup_s: 0.0,
        },
    )
    .unwrap();
    match out.verdict {
        Verdict::Temporal {
            property,
            check,
            lasso,
            walk,
        } => {
            assert_eq!(property, "EventuallyHit");
            assert_eq!(check, 0);
            assert_eq!(lasso.cycle_steps(), 2);
            // the walk starts at the initial state and closes a cycle through two states
            let states: Vec<_> = walk.nodes.iter().map(|(s, _)| s[0]).collect();
            let cycle: BTreeSet<_> = states[walk.close..].iter().copied().collect();
            assert_eq!((states[0], cycle), (0, BTreeSet::from([0, 1])));
            assert_eq!(walk.witnesses.len(), live_wf.checks[0].accept.len());
            for (&at, set) in walk.witnesses.iter().zip(&live_wf.checks[0].accept) {
                assert!(at >= walk.close && set.contains(&walk.nodes[at].1));
            }
        }
        other => panic!("expected Temporal violation under WF, got {other:?}"),
    }

    // Strong fairness: Hit is infinitely often enabled on 0 <-> 1, so SF prunes state 0 and Holds!
    let live_sf = make_live(true);
    let mut dev = MockLiveModel::new(live_sf.clone(), &init_d, edges, sbits);
    let out = run_live(
        &mut dev,
        &meta,
        &live_sf,
        RunParams {
            cap_states: 3,
            cap_edges: 4,
            n_init: 1,
            kept_id: kept_id.clone(),
            deadlock: true,
            setup_s: 0.0,
        },
    )
    .unwrap();
    assert_eq!(out.verdict, Verdict::Holds);

    // a model without a check TLC makes never reaches the recording
    for unchecked in [
        ModelMeta {
            dropped_checks: true,
            ..meta.clone()
        },
        ModelMeta {
            pruned: Pruned::Skipped,
            ..meta.clone()
        },
    ] {
        let mut dev = MockLiveModel::new(live_sf.clone(), &init_d, edges, sbits);
        let err = run_live(
            &mut dev,
            &unchecked,
            &live_sf,
            RunParams {
                cap_states: 3,
                cap_edges: 4,
                n_init: 1,
                kept_id: kept_id.clone(),
                deadlock: true,
                setup_s: 0.0,
            },
        )
        .expect_err("the liveness pass refuses it");
        assert!(matches!(err, LiveError::Load(_)), "{err:?}");
    }

    // ERR_TABLE_FULL in recording returns LiveError::TableFull
    let mut dev = MockLiveModel::new(live_sf.clone(), &init_d, edges, sbits);
    dev.inject_table_full = true;
    let err = run_live(
        &mut dev,
        &meta,
        &live_sf,
        RunParams {
            cap_states: 3,
            cap_edges: 4,
            n_init: 1,
            kept_id: kept_id.clone(),
            deadlock: true,
            setup_s: 0.0,
        },
    )
    .unwrap_err();
    assert!(matches!(err, LiveError::TableFull { slots: 1024 }));

    // Unordered depth-1 action failures return Verdict::Unordered
    let mut dev = MockLiveModel::new(live_sf.clone(), &init_d, edges, sbits);
    dev.inject_unordered_depth1 = true;
    let out = run_live(
        &mut dev,
        &meta,
        &live_sf,
        RunParams {
            cap_states: 3,
            cap_edges: 4,
            n_init: 1,
            kept_id,
            deadlock: true,
            setup_s: 0.0,
        },
    )
    .unwrap();
    assert!(matches!(out.verdict, Verdict::Unordered(_)));
}

#[test]
fn liveness_initial_property_violation_respects_init_order() {
    let live = LiveMeta {
        state_atoms: 1,
        step_atoms: 0,
        atom_names: vec!["InitOk".into()],
        init: vec![("InitProp".into(), 0)],
        action: vec![],
        fair: vec![],
        checks: vec![],
        solutions: vec![],
        tableau_atoms: vec![],
        safety_sinks: vec![],
    };
    let meta = base_meta(vec![0, 1], vec!["Inv"]);
    let (init_d, kept_id) = distinct_init(&meta);
    let mut dev = MockLiveModel::new(
        live.clone(),
        &init_d,
        |s| vec![(s, 0)],
        |s| {
            if s == 0 { 0 } else { 1 } // state 0 violates InitProp (bit 0 == 0)
        },
    );
    let out = run_live(
        &mut dev,
        &meta,
        &live,
        RunParams {
            cap_states: 2,
            cap_edges: 2,
            n_init: 2,
            kept_id,
            deadlock: true,
            setup_s: 0.0,
        },
    )
    .unwrap();
    assert_eq!(
        out.verdict,
        Verdict::InitialViolated {
            property: "InitProp".into(),
            at: InitItem::Kept(0),
        }
    );
    assert_eq!(
        (out.totals.gen_all, out.totals.distinct, out.totals.depth),
        (1, 1, 1)
    );
}

#[test]
fn liveness_long_multi_level_stem_validates_in_log_time() {
    // 200-level linear stem 0 -> 1 -> ... -> 199 -> 200 <-> 201, with WF(Advance) forcing
    // the stem all the way to state 200 so `Sub::of` binary-searches across 200 levels.
    let live = LiveMeta {
        state_atoms: 2,
        step_atoms: 1,
        atom_names: vec!["never".into(), "en_adv".into(), "step_adv".into()],
        init: vec![],
        action: vec![],
        fair: vec![Fair {
            strong: false,
            enabled: 1,
            step: 0,
        }],
        checks: vec![Check {
            property: "EventuallyNever".into(),
            nodes: vec![Node {
                init: true,
                lits: vec![0],
                succ: vec![0],
            }],
            accept: vec![vec![0]],
        }],
        solutions: vec![],
        tableau_atoms: vec![],
        safety_sinks: vec![],
    };
    let meta = base_meta(vec![0], vec![]);
    let (init_d, kept_id) = distinct_init(&meta);
    let mut dev = MockLiveModel::new(
        live.clone(),
        &init_d,
        |s| {
            if s < 200 {
                vec![(s + 1, 1)]
            } else if s == 200 {
                vec![(201, 0)]
            } else {
                vec![(200, 0)]
            }
        },
        |s| if s < 200 { 0b10 } else { 0 },
    );
    let out = run_live(
        &mut dev,
        &meta,
        &live,
        RunParams {
            cap_states: 202,
            cap_edges: 202,
            n_init: 1,
            kept_id,
            deadlock: true,
            setup_s: 0.0,
        },
    )
    .unwrap();
    match out.verdict {
        Verdict::Temporal {
            property, lasso, ..
        } => {
            assert_eq!(property, "EventuallyNever");
            assert_eq!(lasso.stem_steps(), 200);
            assert!(lasso.cycle_steps() >= 1);
        }
        other => panic!("expected Temporal violation, got {other:?}"),
    }
}

// ---------------------------------------------------------------------------
// 5. Simulation mock + tests
// ---------------------------------------------------------------------------

struct MockSim {
    n_init: u64,
    fail_id: Option<u64>,
}

struct MockSimState {
    walks: Vec<Walk>,
    low: Option<u64>,
}

impl SimDevice for MockSim {
    type RunState = MockSimState;
    type Error = SearchError;

    fn device_name(&self) -> String {
        "mock-sim".into()
    }

    fn n_init(&self) -> u64 {
        self.n_init
    }

    fn max_chunk(&self) -> u64 {
        1 << 20
    }

    fn stopped_error(msg: String) -> SearchError {
        SearchError::Stopped(msg)
    }

    fn alloc_run(&self, _chunk: u64, _max_per_sync: u32) -> Result<MockSimState, SearchError> {
        Ok(MockSimState {
            walks: Vec::new(),
            low: None,
        })
    }

    fn start_chunk(
        &self,
        state: &mut MockSimState,
        _seed: u64,
        base: u64,
        n: u64,
        depth: u64,
        _seg: u32,
        _deadlock: bool,
    ) -> Result<(), SearchError> {
        state.walks.clear();
        state.low = None;
        for i in 0..n {
            let id = base + i;
            if self.fail_id == Some(id) {
                state.low = Some(state.low.map_or(i, |l| l.min(i)));
                state.walks.push(Walk {
                    rng: id,
                    retries: id,
                    generated: 5,
                    steps: 3,
                    status: WALK_FAILED,
                    err: ERR_INVARIANT as u32,
                    code: 2,
                });
            } else {
                state.walks.push(Walk {
                    rng: id,
                    retries: id,
                    generated: depth,
                    steps: depth,
                    status: WALK_DONE,
                    err: 0,
                    code: 0,
                });
            }
        }
        Ok(())
    }

    fn step_chunk(
        &self,
        _state: &mut MockSimState,
        _n: u64,
        _depth: u64,
        _seg: u32,
        _deadlock: bool,
        _count: u32,
    ) -> Result<StepResult, SearchError> {
        Ok(StepResult {
            alive: 0,
            timing_s: 0.001,
            gpu_s: 0.001,
        })
    }

    fn finish_chunk(
        &self,
        state: &MockSimState,
        base: u64,
        n: u64,
        totals: &mut crate::sim::Totals,
    ) -> Result<Option<crate::sim::Failed>, SearchError> {
        crate::sim::reduce_chunk_rows(
            base,
            n,
            state.low,
            |i| state.walks[i],
            totals,
            SearchError::Stopped,
        )
    }
}

#[test]
fn simulation_counts_behaviors_below_lowest_failure_across_chunks() {
    assert!(walkable(0, SearchError::Stopped).is_err());
    let sim = MockSim {
        n_init: 1,
        fail_id: Some(13),
    };
    let out = run_sim(
        &sim,
        &SimOptions {
            first: 0,
            traces: 50,
            depth: 10,
            seed: 7,
            deadlock: true,
            chunk: 5,
        },
        0.0,
    )
    .unwrap();
    let f = out.failed.expect("behavior 13 fails");
    assert_eq!((f.id, f.steps, f.err, f.code), (13, 3, ERR_INVARIANT, 2));
    assert_eq!(out.totals.completed, 13);
    assert_eq!(out.totals.steps, 130);
    assert_eq!(out.totals.generated, 135);
    assert_eq!(out.chunks, 3);
}

fn sim_options(first: u64, traces: u64) -> SimOptions {
    SimOptions {
        first,
        traces,
        depth: 10,
        seed: 7,
        deadlock: true,
        chunk: 4,
    }
}

/// A run from a selected behavior keeps that behavior's number and counts nothing before it
#[test]
fn a_selected_behavior_walks_alone_under_its_number() {
    let sim = MockSim {
        n_init: 1,
        fail_id: Some(9),
    };
    let one = |id| run_sim(&sim, &sim_options(id, 1), 0.0).unwrap();
    let failing = one(9);
    assert_eq!(failing.failed.map(|f| f.id), Some(9));
    assert_eq!(failing.totals.completed, 0);
    let passing = one(8);
    assert_eq!(passing.failed, None);
    assert_eq!((passing.totals.completed, passing.totals.steps), (1, 10));
    let past = run_sim(&sim, &sim_options(u64::MAX, 2), 0.0);
    assert!(matches!(past, Err(SearchError::Stopped(m)) if m.contains("passes a u64")));
}

/// Records that disagree with the reported lowest failure, or whose counts no longer fit,
/// stop the run rather than give totals
#[test]
fn damaged_walk_records_stop_the_run() {
    let done = Walk {
        steps: 2,
        generated: 3,
        status: WALK_DONE,
        ..Walk::default()
    };
    let failed = Walk {
        status: WALK_FAILED,
        err: ERR_INVARIANT as u32,
        code: 1,
        ..done
    };
    let reduce = |rows: &[Walk], low| {
        let mut totals = crate::sim::Totals::default();
        crate::sim::reduce_chunk_rows(
            0,
            rows.len() as u64,
            low,
            |i| rows[i],
            &mut totals,
            SearchError::Stopped,
        )
        .map(|f| (f.map(|f| f.id), totals.generated))
    };
    assert_eq!(reduce(&[done, failed], Some(1)).unwrap(), (Some(1), 6));
    let huge = Walk {
        generated: u64::MAX,
        ..done
    };
    for (rows, low) in [
        (vec![done, failed], None),
        (vec![failed, done], Some(1)),
        (vec![done, done], Some(1)),
        (vec![done, failed], Some(2)),
        (vec![Walk::default(), failed], Some(1)),
        (vec![done, huge], None),
    ] {
        let out = reduce(&rows, low);
        assert!(
            matches!(out, Err(SearchError::Stopped(_))),
            "{rows:?} {low:?}"
        );
    }
}

// ---------------------------------------------------------------------------
// 6. Trace mock + tests
// ---------------------------------------------------------------------------

struct MockTrace {
    succ: fn(u64) -> Vec<(u64, u32)>,
    inv: InvFn,
}

impl TraceDevice for MockTrace {
    type Uploaded = Vec<u64>;
    type Error = SearchError;

    fn stopped_error(msg: String) -> SearchError {
        SearchError::Stopped(msg)
    }

    fn wide_keys(&self) -> bool {
        false
    }

    fn initial_stream(&mut self) -> Result<Option<Vec<warpspec_trace::Candidate>>, SearchError> {
        Ok(None)
    }

    // the records a device reads back, decoded by the one decoder every device uses
    fn emit_ordered(
        &mut self,
        uploaded: &Vec<u64>,
        o: &warpspec_trace::twopass::OrderedOffsets,
        words: usize,
        cursor_words: usize,
    ) -> Result<Vec<warpspec_trace::Row>, SearchError> {
        let mut r = crate::trace::OrderedRecords::zeroed(o.total(), words, cursor_words);
        let mut at = 0;
        for &s in &uploaded[..o.ends().len()] {
            for (t, slot) in (self.succ)(s) {
                r.slot[at] = slot;
                r.outcome[at] = warpspec_abi::TracedBuild::Kept.as_wire();
                r.site[at] = warpspec_abi::NO_SITE;
                r.words[at] = t;
                r.key[at] = t + 1;
                r.inv[at] = (self.inv)(t);
                at += 1;
            }
        }
        r.rows(o, words, cursor_words)
            .map_err(SearchError::OrderedRecord)
    }

    fn eval(&mut self, states: &[u64], n: usize) -> Result<(Vec<u64>, Vec<u32>), SearchError> {
        let fps = states[..n].iter().map(|&s| s + 1).collect();
        let codes = states[..n].iter().map(|&s| (self.inv)(s)).collect();
        Ok((fps, codes))
    }

    fn count(&mut self, states: &[u64], n: usize) -> Result<(Vec<u64>, TraceCounts), SearchError> {
        let mut kids = Vec::with_capacity(n);
        let mut generated = Vec::with_capacity(n);
        for &s in &states[..n] {
            let k = (self.succ)(s).len() as u32;
            kids.push(k);
            generated.push(k);
        }
        Ok((
            states[..n].to_vec(),
            TraceCounts {
                kids,
                generated,
                over: vec![warpspec_trace::twopass::NO_SLOT; n],
                site: vec![warpspec_abi::NO_SITE; n],
                npruned: vec![0; n],
            },
        ))
    }

    fn emit(
        &mut self,
        uploaded: &Vec<u64>,
        o: &Offsets,
        _words: usize,
        _cursor_words: usize,
    ) -> Result<Emitted, SearchError> {
        let mut words = Vec::with_capacity(o.total_kids);
        let mut fps = Vec::with_capacity(o.total_kids);
        let mut codes = Vec::with_capacity(o.total_kids);
        let mut slots = Vec::with_capacity(o.total_kids);
        for &s in &uploaded[..o.done] {
            for (t, slot) in (self.succ)(s) {
                words.push(t);
                fps.push(t + 1);
                codes.push((self.inv)(t));
                slots.push(slot);
            }
        }
        Ok(Emitted {
            kids: States {
                words,
                fingerprints: fps.into_iter().map(u128::from).collect(),
                codes,
            },
            slots,
            pruned_codes: Vec::new(),
            pruned_slots: Vec::new(),
            pruned_after: Vec::new(),
            pruned_its: Vec::new(),
        })
    }
}

#[test]
fn two_pass_tracer_reconstructs_shortest_counterexample() {
    // 0 -> 1 (slot 1), 0 -> 2 (slot 2); 1 -> 3 (slot 3); 2 -> 4 (slot 4); state 3 fails inv 1
    let mut meta = base_meta(vec![0], vec!["Bad"]);
    meta.tlc_action_ids = vec![0, 1, 2, 3, 4];
    for max_run in [1, 64] {
        let dev = MockTrace {
            succ: |s| match s {
                0 => vec![(1, 1), (2, 2)],
                1 => vec![(3, 3)],
                2 => vec![(4, 4)],
                _ => vec![],
            },
            inv: |s| if s == 3 { 1 } else { 0 },
        };
        let mut tracer = Tracer::new(dev, &meta, max_run).unwrap();
        let path = warpspec_trace::reconstruct(&mut tracer, Target::Invariant(1), 1000).unwrap();
        assert_eq!(path.states, vec![vec![0], vec![1], vec![3]]);
        assert_eq!(path.slots, vec![1, 3]);
        // the ordered walk ends at the same state, through the device's ordered records
        let ordered = warpspec_trace::reconstruct_ordered(&mut tracer, 1000).unwrap();
        assert_eq!(
            ordered
                .edges()
                .map(|e| (e.parent, e.slot, e.result.clone()))
                .collect::<Vec<_>>(),
            [
                (
                    0,
                    1,
                    warpspec_trace::Candidate::Kept {
                        state: vec![1],
                        key: warpspec_trace::Admission::New,
                        code: 0
                    }
                ),
                (
                    1,
                    3,
                    warpspec_trace::Candidate::Kept {
                        state: vec![3],
                        key: warpspec_trace::Admission::New,
                        code: 1
                    }
                ),
            ]
        );
        assert_eq!(
            tracer.recovery_counts(),
            Some(RecoveryCounts {
                maximum: 2,
                pruned: false,
                failed: false
            })
        );
    }
}

#[test]
fn invalid_pruned_seed_is_never_an_invariant_stop() {
    use warpspec_abi::{INV_EVAL_ERROR, PRUNED_PROPERTY, PRUNED_TRUNCATED};
    use warpspec_lir::meta::{InitError, InitItem, PrunedCodes};

    let mut meta = base_meta(vec![1], vec!["Safe"]);
    meta.init_generated = 3;
    for code in [
        0,
        2,
        INV_EVAL_ERROR,
        PRUNED_PROPERTY,
        PRUNED_TRUNCATED | 1,
        PRUNED_PROPERTY | PRUNED_TRUNCATED | 1,
    ] {
        meta.pruned = Pruned::Checked(PrunedCodes {
            init: vec![1, code],
            property: PRUNED_PROPERTY,
            truncated: PRUNED_TRUNCATED,
        });
        assert_eq!(
            crate::init_pruned_stats(&meta),
            Err(InitError::Code {
                item: InitItem::Pruned(1),
                code
            })
        );
        assert!(matches!(
            crate::checks_pruned(&meta),
            Err(SearchError::Checks(ChecksRefusal::Init(InitError::Code {
                item: InitItem::Pruned(1),
                ..
            })))
        ));
    }
}

#[test]
fn a_model_that_left_out_a_check_is_refused_before_a_verdict_search() {
    let mut meta = base_meta(vec![1], vec!["Safe"]);
    assert!(crate::checks_pruned(&meta).is_ok());
    meta.dropped_checks = true;
    match crate::checks_pruned(&meta) {
        Err(SearchError::Checks(ChecksRefusal::DroppedChecks)) => {}
        other => panic!("expected a refusal to load, got {other:?}"),
    }
}

/// Each search the backends share refuses a probe's model that left out a check, before
/// its device runs anything
#[test]
fn every_shared_search_refuses_a_model_that_left_out_a_check() {
    let mut meta = base_meta(vec![0], vec![]);
    meta.dropped_checks = true;
    let dev = MockBfsModel {
        succ: |s| vec![s],
        fp: |s| s + 1,
        inv: |_| 0,
        deadlock: false,
        mem_words: 0,
    };
    let plain = PlainConfig {
        slots: 16,
        max_slots: 16,
        frontier: 8,
        max_frontier: 8,
        batch: 4,
        grow_load: 0.5,
        fourfold_below: 1 << 26,
        max_in_flight: 1,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: false,
        log_post_level: false,
    };
    match run_plain(&dev, &meta, &plain, Instant::now()) {
        Err(SearchError::Checks(ChecksRefusal::DroppedChecks)) => {}
        other => panic!("run_plain: expected a refusal, got {:?}", other.err()),
    }
    let mut compact = MockDeviceCompact::new(|s| vec![s], |s| s + 1, |_| 0, 100, 100, 100);
    let cfg = DeviceCompactConfig {
        slots: 100,
        frontier: 100,
        cands: 100,
        buckets: cset::MIN_NB,
        levels: false,
        progress: None,
    };
    match run_device_compact(&mut compact, &meta, &cfg, Instant::now()) {
        Err(SearchError::Stopped(why)) => assert_eq!(
            why,
            "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it"
        ),
        other => panic!(
            "run_device_compact: expected a refusal, got {:?}",
            other.err()
        ),
    }
    let mut adapter = SpillAdapter::new(MockSpill::new(|_| 0..1, 4));
    let err = run_host_compact(&mut adapter, &meta, 1, false)
        .err()
        .expect("run_host_compact refuses");
    assert_eq!(
        err.to_string(),
        "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it"
    );
    let dir = tempfile::tempdir().unwrap();
    let spill = SpillConfig {
        dir: dir.path().to_path_buf(),
        ram: 0,
    };
    let err = run_spill(&mut adapter, &meta, &spill, 1, false)
        .err()
        .expect("run_spill refuses");
    assert_eq!(
        err.to_string(),
        "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it"
    );
}

struct UntouchedTraceDev;

impl crate::trace::TraceDevice for UntouchedTraceDev {
    type Uploaded = ();
    type Error = SearchError;

    fn stopped_error(msg: String) -> Self::Error {
        SearchError::Stopped(msg)
    }

    fn wide_keys(&self) -> bool {
        false
    }

    fn initial_stream(&mut self) -> Result<Option<Vec<warpspec_trace::Candidate>>, Self::Error> {
        panic!("initial_stream must not run on an incomplete model")
    }

    fn emit_ordered(
        &mut self,
        _: &Self::Uploaded,
        _: &warpspec_trace::twopass::OrderedOffsets,
        _: usize,
        _: usize,
    ) -> Result<Vec<warpspec_trace::Row>, Self::Error> {
        panic!("emit_ordered must not run on an incomplete model")
    }

    fn eval(&mut self, _: &[u64], _: usize) -> Result<(Vec<u64>, Vec<u32>), Self::Error> {
        panic!("eval must not run on an incomplete model")
    }

    fn count(
        &mut self,
        _: &[u64],
        _: usize,
    ) -> Result<(Self::Uploaded, crate::trace::TraceCounts), Self::Error> {
        panic!("count must not run on an incomplete model")
    }

    fn emit(
        &mut self,
        _: &Self::Uploaded,
        _: &warpspec_trace::twopass::Offsets,
        _: usize,
        _: usize,
    ) -> Result<warpspec_trace::twopass::Emitted, Self::Error> {
        panic!("emit must not run on an incomplete model")
    }
}

#[test]
fn shared_tracer_refuses_models_with_incomplete_checks() {
    let mut dropped = base_meta(vec![0], vec![]);
    dropped.dropped_checks = true;
    let mut skipped = base_meta(vec![0], vec![]);
    skipped.pruned = Pruned::Skipped;
    for (meta, expected) in [
        (
            dropped,
            "the model was lowered for a probe without an INVARIANT or PROPERTY TLC checks, so no verdict comes from it",
        ),
        (
            skipped,
            "the model's kernels skip the checks TLC makes on the states its CONSTRAINT or ACTION_CONSTRAINT prunes; generate it again with this warpspec",
        ),
    ] {
        match crate::trace::Tracer::new(UntouchedTraceDev, &meta, 4) {
            Err(SearchError::Stopped(why)) => assert_eq!(why, expected),
            other => panic!("Tracer::new: expected refusal, got {:?}", other.err()),
        }
    }
}

#[test]
fn seed_resolution_refuses_incomplete_device_results() {
    use warpspec_lir::meta::{InitError, Stop};
    let meta = base_meta(vec![1, 2], vec!["Safe"]);
    let result = crate::resolve_init_stop(&meta, Stop::invariant(1), |_| {
        Ok::<_, InitError>((vec![10], vec![1, 0]))
    });
    assert_eq!(
        result,
        Err(InitError::Length {
            table: "fingerprints",
            expected: 2,
            actual: 1
        })
    );
}

fn plain_cfg(slots: u64, max_slots: u64) -> PlainConfig {
    PlainConfig {
        slots,
        max_slots,
        frontier: 16,
        max_frontier: 16,
        batch: 4,
        grow_load: 2.0,
        fourfold_below: 1 << 26,
        max_in_flight: 1,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: false,
        log_post_level: false,
    }
}

/// A drained search reads as its closing totals with Init's generated states, a full buffer
/// as its capacity kind, and a failed check as the stop an ordered walk resolves
#[test]
fn a_plain_outcome_reads_as_one_typed_end() {
    use crate::bfs::PlainEnd;
    use warpspec_abi::search_counts::WorkerStop;

    let chain = |bad: u32| MockBfsModel {
        succ: |s| if s < 5 { vec![s + 1] } else { vec![s] },
        fp: |s| s + 1,
        inv: if bad == 0 {
            |_| 0
        } else {
            |s| u32::from(s == 3)
        },
        deadlock: true,
        mem_words: 0,
    };
    let mut meta = base_meta(vec![0, 0], vec!["Safe"]);
    // a third initial state the CONSTRAINT pruned passes every check, so no table lists it
    meta.init_generated = 3;
    let out = run_plain(&chain(0), &meta, &plain_cfg(64, 64), Instant::now()).unwrap();
    assert_eq!(
        out.end(&meta).unwrap(),
        PlainEnd::Finished {
            totals: WorkerStop {
                initial: 3,
                generated: out.totals.gen_all,
                distinct: 6,
                queue: 0,
                diameter: 6,
            },
            seeded: 2,
        }
    );
    assert_eq!(out.totals.gen_all, 3 + 6);

    let out = run_plain(&chain(1), &meta, &plain_cfg(64, 64), Instant::now()).unwrap();
    match out.end(&meta).unwrap() {
        PlainEnd::Failed { stop, partial } => {
            assert_eq!((stop.err, stop.inv, stop.init), (ERR_INVARIANT, 1, None));
            assert_eq!(partial.depth, out.totals.depth);
        }
        other => panic!("expected a failed check, got {other:?}"),
    }

    let out = run_plain(&chain(0), &meta, &plain_cfg(2, 2), Instant::now()).unwrap();
    assert!(matches!(
        out.end(&meta).unwrap(),
        PlainEnd::Capacity {
            kind: crate::CapacityKind::TableFull,
            ..
        }
    ));
}

/// An Init that generated nothing is the empty search, never a search whose counts it
/// contradicts, and stop words no kernel writes settle nothing
#[test]
fn empty_init_and_impossible_stops_are_typed() {
    use crate::Inconsistency;
    use crate::bfs::{PlainEnd, PlainOutcome};

    let mut meta = base_meta(Vec::new(), vec!["Safe"]);
    meta.init_generated = 0;
    let outcome = |totals: crate::Totals, stop: Option<Stop>| PlainOutcome {
        totals,
        stop,
        device: "mock".into(),
        setup_s: 0.0,
        seconds: 0.0,
        gpu_s: 0.0,
        slots: 0,
        frontier: 0,
        per_level: Vec::new(),
        table_grows: Vec::new(),
        frontier_grows: Vec::new(),
        frontier_restarts: Vec::new(),
    };
    assert_eq!(
        outcome(crate::Totals::default(), None).end(&meta).unwrap(),
        PlainEnd::EmptyInit
    );
    // Init generated one state and CONSTRAINT pruned it: depth is 1 even with no kept states
    let mut pruned_meta = base_meta(Vec::new(), vec!["Safe"]);
    pruned_meta.init_generated = 1;
    let pruned_model = MockBfsModel {
        succ: |_| vec![],
        fp: |s| s + 1,
        inv: |_| 0,
        deadlock: true,
        mem_words: 0,
    };
    let pruned_out = run_plain(
        &pruned_model,
        &pruned_meta,
        &plain_cfg(64, 64),
        Instant::now(),
    )
    .unwrap();
    assert_eq!(pruned_out.totals.depth, 0);
    assert_eq!(
        pruned_out.end(&pruned_meta).unwrap(),
        PlainEnd::Finished {
            totals: warpspec_abi::search_counts::WorkerStop {
                initial: 1,
                generated: 1,
                distinct: 0,
                queue: 0,
                diameter: 1,
            },
            seeded: 0,
        }
    );
    let counted = crate::Totals {
        distinct: 1,
        gen_all: 1,
        ..crate::Totals::default()
    };
    assert!(matches!(
        outcome(counted, None).end(&meta),
        Err(SearchError::Inconsistent(Inconsistency::EmptyInitCounted {
            generated: 1,
            distinct: 1
        }))
    ));
    assert!(matches!(
        outcome(counted, Some(Stop::new(0, 0))).end(&meta),
        Err(SearchError::Inconsistent(Inconsistency::EmptyStop))
    ));
    assert!(matches!(
        outcome(counted, Some(Stop::new(1 << 40 | ERR_INVARIANT, 1))).end(&meta),
        Err(SearchError::Inconsistent(Inconsistency::UnknownBits(bits))) if bits == 1 << 40
    ));
    // a buffer that filled settles the level before the check failure it recorded
    assert!(matches!(
        outcome(counted, Some(Stop::new(ERR_SET_FULL | ERR_INVARIANT, 1))).end(&meta),
        Ok(PlainEnd::Capacity {
            kind: crate::CapacityKind::CompactSetFull,
            ..
        })
    ));
    meta.init_generated = 1;
    meta.init = Vec::new();
    meta.init_at = vec![3];
    assert!(matches!(
        outcome(counted, None).end(&meta),
        Err(SearchError::Init(_))
    ));
}

#[test]
fn ordered_init_distinguishes_pruning_from_a_bad_generated_count() {
    use crate::trace::OrderedRecordError;

    let device = || MockTrace {
        succ: |_| vec![],
        inv: |_| 0,
    };
    for init in [vec![], vec![7, 7]] {
        let mut meta = base_meta(init, vec!["Safe"]);
        let mut tracer = Tracer::new(device(), &meta, 1).unwrap();
        let stream = tracer.ordered_init().unwrap().unwrap();
        assert_eq!(stream.len(), meta.init.len());
        for candidate in stream {
            assert_eq!(
                candidate,
                warpspec_trace::Candidate::Kept {
                    state: vec![7],
                    key: 8,
                    code: 0
                }
            );
        }
        meta.init_generated += 1;
        let mut tracer = Tracer::new(device(), &meta, 1).unwrap();
        assert!(matches!(
            tracer.ordered_init(),
            Err(SearchError::OrderedRecord(OrderedRecordError::PrunedInit))
        ));
    }
    let mut bad = base_meta(vec![7, 7], vec![]);
    bad.init_generated = 1;
    assert!(matches!(
        bad.init_emission(),
        Err(warpspec_lir::meta::InitError::Generated {
            generated: 1,
            listed: 2
        })
    ));
    assert!(matches!(
        Tracer::new(device(), &bad, 1),
        Err(SearchError::Stopped(_))
    ));
}
