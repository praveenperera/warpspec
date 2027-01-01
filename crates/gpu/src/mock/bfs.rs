//! A plain search device over ordinary functions. It runs each level's states in reverse where
//! the kernels would race, and holds its buffers to a budget of words, so every allocation a
//! driver can be refused is one a test can refuse.

use std::cell::RefCell;
use std::collections::HashSet;

use warpspec_abi::INV_OVERFLOW;
use warpspec_lir::meta::ModelMeta;

use super::{FpFn, InvFn, SuccFn};
use crate::abi::{
    ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_TABLE_FULL, STOP_DONE,
    STOP_PAUSE,
};
use crate::bfs::{
    BfsControl, BfsDevice, BfsStats, MIN_SYM_CANDS, SymCommitResult, SymExpandResult, first_fit,
    growth_sizes,
};
use crate::error::SearchError;
use crate::init_pruned_stop;

mod keys;
mod ordered;
mod outcome;
mod unordered;

pub(super) struct MockBfsModel {
    pub(super) succ: SuccFn,
    pub(super) fp: FpFn,
    /// The state whose fingerprint traps
    pub(super) keyless: Option<u64>,
    pub(super) inv: InvFn,
    pub(super) deadlock: bool,
    /// Simulated memory budget in words (0 = unlimited)
    pub(super) mem_words: u64,
}

impl Default for MockBfsModel {
    fn default() -> Self {
        Self {
            succ: |s| vec![s],
            fp: |s| s + 1,
            keyless: None,
            inv: |_| 0,
            deadlock: false,
            mem_words: 0,
        }
    }
}

impl MockBfsModel {
    /// A state's key, or None when evaluating it traps
    fn key(&self, s: u64) -> Option<u64> {
        (self.keyless != Some(s)).then(|| (self.fp)(s))
    }
}

pub(super) struct MockBfsState {
    front: [Vec<u64>; 2],
    frontier_cap: u64,
    /// Open-addressed hash table of `slots` entries (None = empty)
    table: HashSet<u64>,
    slots: u64,
    ctl: BfsControl,
    stats: BfsStats,
    /// True after `resume(refill=true)` so the retried level appends to its partial `next`
    refilling: bool,
    /// Words the table and frontiers hold of the budget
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
            sym_cand_cap: frontier.max(MIN_SYM_CANDS),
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
                let Some(fp) = self.key(s) else {
                    st.stats.err |= ERR_ENCODING;
                    return;
                };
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
        st.sym_cand_cap = new_f.max(MIN_SYM_CANDS);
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
        Ok(init
            .iter()
            .map(|&s| {
                self.key(s)
                    .map_or((0, INV_OVERFLOW), |fp| (fp, (self.inv)(s)))
            })
            .unzip())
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
                let Some(fp) = self.key(t) else {
                    res.err |= ERR_ENCODING;
                    continue;
                };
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
