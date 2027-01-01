//! A liveness device that records a graph and runs each product sweep by its definition, one
//! cell at a time, sharing no fixpoint code with the kernels.

use std::borrow::Cow;
use std::collections::HashMap;

use eyre::Result;
use warpspec_lir::meta::{Check, LiveMeta};

use crate::abi::{
    ERR_TABLE_FULL, F_CYCLIC, HERE, NEED_ACCEPT, NEED_ANY_EDGE, NEED_CELL, NEED_DISABLED,
    NEED_TAKEN, NONE, P_ACTIVE, P_AGAIN, P_CHANGED, P_CUR, P_FOUND, P_HIT, P_HIT_U, P_HIT_V,
    P_NODES, P_ROOT, P_START, P_WORDS, fair_bit, flag_words,
};
use crate::error::LiveError;
use crate::live::{LiveDevice, RecCtl, Sweep, SweepArgs};

mod fixpoints;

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
                            let internal = chk.nodes[q as usize].succ.iter().any(|&q2| {
                                self.comp[(t * k + q2) as usize] == r
                                    && self.state_ok(q2 as usize, t)
                            });
                            if !internal {
                                continue;
                            }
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
                                if taken {
                                    continue;
                                }
                                if f.strong && en {
                                    bad_sf = true;
                                    let b = fair_bit(n_acc, j as u32, 3);
                                    self.flags[base + (b / 32) as usize] |= 1 << (b % 32);
                                } else if !f.strong && !dis {
                                    bad_wf = true;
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
