//! CPU devices with deliberately small tables and independently counted trace rows

use color_eyre::eyre;
use std::cell::RefCell;
use std::collections::HashSet;
use std::time::{Duration, Instant};
use warpspec_abi::{RaisedKind, SATURATED};
use warpspec_gpu::abi::{
    ERR_DEADLOCK, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_TABLE_FULL, STOP_DONE,
};
use warpspec_gpu::bfs::{
    BfsControl, BfsDevice, BfsStats, PlainConfig, SymCommitResult, SymExpandResult, run_plain,
};
use warpspec_gpu::compact::{HostCompactOutcome, run_host_compact};
use warpspec_gpu::dense::plain_key;
use warpspec_gpu::spill::{SpanExpand, SpillAdapter, SpillDevice, SpillOutcome, run_spill};
use warpspec_gpu::trace::{TraceCounts, TraceDevice, Tracer};
use warpspec_gpu::{CapacityKind, Full, LevelStop, Limit, SearchEnd, SearchError, Totals};
use warpspec_lir::admission::Admitted;
use warpspec_lir::meta::{CheckCoverage, ModelMeta, PrunedChecks, PrunedCodes, Stop};
use warpspec_store::cset;
use warpspec_store::dense::{AtomicBitmap, Insert};
use warpspec_store::spill::{Config, Faults, Misses};
use warpspec_trace::row::{Event, Kept, RowEnd};
use warpspec_trace::twopass::{Emitted, NO_SITE, NO_SLOT, Offsets, OrderedOffsets};
use warpspec_trace::{Build, Candidate, Expand, OrderedEnd, Row, reconstruct_ordered};

fn model() -> ModelMeta {
    ModelMeta {
        name: "Graph".into(),
        words: 1,
        init: vec![1, 2],
        init_generated: 2,
        check_deadlock: true,
        invariant_names: vec!["Safe".into()],
        inv_eval_error: warpspec_abi::INV_EVAL_ERROR,
        inv_overflow: warpspec_abi::INV_OVERFLOW,
        liveness: None,
        runtime: None,
        uses_intern: false,
        invariant_failed: false,
        checks: CheckCoverage::Complete(PrunedChecks::Lowered(PrunedCodes::canonical(vec![]))),
        init_at: vec![],
        unkeyed_init: vec![],
        tlc_action_ids: vec![0, 1, 2],
        cursor_words: 1,
        symmetry: false,
        view: false,
        view_init_error: false,
        inv_one_code: true,
        dense_key_bits: 3,
        int_bits: 64,
    }
}

fn children(s: u64) -> &'static [u64] {
    match s {
        1 => &[3, 3, 4],
        2 => &[3, 4],
        3 => &[3],
        4 => &[4],
        _ => unreachable!(),
    }
}

const TOTALS: Totals = Totals {
    init: 2,
    gen_all: 9,
    gen_in: 7,
    distinct: 4,
    depth: 2,
    widest: 2,
};

struct Plain {
    fail_at: Option<u64>,
}

enum Table {
    Dense(AtomicBitmap),
    Hash { slots: u64, keys: HashSet<u64> },
}

impl Table {
    fn insert(&mut self, key: u64) -> Insert {
        match self {
            Self::Dense(table) => table.insert(key),
            Self::Hash { keys, .. } if keys.contains(&key) => Insert::Present,
            Self::Hash { slots, keys } if keys.len() as u64 == *slots => Insert::Outside,
            Self::Hash { keys, .. } => {
                keys.insert(key);
                Insert::Added
            }
        }
    }
}

struct State {
    frontier: u64,
    table: Table,
    candidate: u64,
    cur: Vec<u64>,
    ctl: BfsControl,
    stats: BfsStats,
}

impl BfsDevice for Plain {
    type State = RefCell<State>;
    type InFlight = ();
    type Error = SearchError;

    fn device_name(&self) -> String {
        "mock".into()
    }
    fn stopped_error(msg: String) -> SearchError {
        SearchError::Stopped(msg)
    }
    fn is_capacity_error(_: &SearchError) -> bool {
        false
    }
    fn init_state(
        &self,
        slots: u64,
        frontier: u64,
        m: &ModelMeta,
    ) -> Result<Self::State, SearchError> {
        let table = match plain_key(m, true, 8) {
            Some(key) => Table::Dense(AtomicBitmap::new(key)),
            None if m.symmetry || m.live() => Table::Hash {
                slots,
                keys: HashSet::new(),
            },
            None => panic!("expected a bitmap"),
        };
        Ok(RefCell::new(State {
            frontier,
            table,
            candidate: 0,
            cur: m.init.clone(),
            ctl: BfsControl::default(),
            stats: BfsStats::default(),
        }))
    }
    fn submit_batch(
        &self,
        state: &Self::State,
        start: u64,
        count: u64,
        _: u64,
        _: bool,
        _: u64,
        _: u64,
    ) -> Result<(), SearchError> {
        let mut s = state.borrow_mut();
        for level in start..start + count {
            if s.ctl.stopped != 0 {
                break;
            }
            assert_eq!(s.ctl.depth, level);
            let parents = std::mem::take(&mut s.cur);
            for p in parents {
                let row = if level == 0 {
                    std::slice::from_ref(&p)
                } else {
                    children(p)
                };
                for &child in row {
                    if level != 0 {
                        s.stats.gen_all += 1;
                        s.stats.gen_in += 1;
                    }
                    match s.table.insert(child) {
                        Insert::Present => (),
                        Insert::Outside => s.stats.err |= ERR_TABLE_FULL,
                        Insert::Added => {
                            s.stats.added += 1;
                            s.cur.push(child);
                            if self.fail_at == Some(child) {
                                s.stats.err |= ERR_INVARIANT;
                                s.stats.inv = 1;
                            }
                        }
                    }
                }
            }
            s.ctl.n = s.cur.len() as u64;
            if level == 1 && s.frontier == 2 {
                s.stats.err |= ERR_FRONTIER_FULL | ERR_DEADLOCK;
            }
            if s.cur.is_empty() || s.stats.err != 0 {
                s.ctl.stopped = STOP_DONE;
            } else {
                s.ctl.depth += 1;
                s.ctl.widest = s.ctl.widest.max(s.ctl.n);
            }
        }
        Ok(())
    }
    fn wait_batch(&self, _: ()) -> Result<f64, SearchError> {
        Ok(0.)
    }
    fn poll_stopped(&self, s: &Self::State) -> Result<bool, SearchError> {
        Ok(s.borrow().ctl.stopped != 0)
    }
    fn read_control(&self, s: &Self::State) -> Result<BfsControl, SearchError> {
        Ok(s.borrow().ctl)
    }
    fn read_stats(&self, s: &Self::State) -> Result<BfsStats, SearchError> {
        Ok(s.borrow().stats)
    }
    fn grow_table(
        &self,
        _: &mut Self::State,
        _: u64,
        _: u64,
    ) -> Result<Option<(u64, f64)>, SearchError> {
        unreachable!()
    }
    fn grow_frontier(
        &self,
        _: &mut Self::State,
        _: u64,
        _: usize,
        _: u64,
    ) -> Result<Option<u64>, SearchError> {
        unreachable!()
    }
    fn resume(&self, _: &mut Self::State, _: &BfsControl, _: bool) -> Result<(), SearchError> {
        unreachable!()
    }
    fn eval_init(&self, _: &[u64]) -> Result<(Vec<u64>, Vec<u32>), SearchError> {
        unreachable!()
    }
    fn sym_cand_cap(&self, _: &Self::State) -> u64 {
        1
    }
    fn sym_expand_span(
        &self,
        state: &mut Self::State,
        _: usize,
        offset: u64,
        n: u64,
    ) -> Result<SymExpandResult, SearchError> {
        // two parents force a split, each has one candidate
        state.get_mut().candidate = offset + 3;
        Ok(SymExpandResult {
            n_cand: n,
            gen_all: n,
            gen_in: n,
            ..Default::default()
        })
    }
    fn sym_read_candidates(
        &self,
        state: &Self::State,
        n: u64,
    ) -> Result<(Vec<u64>, Vec<u64>), SearchError> {
        assert_eq!(n, 1);
        Ok((vec![state.borrow().candidate], vec![0]))
    }
    fn sym_commit_winners(
        &self,
        state: &mut Self::State,
        _: usize,
        _: u64,
        winners: &[u32],
    ) -> Result<SymCommitResult, SearchError> {
        assert_eq!(winners, [0]);
        let s = state.get_mut();
        let mut result = SymCommitResult::default();
        match s.table.insert(s.candidate) {
            Insert::Outside => result.err = ERR_TABLE_FULL,
            Insert::Added => {
                result.added = 1;
                if self.fail_at == Some(s.candidate) {
                    result.err = ERR_INVARIANT;
                    result.inv = 1;
                }
            }
            Insert::Present => unreachable!(),
        }
        Ok(result)
    }
}

fn plain_config(batch: u32, max_in_flight: usize) -> PlainConfig {
    PlainConfig {
        slots: 3,
        max_slots: 3,
        frontier: 8,
        max_frontier: 8,
        batch,
        grow_load: 1.,
        fourfold_below: 8,
        max_in_flight,
        progress_every: Duration::ZERO,
        levels: false,
        progress: None,
        log2_grows: false,
        log_post_level: false,
    }
}

#[path = "../crates/cranelift/tests/support/ir.rs"]
mod fixtures;

#[test]
fn lowered_liveness_can_size_the_graph() {
    let live = warpspec_lir::lower_module(
        fixtures::live_increment(),
        "increment",
        warpspec_lir::Dialect::Msl,
    )
    .unwrap();
    let mut m = model();
    m.checks = CheckCoverage::UNPRUNED;
    m.liveness = live.meta().liveness.clone();
    assert!(m.live());
    let cfg = PlainConfig {
        slots: 8,
        max_slots: 8,
        ..plain_config(1, 1)
    };
    let out = run_plain(
        &Plain { fail_at: None },
        Admitted::check(&m).unwrap(),
        &cfg,
        Instant::now(),
    )
    .unwrap();
    assert_eq!(out.stop, None);
    assert_eq!(out.totals, TOTALS);
}

#[test]
fn frontier_loss_with_a_deadlock_restarts_from_init() {
    let m = model();
    let cfg = PlainConfig {
        frontier: 2,
        max_frontier: 4,
        ..plain_config(1, 1)
    };
    let out = run_plain(
        &Plain { fail_at: None },
        Admitted::check(&m).unwrap(),
        &cfg,
        Instant::now(),
    )
    .unwrap();
    assert_eq!(out.frontier_restarts.len(), 1);
    assert_eq!(out.frontier, 4);
    assert_eq!(out.stop, None);
    assert_eq!(out.totals, TOTALS);
}

#[test]
fn dense_batches_preserve_duplicates_and_never_settle_an_incomplete_level() {
    for (batch, max_in_flight) in [(1, 1), (1, 2), (16, 2)] {
        let cfg = plain_config(batch, max_in_flight);
        let mut m = model();
        let run = |m: &ModelMeta, fail_at| {
            run_plain(
                &Plain { fail_at },
                Admitted::check(m).unwrap(),
                &cfg,
                Instant::now(),
            )
            .unwrap()
        };
        let out = run(&m, None);
        assert_eq!(out.totals, TOTALS);
        assert!(matches!(
            out.ended().read(&m),
            Ok(SearchEnd::Finished { seeded: 2, .. })
        ));
        assert!(
            matches!(run(&m,Some(3)).ended().read(&m),Ok(SearchEnd::Failed {stop, ..}) if stop == Stop::invariant(1))
        );
        // the first span fits exactly, the second cannot enter the table
        m.symmetry = true;
        let before = run(&m, Some(3));
        assert_eq!(before.stop, Some(Stop::invariant(1)));
        assert_eq!(before.totals.gen_all, 3);
        assert_eq!(run(&m, Some(4)).stop, Some(Stop::new(ERR_TABLE_FULL, 0)));
        m.symmetry = false;
        m.dense_key_bits = 2;
        for fail_at in [None, Some(3)] {
            let out = run(&m, fail_at);
            assert_eq!(out.stop.unwrap().err & ERR_TABLE_FULL, ERR_TABLE_FULL);
            assert_eq!(
                out.ended().read(&m).unwrap(),
                SearchEnd::Capacity {
                    kind: CapacityKind::TableFull,
                    failed: fail_at.is_some(),
                    partial: Some(out.totals),
                }
            );
        }
    }
}

struct Compact {
    candidate_limit: u64,
    chunk: usize,
    slots: usize,
    fail_at: Option<u64>,
    seen: HashSet<u64>,
    level: HashSet<u64>,
    candidates: Vec<u64>,
}

impl SpillDevice for Compact {
    type Error = eyre::Report;
    fn words(&self) -> usize {
        1
    }
    fn chunk(&self) -> usize {
        self.chunk
    }
    fn cands(&self) -> u64 {
        self.candidate_limit
    }
    fn level_slots(&self) -> u64 {
        self.slots as u64
    }
    fn geo(&self) -> cset::Geo {
        cset::Geo::new(cset::MIN_NB)
    }
    fn insert_batch_limit(&self) -> usize {
        self.chunk
    }
    fn clear_level_table(&mut self) -> eyre::Result<()> {
        self.level.clear();
        Ok(())
    }
    fn expand_span(
        &mut self,
        words: &[u64],
        seed: bool,
        _: &mut Misses,
    ) -> eyre::Result<SpanExpand> {
        let mut result = SpanExpand::default();
        self.candidates.clear();
        for p in words {
            let row = if seed {
                std::slice::from_ref(p)
            } else if self.candidate_limit == 1 && *p == 2 {
                &[3, 4, 5]
            } else {
                children(*p)
            };
            for &s in row {
                if !seed {
                    result.gen_all += 1;
                    result.gen_in += 1;
                }
                if self.level.contains(&s) {
                    continue;
                }
                if self.level.len() == self.slots {
                    result.err |= ERR_TABLE_FULL;
                    continue;
                }
                self.level.insert(s);
                self.candidates.push(s);
                result.n_cand += 1;
                result.added += 1;
            }
        }
        Ok(result)
    }
    fn filter_misses(&mut self, n: u64, out: &mut Misses) -> eyre::Result<()> {
        for &s in &self.candidates[..n as usize] {
            if !self.seen.contains(&s) {
                out.words.push(s);
                out.fps.push(s);
            }
        }
        Ok(())
    }
    fn check_chunk(&mut self, words: &[u64]) -> eyre::Result<Faults> {
        assert!(words.len() <= self.chunk);
        Ok(if self.fail_at.is_some_and(|s| words.contains(&s)) {
            Faults {
                err: ERR_INVARIANT,
                inv: 1,
            }
        } else {
            Faults::default()
        })
    }
    fn insert_batch(&mut self, _: &[u64], fps: &[u64]) -> eyre::Result<u64> {
        self.seen.extend(fps);
        Ok(0)
    }
    fn flush_hot_buckets(
        &mut self,
        _: u64,
        f: &mut dyn FnMut(Vec<u64>) -> eyre::Result<()>,
    ) -> eyre::Result<()> {
        f(self.seen.drain().collect())
    }
    fn eval_init(&self, _: &[u64]) -> eyre::Result<(Vec<u64>, Vec<u32>)> {
        unreachable!()
    }
}

#[test]
fn compact_and_spill_replay_only_complete_levels_across_chunks() {
    for chunk in [1, 16] {
        for (slots, fail_at, candidate_limit) in [
            (4, None, 16),
            (2, Some(3), 16),
            (1, None, 16),
            (1, Some(3), 16),
            // parent zero fills the candidate buffer, then parent one fills the level table
            (2, None, 1),
        ] {
            let adapter = || {
                SpillAdapter::new(Compact {
                    candidate_limit,
                    chunk,
                    slots,
                    fail_at,
                    seen: HashSet::new(),
                    level: HashSet::new(),
                    candidates: vec![],
                })
            };
            let m = model();
            let dir = tempfile::tempdir().unwrap();
            let cfg = Config {
                dir: dir.path().to_owned(),
                ram: 0,
            };
            let spilled =
                match run_spill(&mut adapter(), Admitted::check(&m).unwrap(), &cfg, 1, false)
                    .unwrap()
                {
                    SpillOutcome::Done { totals, .. } => Ok(totals),
                    SpillOutcome::SpanLimit(limit) => {
                        Err(LevelStop::Capacity(limit.capacity_kind()))
                    }
                    SpillOutcome::Stopped(stop) => Err(LevelStop::try_from(stop).unwrap()),
                };
            let compact =
                match run_host_compact(&mut adapter(), Admitted::check(&m).unwrap(), 1, false) {
                    Ok(HostCompactOutcome::Done { totals, .. }) => Ok(totals),
                    Ok(HostCompactOutcome::Stopped { stop }) => {
                        Err(LevelStop::try_from(stop).unwrap())
                    }
                    Err(e) => {
                        assert_eq!(
                            e.downcast_ref::<Limit>(),
                            Some(&Limit::Span(Full::LevelTable))
                        );
                        Err(LevelStop::Capacity(CapacityKind::TableFull))
                    }
                };
            let expected = if slots == 1 || candidate_limit == 1 {
                Err(LevelStop::Capacity(CapacityKind::TableFull))
            } else if fail_at.is_some() {
                Err(LevelStop::Replay(Stop::invariant(1)))
            } else {
                Ok(TOTALS)
            };
            assert_eq!(spilled, expected);
            assert_eq!(compact, expected);
        }
    }
}

const COPIES: u32 = 65_537;

#[derive(Clone, Copy)]
enum Replay {
    Complete,
    Short,
    Saturated,
    SaturatedKept,
    SaturatedPruned,
}

impl Replay {
    fn row(parent: u64) -> Row {
        let build = |slot, copy, result| Build {
            slot,
            copy,
            cursor: vec![0],
            result,
        };
        let kept = |code| Candidate::Kept {
            state: vec![10],
            key: 10,
            code,
        };
        let pruned = |code| Candidate::Pruned {
            state: vec![11],
            code,
        };
        match parent {
            1 => vec![],
            2 => vec![build(
                0,
                0,
                Candidate::Fault {
                    state: vec![None],
                    site: 7,
                    raised: RaisedKind::Core,
                },
            )],
            3 => vec![build(0, 0, kept(1))],
            4 => vec![
                build(0, 0, pruned(0)),
                build(1, 0, pruned(1)),
                build(2, 0, kept(1)),
            ],
            5 => (0..COPIES).map(|copy| build(0, copy, kept(0))).collect(),
            6 => vec![build(0, 0, pruned(0))],
            _ => unreachable!(),
        }
    }
}

impl TraceDevice for Replay {
    type Error = SearchError;
    type Uploaded = Vec<u64>;
    fn stopped_error(msg: String) -> SearchError {
        SearchError::Stopped(msg)
    }
    fn wide_keys(&self) -> bool {
        false
    }
    fn initial_stream(&mut self) -> Result<Option<Vec<Candidate>>, SearchError> {
        Ok(None)
    }
    fn eval(&mut self, states: &[u64], n: usize) -> Result<(Vec<u64>, Vec<u32>), SearchError> {
        Ok((states.to_vec(), vec![0; n]))
    }
    fn count(&mut self, states: &[u64], n: usize) -> Result<(Vec<u64>, TraceCounts), SearchError> {
        let mut counts = TraceCounts {
            generated: vec![1; n],
            kids: vec![0; n],
            npruned: vec![0; n],
            over: vec![NO_SLOT; n],
            site: vec![NO_SITE; n],
        };
        for (i, &p) in states.iter().enumerate() {
            match p {
                1 => counts.generated[i] = 0,
                2 => {
                    counts.over[i] = 0;
                    counts.site[i] = 7;
                }
                3 => counts.kids[i] = 1,
                4 => {
                    counts.generated[i] = 3;
                    counts.kids[i] = 1;
                    counts.npruned[i] = 1;
                }
                5 => {
                    counts.generated[i] = COPIES;
                    counts.kids[i] = COPIES;
                }
                6 => (),
                _ => unreachable!(),
            }
        }
        match self {
            Self::Saturated => counts.generated[n - 1] = SATURATED,
            Self::SaturatedKept => counts.kids[n - 1] = SATURATED,
            Self::SaturatedPruned => counts.npruned[n - 1] = SATURATED,
            Self::Short | Self::Complete => (),
        }
        Ok((states.to_owned(), counts))
    }
    fn emit_ordered(
        &mut self,
        states: &Vec<u64>,
        o: &OrderedOffsets,
        _: usize,
        _: usize,
    ) -> Result<Vec<Row>, SearchError> {
        assert!(matches!(self, Self::Complete | Self::Short));
        let mut builds: Row = states[..o.ends().len()]
            .iter()
            .copied()
            .flat_map(Self::row)
            .collect();
        if matches!(self, Self::Short) {
            builds.pop();
        }
        o.rows(builds).map_err(|e| SearchError::Stopped(e.into()))
    }
    fn emit(
        &mut self,
        states: &Vec<u64>,
        o: &Offsets,
        _: usize,
        _: usize,
    ) -> Result<Emitted, SearchError> {
        assert!(matches!(self, Self::Complete | Self::Short));
        let mut out = Emitted::default();
        for b in states[..o.done].iter().copied().flat_map(Self::row) {
            match b.result {
                Candidate::Kept { state, key, code } => {
                    out.kids.words.extend(state);
                    out.kids.fingerprints.push(key);
                    out.kids.codes.push(code);
                    out.slots.push(b.slot);
                }
                Candidate::Pruned { code, .. } if code != 0 => {
                    out.pruned_codes.push(code);
                    out.pruned_slots.push(b.slot);
                    out.pruned_after.push(0);
                    out.pruned_its.extend(b.cursor);
                }
                _ => (),
            }
        }
        if matches!(self, Self::Short) {
            out.pruned_codes.clear();
        }
        Ok(out)
    }
}

#[test]
fn first_event_is_in_parent_and_build_order_even_with_discarded_states() {
    for roots in [[1, 2], [2, 1], [3, 2], [4, 3], [6, 1], [5, 4]] {
        let mut m = model();
        m.init = roots.into();
        let run = |chunk| {
            reconstruct_ordered(
                &mut Tracer::new(Replay::Complete, Admitted::check(&m).unwrap(), chunk).unwrap(),
                32,
            )
            .unwrap()
        };
        let path = run(1);
        assert_eq!(path, run(32));
        match roots[0] {
            1 | 6 => {
                assert_eq!(path.end, OrderedEnd::Deadlock);
                assert_eq!(path.initial(), usize::from(roots[0] == 6));
            }
            2 => assert!(matches!(
                path.edges().last().unwrap().result,
                Candidate::Fault { site: 7, .. }
            )),
            3 => assert!(matches!(
                path.edges().last().unwrap().result,
                Candidate::Kept { code: 1, .. }
            )),
            4 | 5 => {
                assert!(matches!(
                    path.edges().last().unwrap().result,
                    Candidate::Pruned { code: 1, .. }
                ));
                assert_eq!(path.steps(), &[(usize::from(roots[0] == 5), 1)]);
                if roots[0] == 5 {
                    assert_eq!(path.rows()[0].len(), COPIES as usize);
                    assert_eq!(path.counts.generated, u64::from(COPIES) + 4);
                    assert_eq!(path.counts.distinct, 3);
                }
            }
            _ => unreachable!(),
        }
    }
}

fn kept(slot: u32, code: u32) -> Event<'static> {
    Event::Kept {
        slot,
        kid: Kept {
            state: &[10],
            key: 10,
            code,
        },
    }
}

fn complete(dead: bool) -> RowEnd {
    RowEnd::Complete {
        dead,
        overflow: None,
    }
}

#[test]
fn count_and_emit_agree_for_duplicate_and_pruned_rows() {
    let mut tracer = Tracer::new(Replay::Complete, Admitted::check(&model()).unwrap(), 8).unwrap();
    let parents = [5, 4, 6, 1];
    let mut batch = tracer
        .expand(&parents)
        .unwrap()
        .rows(1, parents.len())
        .unwrap();

    let mut row = batch.next_row().unwrap();
    assert_eq!(row.parent(), 0);
    let mut copies = 0;
    for event in row.events() {
        assert_eq!(event, kept(0, 0));
        copies += 1;
    }
    assert_eq!(copies, COPIES);
    assert_eq!(row.finish(), Ok(complete(false)));

    let mut row = batch.next_row().unwrap();
    assert_eq!(row.parent(), 1);
    {
        let mut events = row.events();
        let Some(Event::Pruned(pruned)) = events.next() else {
            panic!("the pruned successor comes first")
        };
        assert_eq!((pruned.parent, pruned.slot, pruned.code), (1, 1, 1));
        assert_eq!(events.next(), Some(kept(2, 1)));
        assert_eq!(events.next(), None);
    }
    assert_eq!(row.finish(), Ok(complete(false)));

    for (parent, dead) in [(2, false), (3, true)] {
        let mut row = batch.next_row().unwrap();
        assert_eq!(row.parent(), parent);
        assert_eq!(row.events().count(), 0);
        assert_eq!(row.finish(), Ok(complete(dead)));
    }
    assert!(batch.next_row().is_none());
    assert_eq!(tracer.recovery_counts().unwrap().maximum, COPIES);
}

#[test]
fn a_short_emit_or_a_saturated_count_stops_both_passes() {
    for dev in [
        Replay::Short,
        Replay::Saturated,
        Replay::SaturatedKept,
        Replay::SaturatedPruned,
    ] {
        let mut tracer = Tracer::new(dev, Admitted::check(&model()).unwrap(), 2).unwrap();
        assert!(tracer.ordered_expand(&[3, 4]).is_err());
        assert!(tracer.expand(&[3, 4]).is_err());
    }
}
