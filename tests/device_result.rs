//! A GPU run settles into the canonical claim or a typed stop, never a guessed answer
//!
//! The mock device here runs the shared two-pass tracer (`warpspec_gpu::trace::Tracer`) over
//! a small successor function, and a level-synchronous search over the same function stands
//! in for the GPU's: it knows which level stopped and every error bit that level raised, but
//! not which failure TLC's serial search meets first

// the boundary serves every backend's runner, which bind verified artifacts this mock does not
#[allow(dead_code)]
#[path = "../src/device.rs"]
mod device;

use std::collections::HashSet;
use std::num::NonZeroU64;

use device::{
    Backend, ConstraintNames, CudaCompiler, DeviceExit, DeviceRequest, DeviceStop, Disagreement,
    Evidence, GraphSize, LevelProgress, Metadata, Mismatch, PassEnd, Sighting, Unsettled, settle,
    settle_with,
};
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::{InitPrefix, WorkerStop};
use warpspec_abi::wire::claim::{
    Acceptance, Admission, BfsExit, Candidate as Checked, Check, ClaimError, Edge, Emission,
    EngineStop, Expansion, ExpansionExit, ExpansionFault, Fault, History, InitExit, InitFault,
    InitTail, InitialCheck, Lasso, Node, Occurrence, Predicate, Progress, Request, Search,
    SearchExit, Stop as ClaimStop, SuccessorCheck, TemporalStatus, TrapStage, Visit,
};
use warpspec_abi::{CapacityKind, RaisedKind};
use warpspec_gpu::abi::{
    ERR_DEADLOCK, ERR_ENCODING, ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_TABLE_FULL,
};
use warpspec_gpu::bfs::PlainOutcome;
use warpspec_gpu::live::ProductWalk;
use warpspec_gpu::trace::{TraceCounts, TraceDevice, Tracer};
use warpspec_gpu::{
    Ended, SearchError, Searched, Seeds, Totals, init_pruned_stop, resolve_init_stop,
};
use warpspec_lir::admission::{Admitted, Refusal, Trace};
use warpspec_lir::gpu::Kind;
use warpspec_lir::meta::{
    self as lir_meta, CheckCoverage, ChecksRefusal, InitCutoff, InitError, LiveMeta, Liveness,
    MissingChecks, ModelMeta, PrunedChecks, PrunedCodes, Stop, first_failure,
};
use warpspec_trace::twopass::{Emitted, NO_SITE, NO_SLOT, Offsets, OrderedOffsets};
use warpspec_trace::{
    BeforeInsertion, Build, Candidate, Expand, Expansion as Expanded, Row, States,
};

type Next = fn(u64) -> Vec<Build>;

/// A device whose states are one word, fingerprinted as the word plus one
struct Device {
    /// Init's complete ordered stream, pruned states included, when the metadata alone cannot
    /// give it
    stream: Option<Vec<Candidate>>,
    next: Next,
    inv: fn(u64) -> u32,
}

fn key(s: u64) -> u128 {
    u128::from(s) + 1
}

fn build(slot: u32, copy: u32, result: Candidate) -> Build {
    Build {
        slot,
        cursor: Vec::new(),
        copy,
        result,
    }
}

fn kept(slot: u32, s: u64, code: u32) -> Build {
    copy(slot, 0, s, code)
}

fn copy(slot: u32, copy: u32, s: u64, code: u32) -> Build {
    build(
        slot,
        copy,
        Candidate::Kept {
            state: vec![s],
            key: key(s),
            code,
        },
    )
}

fn pruned(slot: u32, s: u64, code: u32) -> Build {
    build(
        slot,
        0,
        Candidate::Pruned {
            state: vec![s],
            code,
        },
    )
}

fn failing(b: &Build) -> Option<u64> {
    match b.result {
        Candidate::Overflow { site, .. }
        | Candidate::Fault { site, .. }
        | Candidate::BeforeInsertion { site, .. } => Some(site),
        Candidate::Pruned {
            code: warpspec_abi::PRUNED_TRUNCATED,
            ..
        } => Some(warpspec_abi::TRUNCATED_SITE),
        Candidate::Intermediate
        | Candidate::Kept { .. }
        | Candidate::Pruned { .. }
        | Candidate::Incomplete(_)
        | Candidate::Trapped(_) => None,
    }
}

impl TraceDevice for Device {
    type Uploaded = Vec<u64>;
    type Error = SearchError;

    fn stopped_error(msg: String) -> SearchError {
        SearchError::Stopped(msg)
    }

    fn wide_keys(&self) -> bool {
        false
    }

    fn initial_stream(&mut self) -> Result<Option<Vec<Candidate>>, SearchError> {
        Ok(self.stream.clone())
    }

    fn eval(&mut self, states: &[u64], _: usize) -> Result<(Vec<u64>, Vec<u32>), SearchError> {
        Ok((
            states.iter().map(|&s| s + 1).collect(),
            states.iter().map(|&s| (self.inv)(s)).collect(),
        ))
    }

    fn count(&mut self, states: &[u64], _: usize) -> Result<(Vec<u64>, TraceCounts), SearchError> {
        let rows: Vec<Vec<Build>> = states.iter().map(|&s| (self.next)(s)).collect();
        let first = |r: &Vec<Build>| r.iter().find_map(|b| failing(b).map(|site| (b.slot, site)));
        Ok((
            states.to_vec(),
            TraceCounts {
                kids: rows
                    .iter()
                    .map(|r| {
                        r.iter()
                            .filter(|b| {
                                matches!(b.result, Candidate::Kept { .. } | Candidate::Trapped(_))
                            })
                            .count() as u32
                    })
                    .collect(),
                generated: rows.iter().map(|r| r.len() as u32).collect(),
                over: rows
                    .iter()
                    .map(|r| first(r).map_or(NO_SLOT, |f| f.0))
                    .collect(),
                site: rows
                    .iter()
                    .map(|r| first(r).map_or(NO_SITE, |f| f.1))
                    .collect(),
                npruned: rows
                    .iter()
                    .map(|r| {
                        r.iter()
                            .filter(
                                |b| matches!(b.result, Candidate::Pruned { code, .. } if code != 0 && code != warpspec_abi::PRUNED_TRUNCATED),
                            )
                            .count() as u32
                    })
                    .collect(),
            },
        ))
    }

    fn emit(
        &mut self,
        _: &Vec<u64>,
        _: &Offsets,
        _: usize,
        _: usize,
    ) -> Result<Emitted, SearchError> {
        unreachable!()
    }

    fn emit_ordered(
        &mut self,
        states: &Vec<u64>,
        o: &OrderedOffsets,
        _: usize,
        _: usize,
    ) -> Result<Vec<Row>, SearchError> {
        Ok(states
            .iter()
            .take(o.ends().len())
            .map(|&s| (self.next)(s))
            .collect())
    }
}

/// A tracer that shows a path but has no ordered evidence
struct DisplayOnly;

impl Expand for DisplayOnly {
    type Error = String;

    fn check_deadlock(&self) -> bool {
        true
    }

    fn words(&self) -> usize {
        1
    }

    fn init(&mut self) -> Result<States, String> {
        panic!("a display-only tracer settles nothing")
    }

    fn expand(&mut self, _: &[u64]) -> Result<Expanded, String> {
        panic!("a display-only tracer settles nothing")
    }

    fn max_run(&self) -> usize {
        1
    }

    fn init_pruned(&self) -> &[u32] {
        &[]
    }
}

fn meta(init: Vec<u64>, deadlock: bool) -> ModelMeta {
    ModelMeta {
        checks: CheckCoverage::UNPRUNED,
        name: "mock".into(),
        words: 1,
        init_generated: init.len() as u64,
        init,
        check_deadlock: deadlock,
        invariant_names: vec!["Safe".into()],
        inv_eval_error: warpspec_abi::INV_EVAL_ERROR,
        inv_overflow: warpspec_abi::INV_OVERFLOW,
        liveness: None,
        runtime: None,
        uses_intern: false,
        invariant_failed: false,
        init_at: Vec::new(),
        unkeyed_init: Vec::new(),
        tlc_action_ids: vec![0, 1, 2],
        cursor_words: 1,
        symmetry: false,
        view: false,
        view_init_error: false,
        inv_one_code: false,
        dense_key_bits: 0,
        int_bits: 64,
    }
}

/// `meta`, with the one temporal check `Live`, whose tableau accepts every behavior
fn live_meta(init: Vec<u64>, deadlock: bool) -> ModelMeta {
    let mut m = meta(init, deadlock);
    m.liveness = Some(Liveness::Lowered(LiveMeta {
        state_atoms: 0,
        step_atoms: 0,
        atom_names: Vec::new(),
        fair: Vec::new(),
        init: Vec::new(),
        action: Vec::new(),
        checks: vec![lir_meta::Check {
            property: "Live".into(),
            nodes: vec![lir_meta::Node {
                init: true,
                lits: Vec::new(),
                succ: vec![0],
            }],
            accept: Vec::new(),
        }],
        solutions: Vec::new(),
        tableau_atoms: Vec::new(),
        safety_sinks: Vec::new(),
    }));
    m
}

fn with_pruned_init(
    mut m: ModelMeta,
    codes: Vec<u32>,
    init_at: Vec<u32>,
    generated: u64,
) -> ModelMeta {
    m.checks = CheckCoverage::Complete(PrunedChecks::Lowered(PrunedCodes::canonical(codes)));
    m.init_at = init_at;
    m.init_generated = generated;
    m
}

fn claim_request(deadlock: bool) -> Request {
    Request {
        startup: warpspec_abi::wire::claim::StartupId::fresh(),
        execution: warpspec_abi::wire::claim::ExecutionId::fresh(),
        encoding: warpspec_abi::wire::claim::Encoding::Scalar,
        model: "mock".to_owned().try_into().unwrap(),
        words: NonZeroU64::new(1).unwrap(),
        deadlock,
        liveness: false,
        seen_states: false,
        search: Search::Bfs,
    }
}

fn request(meta: &ModelMeta) -> DeviceRequest<'_> {
    try_request(meta).unwrap()
}

fn try_request(meta: &ModelMeta) -> Result<DeviceRequest<'_>, DeviceStop> {
    DeviceRequest::new(
        Backend::Cuda(CudaCompiler::DirectPtx),
        claim_request(meta.check_deadlock),
        meta,
        ConstraintNames::default(),
        NonZeroU64::new(1000).unwrap(),
    )
}

fn outcome(totals: Totals, stop: Option<Stop>) -> Searched {
    PlainOutcome {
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
    }
    .into_searched(None)
}

/// `search` as it reads had the device reported `stop`
fn with_stop(mut search: Searched, stop: Stop) -> Searched {
    let partial = Some(*counted(&mut search));
    search.ended = Ended::Stopped { stop, partial };
    search
}

/// The counts of a search, which every engine but the spill tier keeps at a stop too
fn counted(search: &mut Searched) -> &mut Totals {
    match &mut search.ended {
        Ended::Drained(totals)
        | Ended::Stopped {
            partial: Some(totals),
            ..
        } => totals,
        Ended::Stopped { partial: None, .. } => panic!("a stop with no counts"),
    }
}

/// The GPU's level-synchronous search over the device's successor function, stopping at the
/// end of the first level any check failed in, or when its table of `table` states fills
fn level_search(meta: &ModelMeta, dev: &Device, table: Option<usize>) -> Searched {
    let pruned = init_pruned_stop(meta).unwrap();
    let (mut err, mut inv) = (pruned.err, pruned.inv);
    let mut seen = HashSet::new();
    let mut level = Vec::new();
    for &s in &meta.init {
        if seen.insert(s) {
            level.push(s);
            inv = first_failure(inv, (dev.inv)(s));
        }
    }
    if inv != 0 {
        err |= ERR_INVARIANT;
    }
    let mut t = Totals {
        init: meta.init.len() as u64,
        gen_all: meta.init_generated,
        gen_in: 0,
        distinct: seen.len() as u64,
        depth: u64::from(!level.is_empty()),
        widest: level.len() as u64,
    };
    if err != 0 {
        let stop = resolve_init_stop(meta, Stop::new(err, inv), |init| {
            Ok::<_, InitError>((
                init.iter().map(|&s| s + 1).collect(),
                init.iter().map(|&s| (dev.inv)(s)).collect(),
            ))
        })
        .unwrap();
        return outcome(t, Some(stop));
    }
    while !level.is_empty() {
        let mut next = Vec::new();
        for &s in &level {
            let builds = (dev.next)(s);
            if builds.is_empty() && meta.check_deadlock {
                err |= ERR_DEADLOCK;
            }
            for b in builds {
                t.gen_all += 1;
                match b.result {
                    Candidate::Intermediate => {}
                    Candidate::Kept { state, code, .. } => {
                        t.gen_in += 1;
                        if seen.insert(state[0]) {
                            next.push(state[0]);
                            inv = first_failure(inv, code);
                            if table.is_some_and(|cap| seen.len() > cap) {
                                err |= ERR_TABLE_FULL;
                            }
                        }
                    }
                    Candidate::Pruned {
                        code: warpspec_abi::PRUNED_TRUNCATED,
                        ..
                    } => err |= ERR_ENCODING,
                    Candidate::Pruned { code, .. } => inv = first_failure(inv, code),
                    Candidate::BeforeInsertion { .. }
                    | Candidate::Fault { .. }
                    | Candidate::Overflow { .. }
                    | Candidate::Incomplete(_)
                    | Candidate::Trapped(_) => err |= ERR_ENCODING,
                }
            }
        }
        if inv != 0 {
            err |= ERR_INVARIANT;
        }
        t.distinct = seen.len() as u64;
        if err != 0 {
            return outcome(t, Some(Stop::new(err, inv)));
        }
        if !next.is_empty() {
            t.depth += 1;
            t.widest = t.widest.max(next.len() as u64);
        }
        level = next;
    }
    outcome(t, None)
}

fn run(meta: &ModelMeta, dev: Device, table: Option<usize>) -> Result<DeviceExit, DeviceStop> {
    let search = level_search(meta, &dev, table);
    let mut tracer = Tracer::new(dev, Admitted::check(meta).unwrap(), 2).unwrap();
    settle(&request(meta), Ok(search), &mut tracer)
}

/// What a run that met a failure leaves to the CPU: what the failure says of the model, and why
/// the device does not settle it
fn left_to_cpu(stop: DeviceStop) -> (Sighting, warpspec_lir::Blocker) {
    let DeviceStop::Unsettled(Unsettled { sighting, why }) = stop else {
        panic!("not a failure for the CPU to settle: {stop:?}")
    };
    (sighting, *why)
}

fn answer(meta: &ModelMeta, dev: Device) -> SearchExit {
    run(meta, dev, None).unwrap().into_claim().outcome().clone()
}

fn safe() -> Check {
    Check {
        index: 0,
        name: "Safe".to_owned().try_into().unwrap(),
    }
}

fn new(s: u64) -> Checked {
    Checked {
        state: vec![s],
        admission: Admission::New,
    }
}

/// The `n`th emission of TLC action `action` from its parent, in the coordinates the
/// interpreter replays a claim by, whatever slot, cursor or copy built it
fn at(action: u32, n: u64, s: u64, admission: Admission) -> Emission {
    Emission {
        occurrence: Occurrence {
            action,
            emission: n,
            slot: action,
            cursor: Vec::new(),
            copy: u32::try_from(n).unwrap(),
        },
        candidate: Checked {
            state: vec![s],
            admission,
        },
    }
}

fn row(parent: u64, emissions: Vec<Emission>) -> Expansion {
    Expansion {
        intermediates: 0,
        parent,
        visit: Visit::Dequeue,
        emissions,
    }
}

fn violated(fate: Fate) -> SuccessorCheck {
    SuccessorCheck::Invariant {
        which: safe(),
        fate,
        predicate: Predicate::Violated {},
    }
}

fn counter(s: u64) -> Vec<Build> {
    vec![kept(0, (s + 1).min(3), 0)]
}

fn no_inv(_: u64) -> u32 {
    0
}

#[test]
fn a_drained_search_claims_its_closing_totals_and_distinct_roots() {
    // Init generates 0, 0 again, a state the CONSTRAINT prunes that passes, then 1
    let mut m = with_pruned_init(meta(vec![0, 0, 1], true), Vec::new(), vec![0, 1, 3], 4);
    m.checks = CheckCoverage::UNPRUNED;
    let stream = vec![
        Candidate::Kept {
            state: vec![0],
            key: key(0),
            code: 0,
        },
        Candidate::Kept {
            state: vec![0],
            key: key(0),
            code: 0,
        },
        Candidate::Pruned {
            state: vec![9],
            code: 0,
        },
        Candidate::Kept {
            state: vec![1],
            key: key(1),
            code: 0,
        },
    ];
    let dev = Device {
        stream: Some(stream),
        next: counter,
        inv: no_inv,
    };
    let exit = run(&m, dev, None).unwrap();
    assert!(exit.progress().is_none());
    assert_eq!(
        exit.claim().outcome(),
        &SearchExit::Bfs(BfsExit::Finished {
            totals: WorkerStop {
                initial: 4,
                generated: 8,
                distinct: 4,
                queue: 0,
                diameter: 3,
            },
            roots: 2,
        })
    );
    assert_eq!(exit.claim().history_widths().0, 2);
}

#[test]
fn an_empty_init_passes_with_nothing_generated_and_needs_no_trace() {
    let m = meta(Vec::new(), true);
    let exit = settle(
        &request(&m),
        Ok(outcome(Totals::default(), None)),
        &mut DisplayOnly,
    )
    .unwrap();
    assert_eq!(
        exit.claim().outcome(),
        &SearchExit::Bfs(BfsExit::Finished {
            totals: InitPrefix {
                emitted: 0,
                inserted: 0
            }
            .close()
            .unwrap(),
            roots: 0,
        })
    );
    assert_eq!(
        exit.claim().unverified_totals(),
        warpspec_abi::search_counts::ClosingTotals::Bfs(WorkerStop {
            initial: 0,
            generated: 0,
            distinct: 0,
            queue: 0,
            diameter: 0,
        })
    );
    // an empty Init that counted states is no pass
    let counted = Totals {
        gen_all: 1,
        distinct: 1,
        ..Totals::default()
    };
    assert!(matches!(
        settle(&request(&m), Ok(outcome(counted, None)), &mut DisplayOnly),
        Err(DeviceStop::Evidence(Evidence::Device(_)))
    ));
}

/// Init's kept and pruned states fail in TLC's generation order, wherever the generator
/// listed them
#[test]
fn initial_failures_resolve_in_init_order_for_kept_and_pruned_states() {
    let inv = |s: u64| u32::from(s == 6);
    let stream = |pruned_first: bool| {
        let mut s = vec![
            Candidate::Kept {
                state: vec![5],
                key: key(5),
                code: 0,
            },
            Candidate::Kept {
                state: vec![6],
                key: key(6),
                code: 1,
            },
        ];
        let pruned = Candidate::Pruned {
            state: vec![50],
            code: 1,
        };
        s.insert(if pruned_first { 1 } else { 2 }, pruned);
        s
    };
    // the pruned state at ordinal 1 fails before the kept one at ordinal 2
    let m = with_pruned_init(meta(vec![5, 6], true), vec![1], vec![0, 2, 1], 3);
    let dev = Device {
        stream: Some(stream(true)),
        next: counter,
        inv,
    };
    assert_eq!(
        answer(&m, dev),
        SearchExit::Bfs(BfsExit::InitFailure(InitExit {
            failure: InitFault::Check(InitialCheck::Invariant {
                which: safe(),
                fate: Fate::Pruned,
                predicate: Predicate::Violated {},
            }),
            checked: vec![
                new(5),
                Checked {
                    state: vec![50],
                    admission: Admission::Pruned,
                },
            ],
            tail: InitTail::Immediate,
        }))
    );
    // listed after it in Init's order, the kept state fails first
    let m = with_pruned_init(meta(vec![5, 6], true), vec![1], vec![0, 1, 2], 3);
    let dev = Device {
        stream: Some(stream(false)),
        next: counter,
        inv,
    };
    assert_eq!(
        answer(&m, dev),
        SearchExit::Bfs(BfsExit::InitFailure(InitExit {
            failure: InitFault::Check(InitialCheck::Invariant {
                which: safe(),
                fate: Fate::Kept,
                predicate: Predicate::Violated {},
            }),
            checked: vec![new(5), new(6)],
            tail: InitTail::Immediate,
        }))
    );
}

/// The serial first failure of a level, with repeated builds and pruned siblings kept as
/// exact occurrences in the history
#[test]
fn a_kept_successor_failure_keeps_equal_children_and_pruned_siblings() {
    fn next(s: u64) -> Vec<Build> {
        match s {
            0 => vec![
                kept(0, 1, 0),
                copy(0, 1, 1, 0),
                pruned(1, 20, 0),
                pruned(2, 21, 0),
            ],
            1 => vec![kept(0, 2, 0), kept(1, 3, 1), kept(2, 4, 1)],
            _ => vec![kept(0, s, 0)],
        }
    }
    let m = meta(vec![0], true);
    let dev = Device {
        stream: None,
        next,
        inv: no_inv,
    };
    let exit = run(&m, dev, None).unwrap();
    assert_eq!(
        exit.claim().outcome(),
        &SearchExit::Bfs(BfsExit::ExpansionFailure(ExpansionExit {
            history: History {
                roots: vec![new(0)],
                rows: vec![
                    row(
                        0,
                        vec![
                            at(0, 0, 1, Admission::New),
                            at(0, 1, 1, Admission::Seen { discovery: 1 }),
                            at(1, 0, 20, Admission::Pruned),
                            at(2, 0, 21, Admission::Pruned),
                        ]
                    ),
                    row(
                        1,
                        vec![at(0, 0, 2, Admission::New), at(1, 0, 3, Admission::New)]
                    ),
                ],
            },
            failure: ExpansionFault::Check(violated(Fate::Kept)),
            step: None,
        }))
    );
    assert_eq!(
        exit.claim().unverified_totals(),
        warpspec_abi::search_counts::ClosingTotals::Bfs(WorkerStop {
            initial: 1,
            generated: 7,
            distinct: 4,
            queue: 1,
            diameter: 3,
        })
    );
}

#[test]
fn a_trapped_successor_stops_the_run_only_where_no_failure_comes_first() {
    fn trapped(slot: u32) -> Build {
        build(slot, 0, Candidate::Trapped(vec![2]))
    }
    let settled = |next| {
        let dev = Device {
            stream: None,
            next,
            inv: no_inv,
        };
        run(&meta(vec![0], true), dev, None)
    };
    let exit = settled(|_| vec![kept(0, 1, 1), trapped(1)]).unwrap();
    assert_eq!(
        exit.claim().outcome(),
        &SearchExit::Bfs(BfsExit::ExpansionFailure(ExpansionExit {
            history: History {
                roots: vec![new(0)],
                rows: vec![row(0, vec![at(0, 0, 1, Admission::New)])],
            },
            failure: ExpansionFault::Check(violated(Fate::Kept)),
            step: None,
        }))
    );
    for next in [(|_| vec![kept(0, 1, 0), trapped(1)]) as Next, |_| {
        vec![trapped(0), kept(1, 1, 1)]
    }] {
        assert!(matches!(
            settled(next),
            Err(DeviceStop::Evidence(Evidence::Trapped))
        ));
    }
}

#[test]
fn counted_intermediates_do_not_number_device_witnesses() {
    let mut m = meta(vec![0], true);
    m.tlc_action_ids[1] = 0;
    let dev = Device {
        stream: None,
        next: |_| vec![build(0, 0, Candidate::Intermediate), kept(1, 2, 1)],
        inv: no_inv,
    };
    let exit = run(&m, dev, None).unwrap();
    let SearchExit::Bfs(BfsExit::ExpansionFailure(failure)) = exit.claim().outcome() else {
        panic!("missing violation")
    };
    let row = &failure.history.rows[0];
    assert_eq!(row.intermediates, 1);
    assert_eq!(row.emissions.len(), 1);
    assert_eq!(row.emissions[0].occurrence.emission, 0);
    assert_eq!(row.emissions[0].candidate.state, [2]);
}

/// A pruned successor fails before a kept one a later parent of the same level builds
#[test]
fn a_pruned_successor_failure_comes_first_in_serial_order() {
    fn next(s: u64) -> Vec<Build> {
        match s {
            0 => vec![kept(0, 2, 0), pruned(1, 31, 0), pruned(2, 30, 1)],
            1 => vec![kept(0, 3, 1)],
            _ => vec![kept(0, s, 0)],
        }
    }
    let m = meta(vec![0, 1], true);
    let dev = Device {
        stream: None,
        next,
        inv: no_inv,
    };
    assert_eq!(
        answer(&m, dev),
        SearchExit::Bfs(BfsExit::ExpansionFailure(ExpansionExit {
            history: History {
                roots: vec![new(0), new(1)],
                rows: vec![row(
                    0,
                    vec![
                        at(0, 0, 2, Admission::New),
                        at(1, 0, 31, Admission::Pruned),
                        at(2, 0, 30, Admission::Pruned),
                    ]
                )],
            },
            failure: ExpansionFault::Check(violated(Fate::Pruned)),
            step: None,
        }))
    );
}

fn fault_builds(s: u64) -> Vec<Build> {
    match s {
        0 => Vec::new(),
        1 => vec![build(
            0,
            0,
            Candidate::Fault {
                state: vec![None],
                site: 0,
                raised: RaisedKind::Core,
            },
        )],
        _ => vec![kept(0, s, 0)],
    }
}

/// A deadlock and an evaluation error in the same level: whichever parent dequeues first
#[test]
fn a_fault_and_a_deadlock_resolve_by_dequeue_order() {
    let dev = || Device {
        stream: None,
        next: fault_builds,
        inv: no_inv,
    };
    let m = meta(vec![0, 1], true);
    assert_eq!(
        answer(&m, dev()),
        SearchExit::Bfs(BfsExit::ExpansionFailure(ExpansionExit {
            history: History {
                roots: vec![new(0), new(1)],
                rows: vec![row(0, Vec::new())],
            },
            failure: ExpansionFault::Deadlock,
            step: None,
        }))
    );
    let m = meta(vec![1, 0], true);
    assert_eq!(
        answer(&m, dev()),
        SearchExit::Bfs(BfsExit::ExpansionFailure(ExpansionExit {
            history: History {
                roots: vec![new(1), new(0)],
                rows: vec![row(0, Vec::new())],
            },
            failure: ExpansionFault::Next {
                occurrence: Occurrence {
                    action: 0,
                    emission: 0,
                    slot: 0,
                    cursor: Vec::new(),
                    copy: 0,
                },
                fault: Fault {
                    site: 0,
                    raised: RaisedKind::Core,
                },
            },
            step: None,
        }))
    );
}

/// A value outside the encoding stops the search with its site and the ordered walk's counts,
/// and no answer
#[test]
fn an_encoding_overflow_is_a_stop_with_its_site() {
    fn next(_: u64) -> Vec<Build> {
        vec![build(
            0,
            0,
            Candidate::Overflow {
                state: vec![None],
                site: 3,
                reason: None,
            },
        )]
    }
    let m = meta(vec![0], true);
    let dev = Device {
        stream: None,
        next,
        inv: no_inv,
    };
    let SearchExit::Stopped(EngineStop { reason, progress }) = answer(&m, dev) else {
        panic!("an overflow is no answer")
    };
    assert_eq!(
        reason,
        ClaimStop::Encoding {
            stage: None,
            site: NonZeroU64::new(3).unwrap(),
            reason: None,
        }
    );
    assert_eq!(
        progress,
        Progress::WorkerStop(WorkerStop {
            initial: 1,
            generated: 1,
            distinct: 1,
            queue: 0,
            diameter: 1,
        })
    );
}

/// Typed compiled trap reasons route through `ClaimStop::from_trap_at` instead of collapsing into
/// a generic encoding overflow
#[test]
fn typed_trap_reasons_route_to_matching_claim_stops() {
    use warpspec_abi::TrapReason;

    fn trap_next<const CODE: u32>(_: u64) -> Vec<Build> {
        vec![build(
            0,
            0,
            Candidate::Overflow {
                state: vec![None],
                site: warpspec_abi::NO_SITE,
                reason: Some(TrapReason::from_code(CODE).unwrap()),
            },
        )]
    }

    let run_trap = |next: fn(u64) -> Vec<Build>| {
        let m = meta(vec![0], true);
        let dev = Device {
            stream: None,
            next,
            inv: no_inv,
        };
        let SearchExit::Stopped(EngineStop { reason, .. }) = answer(&m, dev) else {
            panic!("trap must stop without an answer")
        };
        reason
    };

    assert_eq!(
        run_trap(trap_next::<{ TrapReason::Capacity.to_code() }>),
        ClaimStop::Encoding {
            stage: None,
            site: NonZeroU64::new(warpspec_abi::NO_SITE).unwrap(),
            reason: Some(TrapReason::Capacity),
        }
    );
    assert_eq!(
        run_trap(trap_next::<{ TrapReason::Unsupported.to_code() }>),
        ClaimStop::Refusal {
            trap: Some(TrapReason::Unsupported),
            stage: None,
            reason: TrapReason::Unsupported
                .description()
                .to_owned()
                .try_into()
                .unwrap(),
        }
    );
    assert_eq!(
        run_trap(trap_next::<{ TrapReason::MixedKinds.to_code() }>),
        ClaimStop::Refusal {
            trap: Some(TrapReason::MixedKinds),
            stage: None,
            reason: TrapReason::MixedKinds
                .description()
                .to_owned()
                .try_into()
                .unwrap(),
        }
    );
    assert_eq!(
        run_trap(trap_next::<{ TrapReason::SetOrder.to_code() }>),
        ClaimStop::Unsettled {
            trap: Some(TrapReason::SetOrder),
            stage: None,
            reason: TrapReason::SetOrder
                .description()
                .to_owned()
                .try_into()
                .unwrap(),
        }
    );
    assert_eq!(
        run_trap(trap_next::<{ TrapReason::SetCharge.to_code() }>),
        ClaimStop::Unsettled {
            trap: Some(TrapReason::SetCharge),
            stage: None,
            reason: TrapReason::SetCharge
                .description()
                .to_owned()
                .try_into()
                .unwrap(),
        }
    );
}

/// A failed check knows its stage from the code it raised, and a failed build only where its
/// site names one: the trace record keeps no stage, so an ordinary build site names none
#[test]
fn device_encoding_stops_name_the_stage_their_evidence_proves() {
    use warpspec_abi::{
        FORK_SITE, FaultCause, NO_SITE as UNSITED, PRUNED_TRUNCATED, TRUNCATED_SITE, TrapReason,
    };

    fn code() -> u32 {
        FaultCause::Trap(TrapReason::IntervalRoom).check_code(1)
    }
    fn overflow(site: u64) -> Vec<Build> {
        vec![build(
            0,
            0,
            Candidate::Overflow {
                state: vec![None],
                site,
                reason: None,
            },
        )]
    }
    let cases: [(Next, _, _, _); 5] = [
        (
            |_| vec![kept(0, 1, code())],
            UNSITED,
            Some(TrapReason::IntervalRoom),
            Some(TrapStage::Invariant),
        ),
        (
            |_| vec![pruned(0, 1, code())],
            UNSITED,
            Some(TrapReason::IntervalRoom),
            Some(TrapStage::Invariant),
        ),
        (
            |_| vec![pruned(0, 1, PRUNED_TRUNCATED)],
            TRUNCATED_SITE,
            None,
            Some(TrapStage::Next),
        ),
        (
            |_| overflow(FORK_SITE),
            FORK_SITE,
            None,
            Some(TrapStage::Next),
        ),
        (|_| overflow(3), 3, None, None),
    ];
    for (next, site, reason, stage) in cases {
        let m = with_pruned_init(meta(vec![0], true), Vec::new(), Vec::new(), 1);
        let dev = Device {
            stream: None,
            next,
            inv: no_inv,
        };
        let SearchExit::Stopped(stop) = answer(&m, dev) else {
            panic!("an encoding limit is no answer: {site}")
        };
        assert_eq!(
            stop.reason,
            ClaimStop::Encoding {
                stage,
                site: NonZeroU64::new(site).unwrap(),
                reason,
            }
        );
    }
}

/// A full buffer stops the search with its kind and no counts a total reads
#[test]
fn capacity_stops_carry_their_kind_and_only_diagnostic_counts() {
    fn next(s: u64) -> Vec<Build> {
        vec![kept(0, s + 1, 0)]
    }
    let m = meta(vec![0], true);
    let dev = Device {
        stream: None,
        next,
        inv: no_inv,
    };
    let exit = run(&m, dev, Some(3)).unwrap();
    assert_eq!(
        exit.claim().outcome(),
        &SearchExit::Stopped(EngineStop {
            reason: ClaimStop::Capacity {
                limit: CapacityKind::TableFull
            },
            progress: Progress::Unavailable,
        })
    );
    let progress: &LevelProgress = exit.progress().unwrap();
    assert_eq!(progress.diagnostic().distinct, 4);

    let partial = Totals {
        init: 1,
        gen_all: 3,
        distinct: 3,
        depth: 2,
        ..Totals::default()
    };
    let stop = Stop::new(ERR_FRONTIER_FULL | ERR_INVARIANT, 1);
    let exit = settle(
        &request(&m),
        Ok(outcome(partial, Some(stop))),
        &mut DisplayOnly,
    )
    .unwrap();
    assert_eq!(
        exit.claim().outcome(),
        &SearchExit::Stopped(EngineStop {
            reason: ClaimStop::Capacity {
                limit: CapacityKind::FrontierFull
            },
            progress: Progress::Unavailable,
        })
    );
    assert_eq!(exit.progress().unwrap().diagnostic(), &partial);

    let full = SearchError::CapacityLimit {
        kind: CapacityKind::CompactSetFull,
        message: "checker error: compact set full".into(),
    };
    let exit = settle(&request(&m), Err(full), &mut DisplayOnly).unwrap();
    assert_eq!(
        exit.claim().outcome(),
        &SearchExit::Stopped(EngineStop {
            reason: ClaimStop::Capacity {
                limit: CapacityKind::CompactSetFull
            },
            progress: Progress::Unavailable,
        })
    );
    assert!(exit.progress().is_none());
}

fn admit(meta: &ModelMeta) -> Result<DeviceRequest<'_>, DeviceStop> {
    DeviceRequest::new(
        Backend::Metal,
        claim_request(meta.check_deadlock),
        meta,
        ConstraintNames::default(),
        NonZeroU64::new(10).unwrap(),
    )
}

/// Metadata that cannot support a verdict is refused before a kernel runs, and a search that
/// raises the same refusal settles as it
#[test]
fn incomplete_or_corrupted_metadata_is_refused() {
    let mut m = meta(vec![0, 1], true);
    m.init_at = vec![1, 1];
    assert!(matches!(
        admit(&m),
        Err(DeviceStop::Metadata(Metadata::Init(InitError::Repeated {
            at: 1
        })))
    ));
    let mut m = meta(Vec::new(), true);
    m.init_at = vec![0];
    assert!(matches!(
        admit(&m),
        Err(DeviceStop::Metadata(Metadata::Init(
            InitError::Length { .. }
        )))
    ));
    let mut m = meta(vec![0], true);
    m.checks = CheckCoverage::Incomplete(MissingChecks::Configured(PrunedChecks::NotNeeded));
    assert!(matches!(
        admit(&m),
        Err(DeviceStop::Metadata(Metadata::Checks(
            ChecksRefusal::DroppedChecks
        )))
    ));
    let mut m = meta(vec![0], true);
    m.checks = CheckCoverage::Incomplete(MissingChecks::Pruned);
    assert!(matches!(
        admit(&m),
        Err(DeviceStop::Metadata(Metadata::Checks(
            ChecksRefusal::SkippedPruned
        )))
    ));
    let mut m = meta(vec![0], true);
    m.invariant_names = vec![" ".into()];
    assert!(matches!(
        admit(&m),
        Err(DeviceStop::Metadata(Metadata::UnnamedInvariant(0)))
    ));

    let m = meta(vec![0], true);
    let mut wide = claim_request(true);
    wide.words = NonZeroU64::new(2).unwrap();
    let live = Request {
        liveness: true,
        seen_states: false,
        ..claim_request(true)
    };
    let quiet = claim_request(false);
    for (claim, expected) in [
        (
            wide,
            Mismatch::Words {
                request: 2,
                model: 1,
            },
        ),
        (live, Mismatch::Liveness),
        (
            quiet,
            Mismatch::Deadlock {
                request: false,
                model: true,
            },
        ),
    ] {
        match DeviceRequest::new(
            Backend::Cuda(CudaCompiler::Nvrtc),
            claim,
            &m,
            ConstraintNames::default(),
            NonZeroU64::new(10).unwrap(),
        ) {
            Err(DeviceStop::Request(got)) => assert_eq!(got, expected),
            other => panic!("expected a mismatch, got {other:?}"),
        }
    }

    let admitted = admit(&m).unwrap();
    assert_eq!(admitted.backend(), Backend::Metal);
    let refused = DeviceStop::from(Refusal::Checks(ChecksRefusal::PrunedLiveness));
    assert!(matches!(
        refused,
        DeviceStop::Metadata(Metadata::Checks(ChecksRefusal::PrunedLiveness))
    ));
    // the stop reaches the supervisor as a refusal, never an answer
    let claim = refused.claim(&admitted).unwrap();
    assert!(matches!(
        claim.outcome(),
        SearchExit::Stopped(EngineStop {
            reason: ClaimStop::Refusal { .. },
            progress: Progress::Unavailable,
        })
    ));
    let view_refused = DeviceStop::from(Refusal::Checks(ChecksRefusal::ViewLiveness));
    assert!(matches!(
        view_refused,
        DeviceStop::Metadata(Metadata::Checks(ChecksRefusal::ViewLiveness))
    ));
    assert_eq!(
        view_refused.decline_blocker().map(|b| b.kind),
        Some(warpspec_lir::gpu::Kind::Liveness)
    );
    assert!(matches!(
        view_refused.claim(&admitted).unwrap().outcome(),
        SearchExit::Stopped(EngineStop {
            reason: ClaimStop::Refusal { .. },
            progress: Progress::Unavailable,
        })
    ));
    let driver = settle(
        &admitted,
        Err(SearchError::Device("no GPU".into())),
        &mut DisplayOnly,
    )
    .unwrap_err();
    assert!(matches!(driver, DeviceStop::Device(ref m) if m == "no GPU"));
    for stop in [
        driver,
        DeviceStop::Load("kernel unavailable".into()),
        DeviceStop::Memory("allocation failed".into()),
        DeviceStop::Driver("execution failed".into()),
        DeviceStop::Claim(ClaimError::Evidence),
    ] {
        assert!(matches!(
            stop.claim(&admitted).unwrap().outcome(),
            SearchExit::Stopped(EngineStop {
                reason: ClaimStop::Internal { .. },
                progress: Progress::Unavailable,
            })
        ));
    }
}

/// A model of another name, one with temporal checks the request did not ask about, and one
/// mapping no slot to a TLC action are refused at admission, on every backend alike, so no
/// runner reaches a kernel with them
#[test]
fn every_backend_refuses_another_model_a_liveness_pass_and_no_slots() {
    let backends = [
        Backend::Metal,
        Backend::Cuda(CudaCompiler::Nvrtc),
        Backend::Cuda(CudaCompiler::DirectPtx),
    ];
    let admit_on = |backend, m: &ModelMeta| {
        DeviceRequest::new(
            backend,
            claim_request(m.check_deadlock),
            m,
            ConstraintNames::default(),
            NonZeroU64::new(10).unwrap(),
        )
        .map(|_| ())
    };
    let mut other = meta(vec![0], true);
    other.name = "other".into();
    let live = live_meta(vec![0], true);
    let mut unmapped = meta(vec![0], true);
    unmapped.tlc_action_ids.clear();
    for backend in backends {
        assert!(admit_on(backend, &meta(vec![0], true)).is_ok());
        let refused = |m| match admit_on(backend, m) {
            Err(stop) => stop,
            Ok(()) => panic!("{backend:?} admitted {}", m.name),
        };
        assert!(
            matches!(refused(&other), DeviceStop::Request(Mismatch::Model)),
            "{backend:?}"
        );
        // the request asks for no temporal verdict, but the model checks one
        assert!(
            matches!(refused(&live), DeviceStop::Request(Mismatch::Liveness)),
            "{backend:?}"
        );
        assert!(
            matches!(refused(&unmapped), DeviceStop::Metadata(Metadata::NoSlots)),
            "{backend:?}"
        );
    }
}

/// A tracer that can only show a path settles neither a failure nor a pass
#[test]
fn a_display_only_tracer_never_settles_a_run() {
    let m = meta(vec![0], true);
    let failed = outcome(
        Totals {
            init: 1,
            gen_all: 2,
            distinct: 2,
            depth: 2,
            ..Totals::default()
        },
        Some(Stop::invariant(1)),
    );
    assert!(matches!(
        settle(&request(&m), Ok(failed), &mut DisplayOnly),
        Err(DeviceStop::Evidence(Evidence::DisplayOnly))
    ));
    let drained = outcome(
        Totals {
            init: 1,
            gen_all: 2,
            distinct: 1,
            depth: 1,
            ..Totals::default()
        },
        None,
    );
    assert!(matches!(
        settle(&request(&m), Ok(drained), &mut DisplayOnly),
        Err(DeviceStop::Evidence(Evidence::DisplayOnly))
    ));
}

/// The tracer opens only for an end the ordered walk settles, after every check that needs
/// none, and a tracer that fails to open settles as the search's own failure would
#[test]
fn the_tracer_opens_only_for_an_end_the_ordered_walk_settles() {
    fn never() -> Result<&'static mut DisplayOnly, SearchError> {
        panic!("no tracer opens for this end")
    }
    fn no_pass(_: GraphSize) -> Result<PassEnd, DeviceStop> {
        panic!("a model with no PROPERTIES runs no liveness pass")
    }
    fn refused() -> Result<&'static mut DisplayOnly, SearchError> {
        Err(SearchError::Load("the trace kernels would not load".into()))
    }
    let m = meta(vec![0], true);
    let view = outcome(
        Totals {
            init: 1,
            gen_all: 1,
            distinct: 1,
            ..Totals::default()
        },
        Some(Stop::init_view(InitCutoff {
            generated: 1,
            distinct: 1,
        })),
    );
    let stop = settle_with(&request(&m), Ok(view), never, no_pass).unwrap_err();
    let (sighting, why) = left_to_cpu(stop);
    assert_eq!(sighting, Sighting::Certain);
    assert_eq!(why.reason, Evidence::InitView.to_string());
    let full = Stop::new(ERR_FRONTIER_FULL, 0);
    let capacity = settle_with(
        &request(&m),
        Ok(outcome(Totals::default(), Some(full))),
        never,
        no_pass,
    )
    .unwrap();
    assert!(matches!(
        capacity.claim().outcome(),
        SearchExit::Stopped(EngineStop {
            reason: ClaimStop::Capacity {
                limit: CapacityKind::FrontierFull
            },
            ..
        })
    ));
    let empty = meta(Vec::new(), true);
    let passed = settle_with(
        &request(&empty),
        Ok(outcome(Totals::default(), None)),
        never,
        no_pass,
    )
    .unwrap();
    assert!(matches!(
        passed.claim().outcome(),
        SearchExit::Bfs(BfsExit::Finished { roots: 0, .. })
    ));
    assert!(matches!(
        settle_with(&request(&m), Err(SearchError::Device("no GPU".into())), never, no_pass),
        Err(DeviceStop::Device(ref e)) if e == "no GPU"
    ));

    let failed = outcome(
        Totals {
            init: 1,
            gen_all: 2,
            distinct: 2,
            depth: 2,
            ..Totals::default()
        },
        Some(Stop::invariant(1)),
    );
    // the search met a failure, which the CPU settles without the trace kernels
    let left = settle_with(&request(&m), Ok(failed), refused, no_pass).unwrap_err();
    let (sighting, why) = left_to_cpu(left);
    assert_eq!(sighting, Sighting::Certain);
    assert_eq!(why.reason, "the trace kernels would not load");
    let drained = outcome(
        Totals {
            init: 1,
            gen_all: 2,
            distinct: 1,
            depth: 1,
            ..Totals::default()
        },
        None,
    );
    assert!(matches!(
        settle_with(&request(&m), Ok(drained), refused, no_pass),
        Err(DeviceStop::Load(ref e)) if e == "the trace kernels would not load"
    ));
}

/// A failure in the level that filled a buffer is TLC's where the ordered walk reaches it, which
/// needs none of the states the buffer lost. The full buffer stands where the walk finds no
/// failure, and the CPU settles the run where the walk keeps too many states
#[test]
fn a_failure_beside_a_full_buffer_settles_where_the_walk_reaches_it() {
    fn full(partial: Option<Totals>, seeds: Seeds) -> Searched {
        Searched {
            ended: Ended::Stopped {
                stop: Stop::new(ERR_FRONTIER_FULL | ERR_DEADLOCK, 0),
                partial,
            },
            seeds,
            ..outcome(Totals::default(), None)
        }
    }
    fn failing(s: u64) -> Vec<Build> {
        vec![kept(0, s + 1, u32::from(s == 1))]
    }
    fn endless(s: u64) -> Vec<Build> {
        vec![kept(0, s + 1, 0)]
    }
    fn closed(s: u64) -> Vec<Build> {
        vec![kept(0, s, 0)]
    }
    let m = meta(vec![0], true);
    let partial = Totals {
        init: 1,
        gen_all: 3,
        distinct: 2,
        depth: 2,
        ..Totals::default()
    };
    let settled = |next: Next, search: Searched, limit: DeviceRequest<'_>| {
        let dev = Device {
            stream: None,
            next,
            inv: no_inv,
        };
        let mut tracer = Tracer::new(dev, Admitted::check(&m).unwrap(), 2).unwrap();
        settle(&limit, Ok(search), &mut tracer).map(|exit| exit.into_claim().outcome().clone())
    };
    let capacity = SearchExit::Stopped(EngineStop {
        reason: ClaimStop::Capacity {
            limit: CapacityKind::FrontierFull,
        },
        progress: Progress::Unavailable,
    });
    for (partial, seeds) in [
        (Some(partial), Seeds::Listed),
        (Some(partial), Seeds::Distinct),
        (None, Seeds::Distinct),
    ] {
        let SearchExit::Bfs(BfsExit::ExpansionFailure(exit)) =
            settled(failing, full(partial, seeds), request(&m)).unwrap()
        else {
            panic!("{partial:?}: the walk reaches the failure")
        };
        // the walk names the invariant, whatever the full level flagged
        assert!(
            matches!(
                exit.failure,
                ExpansionFault::Check(SuccessorCheck::Invariant { .. })
            ),
            "{:?}",
            exit.failure
        );
        assert_eq!(exit.history.rows.len(), 2);
        let unfailed = settled(closed, full(partial, seeds), request(&m)).unwrap();
        assert_eq!(unfailed, capacity);
        // the walk needs more than the 10 states `admit` keeps
        let left = settled(endless, full(partial, seeds), admit(&m).unwrap()).unwrap_err();
        let (sighting, why) = left_to_cpu(left);
        assert_eq!(sighting, Sighting::Possible);
        assert_eq!(why.reason, Evidence::TraceLimit(10).to_string());
    }
}

/// Equal initial states count once in a search that keeps one state a key, and a search that
/// counts no part of the level it stopped in settles its failure through the walk alone
#[test]
fn distinct_seeds_and_uncounted_stops_settle() {
    let m = meta(vec![0, 0], true);
    let totals = Totals {
        init: 1,
        gen_all: 3,
        gen_in: 3,
        distinct: 1,
        depth: 1,
        widest: 1,
    };
    let dev = |inv| Device {
        stream: None,
        next: |s| vec![kept(0, s, 0)],
        inv,
    };
    for (seeds, settles) in [(Seeds::Distinct, true), (Seeds::Listed, false)] {
        let search = Searched {
            seeds,
            ..outcome(totals, None)
        };
        let mut tracer = Tracer::new(dev(no_inv), Admitted::check(&m).unwrap(), 2).unwrap();
        let exit = settle(&request(&m), Ok(search), &mut tracer);
        match exit {
            Ok(exit) => {
                assert!(settles);
                let SearchExit::Bfs(BfsExit::Finished { totals, roots }) = exit.claim().outcome()
                else {
                    panic!("{:?}", exit.claim().outcome())
                };
                assert_eq!((totals.generated, totals.distinct, *roots), (3, 1, 1));
            }
            Err(stop) => {
                assert!(!settles, "{stop}");
                assert!(
                    matches!(
                        stop,
                        DeviceStop::Evidence(Evidence::Disagree(Disagreement::Seeded {
                            device: 1,
                            ordered: 2
                        }))
                    ),
                    "{stop}"
                );
            }
        }
    }
    let m = meta(vec![0], true);
    let uncounted = Searched {
        ended: Ended::Stopped {
            stop: Stop::invariant(1),
            partial: None,
        },
        seeds: Seeds::Distinct,
        ..outcome(Totals::default(), None)
    };
    let failing = Device {
        stream: None,
        next: |s| vec![kept(0, s + 1, 1)],
        inv: no_inv,
    };
    let mut tracer = Tracer::new(failing, Admitted::check(&m).unwrap(), 2).unwrap();
    let exit = settle(&request(&m), Ok(uncounted), &mut tracer).unwrap();
    assert!(exit.progress().is_none());
    assert!(
        matches!(
            exit.claim().outcome(),
            SearchExit::Bfs(BfsExit::ExpansionFailure(_))
        ),
        "{:?}",
        exit.claim().outcome()
    );
}

/// A failure past the states a trace walk may keep gives no answer, and the CPU can still
/// find one, so the run is a capacity it lacks rather than damaged evidence
#[test]
fn a_failure_past_the_trace_limit_is_a_capacity_decline() {
    let m = meta(vec![0], true);
    let failed = outcome(
        Totals {
            init: 1,
            gen_all: 41,
            distinct: 41,
            depth: 41,
            ..Totals::default()
        },
        Some(Stop::invariant(1)),
    );
    let dev = Device {
        stream: None,
        next: |s| vec![kept(0, s + 1, u32::from(s == 39))],
        inv: no_inv,
    };
    let mut tracer = Tracer::new(dev, Admitted::check(&m).unwrap(), 4).unwrap();
    // `admit` keeps at most 10 states, and the failure is the 41st
    let Err(stop) = settle(&admit(&m).unwrap(), Ok(failed), &mut tracer) else {
        panic!("a walk past its limit settled");
    };
    let (sighting, blocker) = left_to_cpu(stop);
    assert_eq!(sighting, Sighting::Certain);
    assert_eq!(blocker.reason, Evidence::TraceLimit(10).to_string());
    assert_eq!(blocker.kind, warpspec_lir::gpu::Kind::Capacity);
    assert!(
        blocker.hint.starts_with("raise --trace-limit"),
        "{blocker:?}"
    );
}

/// A tracer whose device has no memory for the ordered walk's buffers
struct OutOfMemory;

const OUT_OF_MEMORY: &str = "trace level: Metal could not allocate 64 GiB";

impl OutOfMemory {
    fn error() -> SearchError {
        SearchError::Capacity(OUT_OF_MEMORY.into())
    }
}

impl Expand for OutOfMemory {
    type Error = SearchError;

    fn ordered_init(&mut self) -> Result<Option<Vec<Candidate>>, SearchError> {
        Err(Self::error())
    }

    fn ordered_expand(
        &mut self,
        _: &[u64],
    ) -> Result<Option<Vec<warpspec_trace::Row>>, SearchError> {
        Err(Self::error())
    }

    fn action_ids(&self) -> &[u32] {
        &[0]
    }

    fn check_deadlock(&self) -> bool {
        true
    }

    fn words(&self) -> usize {
        1
    }

    fn init(&mut self) -> Result<States, SearchError> {
        Err(Self::error())
    }

    fn expand(&mut self, _: &[u64]) -> Result<Expanded, SearchError> {
        Err(Self::error())
    }

    fn max_run(&self) -> usize {
        1
    }

    fn init_pruned(&self) -> &[u32] {
        &[]
    }
}

/// A trace walk the device has no memory for stops a drained search as a search out of memory
/// would, and leaves a failure to the CPU for that reason. Neither is damaged evidence
#[test]
fn a_trace_walk_out_of_memory_is_a_memory_stop() {
    let m = meta(vec![0], true);
    let failed = outcome(
        Totals {
            init: 1,
            gen_all: 2,
            distinct: 2,
            depth: 2,
            ..Totals::default()
        },
        Some(Stop::invariant(1)),
    );
    let drained = outcome(
        Totals {
            init: 1,
            gen_all: 2,
            distinct: 1,
            depth: 1,
            ..Totals::default()
        },
        None,
    );
    match settle(&request(&m), Ok(drained), &mut OutOfMemory) {
        Err(DeviceStop::Memory(why)) => assert_eq!(why, OUT_OF_MEMORY),
        other => panic!("expected a memory stop, got {other:?}"),
    }
    let left = settle(&request(&m), Ok(failed), &mut OutOfMemory).unwrap_err();
    let (sighting, why) = left_to_cpu(left);
    assert_eq!(sighting, Sighting::Certain);
    assert_eq!(why.reason, OUT_OF_MEMORY);
}

/// A device report the ordered walk contradicts settles nothing
#[test]
fn a_report_the_ordered_walk_contradicts_is_refused() {
    fn next(s: u64) -> Vec<Build> {
        vec![kept(0, s + 1, u32::from(s + 1 == 2))]
    }
    let m = meta(vec![0], true);
    let dev = || Device {
        stream: None,
        next,
        inv: no_inv,
    };
    let partial = Totals {
        init: 1,
        gen_all: 3,
        distinct: 3,
        depth: 3,
        ..Totals::default()
    };
    // the device says deadlock, the ordered walk meets an invariant first
    let mut tracer = Tracer::new(dev(), Admitted::check(&m).unwrap(), 2).unwrap();
    let got = settle(
        &request(&m),
        Ok(outcome(partial, Some(Stop::new(ERR_DEADLOCK, 0)))),
        &mut tracer,
    );
    assert!(matches!(
        got,
        Err(DeviceStop::Evidence(Evidence::Disagree(
            Disagreement::Kind {
                reported: ERR_DEADLOCK,
                ordered: ERR_INVARIANT
            }
        )))
    ));
    // the device says Init failed, the ordered walk passes Init
    let mut tracer = Tracer::new(dev(), Admitted::check(&m).unwrap(), 2).unwrap();
    let at_init = Stop::in_init(
        ERR_INVARIANT,
        1,
        warpspec_lir::meta::InitCutoff {
            generated: 1,
            distinct: 1,
        },
    );
    let got = settle(
        &request(&m),
        Ok(outcome(partial, Some(at_init))),
        &mut tracer,
    );
    assert!(matches!(
        got,
        Err(DeviceStop::Evidence(Evidence::Disagree(
            Disagreement::Place {
                device: Some(InitCutoff {
                    generated: 1,
                    distinct: 1,
                }),
                ordered: None
            }
        )))
    ));
    // a drained search the device seeded differently from the ordered Init
    let mut tracer = Tracer::new(dev(), Admitted::check(&m).unwrap(), 2).unwrap();
    let wrong = outcome(
        Totals {
            init: 2,
            gen_all: 2,
            distinct: 1,
            depth: 1,
            ..Totals::default()
        },
        None,
    );
    assert!(matches!(
        settle(&request(&m), Ok(wrong), &mut tracer),
        Err(DeviceStop::Evidence(Evidence::Disagree(
            Disagreement::Seeded {
                device: 2,
                ordered: 1
            }
        )))
    ));
}

/// A constraint that raises names the configured constraint, and one the cfg does not name
/// settles nothing
#[test]
fn a_raising_constraint_names_its_check() {
    fn next(s: u64) -> Vec<Build> {
        let raised = |check| {
            build(
                1,
                0,
                Candidate::BeforeInsertion {
                    check,
                    state: vec![7],
                    site: warpspec_abi::GENERATED_SITE,
                    raised: RaisedKind::Module,
                },
            )
        };
        match s {
            0 => vec![kept(0, 1, 0), raised(BeforeInsertion::Constraint(0))],
            _ => vec![raised(BeforeInsertion::ActionConstraint(0))],
        }
    }
    let m = meta(vec![0], true);
    let dev = || Device {
        stream: None,
        next,
        inv: no_inv,
    };
    let bound: warpspec_abi::wire::NonEmpty = "Bound".to_owned().try_into().unwrap();
    let names = ConstraintNames {
        state: vec![bound.clone()],
        action: Vec::new(),
    };
    let admitted = DeviceRequest::new(
        Backend::Metal,
        claim_request(true),
        &m,
        names,
        NonZeroU64::new(10).unwrap(),
    )
    .unwrap();
    let search = level_search(&m, &dev(), None);
    let mut tracer = Tracer::new(dev(), Admitted::check(&m).unwrap(), 2).unwrap();
    let exit = settle(&admitted, Ok(search), &mut tracer).unwrap();
    assert_eq!(
        exit.claim().outcome(),
        &SearchExit::Bfs(BfsExit::ExpansionFailure(ExpansionExit {
            history: History {
                roots: vec![new(0)],
                rows: vec![row(
                    0,
                    vec![
                        at(0, 0, 1, Admission::New),
                        at(1, 0, 7, Admission::BeforeInsertion),
                    ]
                )],
            },
            failure: ExpansionFault::Check(SuccessorCheck::Constraint {
                which: Check {
                    index: 0,
                    name: bound,
                },
                fault: Fault {
                    site: warpspec_abi::GENERATED_SITE,
                    raised: RaisedKind::Module,
                },
            }),
            step: None,
        }))
    );
    // with no names, the same failure cannot be reported
    let search = level_search(&m, &dev(), None);
    let mut tracer = Tracer::new(dev(), Admitted::check(&m).unwrap(), 2).unwrap();
    assert!(matches!(
        settle(&request(&m), Ok(search), &mut tracer),
        Err(DeviceStop::Evidence(Evidence::UnnamedConstraint(0)))
    ));
}

/// An ACTION_CONSTRAINT that raises, reached with no state constraint before it, names itself
#[test]
fn a_raising_action_constraint_names_its_check() {
    let m = meta(vec![1], true);
    let dev = || Device {
        stream: None,
        next: |_| {
            vec![build(
                2,
                0,
                Candidate::BeforeInsertion {
                    check: BeforeInsertion::ActionConstraint(0),
                    state: vec![7],
                    site: warpspec_abi::GENERATED_SITE,
                    raised: RaisedKind::Module,
                },
            )]
        },
        inv: no_inv,
    };
    let moves: warpspec_abi::wire::NonEmpty = "Moves".to_owned().try_into().unwrap();
    let names = ConstraintNames {
        state: Vec::new(),
        action: vec![moves.clone()],
    };
    let admitted = DeviceRequest::new(
        Backend::Metal,
        claim_request(true),
        &m,
        names,
        NonZeroU64::new(10).unwrap(),
    )
    .unwrap();
    let search = level_search(&m, &dev(), None);
    let mut tracer = Tracer::new(dev(), Admitted::check(&m).unwrap(), 2).unwrap();
    let exit = settle(&admitted, Ok(search), &mut tracer).unwrap();
    assert_eq!(
        exit.claim().outcome(),
        &SearchExit::Bfs(BfsExit::ExpansionFailure(ExpansionExit {
            history: History {
                roots: vec![new(1)],
                rows: vec![row(0, vec![at(2, 0, 7, Admission::BeforeInsertion)])],
            },
            failure: ExpansionFault::Check(SuccessorCheck::ActionConstraint {
                which: Check {
                    index: 0,
                    name: moves,
                },
                fault: Fault {
                    site: warpspec_abi::GENERATED_SITE,
                    raised: RaisedKind::Module,
                },
            }),
            step: None,
        }))
    );
    // with no names, the same failure cannot be reported
    let search = level_search(&m, &dev(), None);
    let mut tracer = Tracer::new(dev(), Admitted::check(&m).unwrap(), 2).unwrap();
    assert!(matches!(
        settle(&request(&m), Ok(search), &mut tracer),
        Err(DeviceStop::Evidence(Evidence::UnnamedActionConstraint(0)))
    ));
}

/// A code for an invariant the model does not have is damage on a kept and a pruned successor,
/// never a violation, and a deadlock bit beside it is no deadlock
#[test]
fn an_invariant_code_outside_the_model_is_no_verdict() {
    for next in [(|_| vec![kept(0, 1, 99)]) as Next, |_| {
        vec![pruned(0, 1, 99)]
    }] {
        let m = meta(vec![0], true);
        let dev = || Device {
            stream: None,
            next,
            inv: no_inv,
        };
        let stop = run(&m, dev(), None).expect_err("an unknown invariant settled");
        assert!(
            matches!(
                stop,
                DeviceStop::Evidence(Evidence::UnknownInvariant(98) | Evidence::Code(99))
            ),
            "{stop:?}"
        );
        let beside = with_stop(
            level_search(&m, &dev(), None),
            Stop::new(ERR_INVARIANT | ERR_DEADLOCK, 99),
        );
        let mut tracer = Tracer::new(dev(), Admitted::check(&m).unwrap(), 2).unwrap();
        let stop = settle(&request(&m), Ok(beside), &mut tracer)
            .expect_err("an unknown invariant beside a deadlock settled");
        assert!(stop.decline_blocker().is_none(), "{stop:?}");
    }
    // an invariant bit whose code names none, on a search where every invariant holds
    for err in [ERR_INVARIANT, ERR_INVARIANT | ERR_DEADLOCK] {
        let m = meta(vec![0], true);
        let dev = || Device {
            stream: None,
            next: counter,
            inv: no_inv,
        };
        let search = with_stop(level_search(&m, &dev(), None), Stop::new(err, 0));
        let mut tracer = Tracer::new(dev(), Admitted::check(&m).unwrap(), 2).unwrap();
        let stop = settle(&request(&m), Ok(search), &mut tracer)
            .expect_err("an invariant failure without a code settled");
        assert!(stop.decline_blocker().is_none(), "{stop:?}");
    }
}

/// The GPU and the CPU engines say the same of a VIEW that fails on an initial state
#[test]
fn the_gpu_and_the_drivers_name_the_init_view_error_alike() {
    assert_eq!(
        lir_meta::INIT_VIEW_ERROR,
        warpspec_host::generated::INIT_VIEW_ERROR
    );
}

#[test]
fn a_fully_pruned_init_passes_with_depth_one() {
    let mut m = meta(Vec::new(), true);
    m.init_generated = 1;
    let stream = vec![Candidate::Pruned {
        state: vec![0],
        code: 0,
    }];
    let dev = Device {
        stream: Some(stream),
        next: |_| Vec::new(),
        inv: no_inv,
    };
    let mut tracer = Tracer::new(dev, Admitted::check(&m).unwrap(), 2).unwrap();
    let search = outcome(
        Totals {
            init: 0,
            gen_all: 1,
            gen_in: 0,
            distinct: 0,
            depth: 0,
            widest: 0,
        },
        None,
    );
    let exit = settle(&request(&m), Ok(search), &mut tracer).unwrap();
    assert_eq!(
        exit.claim().outcome(),
        &SearchExit::Bfs(BfsExit::Finished {
            totals: WorkerStop {
                initial: 1,
                generated: 1,
                distinct: 0,
                queue: 0,
                diameter: 1,
            },
            roots: 0,
        })
    );
}

#[test]
fn a_wrong_initial_distinct_cutoff_is_refused() {
    let inv = |s: u64| u32::from(s == 0);
    let m = meta(vec![0], true);
    let dev = Device {
        stream: None,
        next: |_| Vec::new(),
        inv,
    };
    let mut tracer = Tracer::new(dev, Admitted::check(&m).unwrap(), 2).unwrap();
    let wrong_stop = Stop::in_init(
        ERR_INVARIANT,
        1,
        InitCutoff {
            generated: 1,
            distinct: 0,
        },
    );
    let search = outcome(
        Totals {
            init: 1,
            gen_all: 1,
            gen_in: 0,
            distinct: 1,
            depth: 0,
            widest: 1,
        },
        Some(wrong_stop),
    );
    assert!(matches!(
        settle(&request(&m), Ok(search), &mut tracer),
        Err(DeviceStop::Evidence(Evidence::Disagree(
            Disagreement::Place {
                device: Some(InitCutoff {
                    generated: 1,
                    distinct: 0,
                }),
                ordered: Some(InitCutoff {
                    generated: 1,
                    distinct: 1,
                }),
            }
        )))
    ));
}

#[test]
fn a_recorded_pruned_initial_state_settles_at_its_place() {
    use warpspec_abi::wire::claim::UnkeyedInit;

    let device = || Device {
        stream: None,
        next: counter,
        inv: no_inv,
    };
    let pruned = |at: u32, state: u64| UnkeyedInit::Pruned {
        at,
        state: vec![state],
    };
    let skipped = |s: u64| Checked {
        state: vec![s],
        admission: Admission::Pruned,
    };
    for (kept, at, rows, want) in [
        (vec![], vec![0], vec![pruned(0, 7)], vec![skipped(7)]),
        (
            vec![0],
            vec![1, 2],
            vec![pruned(0, 8), pruned(2, 7)],
            vec![skipped(8), new(0), skipped(7)],
        ),
    ] {
        let mut m = with_pruned_init(meta(kept, true), vec![1], at, want.len() as u64);
        m.unkeyed_init = rows;
        let SearchExit::Bfs(BfsExit::InitFailure(exit)) = answer(&m, device()) else {
            panic!("a pruned initial state failed")
        };
        assert_eq!(exit.checked, want);
        assert!(
            matches!(
                &exit.failure,
                InitFault::Check(InitialCheck::Invariant {
                    which,
                    fate: Fate::Pruned,
                    predicate: Predicate::Violated {},
                }) if *which == safe()
            ),
            "{exit:?}"
        );
    }
    // a place named twice, or a failure recorded at no pruned state, is damage
    let mut twice = with_pruned_init(meta(vec![0], true), vec![], vec![0], 2);
    twice.unkeyed_init = vec![pruned(0, 7)];
    let dev = device();
    assert!(Tracer::new(dev, Admitted::check(&twice).unwrap(), 2).is_err());
}

#[test]
fn tracers_decline_a_pruned_init_the_model_does_not_record() {
    use warpspec_gpu::trace::OrderedRecordError;
    use warpspec_lir::gpu::Kind;

    let device = || Device {
        stream: None,
        next: counter,
        inv: no_inv,
    };
    for (fails, m) in [
        (
            false,
            with_pruned_init(meta(vec![], true), vec![], vec![], 1),
        ),
        (
            true,
            with_pruned_init(meta(vec![], true), vec![1], vec![0], 1),
        ),
        (
            false,
            with_pruned_init(meta(vec![0, 0], true), vec![], vec![0, 2], 3),
        ),
        (
            true,
            with_pruned_init(meta(vec![0, 0], true), vec![1], vec![0, 2, 1], 3),
        ),
    ] {
        let stop = run(&m, device(), None).unwrap_err();
        let why = if fails {
            let (sighting, why) = left_to_cpu(stop);
            assert_eq!(sighting, Sighting::Certain);
            why
        } else {
            assert!(matches!(stop, DeviceStop::Evidence(_)), "{stop:?}");
            stop.decline_blocker().unwrap()
        };
        assert_eq!(
            (why.kind, why.reason),
            (
                Kind::UnsupportedConstruct,
                OrderedRecordError::PrunedInit.to_string()
            )
        );
    }
    let duplicate = meta(vec![0, 0], true);
    assert_eq!(
        answer(&duplicate, device()),
        SearchExit::Bfs(BfsExit::Finished {
            totals: WorkerStop {
                initial: 2,
                generated: 6,
                distinct: 4,
                queue: 0,
                diameter: 4
            },
            roots: 1,
        })
    );
}

#[test]
fn contradictions_take_precedence_over_missing_initial_words() {
    let m = with_pruned_init(meta(vec![0], true), vec![], vec![0], 2);
    let device = || Device {
        stream: None,
        next: counter,
        inv: no_inv,
    };
    let mut bad = m.clone();
    bad.init_generated = 0;
    let stop = try_request(&bad).unwrap_err();
    assert!(matches!(
        stop,
        DeviceStop::Metadata(Metadata::Init(InitError::Generated {
            generated: 0,
            listed: 1
        }))
    ));
    assert!(stop.decline_blocker().is_none());

    let failure = with_pruned_init(meta(vec![], true), vec![1], vec![0], 1);
    let mut search = level_search(&failure, &device(), None);
    counted(&mut search).gen_all = 0;
    let mut tracer = Tracer::new(device(), Admitted::check(&failure).unwrap(), 2).unwrap();
    let stop = settle(&request(&failure), Ok(search), &mut tracer).unwrap_err();
    assert!(matches!(stop, DeviceStop::Claim(_)));
    assert!(stop.decline_blocker().is_none());

    // an Init cutoff cannot admit more distinct states than kept Init states or partial totals
    let corrupt_cut = outcome(
        Totals {
            init: 0,
            gen_all: 1,
            distinct: 0,
            ..Totals::default()
        },
        Some(Stop::in_init(
            ERR_INVARIANT,
            1,
            InitCutoff {
                generated: 1,
                distinct: 1,
            },
        )),
    );
    let mut tracer = Tracer::new(device(), Admitted::check(&failure).unwrap(), 2).unwrap();
    let stop = settle(&request(&failure), Ok(corrupt_cut), &mut tracer).unwrap_err();
    assert!(matches!(stop, DeviceStop::Claim(_)));
    assert!(stop.decline_blocker().is_none());

    let corrupt_distinct = outcome(
        Totals {
            init: 0,
            gen_all: 1,
            distinct: 1,
            ..Totals::default()
        },
        Some(Stop::in_init(
            ERR_INVARIANT,
            1,
            InitCutoff {
                generated: 1,
                distinct: 0,
            },
        )),
    );
    let mut tracer = Tracer::new(device(), Admitted::check(&failure).unwrap(), 2).unwrap();
    let stop = settle(&request(&failure), Ok(corrupt_distinct), &mut tracer).unwrap_err();
    assert!(matches!(stop, DeviceStop::Claim(_)));
    assert!(stop.decline_blocker().is_none());

    let valid_cut = outcome(
        Totals {
            init: 0,
            gen_all: 1,
            distinct: 0,
            ..Totals::default()
        },
        Some(Stop::in_init(
            ERR_INVARIANT,
            1,
            InitCutoff {
                generated: 1,
                distinct: 0,
            },
        )),
    );
    let mut tracer = Tracer::new(device(), Admitted::check(&failure).unwrap(), 2).unwrap();
    let stop = settle(&request(&failure), Ok(valid_cut), &mut tracer).unwrap_err();
    let (sighting, why) = left_to_cpu(stop);
    assert_eq!(sighting, Sighting::Certain);
    assert_eq!(
        why.reason,
        warpspec_gpu::trace::OrderedRecordError::PrunedInit.to_string()
    );

    // partially pruned Init: distinct states cannot exceed kept Init states + generated successors
    let partial_failure = with_pruned_init(meta(vec![0], true), vec![1], vec![0, 1], 2);
    let corrupt_partial_distinct = outcome(
        Totals {
            init: 1,
            gen_all: 2,
            distinct: 2,
            ..Totals::default()
        },
        Some(Stop::in_init(
            ERR_INVARIANT,
            1,
            InitCutoff {
                generated: 2,
                distinct: 1,
            },
        )),
    );
    let mut tracer = Tracer::new(device(), Admitted::check(&partial_failure).unwrap(), 2).unwrap();
    let stop = settle(
        &request(&partial_failure),
        Ok(corrupt_partial_distinct),
        &mut tracer,
    )
    .unwrap_err();
    assert!(matches!(stop, DeviceStop::Claim(_)));
    assert!(stop.decline_blocker().is_none());

    // non-symmetric failures must still report the kept Init count
    let corrupt_nonsym_init = outcome(
        Totals {
            init: 0,
            gen_all: 2,
            distinct: 1,
            depth: 0,
            ..Totals::default()
        },
        Some(Stop::in_init(
            ERR_INVARIANT,
            1,
            InitCutoff {
                generated: 2,
                distinct: 1,
            },
        )),
    );
    let mut tracer = Tracer::new(device(), Admitted::check(&partial_failure).unwrap(), 2).unwrap();
    let stop = settle(
        &request(&partial_failure),
        Ok(corrupt_nonsym_init),
        &mut tracer,
    )
    .unwrap_err();
    assert!(matches!(stop, DeviceStop::Claim(_)));
    assert!(stop.decline_blocker().is_none());

    let valid_partial = outcome(
        Totals {
            init: 1,
            gen_all: 2,
            distinct: 1,
            ..Totals::default()
        },
        Some(Stop::in_init(
            ERR_INVARIANT,
            1,
            InitCutoff {
                generated: 2,
                distinct: 1,
            },
        )),
    );
    let mut tracer = Tracer::new(device(), Admitted::check(&partial_failure).unwrap(), 2).unwrap();
    let stop = settle(&request(&partial_failure), Ok(valid_partial), &mut tracer).unwrap_err();
    let (sighting, why) = left_to_cpu(stop);
    assert_eq!(sighting, Sighting::Certain);
    assert_eq!(
        why.reason,
        warpspec_gpu::trace::OrderedRecordError::PrunedInit.to_string()
    );

    let corrupt_finished_distinct = outcome(
        Totals {
            init: 1,
            gen_all: 2,
            distinct: 2,
            depth: 1,
            ..Totals::default()
        },
        None,
    );
    let mut tracer = Tracer::new(device(), Admitted::check(&m).unwrap(), 2).unwrap();
    let stop = settle(&request(&m), Ok(corrupt_finished_distinct), &mut tracer).unwrap_err();
    assert!(matches!(stop, DeviceStop::Claim(_)));
    assert!(stop.decline_blocker().is_none());

    for (init, gen_all) in [(2, 6), (1, 1)] {
        let mut search = level_search(&m, &device(), None);
        counted(&mut search).init = init;
        counted(&mut search).gen_all = gen_all;
        let mut tracer = Tracer::new(device(), Admitted::check(&m).unwrap(), 2).unwrap();
        let stop = settle(&request(&m), Ok(search), &mut tracer).unwrap_err();
        assert!(matches!(
            stop,
            DeviceStop::Evidence(Evidence::Disagree(Disagreement::Seeded { .. }))
                | DeviceStop::Claim(_)
        ));
        assert!(stop.decline_blocker().is_none());
    }
    let dev = Device {
        stream: Some(vec![kept(0, 0, 0).result]),
        ..device()
    };
    let stop = run(&m, dev, None).unwrap_err();
    assert!(matches!(stop, DeviceStop::Evidence(Evidence::Trace(_))));
    assert!(stop.decline_blocker().is_none());
}

#[test]
fn symmetric_init_failure_with_unupdated_frontier_count_settles() {
    let mut m = meta(vec![0], true);
    m.symmetry = true;
    let dev = Device {
        stream: None,
        next: counter,
        inv: |_| 1,
    };
    let sym_init_fail = outcome(
        Totals {
            init: 0,
            gen_all: 1,
            distinct: 1,
            depth: 0,
            ..Totals::default()
        },
        Some(Stop::in_init(
            ERR_INVARIANT,
            1,
            InitCutoff {
                generated: 1,
                distinct: 1,
            },
        )),
    );
    let mut tracer = Tracer::new(dev, Admitted::check(&m).unwrap(), 2).unwrap();
    let exit = settle(&request(&m), Ok(sym_init_fail), &mut tracer).unwrap();
    assert_eq!(
        exit.into_claim().outcome(),
        &SearchExit::Bfs(BfsExit::InitFailure(InitExit {
            failure: InitFault::Check(InitialCheck::Invariant {
                which: safe(),
                fate: Fate::Kept,
                predicate: Predicate::Violated {},
            }),
            checked: vec![new(0)],
            tail: InitTail::Immediate,
        }))
    );
}

/// Settles the search of `m` over `dev` with a liveness pass that ends as `pass`, under a
/// request for the temporal checks
fn checked(m: &ModelMeta, dev: Device, pass: PassEnd) -> Result<DeviceExit, DeviceStop> {
    let search = level_search(m, &dev, None);
    let drained = search.drained().map(|t| t.distinct);
    let mut tracer = Tracer::new(dev, Admitted::check(m).unwrap(), 2).unwrap();
    let claim = Request {
        liveness: true,
        seen_states: false,
        ..claim_request(m.check_deadlock)
    };
    let request = DeviceRequest::new(
        Backend::Cuda(CudaCompiler::Nvrtc),
        claim,
        m,
        ConstraintNames::default(),
        NonZeroU64::new(1000).unwrap(),
    )?;
    settle_with(
        &request,
        Ok(search),
        || Ok(&mut tracer),
        |got| {
            assert_eq!(Some(got.states), drained);
            Ok(pass)
        },
    )
}

/// 0 -> 1 -> 2 -> 1, with 2 stepping to itself too
fn ring(s: u64) -> Vec<Build> {
    match s {
        0 => vec![kept(0, 1, 0)],
        1 => vec![kept(1, 2, 0)],
        _ => vec![kept(0, 1, 0), kept(2, 2, 0)],
    }
}

fn ring_device() -> Device {
    Device {
        stream: None,
        next: ring,
        inv: no_inv,
    }
}

fn cycle(nodes: &[(u64, u32)], close: usize) -> PassEnd {
    PassEnd::Cycle {
        check: 0,
        walk: ProductWalk {
            nodes: nodes.iter().map(|&(s, t)| (vec![s], t)).collect(),
            close,
            witnesses: Vec::new(),
        },
    }
}

/// A pass that finds no failure leaves the search's own claim, and one that finds a cycle
/// claims it over the whole search in TLC's order, each step by the build of Next that makes it
#[test]
fn a_liveness_pass_settles_as_the_search_or_as_its_lasso() {
    let m = live_meta(vec![0], true);
    let totals = WorkerStop {
        initial: 1,
        generated: 5,
        distinct: 3,
        queue: 0,
        diameter: 3,
    };
    let held = checked(&m, ring_device(), PassEnd::Holds).unwrap();
    assert_eq!(
        held.claim().outcome(),
        &SearchExit::Bfs(BfsExit::Finished { totals, roots: 1 })
    );

    let walk = cycle(&[(0, 0), (1, 0), (2, 0), (2, 0)], 1);
    let exit = checked(&m, ring_device(), walk).unwrap();
    let SearchExit::Bfs(BfsExit::Lasso(exit)) = exit.claim().outcome() else {
        panic!("{:?}", exit.claim().outcome());
    };
    let seen = |discovery| Admission::Seen { discovery };
    let back = at(0, 0, 1, seen(1));
    assert_eq!(
        exit.history,
        History {
            roots: vec![new(0)],
            rows: vec![
                row(0, vec![at(0, 0, 1, Admission::New)]),
                row(1, vec![at(1, 0, 2, Admission::New)]),
                row(2, vec![back.clone(), at(2, 0, 2, seen(2))]),
            ],
        }
    );
    assert_eq!(exit.status, TemporalStatus::Complete);
    let node = |s, edge| Node {
        state: vec![s],
        tableau: 0,
        edge,
    };
    let real = |e: Emission| Edge::Real {
        occurrence: e.occurrence,
    };
    assert_eq!(
        exit.lasso,
        Lasso {
            property: Check {
                index: 0,
                name: "Live".to_owned().try_into().unwrap(),
            },
            initial: 0,
            nodes: vec![
                node(0, real(at(0, 0, 1, Admission::New))),
                node(1, real(at(1, 0, 2, Admission::New))),
                node(2, Edge::Stutter {}),
                node(2, real(back)),
            ],
            close_to: 1,
            views: None,
            acceptance: Acceptance::Unconditional {},
        }
    );
}

/// A cycle the search's own graph does not hold, a check the model lacks and a failure in a
/// graph the search drained are damaged evidence, never a verdict
#[test]
fn a_lasso_the_search_does_not_hold_is_refused() {
    let m = live_meta(vec![0], true);
    for (pass, why) in [
        (cycle(&[], 0), "has no state"),
        (cycle(&[(0, 0)], 1), "has no cycle"),
        (cycle(&[(1, 0), (2, 0)], 0), "starts at no initial state"),
        (
            cycle(&[(0, 0), (2, 0)], 1),
            "takes a step Next does not make",
        ),
        (
            cycle(&[(0, 0), (1, 0), (7, 0), (1, 0)], 1),
            "takes a step Next does not make",
        ),
        (
            PassEnd::Cycle {
                check: 1,
                walk: ProductWalk {
                    nodes: vec![(vec![0], 0)],
                    close: 0,
                    witnesses: Vec::new(),
                },
            },
            "names no temporal check",
        ),
        (
            PassEnd::Contradicted,
            "met a check the drained search passed",
        ),
    ] {
        let stop = checked(&m, ring_device(), pass).unwrap_err();
        assert!(stop.decline_blocker().is_none());
        match stop {
            DeviceStop::Evidence(Evidence::Lasso(got)) => assert_eq!(got, why),
            other => panic!("{why}: {other:?}"),
        }
    }
}

/// A PROPERTY a finite behavior violates never reaches a pass that could settle it as a cycle:
/// no backend's request and no tracer takes the model, until fairness leaves it only cycles
#[test]
fn a_finite_failure_never_reaches_a_liveness_pass() {
    let edited = |edit: &dyn Fn(&mut LiveMeta)| {
        let mut m = live_meta(vec![0], true);
        let Some(Liveness::Lowered(live)) = &mut m.liveness else {
            unreachable!()
        };
        edit(live);
        m
    };
    let finite = edited(&|live| live.safety_sinks = vec![0]);
    let cycles = edited(&|live| live.safety_sinks = vec![u32::MAX]);
    let fair = edited(&|live| {
        live.safety_sinks = vec![0];
        live.fair = vec![lir_meta::Fair {
            strong: false,
            enabled: 0,
            step: 0,
        }];
    });
    for backend in [
        Backend::Metal,
        Backend::Cuda(CudaCompiler::Nvrtc),
        Backend::Cuda(CudaCompiler::DirectPtx),
    ] {
        let admit = |m: &ModelMeta| {
            let claim = Request {
                liveness: true,
                seen_states: false,
                ..claim_request(true)
            };
            let limit = NonZeroU64::new(10).unwrap();
            DeviceRequest::new(backend, claim, m, ConstraintNames::default(), limit).map(|_| ())
        };
        let stop = admit(&finite).unwrap_err();
        assert_eq!(stop.decline_blocker().unwrap().kind, Kind::Liveness);
        assert!(
            matches!(
                stop,
                DeviceStop::Metadata(Metadata::Checks(ChecksRefusal::SafetyTemporal))
            ),
            "{backend:?}: {stop:?}"
        );
        assert!(admit(&cycles).is_ok(), "{backend:?}");
        assert!(admit(&fair).is_ok(), "{backend:?}");
    }
    assert!(matches!(
        Admitted::<Trace>::check(&finite),
        Err(Refusal::Checks(ChecksRefusal::SafetyTemporal))
    ));
    assert!(Tracer::new(ring_device(), Admitted::check(&cycles).unwrap(), 2).is_ok());
}

/// What the pass keeps no order for goes to the CPU: a PROPERTY that fails on a state or step,
/// and a check that fails in the search of a model with PROPERTIES. A runner that has no pass
/// for them answers nothing
#[test]
fn a_failure_the_liveness_pass_cannot_order_is_declined() {
    let m = live_meta(vec![0], true);
    let why = "Live fails on a step".to_owned();
    let stop = checked(&m, ring_device(), PassEnd::Unordered(why.clone())).unwrap_err();
    let (sighting, blocker) = left_to_cpu(stop);
    assert_eq!(sighting, Sighting::Possible);
    assert_eq!((blocker.kind, blocker.reason), (Kind::Liveness, why));

    // state 3 has the deadlock, before any liveness pass
    let deadlocked = Device {
        next: |s| {
            if s < 3 {
                vec![kept(0, s + 1, 0)]
            } else {
                Vec::new()
            }
        },
        ..ring_device()
    };
    let stop = checked(&m, deadlocked, PassEnd::Holds).unwrap_err();
    let (sighting, blocker) = left_to_cpu(stop);
    assert_eq!(sighting, Sighting::Certain);
    assert_eq!(blocker.kind, Kind::Liveness);

    // PROPERTIES checked on states and steps alone need the pass, not a temporal request
    let mut steps = live_meta(vec![0], true);
    let Some(Liveness::Lowered(live)) = &mut steps.liveness else {
        unreachable!()
    };
    live.checks.clear();
    live.step_atoms = 1;
    live.atom_names = vec!["Step".into()];
    live.action = vec![("Step".into(), 0)];
    assert!(matches!(
        run(&steps, ring_device(), None),
        Err(DeviceStop::Request(Mismatch::Liveness))
    ));
}
