//! GPU random walks (`--simulate`, `--generate`, `--replay`) against the CPU's walks
//!
//! The tests with no GPU hand the settling owner a device whose evidence is rebuilt from the
//! CPU runner's claim, then damage it one field at a time. The ignored ones need a GPU: they
//! take the compiler from `WARPSPEC_CUDA_BACKEND` (`ptx` or `nvrtc`) on CUDA, and compare each
//! claim and report with the CPU's. Run the prebuilt binary in the GPU queue
//! (`cargo test --locked --test device_walks -- --ignored --test-threads=1`)

// the boundary serves every backend and search, of which these tests drive the walks
#[allow(dead_code, unused_imports)]
#[path = "../src/device.rs"]
mod device;
#[path = "support/harness.rs"]
mod harness;
#[path = "../src/runner.rs"]
pub mod runner;
#[path = "support/toolchain.rs"]
mod toolchain;

use std::collections::BTreeSet;
use std::ops::ControlFlow;
use std::path::Path;
use std::process::{Command, Output};

use device::{
    DeviceExit, DeviceStop, Disagreement, Evidence, Sighting, WalkDecline, WalkMismatch,
    WalkRequest, settle_walks,
};
use harness::json;
use runner::jit::JitRun;
use serde_json::{Value, json};
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::WalkStats;
use warpspec_abi::walk::Rng;
use warpspec_abi::wire::claim::{
    ExitClaim, ExpansionFault, Request, Search, SearchExit, SimulationExit, SuccessorCheck,
    WalkEnd, WalkInit,
};
use warpspec_abi::{FaultKind, wire::claim::InitialCheck};
use warpspec_cranelift::{CompiledModel, TracedModel};
use warpspec_gen::pipeline::{self, CompileRequest, CompileTarget, CompiledPackage, EffectGrant};
use warpspec_gpu::SearchError;
use warpspec_gpu::abi::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT, WALK_DONE, WALK_FAILED};
use warpspec_gpu::sim::{Failed, SimOptions, SimOutcome, Totals, Walk, Walker};
use warpspec_interp::{
    InitCount, Limits, Options, RunConfig, SimOptions as WalkOptions, StartupOutcome, Stop,
    Verdict, WalkKind, WalkPlan, startup_walk,
};
use warpspec_lir::Dialect;
use warpspec_lir::traced::{Event, Outcome, TraceWalk};
use warpspec_trace::{Build, Candidate, Expand, Expansion, Row, States};

const NEXT: &str = "INIT Init\nNEXT Next\n";

/// Several actions, one of them a family, with pruned successors and two invariants
const GRID: &str = r"---- MODULE Grid ----
EXTENDS Naturals
VARIABLES x, y
Init == x \in 0..2 /\ y = 0
Up == x < 6 /\ x' = x + 1 /\ y' = y
Side == \E d \in 1..2 : y + d <= 4 /\ y' = y + d /\ x' = x
Back == x > 1 /\ x' = x - 2 /\ y' = y
Next == Up \/ Side \/ Back
Bound == x < 6
Turn == ~(x = 2 /\ x' = 3)
Low == x + y < 7
Edge == x < 6
Start == x < 2
====
";
const LOW: &str = "INIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT Low\n";
/// The invariant fails only on successors the constraint prunes
const EDGE: &str = "INIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT Edge\n";
const TURN: &str = "INIT Init\nNEXT Next\nCONSTRAINT Bound\nACTION_CONSTRAINT Turn\n";
const START: &str = "INIT Init\nNEXT Next\nCONSTRAINT Bound\nINVARIANT Start\n";

/// Every behavior ends stuck, after a number of steps its draws decide
const STUCK: &str = r"---- MODULE Stuck ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
One == x < 7 /\ x' = x + 1
Two == x < 6 /\ x' = x + 2
Next == One \/ Two
====
";

/// One action that fails the invariant after four steps from 0 and raises on the first from 9,
/// so a behavior's initial state decides which it meets
const RAISE: &str = r"---- MODULE Raise ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 9}
Step == x' = IF x = 9 THEN 1 \div (x - 9) ELSE x + 1
Next == Step
Inv == x # 4
====
";
const INV: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// The invariant raises on the initial state 0, which the constraint of `RAISE_PRUNED` prunes
const RAISE_INIT: &str = r"---- MODULE RaiseInit ----
EXTENDS Naturals
VARIABLE x
Init == x \in {1, 0}
Next == x' = x
Inv == 1 \div x = 1
Positive == x > 0
====
";
const RAISE_PRUNED: &str = "INIT Init\nNEXT Next\nCONSTRAINT Positive\nINVARIANT Inv\n";

/// The constraint prunes every other initial state, so a behavior's draw and the place of its
/// first state in Init's order differ
const GATE: &str = r"---- MODULE Gate ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..5
Jump == x < 20 /\ x' = x + 2
Slip == x' = x + 1
Next == Jump \/ Slip
Odd == x % 2 = 1
None == x > 50
Small == x < 30
Low == x < 9
Two == x # 2
Three == x # 3
====
";
const GATE_SMALL: &str = "INIT Init\nNEXT Next\nCONSTRAINT Odd\nINVARIANT Small\n";
const GATE_LOW: &str = "INIT Init\nNEXT Next\nCONSTRAINT Odd\nINVARIANT Low\n";
/// The pruned initial state 2 fails, before the kept one that does
const GATE_PRUNED: &str = "INIT Init\nNEXT Next\nCONSTRAINT Odd\nINVARIANTS Three Two\n";
const GATE_KEPT: &str = "INIT Init\nNEXT Next\nCONSTRAINT Odd\nINVARIANT Three\n";
/// No behavior can start, and the initial state 2 still fails
const GATE_NONE: &str = "INIT Init\nNEXT Next\nCONSTRAINT None\nINVARIANT Two\n";

/// The step that raises is one of two actions' choices
const CHOICE: &str = r"---- MODULE Choice ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Bad == x' = 1 \div x
Good == x' = x
Next == Bad \/ Good
====
";

/// One successor for every state, so every walk is the same whatever its draws
const LINE: &str = r"---- MODULE Line ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 5 /\ x' = x + 1
Inv == x # 3
Ok == x <= 5
Never == x = 1
Reaches == <>(x = 5)
Few == x < 3
Same == x
====
";

/// What a test asks the walks for
#[derive(Clone, Copy, Debug)]
struct Ask {
    kind: WalkKind,
    traces: u64,
    depth: u64,
    seed: u64,
    replay: Option<u64>,
}

fn ask(kind: WalkKind, traces: u64, depth: u64, seed: u64) -> Ask {
    Ask {
        kind,
        traces,
        depth,
        seed,
        replay: None,
    }
}

impl Ask {
    fn plan(self) -> WalkPlan {
        WalkPlan {
            kind: self.kind,
            configured_traces: self.traces.cast_signed(),
            aril: 0,
            options: WalkOptions {
                traces: self.traces,
                depth: self.depth,
                seed: self.seed,
                startup_seed: self.seed,
                replay: self.replay,
                refuse_draws: false,
                file: None,
                workers: 1,
                per_worker: None,
            },
        }
    }
}

/// One startup's walks: the CPU's answer to compare with, and the GPU package's request
struct Case<'a> {
    package: &'a CompiledPackage,
    request: &'a Request,
    /// The exit of the CPU runner's walks, of behavior `Some(id)` alone or of them all
    cpu: &'a dyn Fn(Option<u64>) -> SearchExit,
}

fn write(dir: &Path, src: &str, cfg: &str) -> (std::path::PathBuf, std::path::PathBuf) {
    let name = src.split_whitespace().nth(2).expect("a module name");
    let (spec, conf) = (
        dir.join(format!("{name}.tla")),
        dir.join(format!("{name}.cfg")),
    );
    std::fs::write(&spec, src).unwrap();
    std::fs::write(&conf, cfg).unwrap();
    (spec, conf)
}

/// Runs `claims` on the walks `ask` wants and hands the claim it returns to the interpreter,
/// giving the verdict and successors of its report
fn with_case(
    src: &str,
    cfg: &str,
    ask: Ask,
    claims: impl FnOnce(&Case<'_>) -> Option<ExitClaim> + Send,
) -> Option<Result<(Verdict, u64), Stop>> {
    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write(dir.path(), src, cfg);
    let config = RunConfig::recorded(Options::default(), Limits::default());
    let result = startup_walk(&spec, &cfg, config, ask.plan(), move |out| {
        let StartupOutcome::Ready(ready) = out else {
            panic!("startup settled the walks")
        };
        let snapshot = ready.snapshot().unwrap().clone();
        let cpu_target = CompileTarget::Cpu(EffectGrant::Denied);
        let host_input = snapshot
            .compiler_input(CompileRequest::verdict(cpu_target))
            .unwrap();
        let host = pipeline::compile(&host_input, Default::default()).unwrap();
        let host_bound = ready.bind_input(&host_input).unwrap();
        let host_request = ready.walk_request(&host_bound, &host)?;
        let cpu = |id: Option<u64>| {
            let mut request = host_request.clone();
            if let Some(id) = id {
                match &mut request.search {
                    Search::Simulate(w) | Search::Generate(w) => {
                        w.selected_walk = Some(id);
                    }
                    other => panic!("{other:?}"),
                }
            }
            let exit = JitRun::new(&host, &request)
                .unwrap()
                .search_with(&Default::default())
                .unwrap();
            exit.claim().outcome().clone()
        };
        let input = snapshot
            .compiler_input(CompileRequest::verdict(CompileTarget::Gpu))
            .unwrap();
        let package = pipeline::compile(&input, Default::default()).unwrap();
        let bound = ready.bind_input(&input).unwrap();
        let request = ready.walk_request(&bound, &package)?;
        let claim = claims(&Case {
            package: &package,
            request: &request,
            cpu: &cpu,
        });
        let Some(claim) = claim else { return Ok(None) };
        let (generated, distinct) = package.lir().unwrap().meta.init_counts();
<<<<<<< HEAD
        let init = InitCount {
            generated,
            distinct,
        };
        Ok(Some(ready.accept_walk(&bound, &package, init, claim).map(
            |done| {
                let stats = done.simulation.expect("walks").stats;
                (done.report.verdict, stats.states_generated)
            },
        )))
||||||| 3e86a7b80
        let init_generated = package.lir().unwrap().meta.init_generated;
        Ok(Some(
            ready
                .accept_walk(&bound, &package, init_generated, claim)
                .map(|done| {
                    let stats = done.simulation.expect("walks").stats;
                    (done.report.verdict, stats.states_generated)
                }),
        ))
=======
        Ok(Some(
            ready
                .accept_walk(
                    &bound,
                    &package,
                    InitCount {
                        generated,
                        distinct,
                    },
                    claim,
                    None,
                    &[],
                )
                .map(|done| {
                    let stats = done.simulation.expect("walks").stats;
                    (done.report.verdict, stats.states_generated)
                }),
        ))
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    });
    result.expect("startup")
}

fn simulation(exit: &SearchExit) -> &SimulationExit {
    match exit {
        SearchExit::Simulate(s) => s,
        other => panic!("the CPU gave no walks: {other:?}"),
    }
}

/// A device that reports the walks the CPU runner took, as its kernels record them
struct Device {
    codes: Vec<u32>,
    out: SimOutcome,
    states: Vec<Vec<u64>>,
    record: Walk,
    traced: TracedModel,
    model: CompiledModel,
    actions: Vec<u32>,
    /// Leaves out the last build of every row
    short_rows: bool,
    /// How often the ordered tracer opened
    opened: usize,
}

impl Device {
    /// A device that has judged the initial states and walked no behavior
    fn idle(case: &Case<'_>) -> Self {
        let module = case.package.lir().unwrap();
        let model = CompiledModel::compile(module).unwrap();
        let meta = &module.meta;
        Self {
            codes: meta
                .init
                .chunks(meta.words as usize)
                .map(|s| model.invariants_hold(s))
                .collect(),
            out: SimOutcome {
                totals: Totals::default(),
                failed: None,
                device: "mock".into(),
                setup_s: 0.0,
                seconds: 0.0,
                gpu_s: 0.0,
                chunks: 1,
                command_buffers: 1,
            },
            states: Vec::new(),
            record: Walk::default(),
            traced: TracedModel::compile(module).unwrap(),
            actions: meta.tlc_action_ids.clone(),
            model,
            short_rows: false,
            opened: 0,
        }
    }

    fn new(case: &Case<'_>) -> Self {
        let mut device = Self::idle(case);
        let exit = (case.cpu)(None);
        let walks = simulation(&exit);
        let stats = &walks.stats;
        let first = match &case.request.search {
            Search::Simulate(w) | Search::Generate(w) => w.selected_walk.unwrap_or(0),
            other => panic!("{other:?}"),
        };
        device.out.totals = Totals {
            completed: stats.completed_walks,
            steps: stats.total_depth,
            generated: stats.generated - stats.initial,
            max_depth: stats.max_depth_reached,
        };
        if let WalkEnd::Failure {
            path,
            successors,
            failure,
        } = &walks.end
        {
            let id = first + stats.completed_walks;
            let alone = (case.cpu)(Some(id));
            let alone = simulation(&alone);
            assert_eq!(alone.end, walks.end, "behavior {id} alone");
            let mut generated = alone.stats.generated - alone.stats.initial;
            let (err, code) = match failure {
                ExpansionFault::Check(SuccessorCheck::Invariant { .. }) => (
                    ERR_INVARIANT,
                    device
                        .model
                        .invariants_hold(&successors.last().unwrap().state),
                ),
                ExpansionFault::Deadlock => (ERR_DEADLOCK, 0),
                ExpansionFault::Next { .. } => {
                    generated -= successors.len() as u64;
                    device.out.totals.generated -= successors.len() as u64;
                    (ERR_ENCODING, 0)
                }
                other => panic!("{other:?}"),
            };
            let steps = path.steps.len() as u64;
            device.states.push(path.initial.state.clone());
            device
                .states
                .extend(path.steps.iter().map(|s| s.state.clone()));
            device.record = Walk {
                generated,
                steps,
                status: WALK_FAILED,
                err: err as u32,
                code,
                ..Walk::default()
            };
            device.out.failed = Some(Failed {
                id,
                steps,
                err,
                code,
                generated,
            });
        }
        device
    }

    fn settle(&mut self, case: &Case<'_>) -> Result<DeviceExit, DeviceStop> {
        let gpu = case.package.runnable_gpu(Dialect::Cuda).unwrap();
        let request = WalkRequest::for_runnable(case.request.clone(), &gpu)?;
        let mut walker = Walks {
            codes: self.codes.clone(),
            out: self.out.clone(),
            states: self.states.clone(),
            record: self.record,
        };
        settle_walks(&request, &mut walker, || {
            self.opened += 1;
            Ok(Box::new(Rows(self)))
        })
    }
}

/// The walk kernels' half of a [`Device`]
struct Walks {
    codes: Vec<u32>,
    out: SimOutcome,
    states: Vec<Vec<u64>>,
    record: Walk,
}

impl Walker for Walks {
    fn device_name(&self) -> String {
        "mock".into()
    }

    fn init_codes(&mut self) -> Result<Vec<u32>, SearchError> {
        Ok(self.codes.clone())
    }

    fn walk(&mut self, _: &SimOptions) -> Result<SimOutcome, SearchError> {
        Ok(self.out.clone())
    }

    fn replay(
        &mut self,
        _: &SimOptions,
        _: u64,
        _: u64,
    ) -> Result<(Vec<Vec<u64>>, Walk), SearchError> {
        Ok((self.states.clone(), self.record))
    }
}

/// The trace kernels' half of a [`Device`]
struct Rows<'d>(&'d Device);

impl Expand for Rows<'_> {
    type Error = SearchError;

    fn ordered_expand(&mut self, states: &[u64]) -> Result<Option<Vec<Row>>, SearchError> {
        let d = self.0;
        let rows = states.chunks(self.words()).map(|s| {
            let mut row = Vec::new();
            d.traced.walk(TraceWalk::Ordered, s, &mut |ev| {
                let Event::Build {
                    slot,
                    copies,
                    outcome,
                    cursor,
                    state,
                } = ev
                else {
                    panic!("the ordered walk reports only builds")
                };
                for copy in 0..copies {
                    let state = state.to_vec();
                    row.push(Build {
                        slot,
                        cursor: cursor.to_vec(),
                        copy,
                        result: match outcome {
                            Outcome::Intermediate => Candidate::Intermediate,
                            Outcome::Kept => Candidate::Kept {
                                key: d.model.fingerprint(&state).into(),
                                code: d.model.invariants_hold(&state),
                                state,
                            },
                            Outcome::Pruned { code } => Candidate::Pruned { state, code },
                            Outcome::Failed { fault, site } => {
                                let kind = FaultKind::from_code(fault);
                                let raised = kind.and_then(|k| k.raised());
                                let state = vec![None; state.len()];
                                match raised {
                                    Some(raised) => Candidate::Fault {
                                        state,
                                        site,
                                        raised,
                                    },
                                    None => Candidate::Overflow {
                                        state,
                                        site,
                                        reason: kind.and_then(|k| k.trap_reason()),
                                    },
                                }
                            }
                            Outcome::Fork => panic!("no fixture forks"),
                        },
                    });
                }
                ControlFlow::Continue(())
            });
            if d.short_rows {
                row.pop();
            }
            row
        });
        Ok(Some(rows.collect()))
    }

    fn action_ids(&self) -> &[u32] {
        &self.0.actions
    }

    fn check_deadlock(&self) -> bool {
        true
    }

    fn words(&self) -> usize {
        self.0.model.words()
    }

    fn init_pruned(&self) -> &[u32] {
        &[]
    }

    // short, so a path spans several device passes
    fn max_run(&self) -> usize {
        2
    }

    fn init(&mut self) -> Result<States, SearchError> {
        panic!("walks read Init from the metadata")
    }

    fn expand(&mut self, _: &[u64]) -> Result<Expansion, SearchError> {
        panic!("walks read ordered rows")
    }
}

/// The specs both the mock and the GPUs walk, with the label of how each should end
fn cases() -> Vec<(&'static str, &'static str, Ask)> {
    use WalkKind::{Generate, Simulate};
    let mut out = Vec::new();
    for kind in [Simulate, Generate] {
        for seed in [1, 2, 7, u64::MAX] {
            out.extend([
                (GRID, LOW, ask(kind, 60, 12, seed)),
                (GRID, EDGE, ask(kind, 60, 12, seed)),
                (GRID, TURN, ask(kind, 60, 12, seed)),
                (GRID, START, ask(kind, 60, 12, seed)),
                (STUCK, NEXT, ask(kind, 40, 20, seed)),
                (GATE, GATE_SMALL, ask(kind, 20, 4, seed)),
                (GATE, GATE_LOW, ask(kind, 20, 12, seed)),
                (GATE, GATE_PRUNED, ask(kind, 20, 4, seed)),
                (GATE, GATE_KEPT, ask(kind, 20, 4, seed)),
                (GATE, GATE_NONE, ask(kind, 20, 4, seed)),
                // too short to get stuck in
                (STUCK, NEXT, ask(kind, 40, 3, seed)),
            ]);
        }
    }
    for seed in 0..8 {
        out.push((RAISE, INV, ask(Simulate, 30, 10, seed)));
    }
    let one = |kind, replay| Ask {
        replay: Some(replay),
        ..ask(kind, 60, 12, 7)
    };
    out.extend([
        (GRID, TURN, one(Simulate, 41)),
        (GRID, TURN, one(Generate, 41)),
        (STUCK, NEXT, one(Simulate, 41)),
    ]);
    out
}

/// How a walk's claim ends, for checking that the cases reach every end
fn label(exit: &SearchExit) -> &'static str {
    match &simulation(exit).end {
        WalkEnd::Completed => "completed",
        WalkEnd::Init(WalkInit::Check {
            failure: InitialCheck::Invariant { .. },
            ..
        }) => "initial invariant",
        WalkEnd::Failure { failure, .. } => match failure {
            ExpansionFault::Check(_) => "invariant",
            ExpansionFault::Deadlock => "deadlock",
            ExpansionFault::Next { .. } => "raised",
            other => panic!("{other:?}"),
        },
        other => panic!("{other:?}"),
    }
}

/// Runs `claim` over every case and requires the CPU's claim, accepted by the interpreter
fn agree(claim: impl Fn(&Case<'_>) -> ExitClaim + Sync) {
    let mut ends = BTreeSet::new();
    for (src, cfg, ask) in cases() {
        let mut end = "";
        let mut generated = 0;
        let verdict = with_case(src, cfg, ask, |case| {
            let want = (case.cpu)(None);
            let got = claim(case);
            assert_eq!(got.outcome(), &want, "{cfg}{ask:?}");
            assert_eq!(got.request(), case.request);
            end = label(&want);
            generated = simulation(&want).stats.generated;
            Some(got)
        });
        let (verdict, counted) = verdict
            .unwrap()
            .unwrap_or_else(|e| panic!("{cfg}{ask:?}: {e:?}"));
        assert_eq!(counted, generated, "{cfg}{ask:?}");
        let want = match end {
            "completed" => matches!(verdict, Verdict::Passed),
            "deadlock" => matches!(verdict, Verdict::Deadlock),
            "raised" => matches!(verdict, Verdict::NextError { .. }),
            _ => matches!(verdict, Verdict::Violated { .. }),
        };
        assert!(want, "{end}: {verdict:?}");
        ends.insert(end);
    }
    assert_eq!(
        ends.into_iter().collect::<Vec<_>>(),
        [
            "completed",
            "deadlock",
            "initial invariant",
            "invariant",
            "raised"
        ]
    );
}

#[test]
fn honest_walks_settle_into_the_cpu_s_claim() {
    agree(|case| {
        let mut device = Device::new(case);
        let exit = device.settle(case).unwrap();
        assert_eq!(exit.device.as_deref(), Some("mock"));
        let failed = device.out.failed.is_some();
        // the tracer's kernels compile only for a failing behavior
        assert_eq!(device.opened, usize::from(failed));
        exit.into_claim()
    });
}

#[test]
fn a_walk_names_its_first_state_by_its_place_in_init() {
    let end = |cfg, seed| {
        let mut end = None;
        with_case(GATE, cfg, ask(WalkKind::Simulate, 20, 12, seed), |case| {
            let claim = Device::new(case).settle(case).unwrap().into_claim();
            let exit = simulation(claim.outcome());
            end = Some((exit.stats.initial, exit.end.clone()));
            None
        });
        end.unwrap()
    };
    let mut ordinals = BTreeSet::new();
    for seed in 0..8 {
        let (initial, walked) = end(GATE_LOW, seed);
        assert_eq!(initial, 6);
        let WalkEnd::Failure { path, .. } = walked else {
            panic!("{walked:?}")
        };
        assert_eq!(path.initial.state, [path.initial.ordinal]);
        ordinals.insert(path.initial.ordinal);
    }
    assert_eq!(ordinals, BTreeSet::from([1, 3, 5]));
    for (cfg, place) in [(GATE_PRUNED, 2), (GATE_KEPT, 3), (GATE_NONE, 2)] {
        let (initial, walked) = end(cfg, 1);
        assert_eq!(initial, 6, "{cfg}");
        let WalkEnd::Init(WalkInit::Check {
            initial,
            failure: InitialCheck::Invariant { fate, .. },
        }) = walked
        else {
            panic!("{cfg}{walked:?}")
        };
        assert_eq!(
            (initial.ordinal, initial.state),
            (place, vec![place]),
            "{cfg}"
        );
        // TLC's simulator checks the invariants before the CONSTRAINT
        assert_eq!(fate, Fate::Kept, "{cfg}");
    }
}

#[test]
fn no_behavior_passes_where_every_initial_state_is_pruned() {
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT None\nCHECK_DEADLOCK FALSE\n";
    let outcome = with_case(GATE, cfg, ask(WalkKind::Simulate, 20, 4, 7), |case| {
        let stats = WalkStats {
            initial: 6,
            generated: 6,
            completed_walks: 20,
            max_depth_reached: 0,
            total_depth: 0,
        };
        let end = WalkEnd::Completed;
        let walks = SearchExit::Simulate(SimulationExit { stats, end });
        Some(ExitClaim::new(case.request.clone(), walks).unwrap())
    });
    assert!(matches!(outcome, Some(Err(_))), "{outcome:?}");
}

/// The stop of a settlement whose device `damage` changed first
fn damaged(src: &str, cfg: &str, ask: Ask, damage: impl FnOnce(&mut Device) + Send) -> DeviceStop {
    let mut stop = None;
    with_case(src, cfg, ask, |case| {
        let mut device = Device::new(case);
        damage(&mut device);
        stop = Some(device.settle(case).expect_err("a damaged walk settled"));
        None
    });
    stop.unwrap()
}

#[test]
fn a_walk_its_draws_contradict_stops_the_run() {
    type Damage = fn(&mut Device);
    type Expected = fn(WalkMismatch) -> bool;
    let failed = |d: &mut Device| d.out.failed.unwrap();
    assert!(
        matches!(
            damaged(GRID, LOW, ask(WalkKind::Simulate, 60, 12, 7), |d| {
                assert!(failed(d).steps >= 2 && d.out.totals.generated > 0);
                d.out.totals.completed += 1;
            }),
            DeviceStop::Evidence(Evidence::Disagree(Disagreement::Walk(WalkMismatch::Totals)))
        ),
        "totals"
    );
    /// Gives the failed walk and its record other error bits, with no invariant's code
    fn fail_with(d: &mut Device, err: u64) {
        (d.record.err, d.record.code) = (err as u32, 0);
        let failed = d.out.failed.as_mut().unwrap();
        (failed.err, failed.code) = (err, 0);
    }
    let damages: [(Damage, Expected); 15] = [
        // no error bit, and a deadlock beside an invariant without a code
        (
            |d| fail_with(d, 0),
            |m| matches!(m, WalkMismatch::Error { device: (0, 0), .. }),
        ),
        (
            |d| fail_with(d, ERR_DEADLOCK | ERR_INVARIANT),
            |m| matches!(m, WalkMismatch::Error { device: (_, 0), .. }),
        ),
        // a bit no kernel sets, which the replay's 32-bit record cannot hold
        (|d| fail_with(d, 1 << 60), |m| m == WalkMismatch::Replay),
        (
            |d| fail_with(d, ERR_DEADLOCK | (1 << 60)),
            |m| m == WalkMismatch::Replay,
        ),
        (
            |d| d.out.totals.max_depth += 100,
            |m| m == WalkMismatch::Totals,
        ),
        (|d| d.out.failed = None, |m| m == WalkMismatch::Totals),
        (
            |d| d.record.status = WALK_DONE,
            |m| m == WalkMismatch::Replay,
        ),
        (|d| d.record.code += 1, |m| m == WalkMismatch::Replay),
        (|d| d.states.truncate(1), |m| m == WalkMismatch::Replay),
        (
            |d| d.states[0] = vec![u64::MAX; d.states[0].len()],
            |m| m == WalkMismatch::State(0),
        ),
        (
            |d| {
                let first = d.states[0].clone();
                d.states[1] = first;
            },
            |m| m == WalkMismatch::State(1),
        ),
        // the successors counted, in both the run and the replay
        (
            |d| {
                d.record.generated += 1;
                d.out.failed.as_mut().unwrap().generated += 1;
                d.out.totals.generated += 1;
            },
            |m| matches!(m, WalkMismatch::Counts { device, rebuilt } if device == rebuilt + 1),
        ),
        // another failure than the one the last step meets
        (
            |d| {
                (d.record.err, d.record.code) = (ERR_DEADLOCK as u32, 0);
                let failed = d.out.failed.as_mut().unwrap();
                (failed.err, failed.code) = (ERR_DEADLOCK, 0);
            },
            |m| matches!(m, WalkMismatch::Error { device: (e, 0), .. } if e == ERR_DEADLOCK),
        ),
        // a walk that stops a step early
        (
            |d| {
                d.states.pop();
                d.record.steps -= 1;
                d.out.failed.as_mut().unwrap().steps -= 1;
            },
            |m| matches!(m, WalkMismatch::End(_)),
        ),
        // rows that lack a build draw another walk
        (|d| d.short_rows = true, |_| true),
    ];
    for (i, (damage, expected)) in damages.into_iter().enumerate() {
        let stop = damaged(GRID, LOW, ask(WalkKind::Simulate, 60, 12, 7), damage);
        assert!(stop.decline_blocker().is_none(), "{i}: {stop:?}");
        let DeviceStop::Evidence(Evidence::Disagree(Disagreement::Walk(m))) = stop else {
            panic!("{i}: {stop:?}")
        };
        assert!(expected(m), "{i}: {m:?}");
    }
    let stop = damaged(GRID, LOW, ask(WalkKind::Simulate, 60, 12, 7), |d| {
        d.codes.pop();
    });
    assert!(
        matches!(
            stop,
            DeviceStop::Evidence(Evidence::Disagree(Disagreement::InitLength { .. }))
        ),
        "{stop:?}"
    );
}

#[test]
fn a_step_the_kernels_cannot_judge_is_declined() {
    for (kind, src, why) in [
        (WalkKind::Simulate, CHOICE, WalkDecline::ChoiceFault),
        (WalkKind::Generate, CHOICE, WalkDecline::ChoiceFault),
        (WalkKind::Generate, RAISE, WalkDecline::ChoiceFault),
    ] {
        let mut stop = None;
        for replay in 0..8 {
            let ask = Ask {
                replay: Some(replay),
                ..ask(kind, 60, 12, 7)
            };
            with_case(src, NEXT, ask, |case| {
                let module = case.package.lir().unwrap();
                let meta = &module.meta;
                let words = meta.words as usize;
                let traced = TracedModel::compile(module).unwrap();
                let ordinal = Rng::for_trace(7, replay).below(meta.init_generated) as usize;
                let state = meta.init[ordinal * words..][..words].to_vec();
                // only a behavior whose first step meets the fault
                traced.first_failure(&state, None)?;
                let mut device = Device {
                    states: vec![state],
                    record: Walk {
                        status: WALK_FAILED,
                        err: ERR_ENCODING as u32,
                        ..Walk::default()
                    },
                    traced,
                    ..Device::idle(case)
                };
                device.out.failed = Some(Failed {
                    id: replay,
                    steps: 0,
                    err: ERR_ENCODING,
                    code: 0,
                    generated: 0,
                });
                stop = Some(device.settle(case).expect_err("an unjudged step settled"));
                None
            });
        }
        let stop = stop.expect("a declined behavior");
        let DeviceStop::Unsettled(left) = stop else {
            panic!("{stop:?}")
        };
        // another draw passes the fault by
        assert_eq!(left.sighting, Sighting::Possible);
        assert_eq!(left.why.reason, why.to_string());
    }
}

/// The kernels report that an invariant raised on an initial state and not what it raised, so the
/// CPU settles it, kept or pruned. It fails there whatever the walks would draw
#[test]
fn an_invariant_that_raises_on_an_initial_state_is_left_to_the_cpu() {
    for cfg in [INV, RAISE_PRUNED] {
        for kind in [WalkKind::Simulate, WalkKind::Generate] {
            let mut stop = None;
            with_case(RAISE_INIT, cfg, ask(kind, 5, 5, 7), |case| {
                stop = Device::idle(case).settle(case).err();
                None
            });
            let Some(DeviceStop::Unsettled(left)) = stop else {
                panic!("{cfg}{kind:?}: {stop:?}")
            };
            assert_eq!(left.sighting, Sighting::Certain, "{cfg}{kind:?}");
            assert_eq!(
                left.why.reason,
                DeviceStop::Evidence(Evidence::UnraisedInvariant(0)).to_string(),
                "{cfg}{kind:?}"
            );
        }
    }
}

#[test]
fn walks_with_no_state_to_start_from_are_declined_before_any_kernel() {
    let src = GRID.replace(r"x \in 0..2", r"x \in 6..7");
    let cfg = "INIT Init\nNEXT Next\nCONSTRAINT Bound\n";
    with_case(&src, cfg, ask(WalkKind::Simulate, 5, 5, 7), |case| {
        let gpu = case.package.runnable_gpu(Dialect::Cuda).unwrap();
        let stop = WalkRequest::for_runnable(case.request.clone(), &gpu).unwrap_err();
        assert!(
            matches!(stop, DeviceStop::Walk(WalkDecline::Initial)),
            "{stop:?}"
        );
        None
    });
}

#[test]
fn the_interpreter_rejects_walks_claimed_for_another_run() {
    let ask = ask(WalkKind::Simulate, 60, 12, 7);
    let mut other = None;
    with_case(GRID, LOW, ask, |case| {
        other = Some(Device::new(case).settle(case).unwrap().into_claim());
        None
    });
    let result = with_case(GRID, LOW, ask, |_| other);
    assert!(matches!(result, Some(Err(Stop::Fault(_)))), "{result:?}");
}

/// Runs `warpspec check` on `src` with a cache of its own
fn check(src: &str, cfg: &str, args: &[&str], env: &[(&str, &str)], cache: &Path) -> Output {
    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write(dir.path(), src, cfg);
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_warpspec"));
    cmd.arg("check")
        .args([&spec, &cfg])
        .args(args)
        .arg("--json")
        .env("WARPSPEC_CACHE_DIR", cache)
        .env_remove("WARPSPEC_CPU_BACKEND");
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.output().expect("run warpspec")
}

/// The parts of a walk's report that no backend may change
fn answer(out: &Output) -> Value {
    let r = json(out);
    let sim = &r["simulation"];
    json!([
        out.status.code(),
        r["result"],
        r["violation"],
        r["trace"],
        r["error"],
        r["prints"],
        [
            &sim["seed"],
            &sim["traces"],
            &sim["depth"],
            &sim["traces_completed"],
            &sim["states_generated"],
            &sim["max_depth_reached"],
            &sim["mean_depth"],
            &sim["failing_trace"],
            &sim["init"],
        ]
    ])
}

const WALK: [&str; 7] = [
    "--simulate",
    "--traces",
    "20",
    "--depth",
    "8",
    "--seed",
    "7",
];

#[test]
fn a_forced_gpu_refuses_what_it_cannot_walk_and_automatic_mode_walks_on_the_cpu() {
    let cache = tempfile::tempdir().unwrap();
    let print = LINE.replace(
        "Next == x < 5 /\\ x' = x + 1",
        "Next == x < 5 /\\ x' = x + 1 /\\ PrintT(x)",
    );
    let print = print.replace("EXTENDS Naturals", "EXTENDS Naturals, TLC");
    let ok = "INIT Init\nNEXT Next\nINVARIANT Ok\nCHECK_DEADLOCK FALSE\n";
    let with = |line: &str| format!("{ok}{line}\n");
    let cases = [
        // no device is reached, so the refusal names it
        (LINE, ok.to_owned(), "device"),
        (LINE, with("VIEW Same"), "unsupported_construct"),
        // an initial or action PROPERTY is the interpreter's
        (LINE, with("PROPERTY Never"), "cpu_only_builtin"),
        (LINE, with("CONSTRAINT Never"), "unsupported_construct"),
        (&print, ok.to_owned(), "cpu_only_builtin"),
    ];
    for (src, cfg, kind) in cases {
        let env = [("WARPSPEC_NO_GPU", "1")];
        let forced = check(
            src,
            &cfg,
            &[&WALK[..], &["--gpu"]].concat(),
            &env,
            cache.path(),
        );
        let r = json(&forced);
        assert_eq!(forced.status.code(), Some(1), "{cfg}: {r}");
        assert_eq!(r["result"], "stopped", "{cfg}: {r}");
        // a missing device has a kind of its own
        match kind {
            "device" => assert_eq!(r["error"]["kind"], "gpu_unavailable", "{r}"),
            _ => assert_eq!(r["error"]["reason"], "unsupported", "{cfg}: {r}"),
        }
        assert_eq!(r["gpu_ineligible"]["outcome"], "refused", "{cfg}: {r}");
        assert_eq!(
            r["gpu_ineligible"]["blockers"][0]["kind"], kind,
            "{cfg}: {r}"
        );
        for part in ["simulation", "stats", "trace", "violation", "cpu_backend"] {
            assert_eq!(r[part], Value::Null, "{cfg}: {part}: {r}");
        }
        assert_eq!(r["prints"], json!([]), "{cfg}");

        let auto = check(src, &cfg, &WALK, &env, cache.path());
        let cpu = check(
            src,
            &cfg,
            &[&WALK[..], &["--cpu"]].concat(),
            &[],
            cache.path(),
        );
        assert_eq!(answer(&auto), answer(&cpu), "{cfg}");
        let r = json(&auto);
        assert_eq!(r["backend"], "cpu", "{cfg}: {r}");
        assert_eq!(r["gpu_ineligible"]["outcome"], "cpu_fallback", "{cfg}: {r}");
        assert_eq!(
            r["gpu_ineligible"]["blockers"][0]["kind"], kind,
            "{cfg}: {r}"
        );
    }
}

/// The answers pinned TLC gives the one walk of `LINE`, whatever its seed: the counts of
/// `-simulate num=1 -depth 9` and the exit codes
#[test]
fn the_cpu_s_one_walk_answers_as_tlc() {
    let cache = tempfile::tempdir().unwrap();
    for (cfg, want) in line_answers() {
        for mode in ["--simulate", "--generate"] {
            let out = check(LINE, cfg, &line_args(mode, "--cpu"), &[], cache.path());
            assert_eq!(line_answer(&out), want, "{mode} {cfg}");
        }
    }
}

fn line_args<'a>(mode: &'a str, backend: &'a str) -> Vec<&'a str> {
    vec![
        mode, "--traces", "1", "--depth", "9", "--seed", "3", backend,
    ]
}

/// Exit code, states generated and the values of `x` along the trace
type LineAnswer = (Option<i32>, u64, Vec<u64>);

fn line_answers() -> [(&'static str, LineAnswer); 4] {
    [
        (INV, (Some(12), 4, vec![0, 1, 2, 3])),
        (NEXT, (Some(11), 6, vec![0, 1, 2, 3, 4, 5])),
        (
            "INIT Init\nNEXT Next\nINVARIANT Ok\nCHECK_DEADLOCK FALSE\n",
            (Some(0), 6, vec![]),
        ),
        (
            "INIT Init\nNEXT Next\nCONSTRAINT Few\nINVARIANT Inv\n",
            (Some(12), 4, vec![0, 1, 2, 3]),
        ),
    ]
}

fn line_answer(out: &Output) -> LineAnswer {
    let r = json(out);
    let xs = r["trace"].as_array().map_or(vec![], |rows| {
        rows.iter()
            .map(|row| row["vars"]["x"].as_u64().unwrap())
            .collect()
    });
    let generated = r["simulation"]["states_generated"].as_u64();
    (out.status.code(), generated.expect("a count"), xs)
}

/// The GPU backend these tests must use, and the cache area only its compiler writes
fn gpu() -> (device::Backend, Option<(&'static str, &'static str)>) {
    use device::{Backend, CudaCompiler};
    if cfg!(target_os = "macos") {
        return (Backend::Metal, None);
    }
    match std::env::var("WARPSPEC_CUDA_BACKEND").as_deref() {
        Ok("ptx") => (
            Backend::Cuda(CudaCompiler::DirectPtx),
            Some(("v1/ptx", "v1/cuda")),
        ),
        Ok("nvrtc") => (
            Backend::Cuda(CudaCompiler::Nvrtc),
            Some(("v1/cuda", "v1/ptx")),
        ),
        other => panic!("set WARPSPEC_CUDA_BACKEND to ptx or nvrtc, not {other:?}"),
    }
}

/// The claim the GPU itself settles for `case`
fn on_gpu(case: &Case<'_>) -> Result<DeviceExit, DeviceStop> {
    device::run_package(
        (gpu().0, 0),
        case.package,
        case.request.clone(),
        Default::default(),
        &Default::default(),
        toolchain::installed(None::<&warpspec_cuda::CacheDir>),
    )
}

#[test]
#[ignore = "needs a GPU"]
fn the_gpu_settles_the_cpu_s_claims() {
    agree(|case| {
        let exit = on_gpu(case).unwrap_or_else(|e| panic!("{e}"));
        assert!(exit.device.as_deref().is_some_and(|d| !d.is_empty()));
        exit.into_claim()
    });
}

/// The lowest failing behavior wins over failures that later behaviors meet in fewer steps
#[test]
#[ignore = "needs a GPU"]
fn the_gpu_stops_on_the_lowest_failing_behavior() {
    let mut first = BTreeSet::new();
    for seed in 0..12 {
        with_case(
            RAISE,
            INV,
            ask(WalkKind::Simulate, 4096, 10, seed),
            |case| {
                let want = (case.cpu)(None);
                assert_eq!(on_gpu(case).unwrap().claim().outcome(), &want, "{seed}");
                assert_eq!(simulation(&want).stats.completed_walks, 0);
                first.insert(label(&want));
                None
            },
        );
    }
    assert_eq!(
        first.into_iter().collect::<Vec<_>>(),
        ["invariant", "raised"]
    );
}

/// Behaviors past the first chunk are numbered and counted as the CPU's are
#[test]
#[ignore = "needs a GPU"]
fn the_gpu_walks_past_one_chunk() {
    let traces = warpspec_gpu::sim::CHUNK + 1000;
    for kind in [WalkKind::Simulate, WalkKind::Generate] {
        with_case(GRID, TURN, ask(kind, traces, 3, 7), |case| {
            let want = (case.cpu)(None);
            assert_eq!(simulation(&want).stats.completed_walks, traces);
            assert_eq!(on_gpu(case).unwrap().claim().outcome(), &want);
            None
        });
    }
}

#[test]
#[ignore = "needs a GPU"]
fn the_cpu_settles_a_fault_among_choices_the_gpu_walks_met() {
    for (src, cfg, why) in [
        (CHOICE, NEXT, WalkDecline::ChoiceFault.to_string()),
        (RAISE_INIT, INV, Evidence::UnraisedInvariant(0).to_string()),
        (
            RAISE_INIT,
            RAISE_PRUNED,
            Evidence::UnraisedInvariant(0).to_string(),
        ),
    ] {
        with_case(src, cfg, ask(WalkKind::Simulate, 5, 5, 7), |case| {
            let stop = on_gpu(case).expect_err("an unjudged state settled");
            assert!(
                matches!(&stop, DeviceStop::Unsettled(left) if left.why.reason == why),
                "{cfg}: {stop:?}"
            );
            None
        });
        let cache = tempfile::tempdir().unwrap();
        let run = |choice: &[&str]| {
            let args = [&WALK[..], choice].concat();
            check(src, cfg, &args, &[], cache.path())
        };
        let cpu = run(&["--cpu"]);
        for choice in [&["--gpu"][..], &[]] {
            let got = run(choice);
            assert_eq!(answer(&got), answer(&cpu), "{cfg}{choice:?}");
            let r = json(&got);
            assert_eq!(r["backend"], "cpu", "{r}");
            assert_eq!(r["gpu_ineligible"]["outcome"], "cpu_settled", "{r}");
        }
    }
}

/// Files under `area` of the cache at `root`
fn entries(root: &Path, area: &str) -> usize {
    std::fs::read_dir(root.join(area)).map_or(0, |d| d.count())
}

#[test]
#[ignore = "needs a GPU"]
fn the_command_reports_the_gpu_s_walks_as_the_cpu_s() {
    let (backend, areas) = gpu();
    let named = match backend {
        device::Backend::Metal => "metal",
        device::Backend::Cuda(_) => "gpu",
    };
    let report = |src, cfg, args: &[&str]| {
        let cache = tempfile::tempdir().unwrap();
        let cpu = check(src, cfg, &[args, &["--cpu"]].concat(), &[], cache.path());
        // forced and automatic mode both walk on the GPU
        for extra in [&["--gpu"][..], &[]] {
            let cache = tempfile::tempdir().unwrap();
            let out = check(src, cfg, &[args, extra].concat(), &[], cache.path());
            let r = json(&out);
            assert_eq!(r["backend"], named, "{args:?} {extra:?}: {r}");
            assert!(r["device"].as_str().is_some_and(|d| !d.is_empty()), "{r}");
            assert_eq!(r["cpu_backend"], Value::Null, "{r}");
            assert_eq!(answer(&out), answer(&cpu), "{args:?} {extra:?}");
            if let Some((used, other)) = areas {
                assert!(entries(cache.path(), used) > 0, "no kernels in {used}");
                assert_eq!(entries(cache.path(), other), 0, "kernels in {other}");
            }
        }
        cpu.status.code()
    };
    for mode in ["--simulate", "--generate"] {
        let args = [mode, "--traces", "60", "--depth", "12", "--seed", "7"];
        assert_eq!(report(GRID, LOW, &args), Some(12));
        assert_eq!(report(GRID, TURN, &args), Some(0));
        assert_eq!(report(STUCK, NEXT, &args), Some(11));
        let aril = [&args[..], &["--aril", "3", "--replay", "5"]].concat();
        assert_eq!(report(GRID, TURN, &aril), Some(0));
        assert_eq!(report(STUCK, NEXT, &aril), Some(11));
        for (cfg, want) in line_answers() {
            let cache = tempfile::tempdir().unwrap();
            let out = check(LINE, cfg, &line_args(mode, "--gpu"), &[], cache.path());
            assert_eq!(line_answer(&out), want, "{mode} {cfg}");
            assert_eq!(json(&out)["backend"], named);
        }
    }
}
