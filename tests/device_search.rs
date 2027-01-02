//! A GPU search's answer against TLC's, on machines with no GPU
//!
//! The device here runs the verified module the GPU kernels are written from, compiled for the
//! CPU, as the kernels search it: level by level, reporting each failure a level met and not
//! which one comes first. The one device boundary settles that report into a claim, which the
//! interpreter verifies and reports. The expected exits and counts are TLC's

// the boundary serves every backend's runner, of which this test drives the settlement
#[allow(dead_code, unused_imports)]
#[path = "../src/device.rs"]
mod device;
#[path = "support/ordered_rows.rs"]
mod ordered_rows;

use std::collections::HashSet;
use std::num::NonZeroU64;
use std::path::Path;

use device::{ConstraintNames, DeviceExit, DeviceRequest, DeviceStop, settle};
use warpspec_abi::check_order::{CheckMode, later_invariant_error_exit};
use warpspec_cranelift::{CompiledModel, TracedModel};
use warpspec_gen::pipeline::{self, CompileRequest, CompileTarget};
use warpspec_gpu::abi::{ERR_DEADLOCK, ERR_ENCODING, ERR_INVARIANT};
use warpspec_gpu::bfs::PlainOutcome;
use warpspec_gpu::{SearchError, Totals, resolve_init_stop};
use warpspec_interp::{
    CompiledRegisters, CompiledSeenStates, InvariantErrorAt, Limits, Options, Report, RunConfig,
    StartupOutcome, Verdict, startup,
};
use warpspec_lir::meta::{InitError, ModelMeta, Stop, first_failure};
use warpspec_lir::{Dialect, RunnableGpu};
use warpspec_trace::{Candidate, Expand, Expansion, Row, States};

/// The search and trace kernels of a model, run on the CPU
struct Device<'m> {
    meta: &'m ModelMeta,
    model: CompiledModel,
    traced: TracedModel,
}

impl<'m> Device<'m> {
    fn new(gpu: &'m RunnableGpu) -> Self {
        Self {
            meta: gpu.meta(),
            model: CompiledModel::compile(gpu.module()).unwrap(),
            traced: TracedModel::compile(gpu.module()).unwrap(),
        }
    }

    fn row(&self, state: &[u64]) -> Row {
        ordered_rows::row(&self.traced, &self.model, state)
    }

    fn inits(&self) -> impl Iterator<Item = &'m [u64]> {
        self.meta.init.chunks(self.meta.words)
    }

    /// What the search kernels report: each level's states, whole, and every failure met in the
    /// level that stopped
    fn search(&self) -> PlainOutcome {
        let meta = self.meta;
        let mut seen = HashSet::new();
        let mut level: Vec<Vec<u64>> = Vec::new();
        let (mut err, mut inv) = (0, 0);
        for s in self.inits() {
            if seen.insert(self.model.fingerprint(s)) {
                inv = first_failure(inv, self.model.invariants_hold(s));
                level.push(s.to_vec());
            }
        }
        let mut totals = Totals {
            init: meta.init_states() as u64,
            gen_all: meta.init_generated,
            gen_in: 0,
            distinct: seen.len() as u64,
            depth: u64::from(!level.is_empty()),
            widest: level.len() as u64,
        };
        if inv != 0 {
            let stop = resolve_init_stop(meta, Stop::new(ERR_INVARIANT, inv), |init| {
                let states = init.chunks(meta.words);
                Ok::<_, InitError>((
                    states.clone().map(|s| self.model.fingerprint(s)).collect(),
                    states.map(|s| self.model.invariants_hold(s)).collect(),
                ))
            });
            return outcome(totals, Some(stop.unwrap()));
        }
        while !level.is_empty() {
            let mut next = Vec::new();
            for s in &level {
                let row = self.row(s);
                if row.is_empty() && meta.check_deadlock {
                    err |= ERR_DEADLOCK;
                }
                for build in row {
                    totals.gen_all += 1;
                    match build.result {
                        Candidate::Intermediate => {}
                        Candidate::Kept { state, code, .. } => {
                            totals.gen_in += 1;
                            if seen.insert(self.model.fingerprint(&state)) {
                                inv = first_failure(inv, code);
                                next.push(state);
                            }
                        }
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
            totals.distinct = seen.len() as u64;
            if err != 0 {
                return outcome(totals, Some(Stop::new(err, inv)));
            }
            totals.depth += u64::from(!next.is_empty());
            totals.widest = totals.widest.max(next.len() as u64);
            level = next;
        }
        outcome(totals, None)
    }
}

fn outcome(totals: Totals, stop: Option<Stop>) -> PlainOutcome {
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
}

impl Expand for Device<'_> {
    type Error = SearchError;

    fn ordered_init(&mut self) -> Result<Option<Vec<Candidate>>, SearchError> {
        Ok(Some(
            self.inits()
                .map(|s| ordered_rows::kept(&self.model, s))
                .collect(),
        ))
    }

    fn ordered_expand(&mut self, states: &[u64]) -> Result<Option<Vec<Row>>, SearchError> {
        let rows = states.chunks(self.meta.words).map(|s| self.row(s));
        Ok(Some(rows.collect()))
    }

    fn action_ids(&self) -> &[u32] {
        &self.meta.tlc_action_ids
    }

    fn check_deadlock(&self) -> bool {
        self.meta.check_deadlock
    }

    fn words(&self) -> usize {
        self.meta.words
    }

    fn init_pruned(&self) -> &[u32] {
        &[]
    }

    // short, so a search spans several device passes
    fn max_run(&self) -> usize {
        2
    }

    fn init(&mut self) -> Result<States, SearchError> {
        panic!("a settlement reads the ordered Init stream")
    }

    fn expand(&mut self, _: &[u64]) -> Result<Expansion, SearchError> {
        panic!("a settlement reads ordered rows")
    }
}

/// The interpreter's report of the claim a GPU search of `spec` under `cfg` settles into
fn settled(spec: &Path, cfg: &Path) -> Result<Report, DeviceStop> {
    let config = RunConfig::recorded(Options::default(), Limits::default());
    startup(spec, cfg, config, |out| {
        let StartupOutcome::Ready(ready) = out else {
            panic!("startup settled the check")
        };
        let snapshot = ready.snapshot().unwrap().clone();
        let input = snapshot
            .compiler_input(CompileRequest::verdict(CompileTarget::Gpu))
            .unwrap();
        let package = pipeline::compile(&input, Default::default())
            .unwrap_or_else(|e| panic!("{}: {e}", cfg.display()));
        let bound = ready.bind_input(&input).unwrap();
        let claim = ready.packed_request(&bound, &package)?;
        let gpu = package.runnable_gpu(Dialect::Cuda).unwrap();
        let mut device = Device::new(&gpu);
        let limit = NonZeroU64::new(100_000).unwrap();
        let request =
            DeviceRequest::for_runnable(claim, &gpu, ConstraintNames::default(), limit).unwrap();
        let search = device.search();
        let exit: DeviceExit = match settle(&request, Ok(search), &mut device) {
            Ok(exit) => exit,
            Err(stop) => return Ok(Err(stop)),
        };
        let claim = ready.bind_packed_claim(
            &bound,
            &package,
            exit.into_claim(),
            CompiledRegisters::Unused(ready.prove_unused().unwrap()),
            CompiledSeenStates::Unused(ready.prove_unused().unwrap()),
        )?;
        let (searched, verified) = ready.accept_claim(claim)?;
        Ok(Ok(searched.finish(verified)?.report))
    })
    .unwrap_or_else(|stop| panic!("{}: {stop:?}", cfg.display()))
}

/// TLC's exit for an invariant that raised
fn raised_exit(at: &InvariantErrorAt) -> Option<u8> {
    match at {
        InvariantErrorAt::Initial(_) => Some(75),
        InvariantErrorAt::Successor(replay) => {
            later_invariant_error_exit(CheckMode::Bfs, None, *replay)
        }
    }
}

/// An invariant that raises leaves only its name on the device. The claim keeps its place in
/// TLC's order and the interpreter raises the error again
#[test]
fn an_invariant_that_raises_answers_as_tlc() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("specs/regress");
    for (spec, cfg, invariant, (exit, generated, distinct)) in [
        ("ChooseNone", "ChooseNoneInv", "InvNone", (76, 2, 2)),
        ("ChooseNone", "ChooseNoneTuple", "InvTuple", (76, 3, 3)),
        ("CrossTypeErr", "CrossTypeErrInv", "InvTup", (76, 4, 4)),
        ("LazyApplyOut", "LazyApplyOut", "Inv", (76, 3, 3)),
        ("MemoChecks", "MemoChecks2", "Inv2", (76, 2, 2)),
        ("VariantField", "VariantField", "Bound", (76, 2, 2)),
        (
            "EnabledErr",
            "EnabledErrInvBeforeGuard",
            "InvBeforeGuard",
            (75, 1, 1),
        ),
        ("FieldOrder", "FieldOrder", "Inv", (75, 1, 1)),
        ("FloorDiv", "FloorDivModErr", "ModErr", (75, 1, 1)),
        ("LazyOut", "LazyOut", "Inv", (75, 1, 1)),
        (
            "SearchOrder",
            "SearchOrderUnionFails",
            "InvUnionFails",
            (75, 1, 1),
        ),
        ("SparseJoinClash", "SparseJoinClash", "Inv", (75, 1, 1)),
    ] {
        let spec = dir.join(spec).with_extension("tla");
        let report = settled(&spec, &dir.join(cfg).with_extension("cfg"))
            .unwrap_or_else(|stop| panic!("{cfg}: {stop:?}"));
        let Verdict::InvariantError {
            invariant: named,
            at,
            ..
        } = &report.verdict
        else {
            panic!("{cfg}: {:?}", report.verdict)
        };
        assert_eq!(named, invariant, "{cfg}");
        assert_eq!(
            (
                raised_exit(at),
                report.stats.generated,
                report.stats.distinct
            ),
            (Some(exit), generated, distinct),
            "{cfg}"
        );
        assert!(report.trace.is_some(), "{cfg}");
    }
}
