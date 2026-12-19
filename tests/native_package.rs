//! A real spec compiled for the CPU, searched in-process by the Cranelift JIT through the host's
//! model ABI, whose claim the reference machine then verifies
//!
//! Each run goes startup → `pipeline::compile` (`CompileTarget::Cpu`) → the JIT runner →
//! `ReadyRun::accept_claim`. The expected verdicts and traces are TLC's. The host's claim search
//! takes no build evidence from a model loaded through the ABI yet, so a run that expands a state
//! stops with a typed refusal and no part of an answer, while one Init settles is verified whole.
//! A package or request the runner was not admitted for is refused with a typed reason before any
//! code runs

// the runners are reached only through the tests until the dispatcher runs models in-process
#[path = "support/pipeline.rs"]
mod pipeline;
#[allow(dead_code)]
#[path = "../src/runner.rs"]
mod runner;

use std::{fs, num::NonZeroU64};

use pipeline::Fixture;
use runner::jit::{JitError, JitRun, Refusal};
use warpspec_abi::wire::claim::{self, Request, Search, SearchExit};
use warpspec_gen::pipeline::{
    self as compiler, CompileRequest, CompileTarget, CompiledPackage, EffectGrant, ProbePlatform,
};
use warpspec_host::Registers;
use warpspec_interp::{
    CompiledRegisters, CompiledSeenStates, Limits, Report, RunConfig, StartupOutcome, Stop,
    Verdict, startup,
};

const CPU: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Runtime));

/// A three-state ring: TLC generates 4 states, 3 distinct, to depth 3 under `Inv`, fails
/// `Moved` on the initial `x = 0`, and fails `P`'s `[](x < 2)` at `x = 2`, kept or, under
/// `CONSTRAINT Keep` or `ACTION_CONSTRAINT Step`, pruned
const CUT: &str = "---- MODULE Cut ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Inv == x < 3
Moved == x > 0
P == [](x < 2)
Keep == x < 2
Step == x' < 2
====
";

/// Four initial states, of which TLC fails `Small` at the third, `y = 2`
const PICK: &str = "---- MODULE Pick ----
EXTENDS Naturals
VARIABLE y
Init == y \\in 0..3
Next == y' = y
Small == y < 2
====
";

/// Two variables over a three-step chain: TLC generates 4 states, 4 distinct, to depth 4 and
/// fails `Inv` at the fourth
const TWO: &str = "---- MODULE Two ----
EXTENDS Integers
VARIABLES x, b
Init == x = -1 /\\ b = FALSE
Next == x < 3 /\\ x' = x + 1 /\\ b' = ~b
Inv == x < 2
====
";

/// What one search through the JIT runner settled, as the reference machine verified it
#[derive(Debug, PartialEq)]
struct Settled {
    verdict: Verdict,
    counts: (u64, u64, u64),
    trace: Option<Vec<i64>>,
}

/// Why a search through the JIT runner gave no verified answer
#[derive(Debug, PartialEq)]
enum Unsettled {
    /// The runner refused the request before any model code ran
    Refused(Refusal),
    /// The host's search stopped with a typed reason, giving no part of an answer
    Stopped(claim::Stop),
}

fn write(
    dir: &tempfile::TempDir,
    name: &str,
    tla: &str,
    cfg: &str,
) -> (std::path::PathBuf, std::path::PathBuf) {
    let spec = dir.path().join(format!("{name}.tla"));
    let config = spec.with_extension("cfg");
    fs::write(&spec, tla).unwrap();
    fs::write(&config, cfg).unwrap();
    (spec, config)
}

/// The values of the one variable along the trace TLC prints, in order
fn xs(report: &Report) -> Option<Vec<i64>> {
    let trace = report.trace.as_ref()?;
    Some(
        trace
            .text
            .lines()
            .filter_map(|l| {
                let l = l.trim();
                let (var, value) = l.strip_prefix("/\\ ").unwrap_or(l).split_once(" = ")?;
                (var.len() == 1).then(|| value.trim().parse().unwrap())
            })
            .collect(),
    )
}

/// Run startup, compile for the CPU, search with the JIT runner and settle the claim
fn settle(name: &str, tla: &str, cfg: &str) -> Result<Settled, Unsettled> {
    let dir = tempfile::tempdir().unwrap();
    let (spec, config) = write(&dir, name, tla, cfg);
    startup(
        &spec,
        &config,
        RunConfig::recorded(Default::default(), Limits::default()),
        |out| {
            let StartupOutcome::Ready(ready) = out else {
                panic!("{name}: expected a search")
            };
            let snap = ready.snapshot().unwrap().clone();
            let input = snap.compiler_input(CPU).unwrap();
            let package = compiler::compile(&input, Default::default()).unwrap();
            let bound = ready.bind_input(&input).unwrap();
            let request = ready.claim_request(&bound)?;
            let exit = match JitRun::new(&package, &request).and_then(|run| run.search()) {
                Ok(exit) => exit,
                Err(JitError::Refused(refusal)) => return Ok(Err(Unsettled::Refused(refusal))),
                Err(e) => panic!("{name}: {e}"),
            };
            let (claim, registers, _seen) = exit.into_parts();
            if let SearchExit::Stopped(stop) = claim.outcome() {
                assert_eq!(registers, Registers::Unavailable {});
                return Ok(Err(Unsettled::Stopped(stop.reason.clone())));
            }
            assert_eq!(registers, Registers::Unchanged {});
            let exit = ready.bind_claim(
                &bound,
                claim,
                CompiledRegisters::Unused(ready.prove_unused().unwrap()),
                CompiledSeenStates::Unused(ready.prove_unused().unwrap()),
            )?;
            let (searched, verified) = ready.accept_claim(exit)?;
            let report = searched.finish(verified)?.report;
            Ok(Ok(Settled {
                counts: (
                    report.stats.generated,
                    report.stats.distinct,
                    report.stats.depth,
                ),
                trace: xs(&report),
                verdict: report.verdict,
            }))
        },
    )
    .unwrap_or_else(|e: Stop| panic!("{name}: {e:?}"))
}

fn package(name: &str, tla: &str, cfg: &str, request: CompileRequest) -> CompiledPackage {
    Fixture::load(name, tla, cfg)
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .compile(request, Default::default())
        .unwrap_or_else(|e| panic!("{name}: {e}"))
}

fn request(model: &str, words: u64) -> Request {
    Request {
        model: model.to_owned().try_into().unwrap(),
        words: NonZeroU64::new(words).unwrap(),
        deadlock: true,
        liveness: false,
        search: Search::Bfs,
    }
}

/// The typed stop of a run whose search expanded a state
fn no_evidence() -> Result<Settled, Unsettled> {
    Err(Unsettled::Stopped(claim::Stop::Refusal {
        reason: "missing original build evidence"
            .to_owned()
            .try_into()
            .unwrap(),
    }))
}

/// TLC exits 12 with `Moved` violated by the initial state `x = 0`
fn moved() -> Settled {
    Settled {
        verdict: Verdict::Violated {
            invariant: "Moved".into(),
        },
        counts: (1, 1, 0),
        trace: Some(vec![0]),
    }
}

/// TLC exits 12 with `Small` violated by the initial state `y = 2`, the third it computes
fn small() -> Settled {
    Settled {
        verdict: Verdict::Violated {
            invariant: "Small".into(),
        },
        counts: (3, 3, 0),
        trace: Some(vec![2]),
    }
}

#[test]
fn an_initial_violation_settles_with_tlc_trace() {
    assert_eq!(
        settle("Cut", CUT, "INIT Init\nNEXT Next\nINVARIANT Moved\n"),
        Ok(moved())
    );
    assert_eq!(
        settle("Pick", PICK, "INIT Init\nNEXT Next\nINVARIANT Small\n"),
        Ok(small())
    );
}

/// TLC passes `Inv` (4 generated, 3 distinct, depth 3), fails `P` at the kept `x = 2` (3, 3,
/// trace 0, 1, 2) and at the pruned `x = 2` (3, 2, trace 0, 1, 2); every one expands a state, so
/// each stops with the typed refusal and gives no part of an answer
#[test]
fn an_expanded_state_stops_without_an_answer() {
    for extra in [
        "INVARIANT Inv",
        "PROPERTY P",
        "PROPERTY P\nCONSTRAINT Keep",
        "PROPERTY P\nACTION_CONSTRAINT Step",
    ] {
        let cfg = format!("INIT Init\nNEXT Next\n{extra}\n");
        assert_eq!(settle("Cut", CUT, &cfg), no_evidence(), "{extra}");
    }
}

/// One process runs one installed model at a time; each run sees only its own model and a
/// clean checker runtime, whatever the run before it settled, refused or stopped
#[test]
fn sequential_runs_are_isolated() {
    for _ in 0..2 {
        assert_eq!(
            settle("Cut", CUT, "INIT Init\nNEXT Next\nINVARIANT Moved\n"),
            Ok(moved())
        );
        assert_eq!(
            settle("Two", TWO, "INIT Init\nNEXT Next\nINVARIANT Inv\n"),
            // the claim takes a word per variable and the model packs both in one
            Err(Unsettled::Refused(Refusal::Words {
                request: 2,
                model: 1
            }))
        );
        assert_eq!(
            settle(
                "Cut",
                CUT,
                "INIT Init\nNEXT Next\nPROPERTY P\nCONSTRAINT Keep\n"
            ),
            no_evidence()
        );
        assert_eq!(
            settle("Pick", PICK, "INIT Init\nNEXT Next\nINVARIANT Small\n"),
            Ok(small())
        );
    }
}

#[test]
fn a_request_for_another_width_is_refused() {
    let two = package("Two", TWO, "INIT Init\nNEXT Next\nINVARIANT Inv\n", CPU);
    let words = two.lir().unwrap().meta.words;
    match JitRun::new(&two, &request("Two", words + 1)) {
        Err(JitError::Refused(Refusal::Words { request, model })) => {
            assert_eq!((request, model as u64), (words + 1, words));
        }
        other => panic!("expected a width refusal, got {:?}", other.err()),
    }
}

#[test]
fn probes_and_other_targets_are_refused() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let probe = package("Cut", CUT, cfg, CompileRequest::probe(ProbePlatform::Cpu));
    assert!(matches!(
        JitRun::new(&probe, &request("Cut", 1)),
        Err(JitError::Probe)
    ));
    let gpu = package("Cut", CUT, cfg, CompileRequest::verdict(CompileTarget::Gpu));
    assert!(matches!(
        JitRun::new(&gpu, &request("Cut", 1)),
        Err(JitError::Target(CompileTarget::Gpu))
    ));
}
