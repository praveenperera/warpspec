//! Claims whose history leaves out the rows a counterexample does not need, and failures the
//! compiled search can place but not classify. The interpreter must reach TLC's verdict from
//! them, or refuse a claim it cannot confirm

use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering};

use serde_json::json;
use warpspec_abi::RaisedKind;
use warpspec_abi::check_order::Fate;
use warpspec_abi::search_counts::BfsFrontier;
use warpspec_abi::wire::claim::{
    Admission, BfsExit, Candidate, Check, ConstraintKind, Emission, ExitClaim, Expansion,
    ExpansionExit, ExpansionFault, Fault, History, Later, Occurrence, Passed, Predicate,
    SearchExit, Standing, SuccessorCheck, Visit,
};
use warpspec_interp::{
    CompileRequest, CompileTarget, CompiledRegisters, CompiledSeenStates, EffectGrant, FinalReport,
    Limits, Options, RunConfig, StartupOutcome, Stop, Verdict, startup,
};

/// A directory of its own for the spec, removed when the test ends
struct Dir(PathBuf);

impl Drop for Dir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// Row 2 discovers 20, which row 3 generates again before the 3 it discovers. The trace to 3
/// needs rows 0, 1 and 3 alone
const NEXT: &str = "Next == \\/ x = 10 /\\ x' = 20
        \\/ x = 2 /\\ x' = 20
        \\/ x < 4 /\\ x' = x + 1
        \\/ x < 4 /\\ x' = x + 10";

/// What the interpreter makes of the claim that the search ended as `exit`
fn settle(body: &str, checks: &str, exit: ExpansionExit) -> Result<FinalReport, Stop> {
    static NEXT_DIR: AtomicU32 = AtomicU32::new(0);
    let n = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
    let dir = Dir(std::env::temp_dir().join(format!("warpspec-gap-{}-{n}", std::process::id())));
    std::fs::create_dir_all(&dir.0).expect("a spec directory");
    let (spec, conf) = (dir.0.join("Gap.tla"), dir.0.join("Gap.cfg"));
    let text = format!(
        "---- MODULE Gap ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\n{NEXT}\n{body}\n====\n"
    );
    std::fs::write(&spec, text).expect("write the spec");
    let text = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{checks}\n");
    std::fs::write(&conf, text).expect("write the cfg");
    startup(
        &spec,
        &conf,
        RunConfig::recorded(Options::default(), Limits::default()),
        |out| {
            let StartupOutcome::Ready(ready) = out else {
                panic!("expected a search")
            };
            let snapshot = ready.snapshot().unwrap().clone();
            let input = snapshot
                .compiler_input(CompileRequest::verdict(CompileTarget::Cpu(
                    EffectGrant::Runtime,
                )))
                .unwrap();
            let bound = ready.bind_input(&input).unwrap();
            let exit = SearchExit::Bfs(BfsExit::ExpansionFailure(exit));
            let claim = ExitClaim::new(ready.claim_request(&bound)?, exit).expect("a sound shape");
            let registers = ready.prove_unused().map_or_else(
                || CompiledRegisters::Supplied(vec![]),
                CompiledRegisters::Unused,
            );
            let seen = CompiledSeenStates::Unused(ready.prove_unused().expect("no seen reads"));
            let exit = ready.bind_claim(&bound, claim, registers, seen)?;
            let (searched, verified) = ready.accept_claim(exit)?;
            searched.finish(verified)
        },
    )
}

fn at(action: u32) -> Occurrence {
    Occurrence {
        action,
        emission: 0,
        slot: action,
        cursor: vec![],
        copy: 0,
    }
}

fn row(parent: u64, visit: Visit, emissions: &[(u32, u64, Admission)]) -> Expansion {
    let emissions = emissions
        .iter()
        .map(|(action, x, admission)| Emission {
            occurrence: at(*action),
            candidate: Candidate {
                state: vec![*x],
                admission: admission.clone(),
            },
        })
        .collect();
    Expansion {
        parent,
        visit,
        emissions,
    }
}

/// The search to row 3, whose predecessor the history leaves out, with `last` emitted there
fn gapped(last: &[(u32, u64, Admission)]) -> History {
    let level = BfsFrontier {
        initial: 1,
        generated: 6,
        distinct: 6,
        width: 3.try_into().unwrap(),
        level: 3.try_into().unwrap(),
    };
    let passed = Passed {
        level,
        generated: 6,
        distinct: 6,
        widest: 2,
    };
    History {
        roots: vec![Candidate {
            state: vec![0],
            admission: Admission::New,
        }],
        rows: vec![
            row(
                0,
                Visit::Dequeue,
                &[(2, 1, Admission::New), (3, 10, Admission::New)],
            ),
            row(
                1,
                Visit::Dequeue,
                &[(2, 2, Admission::New), (3, 11, Admission::New)],
            ),
            row(3, Visit::Resumed(passed), last),
        ],
    }
}

fn recalled(x: u64) -> (u32, u64, Admission) {
    let admission = Admission::Recalled {
        discovery: 5,
        representative: vec![x],
    };
    (1, 20, admission)
}

fn invariant(predicate: Predicate) -> ExpansionFault {
    ExpansionFault::Check(SuccessorCheck::Invariant {
        which: Check {
            index: 0,
            name: "Inv".to_owned().try_into().unwrap(),
        },
        fate: Fate::Kept,
        predicate,
    })
}

fn failed(last: &[(u32, u64, Admission)], failure: ExpansionFault) -> ExpansionExit {
    ExpansionExit {
        history: gapped(last),
        failure,
        step: None,
    }
}

/// Asserts the reported trace takes `x` through `want`
fn assert_trace(r: &FinalReport, want: &[u64]) {
    let trace = &r.report.trace.as_ref().expect("a trace").json["trace"];
    let xs: Vec<_> = trace
        .as_array()
        .expect("states")
        .iter()
        .map(|s| s["vars"]["x"].clone())
        .collect();
    assert_eq!(json!(xs), json!(want));
}

#[test]
fn a_history_with_a_gap_gives_the_whole_trace_and_totals() {
    let last = [recalled(20), (2, 3, Admission::New)];
    let r = settle(
        "Inv == x # 3",
        "INVARIANT Inv",
        failed(&last, invariant(Predicate::Violated {})),
    )
    .expect("a verified violation");
    assert!(matches!(&r.report.verdict, Verdict::Violated { invariant } if invariant == "Inv"));
    assert_trace(&r, &[0, 1, 2, 3]);
}

#[test]
fn a_repeat_must_recall_the_state_it_stands_for() {
    let last = [recalled(21), (2, 3, Admission::New)];
    let r = settle(
        "Inv == x # 3",
        "INVARIANT Inv",
        failed(&last, invariant(Predicate::Violated {})),
    );
    assert!(matches!(r, Err(Stop::Fault(_))), "{r:?}");
}

#[test]
fn an_unclassified_invariant_takes_its_class_from_the_replay() {
    const RAISES: &str = "Inv == x # 3 \\/ Assert(FALSE, \"three\")";
    let last = [recalled(20), (2, 3, Admission::New)];
    let check = |later| {
        let which = Check {
            index: 0,
            name: "Inv".to_owned().try_into().unwrap(),
        };
        let fate = Fate::Kept;
        let check = SuccessorCheck::Unclassified { which, fate, later };
        failed(&last, ExpansionFault::Check(check))
    };
    let twelve = |standing| Later {
        state: vec![12],
        standing,
    };
    let claim = || check(vec![twelve(Standing::New {})]);
    let r = settle(RAISES, "INVARIANT Inv", claim()).expect("a verified error");
    assert!(
        matches!(&r.report.verdict, Verdict::InvariantError { invariant, .. } if invariant == "Inv"),
        "{:?}",
        r.report.verdict
    );
    assert_trace(&r, &[0, 1, 2, 3]);
    // TLC passes over the 3 it kept and goes on to 12, so the claim must cover it
    assert!(matches!(
        settle(RAISES, "INVARIANT Inv", check(vec![])),
        Err(Stop::Unsupported(_))
    ));
    let repeat = Standing::Repeats {
        discovery: 4,
        representative: vec![11],
    };
    let r = settle(RAISES, "INVARIANT Inv", check(vec![twelve(repeat)]));
    assert!(matches!(r, Err(Stop::Fault(_))), "{r:?}");
    // an invariant that is only false, or holds, raises nothing
    for inv in ["x # 3", "x < 30"] {
        let r = settle(&format!("Inv == {inv}"), "INVARIANT Inv", claim());
        assert!(matches!(r, Err(Stop::Fault(_))), "{inv}: {r:?}");
    }
}

#[test]
fn a_constraint_fault_is_confirmed_on_the_successor_it_names() {
    let claim = |constraint| {
        failed(
            &[recalled(20)],
            ExpansionFault::Constraint {
                occurrence: at(2),
                constraint,
                fault: Fault {
                    site: 0,
                    raised: RaisedKind::Assert,
                },
            },
        )
    };
    let raises = "Fits == x # 3 \\/ Assert(FALSE, \"three\")";
    let r =
        settle(raises, "CONSTRAINT Fits", claim(ConstraintKind::State)).expect("a verified error");
    assert!(
        matches!(&r.report.verdict, Verdict::NextError { .. }),
        "{:?}",
        r.report.verdict
    );
    // the successor's constraint must be the kind that raised, and must raise
    let r = settle(raises, "CONSTRAINT Fits", claim(ConstraintKind::Action));
    assert!(matches!(r, Err(Stop::Fault(_))), "{r:?}");
    let r = settle(
        "Fits == x < 30",
        "CONSTRAINT Fits",
        claim(ConstraintKind::State),
    );
    assert!(matches!(r, Err(Stop::Fault(_))), "{r:?}");
}
