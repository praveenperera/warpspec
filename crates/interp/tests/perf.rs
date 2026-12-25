//! The interpreter's fast paths against TLC: each spec here takes a shortcut the search makes
//! for speed (a part with no model value skipped by SYMMETRY, a successor probed before it is
//! built, a CONSTRAINT decided before every variable is assigned), and must give what TLC
//! 2026.12.01 gives for it, counts, verdict and trace

use std::path::PathBuf;

use warpspec_abi::check_order::KeepCallStack;
use warpspec_interp::{
    CheckError, Limits, NextCause, Options, Pruner, Report, Stop, Verdict, check,
};
use warpspec_value::TlcError;

fn path(name: &str, ext: &str) -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(format!("tests/specs/{name}.{ext}"))
}

fn run(name: &str) -> Result<Report, Stop> {
    run_with(name, name)
}

/// Checks `module` under the cfg `config`
fn run_with(module: &str, config: &str) -> Result<Report, Stop> {
    check(
        &path(module, "tla"),
        &path(config, "cfg"),
        &Options::default(),
        Limits::default(),
    )
}

/// The distinct and generated states of a passing check
fn passed(name: &str) -> (u64, u64) {
    match run(name) {
        Ok(r) if r.verdict == Verdict::Passed => (r.stats.distinct, r.stats.generated),
        other => panic!("{name}: expected a pass, got {other:?}"),
    }
}

/// A failed check's verdict, distinct and generated states, and its trace's states, each
/// as its variables' lines
fn failed(module: &str, config: &str) -> (Verdict, u64, u64, Vec<String>) {
    let r = run_with(module, config).unwrap_or_else(|e| panic!("{config}: {e:?}"));
    let text = r.trace.expect("a failure has a trace").text;
    let states = text
        .split("\n\n")
        .filter_map(|block| {
            let (_, vars) = block.split_once(">\n")?;
            Some(vars.replace('\n', " "))
        })
        .collect();
    (r.verdict, r.stats.distinct, r.stats.generated, states)
}

#[test]
fn symmetry_permutes_model_values_nested_beside_model_free_parts() {
    // model values in a record field, a function's keys, a sequence of records holding sets,
    // and a set of tuples, beside integer, string and set parts holding none
    assert_eq!(passed("SymNested"), (54, 90));
}

#[test]
fn successors_checked_in_place_count_and_trace_as_tlc() {
    // x' assigned in one disjunct is unassigned before the next tries it
    assert_eq!(passed("StreamUndo"), (18, 127));
    let states = |xs: &[[i64; 3]]| -> Vec<String> {
        xs.iter()
            .map(|[x, y, z]| format!("/\\ x = {x} /\\ y = {y} /\\ z = {z}"))
            .collect()
    };
    // a kept state fails the invariant
    let (v, d, g, trace) = failed("StreamUndo", "StreamUndoInv");
    assert_eq!(
        v,
        Verdict::Violated {
            invariant: "Small".into()
        }
    );
    assert_eq!((d, g), (11, 26));
    assert_eq!(trace, states(&[[0, 0, 0], [1, 1, 0], [2, 2, 0]]));
    // a state the CONSTRAINT prunes fails it, and is built only for the trace
    let (v, d, g, trace) = failed("StreamUndo", "StreamUndoPruned");
    assert_eq!(
        v,
        Verdict::Violated {
            invariant: "NoThree".into()
        }
    );
    assert_eq!((d, g), (18, 75));
    assert_eq!(trace, states(&[[0, 0, 0], [1, 1, 0], [2, 2, 0], [3, 3, 0]]));
    // a step to a state seen before fails the [][A]_v property
    let (v, d, g, trace) = failed("StreamUndo", "StreamUndoProp");
    assert_eq!(
        v,
        Verdict::PropertyViolated {
            kind: warpspec_interp::PropertyKind::Action,
            property: "Grows".into()
        }
    );
    assert_eq!((d, g), (10, 17));
    assert_eq!(trace, states(&[[0, 0, 0], [0, 0, 1], [0, 0, 0]]));
}

/// The verdict, distinct and generated states of checking `EarlyCon` under `config`
fn early(config: &str) -> (Verdict, u64, u64) {
    let r = run_with("EarlyCon", config).unwrap_or_else(|e| panic!("{config}: {e:?}"));
    (r.verdict, r.stats.distinct, r.stats.generated)
}

#[test]
fn constraint_asked_before_the_successor_is_built_answers_as_tlc() {
    // a conjunct reading x fails on the branch x' = 3, which the later guard leaves with
    // no successor, so TLC never asks it there
    assert_eq!(early("EarlyConGuarded"), (Verdict::Passed, 6, 55));
    // the conjunct on y comes first and is false wherever the one on x would fail, so the
    // one on x is not asked out of order
    assert_eq!(early("EarlyConPaired"), (Verdict::Passed, 2, 9));
    // every branch with x' = 3 completes, so the failure is raised on its first successor
    let (v, d, g) = early("EarlyConOpen");
    assert!(
        matches!(&v, Verdict::NextError {
            action: Some(a),
            cause: NextCause::ConstraintEval(Pruner::Constraint),
            ..
        } if a == "Open"),
        "{v:?}"
    );
    assert_eq!((d, g), (6, 11));
    let (v, d, g) = early("EarlyConAssert");
    assert_eq!(
        v,
        Verdict::NextError {
            action: Some("Open".into()),
            message: CheckError::Raised(TlcError::Assert("The first argument of Assert evaluated to FALSE; the second argument was:\n\"x is too big\""
                .into())),
            cause: NextCause::ConstraintAssert(Pruner::Constraint),
            keep_call_stack: KeepCallStack::Kept,
            then_deadlocked: false,
        }
    );
    assert_eq!((d, g), (6, 11));
    // the action fails assigning y on the branch where the conjunct on x already failed, and
    // TLC reports the action's error
    let (v, d, g) = early("EarlyConFailing");
    assert!(
        matches!(&v, Verdict::NextError { action: Some(a), message, cause: NextCause::Eval, .. }
            if a == "Failing" && message.contains("CHOOSE")),
        "{v:?}"
    );
    assert_eq!((d, g), (3, 4));
}

#[test]
fn constraint_that_prints_is_asked_where_tlc_asks_it() {
    // the conjunct on x is asked as x' is assigned, the printing one after it only once the
    // successor is built, after the action's own print
    let r = run_with("EarlyCon", "EarlyConPrinting").expect("checks");
    assert_eq!(r.verdict, Verdict::Passed);
    assert_eq!((r.stats.distinct, r.stats.generated), (4, 33));
    let a = |x: i64| format!("<<\"a\", {x}>>");
    let c = |x: i64, y: i64| format!("<<\"c\", {x}, {y}>>");
    let mut want = vec![c(0, 0)];
    for _ in 0..4 {
        want.extend([a(0), c(0, 0), c(0, 1), a(1), c(1, 0), c(1, 1), a(2), a(3)]);
    }
    let got: Vec<String> = r
        .prints
        .into_values()
        .into_iter()
        .map(|p| p.join("  "))
        .collect();
    assert_eq!(got, want);
}
