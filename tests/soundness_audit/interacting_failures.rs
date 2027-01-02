//! Failures that meet in one check: a register write reached through a cfg substitution, an
//! encoding overflow and an unsupported runtime effect on one parent, and a deadlock or an
//! evaluation error found before a later runtime effect, with the trace, ALIAS, `_POSSIBLE`
//! and POSTCONDITION steps that follow it. Each run must give TLC's verdict, counts and trace
//! or stop with no part of an answer, and a replay too short to order the failures must not
//! name an order or counts. A statement's register writes and a process run through a
//! substitution are covered by `startup_scope` and `startup_effects`. Every verdict, count,
//! trace and print here was confirmed with TLC 2026.11.28

use serde_json::{Value, json};

use crate::gen_error_class::{Answer, Decline, transcript};
use crate::harness::{AUTO_COLD, json as parse, refusal_kind, run};
use crate::support::{Run, arg, check_every_run, tlc, write_spec};

/// The trace's variable records, or `None` when the report has no trace
fn trace(v: &Value) -> Option<Vec<Value>> {
    v["trace"]
        .as_array()
        .map(|t| t.iter().map(|s| s["vars"].clone()).collect())
}

/// Distinct, generated and queued states of whichever search answered: tier 0's
/// `stopped_bfs`, a compiled search's `compiled_bfs`, or a pass's `stats`,
/// exactly one of which a report carries
fn totals(at: &str, v: &Value) -> [u64; 3] {
    let given: Vec<&Value> = ["stats", "stopped_bfs", "compiled_bfs"]
        .into_iter()
        .map(|f| &v[f])
        .filter(|t| !t.is_null())
        .collect();
    assert_eq!(given.len(), 1, "{at}");
    let t = given[0];
    let count = |k: &str| t[k].as_u64().expect(at);
    [count("distinct"), count("generated"), count("queue")]
}

/// Asserts the run stopped with an error of `kind` whose message starts with `message`, and
/// carries no part of an answer: no totals, violation, trace, print the search made,
/// postcondition or tier-0 check, and, unless `partial`, none of the compiled search's partial
/// counts or failure order
fn assert_stop(at: &str, code: Option<i32>, v: &Value, kind: &str, message: &str, partial: bool) {
    assert_stop_after(at, code, v, kind, message, partial, &[]);
}

/// [`assert_stop`] of a run whose startup printed `startup`, which TLC prints before any
/// verdict and the report keeps
fn assert_stop_after(
    at: &str,
    code: Option<i32>,
    v: &Value,
    kind: &str,
    message: &str,
    partial: bool,
    startup: &[&str],
) {
    assert_eq!(code, Some(1), "{at}");
    assert_eq!(v["result"], "stopped", "{at}");
    assert_eq!(v["error"]["kind"], kind, "{at}");
    let said = v["error"]["message"].as_str().unwrap_or_default();
    assert!(said.starts_with(message), "{at}");
    for field in [
        "stats",
        "stopped_bfs",
        "violation",
        "trace",
        "lasso_trace",
        "postcondition",
    ] {
        assert!(v[field].is_null(), "{field}: {at}");
    }
    assert_eq!(v["prints"], json!(startup), "{at}");
    assert_ne!(v["tier0"]["outcome"], "checked", "{at}");
    if !partial {
        assert!(v["compiled_bfs"].is_null(), "{at}");
        assert!(v.get("invariants_before_stop").is_none(), "{at}");
    }
}

/// A forced compiled backend refuses, before searching, a continued check whose search has
/// runtime effects; automatic selection gives it to the interpreter
const EFFECTS_REFUSED: &str =
    "continued checks with properties or runtime effects require the interpreter";

/// Whether `run` forces a compiled backend
fn compiled(run: Run) -> bool {
    match run {
        Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => true,
        Run::Interp | Run::AutoCold | Run::AutoWarm => false,
    }
}

/// Asserts a forced compiled backend declined at `kind` with no part of an answer
fn assert_unsupported(at: &str, code: Option<i32>, v: &Value, kind: &str) {
    assert_stop(at, code, v, kind, "", false);
    assert_eq!(v["error"]["reason"], "unsupported", "{at}");
}

/// Asserts the finalizer the check could not compute stopped it with no part of an answer: the
/// report names that finalizer's refusal, and nothing it printed or settled
fn assert_finalizer_unsupported(at: &str, code: Option<i32>, v: &Value, message: &str) {
    let post = &v["postcondition"];
    assert!(
        post["error"]
            .as_str()
            .is_some_and(|e| e.starts_with(message)),
        "{at}"
    );
    assert_eq!(post["printed"], json!([]), "{at}");
    for check in post["checked"].as_array().expect(at) {
        assert_eq!(check["outcome"], "refused", "{at}");
    }
    let mut search = v.clone();
    search["postcondition"] = Value::Null;
    assert_stop(at, code, &search, "runner", message, false);
    assert_eq!(v["error"]["reason"], "unsupported", "{at}");
}

/// A model whose `Next` writes the register `key` through the constant `C`, which the cfg
/// substitutes with `D`, on even steps and writes `x + 10` on odd ones, then reads the
/// register into `y`. A step from `x = 3` with `y = 11` exists only when the second use of
/// `C` writes nothing
fn substituted_write_spec(key: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, TLC\nCONSTANT C\nVARIABLES x, y\nD == TLCSet({key}, 1)\nInit == x = 0 /\\ y = 0\nNext == \\/ /\\ x < 4\n           /\\ IF x % 2 = 0 THEN C ELSE TLCSet({key}, x + 10)\n           /\\ x' = x + 1\n           /\\ y' = TLCGet({key})\n        \\/ x = 3 /\\ y = 11 /\\ x' = 9 /\\ y' = 0\n        \\/ UNCHANGED <<x, y>>\n====\n"
    )
}

/// TLC computes `D` at each use of `C` under `C <- D`, numeric and named key alike, so
/// the second use writes again (exit 0, 5 distinct, 10 generated), where a named write in
/// a plain definition folds at startup. Every compiled run declines the registers, whose order
/// it does not fix; every run that answers gives TLC's counts
#[test]
fn a_substituted_definition_writes_its_register_at_each_use() {
    for key in ["1", "\"s:d\""] {
        let cfg = "CONSTANT C <- D\nINIT Init\nNEXT Next\n";
        for (run, code, v) in
            check_every_run(&substituted_write_spec(key), cfg, &[], &["--threads", "1"])
        {
            let at = format!("{key} on {run:?}: {v}");
            if compiled(run) {
                assert_unsupported(&at, code, &v, refusal_kind(&v));
                continue;
            }
            Answer::new(0, (5, 10, 5)).assert(&at, code, &v);
        }
    }
}

/// `Step` counts `x` round 0..5. `Wide` leaves the narrow encoding a first search infers,
/// and `Quit` asks TLC to stop, from the same parent in either order or from different
/// parents
const MISSED: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Step == x' = (x + 1) % 6
Wide(at) == x = at /\ x' = x + 40
Quit(at) == x = at /\ TLCSet("exit", TRUE) /\ x' = x
WideFirst == Step \/ Wide(2) \/ Quit(2)
QuitFirst == Step \/ Quit(2) \/ Wide(2)
WideEarlier == Step \/ Wide(2) \/ Quit(3)
QuitEarlier == Step \/ Quit(2) \/ Wide(3)
Late == x # 4
====
"#;

fn missed_cfg(next: &str) -> String {
    format!("INIT Init\nNEXT {next}\nINVARIANT Late\n")
}

/// TLC finishes the parent that requests exit. A forced compiled backend declines before its
/// search, so neither the overflow nor the effect shows as part of an answer
#[test]
fn an_overflow_beside_a_runtime_effect_never_hides_it() {
    for (next, expected) in [
        ("WideFirst", [5, 6, 2]),
        ("QuitFirst", [5, 6, 2]),
        ("WideEarlier", [6, 7, 2]),
        ("QuitEarlier", [4, 5, 1]),
    ] {
        let dir = tempfile::tempdir().unwrap();
        write_spec(dir.path(), "M", MISSED, &missed_cfg(next));
        let (exit, text) = tlc(dir.path(), "interp", &["-continue", "M"]);
        assert_eq!(exit, Some(0), "{text}");
        let [d, g, q] = expected;
        assert!(
            text.contains(&format!(
                "{g} states generated, {d} distinct states found, {q} states left on queue."
            )),
            "{text}"
        );
        for (run, code, v) in check_every_run(
            MISSED,
            &missed_cfg(next),
            &[],
            &["--continue", "--threads", "1"],
        ) {
            let at = format!("{next} on {run:?}: {v}");
            if compiled(run) {
                assert_stop(&at, code, &v, "generation", EFFECTS_REFUSED, false);
                continue;
            }
            assert_eq!(totals(&at, &v), expected, "{at}");
            if next == "WideEarlier" {
                // check reports the invariant even though tlc -continue exits successfully
                assert_eq!(code, Some(12), "{at}");
                assert_eq!(v["result"], "violation", "{at}");
                assert_eq!(v["violation"]["property"], "Late", "{at}");
                assert_eq!(
                    trace(&v),
                    Some((0..5).map(|x| json!({"x":x})).collect()),
                    "{at}"
                );
            } else {
                assert_eq!(code, Some(0), "{at}");
                assert_eq!(v["result"], "ok", "{at}");
                assert!(v["trace"].is_null(), "{at}");
            }
        }
    }
}

/// Without `-continue` TLC stops at the first failure: `Quit` with exit 0 (6 generated, 5
/// distinct, 2 left) when it shares the overflow's parent, which every compiled run declines
/// with no part of an answer, and `Late` at `x = 4` (exit 12, 6 generated,
/// 6 distinct, 1 left) before an effect a level later, which every compiled run reports
/// with TLC's trace and totals, `--compact` and `--spill` included
#[test]
fn the_first_of_an_overflow_and_a_runtime_effect_decides_the_check() {
    for (run, code, v) in
        check_every_run(MISSED, &missed_cfg("WideFirst"), &[], &["--threads", "1"])
    {
        let at = format!("WideFirst on {run:?}: {v}");
        if compiled(run) {
            assert_unsupported(&at, code, &v, "runner");
            continue;
        }
        assert_eq!(code, Some(0), "{at}");
        assert_eq!(v["result"], "ok", "{at}");
        assert_eq!(totals(&at, &v), [5, 6, 2], "{at}");
        assert!(v["trace"].is_null(), "{at}");
    }
    for (run, code, v) in
        check_every_run(MISSED, &missed_cfg("WideEarlier"), &[], &["--threads", "1"])
    {
        let at = format!("WideEarlier on {run:?}: {v}");
        assert_eq!(code, Some(12), "{at}");
        assert_eq!(v["violation"]["property"], "Late", "{at}");
        assert_eq!(totals(&at, &v), [6, 6, 1], "{at}");
        let xs: Vec<Value> = (0..5).map(|x| json!({ "x": x })).collect();
        assert_eq!(trace(&v), Some(xs), "{at}");
    }
}

/// `x = 1` deadlocks a level before `x = 2` asks TLC to stop. The `ALIAS` doubles `x` and
/// the POSTCONDITION prints the level it reads
const DEADLOCK_FIRST: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in {1, 2}
        \/ x = 2 /\ TLCSet("exit", TRUE) /\ x' = 3
        \/ x = 3 /\ x' = 0
Alias == [x |-> x, double |-> 2 * x]
View == [v |-> x + 10]
Late == x # 3
Seen == x = 2
Never == x = 7
Post == PrintT(<<"POST", TLCGet("level")>>)
====
"#;

/// The `ALIAS` trace TLC prints to the state that deadlocks or fails to evaluate `Next`
fn alias_trace() -> Option<Vec<Value>> {
    Some(vec![
        json!({"x": 0, "double": 0}),
        json!({"x": 1, "double": 2}),
    ])
}

/// TLC's `-continue` stops at a deadlock (exit 11; 3 generated, 3 distinct, 1 left), prints
/// the trace through the `ALIAS` and then runs the POSTCONDITION (`<<"POST", 0>>`), which
/// the interpreter gives too, and automatic selection with it. `--no-trace` and a
/// `--trace-limit` the trace passes drop only the trace. Under the cfg's VIEW TLC gives the
/// same totals over the trace 0, 1. A forced compiled backend refuses each before the search
#[test]
fn a_deadlock_before_a_runtime_effect_keeps_its_trace_and_postcondition() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Late\nALIAS Alias\nPOSTCONDITION Post\n";
    for (flags, traced) in [(&[][..], true), (&["--no-trace"][..], false)] {
        let extra = [&["--continue", "--threads", "1"][..], flags].concat();
        for (run, code, v) in check_every_run(DEADLOCK_FIRST, cfg, &[], &extra) {
            let at = format!("{flags:?} on {run:?}: {v}");
            if compiled(run) {
                assert_stop(&at, code, &v, "generation", EFFECTS_REFUSED, false);
                continue;
            }
            assert_eq!(code, Some(11), "{at}");
            assert_eq!(v["result"], "deadlock", "{at}");
            assert_eq!(totals(&at, &v), [3, 3, 1], "{at}");
            assert_eq!(v["invariants_before_stop"], json!([]), "{at}");
            let want = if traced { alias_trace() } else { None };
            assert_eq!(trace(&v), want, "{at}");
            let printed = json!(["<<\"POST\", 0>>"]);
            assert_eq!(v["postcondition"]["printed"], printed, "{at}");
        }
    }

    let viewed = "INIT Init\nNEXT Next\nINVARIANT Late\nVIEW View\nPOSTCONDITION Post\n";
    let states = Some(vec![json!({"x": 0}), json!({"x": 1})]);
    for (what, cfg, flags, want) in [
        ("trace limit", cfg, &["--trace-limit", "1"][..], None),
        ("VIEW", viewed, &[][..], states),
    ] {
        let extra = [&["--continue", "--threads", "1"][..], flags].concat();
        for (run, code, v) in check_every_run(DEADLOCK_FIRST, cfg, &[], &extra) {
            let at = format!("{what} on {run:?}: {v}");
            if compiled(run) {
                assert_unsupported(&at, code, &v, "generation");
                continue;
            }
            assert_eq!(code, Some(11), "{at}");
            assert_eq!(totals(&at, &v), [3, 3, 1], "{at}");
            assert_eq!(trace(&v), want, "{at}");
            let printed = json!(["<<\"POST\", 0>>"]);
            assert_eq!(v["postcondition"]["printed"], printed, "{at}");
        }
    }

    // TLC writes a trace dump where -continue stops at a deadlock, which warpspec does not
    // write, so it refuses the pair before checking anything
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "M", DEADLOCK_FIRST, cfg);
    let dump = dir.path().join("dump.json");
    let out = run(&[
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--json",
        "--continue",
        "--dump-trace-json",
        arg(&dump),
    ]);
    let v = parse(&out);
    assert_stop(
        &format!("{v}"),
        out.status.code(),
        &v,
        "usage",
        "error: the argument '--continue' cannot be used with '--dump-trace-json",
        false,
    );
    assert!(!dump.exists());
}

/// Without `-continue` TLC stops at the deadlock (exit 11; 3, 3, 1) and replays the
/// `_POSSIBLE` witnesses it counted: `Seen`, generated beside the deadlocked state, holds and
/// the POSTCONDITION runs (`<<"POST", 0>>`), while an unwitnessed `Never` prints
/// `[Never |-> 0]` and fails before the POSTCONDITION. Counting a witness sets a register,
/// which every forced compiled search declines
#[test]
fn a_deadlock_replays_possible_witnesses_before_finalizers() {
    for (possible, outcome, printed) in [
        ("Seen", "true", ["<<\"POST\", 0>>"]),
        ("Never", "false", ["[Never |-> 0]"]),
    ] {
        let cfg = format!(
            "INIT Init\nNEXT Next\nINVARIANT Late\nALIAS Alias\nPOSTCONDITION Post\n_POSSIBLE {possible}\n"
        );
        for (run, code, v) in check_every_run(DEADLOCK_FIRST, &cfg, &[], &["--threads", "1"]) {
            let at = format!("{possible} on {run:?}: {v}");
            if compiled(run) {
                assert_unsupported(&at, code, &v, "generation");
                continue;
            }
            Answer::new(11, (3, 3, 2))
                .prints(&printed)
                .trace(&["double = 0, x = 0", "double = 2, x = 1"])
                .assert(&at, code, &v);
            assert_eq!(totals(&at, &v), [3, 3, 1], "{at}");
            let checked = &v["postcondition"]["checked"];
            assert_eq!(checked[0]["kind"], "possible", "{at}");
            assert_eq!(checked[0]["outcome"], outcome, "{at}");
            let finalized = checked.as_array().map(Vec::len);
            assert_eq!(
                finalized,
                Some(if outcome == "true" { 2 } else { 1 }),
                "{at}"
            );
            assert_eq!(v["postcondition"]["printed"], json!(printed), "{at}");
        }
    }
}

/// `x = 1` fails to evaluate `Next` before it generates a successor, a level before `x = 2`
/// asks TLC to stop
const ERROR_FIRST: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in {1, 2}
        \/ x = 1 /\ x' = 1 \div (x - 1)
        \/ x = 2 /\ TLCSet("exit", TRUE) /\ x' = 3
        \/ x = 3 /\ x' = 0
Alias == [x |-> x, double |-> 2 * x]
Late == x # 3
Never == x = 7
Post == PrintT(<<"POST", TLCGet("level")>>)
====
"#;

/// With deadlock checking off, TLC stops at the error with or without `-continue` (exit 255;
/// 3 generated, 3 distinct, 1 left), prints the trace through the `ALIAS`, and neither replays
/// `_POSSIBLE` witnesses nor runs the POSTCONDITION. With it on, `-continue` goes on from the
/// error to find the state deadlocked, since Next generated nothing from it, and stops there
/// (exit 11, same totals and trace) after printing the error, then runs the POSTCONDITION
/// (`<<"POST", 0>>`). A forced compiled backend refuses the register reads and writes before
/// the search. `--continue` refuses `_POSSIBLE`, which only the plain search counts
#[test]
fn an_error_before_a_runtime_effect_runs_no_finalizers() {
    let on = "INIT Init\nNEXT Next\nINVARIANT Late\nALIAS Alias\nPOSTCONDITION Post\n";
    let off = format!("{on}CHECK_DEADLOCK FALSE\n");
    let possible = format!("{off}_POSSIBLE Never\n");
    for (what, cfg, extra) in [
        (
            "continue",
            off.as_str(),
            &["--continue", "--threads", "1"][..],
        ),
        ("deadlock", on, &["--continue", "--threads", "1"][..]),
        (
            "deadlock without a trace",
            on,
            &["--continue", "--threads", "1", "--no-trace"][..],
        ),
        ("_POSSIBLE", possible.as_str(), &["--threads", "1"][..]),
    ] {
        let deadlock = what.starts_with("deadlock");
        for (run, code, v) in check_every_run(ERROR_FIRST, cfg, &[], extra) {
            let at = format!("{what} on {run:?}: {v}");
            match run {
                _ if compiled(run) && what == "_POSSIBLE" => {
                    assert_unsupported(&at, code, &v, "generation");
                }
                _ if compiled(run) => {
                    assert_stop(&at, code, &v, "generation", EFFECTS_REFUSED, false);
                }
                _ if deadlock => {
                    assert_eq!(code, Some(11), "{at}");
                    assert_eq!(v["result"], "deadlock", "{at}");
                    assert_eq!(v["error_before_stop"]["kind"], "next_evaluation", "{at}");
                    assert_eq!(v["invariants_before_stop"], json!([]), "{at}");
                    assert_eq!(totals(&at, &v), [3, 3, 1], "{at}");
                    let want = if extra.contains(&"--no-trace") {
                        None
                    } else {
                        alias_trace()
                    };
                    assert_eq!(trace(&v), want, "{at}");
                    let post = json!(["<<\"POST\", 0>>"]);
                    assert_eq!(v["postcondition"]["printed"], post, "{at}");
                }
                _ => {
                    assert_eq!(code, Some(255), "{at}");
                    assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
                    assert_eq!(totals(&at, &v), [3, 3, 1], "{at}");
                    assert_eq!(trace(&v), alias_trace(), "{at}");
                    assert!(v["postcondition"].is_null(), "{at}");
                    assert_eq!(v["prints"], json!([]), "{at}");
                    if what == "continue" {
                        assert_eq!(v["invariants_before_stop"], json!([]), "{at}");
                    }
                }
            }
        }
    }

    for (run, code, v) in check_every_run(ERROR_FIRST, &possible, &[], &["--continue"]) {
        let at = format!("_POSSIBLE with --continue on {run:?}: {v}");
        assert_stop(&at, code, &v, "generation", "the cfg's _POSSIBLE", false);
        assert_eq!(v["error"]["reason"], "unsupported", "{at}");
    }
}

/// `x = 10` breaks `Early` a level before `x = 1` deadlocks, and `x = 12` breaks `Late` a
/// level after it; under `Raise`, `x = 1` first fails to evaluate `Next`. The POSTCONDITION
/// prints the search's statistics and the length of the counterexample it reads, and holds
/// only on a two-state counterexample. `Next` stays one action, whose record in the
/// counterexample needs no split; `Split` has two
const STOP_STATS: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC, FiniteSets, TLCExt
VARIABLE x
Init == x = 0
After(stuck) == IF x = 0 THEN {1, 10} ELSE IF x = 1 THEN stuck ELSE {n \in {x + 1} : x \in 10..12}
Grow == x' \in After({})
Raise == x' \in After({1 \div (x - 1)})
Split == \/ x = 0 /\ x' \in {1, 10}
         \/ x \in 10..12 /\ x' = x + 1
Early == x # 10
Late == x # 12
Stats == TLCGet("stats")
Post == /\ PrintT(<<"POST", Stats.distinct, Stats.generated, Stats.queue, Stats.diameter,
                    Cardinality(CounterExample.state)>>)
        /\ Cardinality(CounterExample.state) = 2
====
"#;

/// TLC's `-continue` stops at the deadlock at `x = 1` (exit 11; 3 generated, 3 distinct, 1
/// left), having printed `Early`, and after the error first where `Next` raises one, and
/// never reaches `Late`. Its POSTCONDITION reads the statistics and counterexample of that
/// stop: `<<"POST", 3, 3, 1, 2, 2>>`, which holds. Every run gives them too, `--no-trace`
/// included, which drops only the report's trace, and so does the TLC adapter, in TLC's order.
/// Under `Split`, which TLC answers alike, warpspec does not know the record of each action TLC
/// splits `Next` into, so reading the counterexample stops the check with no part of an answer
#[test]
fn a_continued_deadlock_gives_its_postcondition_the_stop() {
    let post = "<<\"POST\", 3, 3, 1, 2, 2>>";
    for next in ["Grow", "Raise"] {
        let cfg = format!("INIT Init\nNEXT {next}\nINVARIANT Early Late\nPOSTCONDITION Post\n");
        for traced in [true, false] {
            let mut extra = vec!["--continue", "--threads", "1"];
            if !traced {
                extra.push("--no-trace");
            }
            for (run, code, v) in check_every_run(STOP_STATS, &cfg, &[], &extra) {
                let at = format!("{next} traced {traced} on {run:?}: {v}");
                assert_eq!(code, Some(11), "{at}");
                assert_eq!(v["result"], "deadlock", "{at}");
                assert_eq!(totals(&at, &v), [3, 3, 1], "{at}");
                assert_eq!(v["invariants_before_stop"], json!(["Early"]), "{at}");
                let raised = &v["error_before_stop"]["kind"];
                match next {
                    "Raise" => assert_eq!(raised, "next_evaluation", "{at}"),
                    _ => assert!(raised.is_null(), "{at}"),
                }
                let want = traced.then(|| vec![json!({"x": 0}), json!({"x": 1})]);
                assert_eq!(trace(&v), want, "{at}");
                assert_eq!(v["postcondition"]["printed"], json!([post]), "{at}");
                assert_eq!(v["postcondition"]["checked"][0]["outcome"], "true", "{at}");
            }
        }

        let dir = tempfile::tempdir().expect("temp dir");
        write_spec(dir.path(), "M", STOP_STATS, &cfg);
        for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
            let (code, text) = tlc(dir.path(), backend, &["-continue", "M"]);
            let at = format!("{next} through tlc on {backend}: {text}");
            assert_eq!(code, Some(11), "{at}");
            let mut want = vec!["Error: Invariant Early is violated."];
            if next == "Raise" {
                want.push("Error: The second argument of \\div is 0.");
            }
            want.extend([
                "Error: Deadlock reached.",
                post,
                "3 states generated, 3 distinct states found, 1 states left on queue.",
            ]);
            let mut from = 0;
            for line in want {
                let found = text[from..]
                    .find(line)
                    .unwrap_or_else(|| panic!("{line}: {at}"));
                from += found + line.len();
            }
            assert!(!text.contains("Late"), "{at}");
        }
    }

    let split = "INIT Init\nNEXT Split\nINVARIANT Early Late\nPOSTCONDITION Post\n";
    for (run, code, v) in check_every_run(STOP_STATS, split, &[], &["--continue", "--threads", "1"])
    {
        let at = format!("Split on {run:?}: {v}");
        let why = "TLCExt!CounterExample's action record of an action TLC's split of Next gives";
        assert_finalizer_unsupported(&at, code, &v, why);
    }
}

/// `x = 5` breaks `Early` as an initial state, its successor `x = 6` breaks `Mid`, and `x = 1`
/// then fails to evaluate `Next` before `x = 10` asks TLC to stop
const INIT_ORIGIN: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0, 5}
Next == \/ x = 0 /\ x' \in {1, 10}
        \/ x = 5 /\ x' = 6
        \/ x = 1 /\ x' = 1 \div (x - 1)
        \/ x = 10 /\ TLCSet("exit", TRUE) /\ x' = 11
Early == x # 5
Mid == x # 6
====
"#;

/// TLC's `-continue` prints `Early` as a violation by the initial state before it finishes
/// computing them, then `Mid` with its trace 5, 6 and the error after (exit 255; 5
/// generated, 5 distinct, 2 left), as the TLC adapter does wherever the interpreter may
/// answer. The runtime effect at `x = 10` comes after the stop in TLC's order. A forced
/// compiled backend refuses a continued check with runtime effects
#[test]
fn the_tlc_adapter_keeps_where_a_continued_failure_was_found() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Early\nINVARIANT Mid\nCHECK_DEADLOCK FALSE\n";
    let dir = tempfile::tempdir().expect("temp dir");
    write_spec(dir.path(), "M", INIT_ORIGIN, cfg);
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        let (code, text) = tlc(dir.path(), backend, &["-continue", "M"]);
        let at = format!("{backend}: {text}");
        if matches!(backend, "jit" | "rustc") {
            assert_eq!(code, Some(1), "{at}");
            assert!(text.contains("require the interpreter"), "{at}");
            for answer in ["Invariant", "states generated", "x = "] {
                assert!(!text.contains(answer), "{answer}: {at}");
            }
            continue;
        }
        assert_eq!(code, Some(255), "{at}");
        let mut from = 0;
        for line in [
            "Computing initial states...",
            "Error: Invariant Early is violated by the initial state:",
            "x = 5",
            "Finished computing initial states: 2 distinct states generated",
            "Error: Invariant Mid is violated.",
            "Error: The behavior up to this point is:",
            "x = 5",
            "x = 6",
            "Error: The second argument of \\div is 0.",
            "x = 0",
            "x = 1",
            "Error: The second argument of \\div is 0.",
            "x = 0",
            "x = 1",
            "5 states generated, 5 distinct states found, 2 states left on queue.",
        ] {
            let found = text[from..]
                .find(line)
                .unwrap_or_else(|| panic!("{line}: {at}"));
            from += found + line.len();
        }
        assert!(!text.contains("Invariant Early is violated.\n"), "{at}");
    }
}

/// `Pick` draws one random value at startup, which TLC reads in the `ALIAS` and in the
/// POSTCONDITION it computes then, and the search prints at each step
const REDRAW: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Pick == RandomElement(1..5)
Init == x = 0
Next == x < 3 /\ PrintT(<<"step", x>>) /\ x' = x + 1
Inv == x < 2
Alias == [x |-> x, pick |-> Pick]
Post == PrintT(<<"POST", Pick>>)
====
"#;

/// TLC prints `<<"POST", p>>` as it computes the constant POSTCONDITION at startup, then
/// each step in the search and both recovery walks, and stops at `Inv`
/// (exit 12; 3 generated, 3 distinct, 0 left) with every
/// `ALIAS` state reading the same `p`
#[test]
fn the_alias_replays_the_startup_draw() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nALIAS Alias\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n";
    for (run, code, v) in check_every_run(REDRAW, cfg, &[], &["--threads", "1"]) {
        let at = format!("{run:?}: {v}");
        match run {
            // the search prints, so these stop after only the startup print
            Run::Jit | Run::JitCompact | Run::JitSpill | Run::Rustc => {
                let drawn = v["prints"][0].as_str().unwrap_or_default().to_string();
                assert!(drawn.starts_with("<<\"POST\", "), "{at}");
                Decline::Effects.assert_after(&at, code, &v, &[&drawn]);
            }
            Run::Interp | Run::AutoCold | Run::AutoWarm => {
                assert_eq!(code, Some(12), "{at}");
                assert_eq!(totals(&at, &v), [3, 3, 0], "{at}");
                let states = trace(&v).expect(&at);
                let pick = &states[0]["pick"];
                let xs: Vec<Value> = (0..3).map(|x| json!({"x": x, "pick": pick})).collect();
                assert_eq!(states, xs, "{at}");
                assert_eq!(
                    v["prints"],
                    json!([
                        format!("<<\"POST\", {pick}>>"),
                        "<<\"step\", 0>>",
                        "<<\"step\", 1>>",
                        "<<\"step\", 0>>",
                        "<<\"step\", 1>>",
                        "<<\"step\", 0>>",
                        "<<\"step\", 1>>"
                    ]),
                    "{at}"
                );
                let stopped = &v["stopped_bfs"];
                let given = ["distinct", "generated", "depth"].map(|k| stopped[k].as_u64());
                assert_eq!(given, [Some(3); 3], "{at}");
            }
        }
    }

    // the declined check's state dump goes with it: a file already at the path keeps what it
    // held, and none is made where there was none
    let dir = tempfile::tempdir().expect("temp dir");
    let at_use = REDRAW.replace("x < 3", "x < RandomElement(3..5)");
    let (spec, conf) = write_spec(dir.path(), "M", &at_use, cfg);
    let kept = dir.path().join("kept.dump");
    std::fs::write(&kept, "KEEP").expect("write the old dump");
    let fresh = dir.path().join("fresh.dump");
    for dump in [&kept, &fresh] {
        let out = crate::harness::tier0(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--json",
            "--no-cache",
            "--cpu-backend",
            "interp",
            "--threads",
            "1",
            "--dump-states",
            arg(dump),
        ])
        .output()
        .expect("run warpspec");
        let v = parse(&out);
        assert_eq!(out.status.code(), Some(1), "{v}");
        assert_eq!(v["error"]["kind"], "runner", "{v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
        assert!(v["dump_states"].is_null(), "{v}");
    }
    assert_eq!(
        std::fs::read_to_string(&kept).expect("the old dump"),
        "KEEP"
    );
    assert!(!fresh.exists());
}

/// One model checked with `--continue --threads 1` on every run: a forced compiled one refuses it
/// where the search prints, and every other gives TLC's exit, result, (distinct, generated,
/// queued) totals, trace values of `x`, prints and the invariants it reported before the stop,
/// where `before` names them
struct ContinuedStop<'a> {
    what: &'a str,
    tla: &'a str,
    cfg: &'a str,
    exit: i32,
    result: &'a str,
    totals: [u64; 3],
    trace: &'a [i64],
    prints: &'a [&'a str],
    before: Option<&'a [&'a str]>,
}

/// An Assert in a CONSTRAINT or an ACTION_CONSTRAINT fails on the successor `x = 2`
const CONSTRAINT_ASSERT: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
StepCheck == Assert(x' # 2, "step check")
Keep == Assert(x # 2, "state check")
====
"#;

/// `x = 0` breaks `Inv` as Init's first state, and Init's second fails to evaluate
const INIT_FAULT: &str = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0 \/ x = (1 \div 0)
Next == UNCHANGED x
Inv == x # 0
====
"#;

/// `x = 0`'s successor breaks `Inv`, and `x = 1` has none, so it deadlocks
const VIOLATION_THEN_DEADLOCK: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0, 1}
Next == PrintT(<<"next", x>>) /\ x = 0 /\ x' = 2
Inv == x # 2
====
"#;

/// `Next` prints, then fails an Assert from `x = 1` before it generates any successor
const ERROR_THEN_DEADLOCK: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ PrintT(<<"n", x>>) /\ Assert(x # 1, "boom") /\ x' = x + 1
====
"#;

/// TLC's `-continue` stops at the first error or deadlock and nowhere else:
/// - an Assert in a CONSTRAINT or ACTION_CONSTRAINT on `x = 2` exits 14 with 3 generated, 2
///   distinct, 0 left and the trace 0, 1, 2, counting the successor that raised;
/// - Init's error exits 75 after `Inv` fails on `x = 0` (1 generated, 1 distinct, 1 left),
///   whatever the false invariant before it;
/// - `Inv` fails on `x = 2`, then `x = 1` deadlocks (exit 11; 3 generated, 3 distinct, 1
///   left), with a second print at x = 0 while recovering the violation;
/// - the Assert raised at `x = 1` before any successor, then the deadlock there (exit 11; 2
///   generated, 2 distinct, 0 left), with two traces and a worker counterexample
#[test]
fn a_continued_search_stops_where_tlc_does() {
    let cases = [
        ContinuedStop {
            what: "CONSTRAINT Assert",
            tla: CONSTRAINT_ASSERT,
            cfg: "INIT Init\nNEXT Next\nCONSTRAINT Keep\n",
            exit: 14,
            result: "error",
            totals: [2, 3, 0],
            trace: &[0, 1, 2],
            prints: &[],
            before: None,
        },
        ContinuedStop {
            what: "ACTION_CONSTRAINT Assert",
            tla: CONSTRAINT_ASSERT,
            cfg: "INIT Init\nNEXT Next\nACTION_CONSTRAINT StepCheck\n",
            exit: 14,
            result: "error",
            totals: [2, 3, 0],
            trace: &[0, 1, 2],
            prints: &[],
            before: None,
        },
        ContinuedStop {
            what: "Init error",
            tla: INIT_FAULT,
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            exit: 75,
            result: "error",
            totals: [1, 1, 1],
            trace: &[],
            prints: &[],
            before: None,
        },
        ContinuedStop {
            what: "violation then deadlock",
            tla: VIOLATION_THEN_DEADLOCK,
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            exit: 11,
            result: "deadlock",
            totals: [3, 3, 1],
            trace: &[1],
            prints: &["<<\"next\", 0>>", "<<\"next\", 0>>", "<<\"next\", 1>>"],
            before: Some(&["Inv"]),
        },
        ContinuedStop {
            what: "error then deadlock",
            tla: ERROR_THEN_DEADLOCK,
            cfg: "INIT Init\nNEXT Next\n",
            exit: 11,
            result: "deadlock",
            totals: [2, 2, 0],
            trace: &[0, 1],
            prints: &[
                "<<\"n\", 0>>",
                "<<\"n\", 1>>",
                "<<\"n\", 0>>",
                "<<\"n\", 0>>",
                "<<\"n\", 0>>",
            ],
            before: Some(&[]),
        },
    ];
    for c in cases {
        for (run, code, v) in check_every_run(c.tla, c.cfg, &[], &["--continue", "--threads", "1"])
        {
            let at = format!("{} on {run:?}: {v}", c.what);
            if compiled(run) && !c.prints.is_empty() {
                assert_stop(&at, code, &v, "generation", EFFECTS_REFUSED, false);
                continue;
            }
            assert_eq!(code, Some(c.exit), "{at}");
            assert_eq!(v["result"], c.result, "{at}");
            assert_eq!(totals(&at, &v), c.totals, "{at}");
            let xs: Vec<Value> = c.trace.iter().map(|&x| json!({ "x": x })).collect();
            assert_eq!(trace(&v).unwrap_or_default(), xs, "{at}");
            assert_eq!(v["prints"], json!(c.prints), "{at}");
            if let Some(names) = c.before {
                assert_eq!(v["invariants_before_stop"], json!(names), "{at}");
            }
        }
    }
}

/// The human report of a continued stop at a deadlock that followed an error names the
/// error once, then TLC's `Deadlock reached.` over the trace to the state
#[test]
fn a_continued_deadlock_after_an_error_reads_as_tlc_reports_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(
        dir.path(),
        "M",
        ERROR_THEN_DEADLOCK,
        "INIT Init\nNEXT Next\n",
    );
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            backend,
            "--continue",
            "--threads",
            "1",
        ]);
        let mut text = String::from_utf8_lossy(&out.stdout).into_owned();
        if matches!(backend, "jit" | "rustc") {
            text.push_str(&String::from_utf8_lossy(&out.stderr));
        }
        let at = format!("{backend}: {text}");
        if matches!(backend, "jit" | "rustc") {
            assert_eq!(out.status.code(), Some(1), "{at}");
            assert!(text.contains(EFFECTS_REFUSED), "{at}");
            for answer in ["Assert", "Deadlock", "x = 0", "\"n\""] {
                assert!(!text.contains(answer), "{answer}: {at}");
            }
            continue;
        }
        assert_eq!(out.status.code(), Some(11), "{at}");
        assert!(!text.contains("Error: Error:"), "{at}");
        assert_eq!(text.matches("Assert evaluated to FALSE").count(), 1, "{at}");
        let mut from = 0;
        for line in [
            "<<\"n\", 1>>",
            "Error: The first argument of Assert evaluated to FALSE",
            "Error: Deadlock reached.",
            "Error: The behavior up to this point is:",
            "x = 0",
            "x = 1",
        ] {
            let found = text[from..]
                .find(line)
                .unwrap_or_else(|| panic!("{line}: {at}"));
            from += found + line.len();
        }
    }
}

/// `Late` comes first in the cfg but `x = 1` breaks `Early` a level before `x = 2` breaks
/// `Late`, and `x = 3` deadlocks
const MET_ORDER: &str = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Early == x # 1
Late == x # 2
====
"#;

/// TLC's `-continue` reports the false invariants in the order it meets them, `Early` then
/// `Late`, not the cfg's: before the deadlock at `x = 3` it stops at (exit 11; 4 generated, 4
/// distinct, 0 left), and in a search it finishes (4 generated, 4 distinct), with the traces
/// 0, 1 and 0, 1, 2
#[test]
fn continued_invariants_come_in_the_order_tlc_met_them() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Late\nINVARIANT Early\n";
    for (run, code, v) in check_every_run(MET_ORDER, cfg, &[], &["--continue", "--threads", "1"]) {
        let at = format!("stop on {run:?}: {v}");
        assert_eq!(code, Some(11), "{at}");
        assert_eq!(totals(&at, &v), [4, 4, 0], "{at}");
        assert_eq!(
            v["invariants_before_stop"],
            json!(["Early", "Late"]),
            "{at}"
        );
    }
    let cfg = format!("{cfg}CHECK_DEADLOCK FALSE\n");
    for (run, code, v) in check_every_run(MET_ORDER, &cfg, &[], &["--continue", "--threads", "1"]) {
        let at = format!("finished on {run:?}: {v}");
        assert_eq!(code, Some(12), "{at}");
        assert_eq!(totals(&at, &v), [4, 4, 0], "{at}");
        let found: Vec<(Value, Vec<Value>)> = (v["violations"].as_array().expect(&at).iter())
            .map(|f| {
                let xs = f["trace"].as_array().expect(&at);
                (
                    f["name"].clone(),
                    xs.iter().map(|s| s["vars"]["x"].clone()).collect(),
                )
            })
            .collect();
        let want = vec![
            (json!("Early"), vec![json!(0), json!(1)]),
            (json!("Late"), vec![json!(0), json!(1), json!(2)]),
        ];
        assert_eq!(found, want, "{at}");
    }
}

/// `x = 1` breaks `Inv`, and the POSTCONDITION reads the distinct states
const HIDDEN_TRACES: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x # 1
Post == PrintT(<<"POST", TLCGet("stats").distinct>>)
====
"#;

/// TLC's `-continue` searches past `Inv` to the end (4 generated, 4 distinct) and prints
/// `<<"POST", 4>>`; `--no-trace` drops every trace of the report, each violation's too, and
/// keeps the rest
#[test]
fn no_trace_hides_every_continued_violation_trace() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\nCHECK_DEADLOCK FALSE\n";
    let extra = ["--continue", "--threads", "1", "--no-trace"];
    for (run, code, v) in check_every_run(HIDDEN_TRACES, cfg, &[], &extra) {
        let at = format!("{run:?}: {v}");
        assert_eq!(code, Some(12), "{at}");
        assert_eq!(totals(&at, &v), [4, 4, 0], "{at}");
        assert!(v["trace"].is_null(), "{at}");
        let found = v["violations"].as_array().expect(&at);
        assert_eq!(found.len(), 1, "{at}");
        assert_eq!(found[0]["name"], "Inv", "{at}");
        assert!(found[0]["trace"].is_null(), "{at}");
        assert_eq!(
            v["postcondition"]["printed"],
            json!(["<<\"POST\", 4>>"]),
            "{at}"
        );
    }
}

/// `x = 3` breaks `Small`, and the ALIAS shows each state as `total` and `next`
const ALIASED_CONTINUE: &str = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLES x, secret
Init == x = 0 /\ secret = 7
Next == x < 3 /\ x' = x + 1 /\ UNCHANGED secret
Small == x < 3
Shown == [total |-> x, next |-> x']
====
"#;

/// TLC's `-continue` prints `Small`'s trace through the ALIAS, and with deadlock checking
/// then stops at the deadlock at `x = 3` (exit 11; 4 generated, 4 distinct, 0 left) over the
/// same aliased trace; without, it finishes (exit 0, same totals). The report's every trace
/// goes through the ALIAS too, and the TLC adapter's
#[test]
fn continued_traces_go_through_the_alias() {
    let aliased: Vec<Value> = [(0, 1), (1, 2), (2, 3), (3, 3)]
        .into_iter()
        .map(|(total, next)| json!({ "total": total, "next": next }))
        .collect();
    let on = "INIT Init\nNEXT Next\nINVARIANT Small\nALIAS Shown\n";
    let off = format!("{on}CHECK_DEADLOCK FALSE\n");
    for (cfg, exit) in [(on, 11), (off.as_str(), 12)] {
        for (run, code, v) in check_every_run(
            ALIASED_CONTINUE,
            cfg,
            &[],
            &["--continue", "--threads", "1"],
        ) {
            let at = format!("{run:?}: {v}");
            assert_eq!(code, Some(exit), "{at}");
            assert_eq!(totals(&at, &v), [4, 4, 0], "{at}");
            assert_eq!(trace(&v), Some(aliased.clone()), "{at}");
            if exit == 12 {
                let found = &v["violations"][0]["trace"];
                let states: Vec<Value> = found
                    .as_array()
                    .expect(&at)
                    .iter()
                    .map(|s| s["vars"].clone())
                    .collect();
                assert_eq!(states, aliased, "{at}");
            }
        }
    }
    let dir = tempfile::tempdir().expect("temp dir");
    write_spec(dir.path(), "M", ALIASED_CONTINUE, on);
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        let (code, text) = tlc(dir.path(), backend, &["-continue", "M"]);
        let at = format!("{backend}: {text}");
        assert_eq!(code, Some(11), "{at}");
        assert!(!text.contains("secret = "), "{at}");
        let mut from = 0;
        for line in [
            "Error: Invariant Small is violated.",
            "/\\ total = 3",
            "/\\ next = 3",
            "Error: Deadlock reached.",
            "/\\ total = 3",
            "/\\ next = 3",
            "4 states generated, 4 distinct states found, 0 states left on queue.",
        ] {
            let found = text[from..]
                .find(line)
                .unwrap_or_else(|| panic!("{line}: {at}"));
            from += found + line.len();
        }
    }
}

/// `x = 1` fails to evaluate `Next` before generating any successor; `Spread` generates
/// `x = 2` from it first
const RAISED_FIRST: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x = 0
Next == x' = 1 \div (1 - x)
Spread == \/ x < 3 /\ x' = x + 1
          \/ x' = 1 \div (1 - x)
Post == PrintT(<<"POST", TLCGet("stats").distinct, TLCGet("stats").generated,
                 TLCGet("stats").queue, TLCGet("stats").diameter, CounterExample>>)
====
"#;

/// What TLC prints for `Post` under `RAISED_FIRST`, laid out by `Values.ppr` since the value
/// is wider than its line (tla2tools.jar with CommunityModules-deps.jar,
/// `java -cp tla2tools.jar:CommunityModules-deps.jar tlc2.TLC -workers 1 M`)
const RAISED_FIRST_POST: &[&str] = &[
    r#"<< "POST","#,
    r#"   2,"#,
    r#"   2,"#,
    r#"   0,"#,
    r#"   2,"#,
    r#"   [ state |-> {<<1, [x |-> 0]>>, <<2, [x |-> 1]>>},"#,
    r#"     console |-> FALSE,"#,
    r#"     action |->"#,
    r#"         { << <<1, [x |-> 0]>>,"#,
    r#"              [ name |-> "Next","#,
    r#"                location |->"#,
    r#"                    [ beginLine |-> 5,"#,
    r#"                      beginColumn |-> 9,"#,
    r#"                      endLine |-> 5,"#,
    r#"                      endColumn |-> 27,"#,
    r#"                      module |-> "M" ] ],"#,
    r#"              <<2, [x |-> 1]>> >> } ] >>"#,
];

/// [`RAISED_FIRST_POST`] once an unused definition gave `location`, `beginColumn` and
/// `endColumn` earlier ranks than RecordValue does (the same jar and command)
const RAISED_FIRST_POST_REORDERED: &[&str] = &[
    r#"<< "POST","#,
    r#"   2,"#,
    r#"   2,"#,
    r#"   0,"#,
    r#"   2,"#,
    r#"   [ state |-> {<<1, [x |-> 0]>>, <<2, [x |-> 1]>>},"#,
    r#"     console |-> FALSE,"#,
    r#"     action |->"#,
    r#"         { << <<1, [x |-> 0]>>,"#,
    r#"              [ location |->"#,
    r#"                    [ beginColumn |-> 9,"#,
    r#"                      endColumn |-> 27,"#,
    r#"                      beginLine |-> 5,"#,
    r#"                      endLine |-> 5,"#,
    r#"                      module |-> "M" ],"#,
    r#"                name |-> "Next" ],"#,
    r#"              <<2, [x |-> 1]>> >> } ] >>"#,
];

/// Without `-continue`, TLC stops at the error at `x = 1` (exit 255; 2 generated, 2
/// distinct, 0 left, trace 0, 1). With deadlock checking on and no successor generated from
/// `x = 1`, its worker goes on to check the state for a deadlock, which prints nothing past
/// the stop but runs the POSTCONDITION over the stop's totals and the trace, marked as not
/// printed (`console |-> FALSE`). With deadlock checking off, or under `Spread`, which
/// generates `x = 2` from `x = 1` first (4 generated, 3 distinct, 1 left), no POSTCONDITION
/// runs
#[test]
fn an_error_before_any_successor_runs_the_postcondition_tlc_runs() {
    // even an unused definition can give these fields earlier ranks than RecordValue
    let prior = RAISED_FIRST.replace(
        "====",
        "Prior == <<\"location\", \"beginColumn\", \"endColumn\">>\n====",
    );
    let cases = [
        (RAISED_FIRST, "Next", "", [2, 2, 0], Some(RAISED_FIRST_POST)),
        (
            &prior,
            "Next",
            "",
            [2, 2, 0],
            Some(RAISED_FIRST_POST_REORDERED),
        ),
        (
            RAISED_FIRST,
            "Next",
            "CHECK_DEADLOCK FALSE\n",
            [2, 2, 0],
            None,
        ),
        (RAISED_FIRST, "Spread", "", [3, 4, 1], None),
    ];
    for (spec, next, extra, counts, printed) in cases {
        let cfg = format!("INIT Init\nNEXT {next}\nPOSTCONDITION Post\n{extra}");
        for (run, code, v) in check_every_run(spec, &cfg, &[], &["--threads", "1"]) {
            let at = format!("{next} {extra:?} on {run:?}: {v}");
            assert_eq!(code, Some(255), "{at}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
            assert_eq!(totals(&at, &v), counts, "{at}");
            assert_eq!(
                trace(&v),
                Some(vec![json!({"x": 0}), json!({"x": 1})]),
                "{at}"
            );
            match printed {
                Some(p) => assert_eq!(v["postcondition"]["printed"], json!(p), "{at}"),
                None => assert!(v["postcondition"].is_null(), "{at}"),
            }
        }
    }
    let dir = tempfile::tempdir().expect("temp dir");
    write_spec(
        dir.path(),
        "M",
        RAISED_FIRST,
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    );
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        let (code, text) = tlc(dir.path(), backend, &["M"]);
        let at = format!("{backend}: {text}");
        assert_eq!(code, Some(255), "{at}");
        let post = RAISED_FIRST_POST.join("\n");
        let mut from = 0;
        for line in [
            "Error: The behavior up to this point is:",
            "x = 1",
            &post,
            "2 states generated, 2 distinct states found, 0 states left on queue.",
        ] {
            let found = text[from..]
                .find(line)
                .unwrap_or_else(|| panic!("{line}: {at}"));
            from += found + line.len();
        }
    }

    // With --no-trace, the POSTCONDITION still gets the full CounterExample and only the report
    // hides it, including any raw compiled runner trace fields
    let cfg = "INIT Init\nNEXT Next\nPOSTCONDITION Post\n";
    for (run, code, v) in check_every_run(RAISED_FIRST, cfg, &[], &["--threads", "1", "--no-trace"])
    {
        let at = format!("--no-trace on {run:?}: {v}");
        assert_eq!(code, Some(255), "{at}");
        assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
        assert_eq!(totals(&at, &v), [2, 2, 0], "{at}");
        assert_eq!(trace(&v), None, "{at}");
        assert!(v["runner"]["trace"].is_null(), "{at}");
        assert_eq!(
            v["postcondition"]["printed"],
            json!(RAISED_FIRST_POST),
            "{at}"
        );
    }

    // Spread and CHECK_DEADLOCK FALSE never run the POSTCONDITION and keep exit 255
    for (next, extra, counts) in [
        ("Next", "CHECK_DEADLOCK FALSE\n", [2, 2, 0]),
        ("Spread", "", [3, 4, 1]),
    ] {
        let cfg = format!("INIT Init\nNEXT {next}\nPOSTCONDITION Post\n{extra}");
        for (run, code, v) in
            check_every_run(RAISED_FIRST, &cfg, &[], &["--threads", "1", "--no-trace"])
        {
            let at = format!("{next} {extra:?} --no-trace on {run:?}: {v}");
            assert_eq!(code, Some(255), "{at}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{at}");
            assert_eq!(totals(&at, &v), counts, "{at}");
            assert_eq!(trace(&v), None, "{at}");
            assert!(v["postcondition"].is_null(), "{at}");
        }
    }
}

/// Completed `--continue` searches order same-depth false invariants by discovery position, not
/// cfg order, and select the first-discovered invariant's trace as the primary trace (TLC
/// 2026.11.28, `-workers 1 -continue`: `Early` is reported before `Late` at both Init and depth 2)
#[test]
fn completed_continue_orders_same_depth_invariants_by_discovery() {
    let cases = [
        (
            "init",
            r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Late == x # 1
Early == x # 0
====
"#,
            [2, 4, 0],
            vec![json!({"x": 0})],
        ),
        (
            "depth2",
            r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' \in {1, 2}
Late == x # 2
Early == x # 1
====
"#,
            [3, 3, 0],
            vec![json!({"x": 0}), json!({"x": 1})],
        ),
    ];
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Late Early\n";
    for (label, spec, counts, primary_trace) in cases {
        for (run, code, v) in check_every_run(spec, cfg, &[], &["--continue", "--threads", "1"]) {
            let at = format!("{label} on {run:?}: {v}");
            assert_eq!(code, Some(12), "{at}");
            assert_eq!(v["result"], "violation", "{at}");
            assert_eq!(v["violation"]["property"], "Early", "{at}");
            assert_eq!(totals(&at, &v), counts, "{at}");
            assert_eq!(trace(&v), Some(primary_trace.clone()), "{at}");
            let names: Vec<_> = v["violations"]
                .as_array()
                .expect("violations array")
                .iter()
                .filter_map(|item| item["name"].as_str())
                .collect();
            assert_eq!(names, vec!["Early", "Late"], "{at}");
        }

        let dir = tempfile::tempdir().expect("temp dir");
        write_spec(dir.path(), "M", spec, cfg);
        for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
            let (code, text) = tlc(dir.path(), backend, &["-continue", "M"]);
            let at = format!("{label} through tlc on {backend}: {text}");
            assert_eq!(code, Some(0), "{at}");
            let early = text
                .find("Error: Invariant Early is violated")
                .unwrap_or_else(|| panic!("missing Early: {at}"));
            let late = text
                .find("Error: Invariant Late is violated")
                .unwrap_or_else(|| panic!("missing Late: {at}"));
            assert!(early < late, "expected Early before Late: {at}");
        }
    }
}

/// `ASSUME` prints at startup and each expansion prints, past what three slots hold
const STARTUP_PRINT: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
ASSUME PrintT("start")
Init == x = 0
Next == x < 5 /\ PrintT(<<"next", x>>) /\ x' = x + 1
====
"#;

/// TLC prints `"start"` and then each step (exit 0; 6 distinct). A table of three slots
/// stops each run that searches once it is full, with the startup print and the steps
/// before it, as the interpreter does too. The compiled searches decline the steps' prints after
/// the startup print
#[test]
fn a_full_table_keeps_the_startup_prints() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for (run, code, v) in
        check_every_run(STARTUP_PRINT, cfg, &[], &["--threads", "1", "--slots", "3"])
    {
        let at = format!("{run:?}: {v}");
        if compiled(run) {
            Decline::Effects.assert_after(&at, code, &v, &["\"start\""]);
            continue;
        }
        assert_eq!(code, Some(1), "{at}");
        assert_eq!(v["error"]["kind"], "capacity", "{at}");
        let steps = json!([
            "\"start\"",
            "<<\"next\", 0>>",
            "<<\"next\", 1>>",
            "<<\"next\", 2>>"
        ]);
        assert_eq!(v["prints"], steps, "{at}");
        assert!(v["violation"].is_null() && v["trace"].is_null(), "{at}");
    }
}

/// The interpreter writes `--dump-states` whole into place, leaving no partial file beside it
#[test]
fn the_interpreter_dump_leaves_no_partial_file() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let (spec, conf) = write_spec(dir.path(), "M", STARTUP_PRINT, cfg);
    let dump = dir.path().join("out.dump");
    let out = crate::harness::tier0(&[
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--json",
        "--no-cache",
        "--cpu-backend",
        "interp",
        "--threads",
        "1",
        "--dump-states",
        arg(&dump),
    ])
    .output()
    .expect("run warpspec");
    let v = parse(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    let text = std::fs::read_to_string(&dump).expect("the dump");
    assert_eq!(text.matches("State ").count(), 6, "{text}");
    let mut names: Vec<String> = std::fs::read_dir(dir.path())
        .expect("the directory")
        .map(|e| {
            e.expect("an entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    names.sort();
    assert_eq!(names, ["M.cfg", "M.tla", "out.dump"], "{v}");
}

/// Why a check whose Init left a variable unset computes no POSTCONDITION or `_POSSIBLE`
const INCOMPLETE_INIT_POST: &str = "postcondition over incomplete Init";

/// Under `--continue`, an incomplete initial state after a false initial invariant exits 255
/// (TLC's EC 2102), prints the partial initial state, and prints no closing totals (TLC
/// 2026.11.28, `-workers 1 -continue`)
#[test]
fn incomplete_init_after_false_initial_invariant_matches_tlc_under_continue() {
    let spec = r#"---- MODULE M ----
VARIABLES x, y
Init == (x = 0 /\ y = 0) \/ (x = 1)
Next == UNCHANGED <<x, y>>
Inv == x # 0
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for (run, code, v) in check_every_run(spec, cfg, &[], &["--continue", "--threads", "1"]) {
        let at = format!("{run:?}: {v}");
        if !compiled(run) {
            assert_eq!(code, Some(255), "{at}");
            let vs = v["violations"].as_array().expect("violations array");
            assert_eq!(vs.len(), 2, "{at}");
            assert_eq!(vs[0]["kind"], "invariant", "{at}");
            assert_eq!(vs[0]["name"], "Inv", "{at}");
            assert_eq!(vs[1]["kind"], "init_evaluation", "{at}");
        } else {
            assert_stop(
                &at,
                code,
                &v,
                "generation",
                "unsupported feature: an Init that stops with an error",
                false,
            );
        }
    }
    let dir = tempfile::tempdir().expect("temp dir");
    write_spec(dir.path(), "M", spec, cfg);
    for backend in ["interp", AUTO_COLD] {
        let (code, text) = tlc(dir.path(), backend, &["-continue", "M"]);
        let at = format!("{backend}: {text}");
        assert_eq!(code, Some(255), "{at}");
        assert!(
            text.contains("Invariant Inv is violated by the initial state:"),
            "{at}"
        );
        assert!(text.contains("While working on the initial state:"), "{at}");
        assert!(text.contains("y = null"), "{at}");
        assert!(!text.contains("states generated"), "{at}");
        assert!(text.contains("Finished in "), "{at}");
    }

    // With POSTCONDITION on an incomplete initial state, TLC invokes doPostCondition over the
    // partial state (and exits 151 for a constant Post), so warpspec stops cleanly rather than
    // silently skipping Post or diverging from TLC
    let post_spec = r#"---- MODULE M ----
EXTENDS TLC
VARIABLES x, y
Init == (x = 0 /\ y = 0) \/ (x = 1)
Next == UNCHANGED <<x, y>>
Inv == x # 0
Post == PrintT(<<"INIT-POST", TLCGet("stats").distinct>>)
====
"#;
    let post_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n";
    for extra in [
        &["--threads", "1"][..],
        &["--continue", "--threads", "1"][..],
    ] {
        for (run, code, v) in check_every_run(post_spec, post_cfg, &[], extra) {
            let at = format!("{extra:?} on {run:?}: {v}");
            if compiled(run) {
                assert_unsupported(&at, code, &v, "generation");
            } else if extra.contains(&"--continue") {
                assert_finalizer_unsupported(&at, code, &v, INCOMPLETE_INIT_POST);
            } else {
                // Without --continue, the false initial invariant Inv stops before the
                // incomplete state (exit 12) and runs Post normally
                assert_eq!(code, Some(12), "{at}");
                assert_eq!(v["prints"], json!(["<<\"INIT-POST\", 1>>"]), "{at}");
            }
        }
    }

    // Without a false earlier invariant, both plain and --continue runs reach the incomplete
    // initial state and refuse POSTCONDITION and _POSSIBLE cleanly
    let direct_post_cfg = "INIT Init\nNEXT Next\nPOSTCONDITION Post\n";
    let possible_spec = r#"---- MODULE M ----
EXTENDS TLC
VARIABLES x, y
Init == (x = 0 /\ y = 0) \/ (x = 1)
Next == UNCHANGED <<x, y>>
P == x = 0
====
"#;
    let possible_cfg = "INIT Init\nNEXT Next\n_POSSIBLE P\n";
    for (label, s, c, flags) in [
        (
            "direct POSTCONDITION",
            post_spec,
            direct_post_cfg,
            &[
                &["--threads", "1"][..],
                &["--continue", "--threads", "1"][..],
            ][..],
        ),
        (
            "_POSSIBLE",
            possible_spec,
            possible_cfg,
            &[&["--threads", "1"][..]][..],
        ),
    ] {
        for extra in flags {
            for (run, code, v) in check_every_run(s, c, &[], extra) {
                let at = format!("{label} {extra:?} on {run:?}: {v}");
                if compiled(run) {
                    assert_unsupported(&at, code, &v, "generation");
                } else {
                    assert_finalizer_unsupported(&at, code, &v, INCOMPLETE_INIT_POST);
                }
            }
        }
    }
}

/// Under `--tlc-ints`, a 32-bit integer overflow in `Next` before generating any successor
/// (reclassified to `EvalError::Int`) still runs the POSTCONDITION over the 2-state
/// `CounterExample` with `console |-> FALSE` (TLC 2026.11.28: exit 255, distinct 2). A
/// `CONSTRAINT` overflow runs after `Next` generated the successor and skips the POSTCONDITION.
#[test]
fn integer_overflow_before_any_successor_runs_postcondition_under_tlc_ints() {
    let next_spec = r#"---- MODULE M ----
EXTENDS Integers, FiniteSets, TLC, TLCExt
VARIABLE x
Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE 2147483647 + x
Post == PrintT(<<"POST", TLCGet("stats").distinct, CounterExample.console,
                 Cardinality(CounterExample.state)>>)
====
"#;
    let next_cfg = "INIT Init\nNEXT Next\nPOSTCONDITION Post\n";
    let expected = "<<\"POST\", 2, FALSE, 2>>";
    for (run, code, v) in
        check_every_run(next_spec, next_cfg, &[], &["--tlc-ints", "--threads", "1"])
    {
        let at = format!("Next overflow on {run:?}: {v}");
        assert_eq!(code, Some(255), "{at}");
        assert_eq!(v["postcondition"]["printed"], json!([expected]), "{at}");
    }

    // Under `--continue --tlc-ints`, TLC prints the overflow error, then Deadlock reached,
    // runs Post with `console |-> FALSE`, and exits 11
    for (run, code, v) in check_every_run(
        next_spec,
        next_cfg,
        &[],
        &["--continue", "--tlc-ints", "--threads", "1"],
    ) {
        let at = format!("Next overflow --continue on {run:?}: {v}");
        assert_eq!(code, Some(11), "{at}");
        assert_eq!(v["postcondition"]["printed"], json!([expected]), "{at}");
    }
    let dir = tempfile::tempdir().expect("temp dir");
    write_spec(dir.path(), "M", next_spec, next_cfg);
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        let (code, text) = tlc(dir.path(), backend, &["-continue", "M"]);
        let at = format!("{backend}: {text}");
        assert_eq!(code, Some(11), "{at}");
        let mut from = 0;
        for line in [
            "Error: Overflow when computing 2147483647+1",
            "Error: Deadlock reached.",
            expected,
            "2 states generated, 2 distinct states found, 0 states left on queue.",
        ] {
            let found = text[from..]
                .find(line)
                .unwrap_or_else(|| panic!("{line}: {at}"));
            from += found + line.len();
        }
    }

    // A PrintT before the overflowing assignment in Next must neither block explaining the
    // overflow nor duplicate the print during replay
    let print_next_spec = r#"---- MODULE M ----
EXTENDS Integers, FiniteSets, TLC, TLCExt
VARIABLE x
Init == x = 0
Next == PrintT(<<"STEP", x>>) /\ x' = IF x = 0 THEN 1 ELSE 2147483647 + x
Post == PrintT(<<"POST", TLCGet("stats").distinct, CounterExample.console,
                 Cardinality(CounterExample.state)>>)
====
"#;
    let print_dir = tempfile::tempdir().expect("temp dir");
    write_spec(print_dir.path(), "M", print_next_spec, next_cfg);
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        let (code, text) = tlc(print_dir.path(), backend, &["-continue", "M"]);
        let at = format!("PrintT before overflow {backend}: {text}");
        // a forced compiled backend refuses the print before the search
        if matches!(backend, "jit" | "rustc") {
            assert_eq!(code, Some(1), "{at}");
            assert!(text.contains(EFFECTS_REFUSED), "{at}");
            assert!(!text.contains("STEP") && !text.contains("POST"), "{at}");
            continue;
        }
        assert_eq!(code, Some(11), "{at}");
        assert_eq!(text.matches("<<\"STEP\", 1>>").count(), 1, "{at}");
        let mut from = 0;
        for line in [
            "<<\"STEP\", 0>>",
            "<<\"STEP\", 1>>",
            "Error: Overflow when computing 2147483647+1",
            "Error: Deadlock reached.",
            expected,
            "2 states generated, 2 distinct states found, 0 states left on queue.",
        ] {
            let found = text[from..]
                .find(line)
                .unwrap_or_else(|| panic!("{line}: {at}"));
            from += found + line.len();
        }
    }

    // A PrintT whose argument fails while materializing a lazy set must still raise that
    // error rather than being muted and misclassified as the later overflow
    let lazy_print_spec = r#"---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == PrintT(IF x = 0 THEN {1} ELSE ({1, 2} \cap {1, "a"}))
        /\ x' = IF x = 0 THEN 1 ELSE 2147483647 + x
====
"#;
    let lazy_print_cfg = "INIT Init\nNEXT Next\n";
    let lazy_dir = tempfile::tempdir().expect("temp dir");
    write_spec(lazy_dir.path(), "M", lazy_print_spec, lazy_print_cfg);
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        if let Some((code, text)) = transcript(lazy_dir.path(), backend, &["M"]) {
            let at = format!("Lazy PrintT before overflow plain {backend}: {text}");
            assert_eq!(code, Some(75), "{at}");
            assert!(!text.contains("Overflow when computing"), "{at}");
            let mut from = 0;
            for line in [
                "Error: The behavior up to this point is:",
                "State 1: <Initial predicate>",
                "x = 0",
                "State 2: <Next",
                "x = 1",
                "2 states generated, 2 distinct states found, 0 states left on queue.",
            ] {
                let found = text[from..]
                    .find(line)
                    .unwrap_or_else(|| panic!("{line}: {at}"));
                from += found + line.len();
            }
        }
        let (code, text) = tlc(lazy_dir.path(), backend, &["-continue", "M"]);
        let at = format!("Lazy PrintT before overflow continue {backend}: {text}");
        if matches!(backend, "jit" | "rustc") {
            assert_eq!(code, Some(1), "{at}");
            assert!(text.contains(EFFECTS_REFUSED), "{at}");
            continue;
        }
        assert_eq!(code, Some(11), "{at}");
        assert!(!text.contains("Overflow when computing"), "{at}");
        let mut from = 0;
        for line in [
            "Error: Deadlock reached.",
            "Error: The behavior up to this point is:",
            "State 1: <Initial predicate>",
            "x = 0",
            "State 2: <Next",
            "x = 1",
            "2 states generated, 2 distinct states found, 0 states left on queue.",
        ] {
            let found = text[from..]
                .find(line)
                .unwrap_or_else(|| panic!("{line}: {at}"));
            from += found + line.len();
        }
    }

    let constraint_spec = r#"---- MODULE M ----
EXTENDS Integers, TLC, TLCExt
VARIABLE x
Init == x = 0
Next == x' = IF x = 0 THEN 1 ELSE 2
C == IF x = 0 THEN TRUE ELSE 2147483647 + x > 0
Post == PrintT(<<"POST", TLCGet("stats").distinct>>)
====
"#;
    let constraint_cfg = "INIT Init\nNEXT Next\nCONSTRAINT C\nPOSTCONDITION Post\n";
    for (run, code, v) in check_every_run(
        constraint_spec,
        constraint_cfg,
        &[],
        &["--tlc-ints", "--threads", "1"],
    ) {
        let at = format!("Constraint overflow on {run:?}: {v}");
        assert_eq!(code, Some(255), "{at}");
        assert_eq!(v["error"]["kind"], "int_overflow", "{at}");
        assert_eq!(totals(&at, &v), [1, 2, 0], "{at}");
        assert_eq!(
            trace(&v),
            Some(vec![json!({"x": 0}), json!({"x": 1})]),
            "{at}"
        );
        assert!(v["postcondition"].is_null(), "{at}");
    }
}

/// `Small` and `Low` fail at `x = 2` and `x = 1`, whose traces go through an ALIAS that
/// prints, and the search then ends, or deadlocks at `x = 3`
const FINALIZED: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC, TLCExt, FiniteSets
VARIABLES x, y
Init == x = 0 /\ y = 7
First == x \in {0, 1} /\ y = 7
Next == x < 3 /\ x' = x + 1 /\ y' = y
Low == x # 1
Small == x # 2
RaisedInit == IF x = 1 THEN Assert(FALSE, "raised") ELSE x # 0
Shown == [total |-> x + y, printed |-> PrintT(<<"ALIAS", x>>)]
Formatted == [total |-> x + y, _format |-> "%1$s is %2$s;\n"]
Listed == [total |-> x + y]
Post == PrintT(<<"POST", TLCGet("distinct"), Cardinality(CounterExample.state)>>)
False == PrintT(<<"FALSE", TLCGet("distinct")>>) /\ TLCGet("distinct") = 0
====
"#;

/// The lines of `text` that `FINALIZED` decides: its errors, ALIAS rows and prints
fn finalized_lines(text: &str) -> Vec<&str> {
    let ours = ["Error: ", "/\\ total", "total = ", "<<\""];
    text.lines()
        .filter(|l| ours.iter().any(|start| l.starts_with(start)))
        .filter(|l| *l != "Error: The behavior up to this point is:")
        .collect()
}

/// TLC's `-continue` evaluates the ALIAS as it prints each trace, before an initial state's
/// error and after a successor's. A violation it goes on from runs no POSTCONDITION: one runs
/// once the search ends, over an empty counterexample (exit 0), or at the deadlock the search
/// stops at, after the ALIAS runs again on its trace (exit 11). `-postCondition` runs with the
/// cfg's. `check --continue` gives the same prints and rows with its own exit code
#[test]
fn a_continued_search_finalizes_only_where_it_ends() {
    let dir = tempfile::tempdir().expect("temp dir");
    let module = "---- MODULE Extra ----\nEXTENDS TLC\nMore == PrintT(<<\"MORE\", TLCGet(\"distinct\")>>)\n====\n";
    std::fs::write(dir.path().join("Extra.tla"), module).expect("write module");
    let base = "NEXT Next\nINVARIANT Low Small\nALIAS Shown\nPOSTCONDITION Post\n";
    let quiet = "CHECK_DEADLOCK FALSE\n";
    let low = [
        "Error: Invariant Low is violated.",
        "<<\"ALIAS\", 0>>",
        "/\\ total = 7",
        "<<\"ALIAS\", 1>>",
        "/\\ total = 8",
    ];
    let small = [
        "Error: Invariant Small is violated.",
        "<<\"ALIAS\", 0>>",
        "/\\ total = 7",
        "<<\"ALIAS\", 1>>",
        "/\\ total = 8",
        "<<\"ALIAS\", 2>>",
        "/\\ total = 9",
    ];
    let deadlock = [
        "Error: Deadlock reached.",
        "<<\"ALIAS\", 0>>",
        "/\\ total = 7",
        "<<\"ALIAS\", 1>>",
        "/\\ total = 8",
        "<<\"ALIAS\", 2>>",
        "/\\ total = 9",
        "<<\"ALIAS\", 3>>",
        "/\\ total = 10",
        "<<\"ALIAS\", 0>>",
        "<<\"ALIAS\", 1>>",
        "<<\"ALIAS\", 2>>",
        "<<\"ALIAS\", 3>>",
        "<<\"POST\", 4, 4>>",
    ];
    let initial = [
        "<<\"ALIAS\", 1>>",
        "Error: Invariant Low is violated by the initial state:",
        "/\\ total = 8",
        "Error: Invariant Small is violated.",
        "<<\"ALIAS\", 1>>",
        "/\\ total = 8",
        "<<\"ALIAS\", 2>>",
        "/\\ total = 9",
        "<<\"POST\", 4, 0>>",
    ];
    let ended = [&low[..], &small, &["<<\"POST\", 4, 0>>"]].concat();
    let more = [&low[..], &small, &["<<\"MORE\", 4>>", "<<\"POST\", 4, 0>>"]].concat();
    let stopped = [&low[..], &small, &deadlock].concat();
    for (what, init, tail, flags, exits, want) in [
        ("ended", "Init", quiet, &[][..], [0, 12], &ended[..]),
        (
            "command line",
            "Init",
            quiet,
            &["-postCondition", "Extra!More"],
            [0, 12],
            &more,
        ),
        ("deadlock", "Init", "", &[], [11, 11], &stopped),
        ("initial", "First", quiet, &[], [0, 12], &initial),
    ] {
        let cfg = format!("INIT {init}\n{base}{tail}");
        let (spec, conf) = write_spec(dir.path(), "M", FINALIZED, &cfg);
        for backend in ["interp", "jit", AUTO_COLD] {
            let args = [&["-continue"][..], flags, &["M"]].concat();
            let (code, text) = tlc(dir.path(), backend, &args);
            let at = format!("{what} on {backend}: {text}");
            assert_eq!(code, Some(exits[0]), "{at}");
            assert_eq!(finalized_lines(&text), want, "{at}");
            if !flags.is_empty() {
                continue;
            }
            let out = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu-backend",
                if backend == AUTO_COLD {
                    "auto"
                } else {
                    backend
                },
                "--cpu",
                "--threads",
                "1",
                "--continue",
                "--json",
            ]);
            let v = parse(&out);
            let at = format!("{what} on {backend}: {v}");
            assert_eq!(out.status.code(), Some(exits[1]), "{at}");
            let prints: Vec<&&str> = want.iter().filter(|l| l.starts_with("<<")).collect();
            assert_eq!(v["prints"], json!(prints), "{at}");
            let last = &want[want.len() - 1..];
            assert_eq!(v["postcondition"]["printed"], json!(last), "{at}");
            let lists = ["violations", "failures_before_stop"];
            let found = lists.iter().find_map(|k| v[*k].as_array()).expect(&at);
            let row = |s: &Value| (s["vars"]["total"].clone(), s["unaliased"]["vars"].clone());
            let first = found[0]["trace"].as_array().expect(&at);
            let start = if init == "First" { 1 } else { 0 };
            let states: Vec<_> = (start..=1)
                .map(|x| (json!(x + 7), json!({"x": x, "y": 7})))
                .collect();
            assert_eq!(first.iter().map(row).collect::<Vec<_>>(), states, "{at}");
        }
    }
}

/// A continued search whose lines after the first error are all TLC's: what it goes on from,
/// then the postconditions, then the totals
const CONTINUED_END: &str = r#"---- MODULE M ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x = 0
First == x \in {0, 1}
Next == x < 2 /\ x' = x + 1
Two == x < 2 /\ x' \in {x + 1, x + 2, x + 3}
Low == x # 1
Start == x # 0
Kept == x # 1
RaisedInit == IF x = 1 THEN Assert(FALSE, "raised") ELSE x # 0
RaisedStep == IF x = 2 THEN 1 \div (x - 2) = 1 ELSE x # 1
Good == PrintT(<<"GOOD", TLCGet("distinct")>>)
False == PrintT(<<"FALSE", TLCGet("distinct"), CounterExample>>) /\ TLCGet("distinct") = 0
Raised == TLCGet("distinct") \div 0 = 1
Constant == FALSE
Shown == [total |-> x + 7, printed |-> PrintT(<<"ALIAS", x>>)]
Formatted == [total |-> x + 7, _format |-> "%1$s is %2$s;\n"]
Counts == [x |-> x, g |-> TLCGet("generated"), q |-> TLCGet("queue")]
====
"#;

/// The lines `text` gives from its first error on, without the source of a step's action, the
/// progress of Init, the time and the statistics of the whole state graph
fn ending(text: &str) -> Vec<String> {
    let noise = [" initial states", "outdegree", "Finished in ", "State 1: "];
    text.lines()
        .skip_while(|l| !l.starts_with("Error: ") && !l.starts_with("<<"))
        .filter(|l| !l.is_empty() && !noise.iter().any(|n| l.contains(n)))
        .map(|l| match l.split_once(" line ") {
            Some((state, _)) if l.starts_with("State ") => format!("{state}>"),
            Some(_) | None => l.into(),
        })
        .collect()
}

/// After the violations `-continue` went on from, TLC prints the postcondition that does not
/// hold and then the totals, and exits 10. It evaluates none after the first that fails, keeps
/// a deadlock's exit 11, and exits 255 where it cannot use the operator named. `check
/// --continue` keeps the exit of the failures it found (TLC 2026.11.28)
#[test]
fn a_continued_search_ends_with_the_postcondition_that_does_not_hold() {
    let dir = tempfile::tempdir().expect("temp dir");
    let quiet = "CHECK_DEADLOCK FALSE\n";
    let low = [
        "Error: Invariant Low is violated.",
        "Error: The behavior up to this point is:",
        "x = 0",
        "State 2: <Next>",
        "x = 1",
    ];
    let totals = [
        "3 states generated, 3 distinct states found, 0 states left on queue.",
        "The depth of the complete state graph search is 3.",
    ];
    let empty = "<<\"FALSE\", 3, [action |-> {}, state |-> {}]>>";
    let not_true =
        "Error: Postcondition False at line 14, col 10 to line 14, col 90 of module M is false.";
    let raised = [
        "Error: Evaluating postcondition Raised at line 15, col 11 to line 15, col 39 of module M failed.",
        "The second argument of \\div is 0.",
    ];
    for (init, post, exits, want) in [
        (
            "INIT Init\nINVARIANT Low\n",
            format!("POSTCONDITION False\n{quiet}"),
            [10, 12],
            [&low[..], &[empty, not_true], &totals].concat(),
        ),
        (
            "INIT Init\nINVARIANT Low\n",
            format!("POSTCONDITION Raised\n{quiet}"),
            [10, 12],
            [&low[..], &raised, &totals].concat(),
        ),
        (
            "INIT Init\nINVARIANT Low\n",
            format!("POSTCONDITION Good False Raised Good\n{quiet}"),
            [10, 12],
            [&low[..], &["<<\"GOOD\", 3>>", empty, not_true], &totals].concat(),
        ),
        (
            "INIT First\nINVARIANT Start\n",
            format!("POSTCONDITION False\n{quiet}"),
            [10, 12],
            vec![
                "Error: Invariant Start is violated by the initial state:",
                "x = 0",
                empty,
                not_true,
                "4 states generated, 3 distinct states found, 0 states left on queue.",
                "The depth of the complete state graph search is 2.",
            ],
        ),
        (
            "INIT Init\nINVARIANT Low\n",
            "POSTCONDITION Raised\n".into(),
            [11, 11],
            [
                &low[..],
                &[
                    "Error: Deadlock reached.",
                    "Error: The behavior up to this point is:",
                    "x = 0",
                    "State 2: <Next>",
                    "x = 1",
                    "State 3: <Next>",
                    "x = 2",
                ],
                &raised,
                &totals,
            ]
            .concat(),
        ),
        (
            "INIT Init\nINVARIANT Low\n",
            format!("POSTCONDITION Constant\n{quiet}"),
            [255, 12],
            [
                &low[..],
                &[
                    "Error: TLC threw an unexpected exception.",
                    "This was probably caused by an error in the spec or model.",
                    "See the User Output or TLC Console for clues to what happened.",
                    "The exception was a java.lang.RuntimeException",
                    ": The post condition Constant cannot be a constant.",
                ],
                &totals,
            ]
            .concat(),
        ),
    ] {
        let cfg = format!("NEXT Next\n{init}{post}");
        let (spec, conf) = write_spec(dir.path(), "M", CONTINUED_END, &cfg);
        for backend in ["interp", "jit", AUTO_COLD] {
            let (code, text) = tlc(dir.path(), backend, &["-continue", "M"]);
            let at = format!("{cfg} on {backend}: {text}");
            assert_eq!(code, Some(exits[0]), "{at}");
            assert_eq!(ending(&text), want, "{at}");
        }
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu-backend",
            "interp",
            "--threads",
            "1",
            "--continue",
            "--json",
        ]);
        let v = parse(&out);
        assert_eq!(out.status.code(), Some(exits[1]), "{cfg}: {v}");
        let checked = |outcome: &str| {
            let checks = v["postcondition"]["checked"].as_array();
            checks.is_some_and(|c| c.iter().any(|c| c["outcome"] == outcome))
        };
        if want.contains(&not_true) {
            assert!(checked("false"), "{cfg}: {v}");
        } else if want.contains(&raised[0]) {
            assert!(checked("failed"), "{cfg}: {v}");
        }
    }
}

/// Under `-continue` every trace shows the ALIAS as TLC evaluates it when it meets the
/// violation: the rows a `_format` gives, the counters as the search left them in the middle of
/// a step, and the rows of a violation TLC prints again while it places an invariant's error
/// (TLC 2026.11.28)
#[test]
fn a_continued_trace_shows_the_alias_as_tlc_evaluates_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let placed = [
        "Error: The error occurred when TLC was evaluating the nested",
        "expressions at the following positions:",
    ];
    for (cfg, exit, want) in [
        (
            "INIT Init\nNEXT Next\nINVARIANT Low\nALIAS Formatted\n",
            0,
            vec![
                "Error: Invariant Low is violated.",
                "Error: The behavior up to this point is:",
                "total is 7;",
                "State 2: <Next>",
                "total is 8;",
                "Model checking completed. No error has been found.",
            ],
        ),
        (
            "INIT Init\nNEXT Next\nINVARIANT Low\nALIAS Counts\n",
            0,
            vec![
                "Error: Invariant Low is violated.",
                "Error: The behavior up to this point is:",
                "/\\ x = 0",
                "/\\ g = 2",
                "/\\ q = 0",
                "State 2: <Next>",
                "/\\ x = 1",
                "/\\ g = 2",
                "/\\ q = 0",
                "Model checking completed. No error has been found.",
            ],
        ),
        (
            "INIT First\nNEXT Next\nINVARIANT Start\nALIAS Counts\n",
            0,
            vec![
                "Error: Invariant Start is violated by the initial state:",
                "/\\ x = 0",
                "/\\ g = 1",
                "/\\ q = 1",
                "Model checking completed. No error has been found.",
            ],
        ),
        (
            "INIT First\nNEXT Next\nINVARIANT RaisedInit\nALIAS Shown\n",
            75,
            vec![
                "<<\"ALIAS\", 0>>",
                "Error: Invariant RaisedInit is violated by the initial state:",
                "/\\ total = 7",
                "/\\ printed = TRUE",
                "Error: Evaluating invariant RaisedInit failed on an initial state:",
                "The first argument of Assert evaluated to FALSE; the second argument was:",
                "\"raised\"",
                "<<\"ALIAS\", 0>>",
                "Error: Invariant RaisedInit is violated by the initial state:",
                "/\\ total = 7",
                "/\\ printed = TRUE",
                placed[0],
                placed[1],
            ],
        ),
        (
            "INIT Init\nNEXT Two\nINVARIANT RaisedStep\nCONSTRAINT Kept\nALIAS Shown\n",
            255,
            vec![
                "Error: Invariant RaisedStep is violated.",
                "Error: The behavior up to this point is:",
                "<<\"ALIAS\", 0>>",
                "/\\ total = 7",
                "/\\ printed = TRUE",
                "<<\"ALIAS\", 1>>",
                "State 2: <Two>",
                "/\\ total = 8",
                "/\\ printed = TRUE",
            ],
        ),
    ] {
        let cfg = format!("{cfg}CHECK_DEADLOCK FALSE\n");
        write_spec(dir.path(), "M", CONTINUED_END, &cfg);
        for backend in ["interp", "jit", AUTO_COLD] {
            let (code, text) = tlc(dir.path(), backend, &["-continue", "M"]);
            let at = format!("{cfg} on {backend}: {text}");
            assert_eq!(code, Some(exit), "{at}");
            let lines = ending(&text);
            assert_eq!(lines[..want.len().min(lines.len())], want, "{at}");
            if exit == 255 {
                // the violation of the pruned successor comes again as TLC replays the step
                let again = "Error: Invariant RaisedStep is violated.";
                assert_eq!(lines.iter().filter(|l| *l == again).count(), 2, "{at}");
                assert_eq!(text.matches("/\\ total = 8\n").count(), 2, "{at}");
            }
        }
    }
}

/// TLC evaluates the ALIAS of a violation it prints again among the counts and registers of its
/// second pass, which warpspec does not rebuild, so an ALIAS that reads them stops the check.
/// The neighboring ALIAS that reads none answers
#[test]
fn a_violation_shown_again_refuses_an_alias_of_the_counts() {
    let dir = tempfile::tempdir().expect("temp dir");
    for (alias, exit) in [("Counts", 1), ("Shown", 75)] {
        let cfg = format!("INIT First\nNEXT Next\nINVARIANT RaisedInit\nALIAS {alias}\n");
        write_spec(dir.path(), "M", CONTINUED_END, &cfg);
        for backend in ["interp", "jit", AUTO_COLD] {
            let (code, text) = tlc(dir.path(), backend, &["-continue", "M"]);
            assert_eq!(code, Some(exit), "{alias} on {backend}: {text}");
            assert_eq!(
                text.contains("is violated"),
                exit != 1,
                "{alias} on {backend}: {text}"
            );
        }
    }
}

/// `--no-trace --json` under `--continue` with a POSTCONDITION hides every trace from both
/// public `violations` and the raw `runner.violations` payload
#[test]
fn no_trace_json_with_continue_and_postcondition_hides_runner_traces() {
    let spec = r#"---- MODULE M ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1
Inv == x = 0
Post == PrintT(<<"POST", TLCGet("stats").distinct>>)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n";
    for (run, code, v) in check_every_run(
        spec,
        cfg,
        &[],
        &["--continue", "--no-trace", "--threads", "1"],
    ) {
        let at = format!("{run:?}: {v}");
        assert_eq!(code, Some(12), "{at}");
        assert_eq!(
            v["postcondition"]["printed"],
            json!(["<<\"POST\", 2>>"]),
            "{at}"
        );
        assert!(v["trace"].is_null(), "{at}");
        for entry in v["violations"].as_array().expect("violations") {
            assert!(entry["trace"].is_null(), "{at}");
        }
        if let Some(runner) = v["runner"].as_object() {
            assert!(runner.get("trace").is_none_or(|t| t.is_null()), "{at}");
            assert!(
                runner.get("counterexample").is_none_or(|t| t.is_null()),
                "{at}"
            );
            if let Some(vs) = runner.get("violations").and_then(|v| v.as_array()) {
                for entry in vs {
                    assert!(entry["trace"].is_null(), "{at}");
                    assert!(entry["text"].is_null(), "{at}");
                }
            }
        }
    }
}

/// Multi-threaded `--continue` preserves TLC's single-worker BFS frontier order across levels,
/// so same-depth false invariants at depth 3 (expanded from a multi-chunk level 2) report
/// `Early` before `Late` under `--threads 4` just as under `--threads 1`
#[test]
fn multithreaded_continue_preserves_discovery_order_across_chunks() {
    let spec = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ x = 0 /\ x' \in 1..2500
        \/ x = 1 /\ x' = 10001
        \/ x = 2000 /\ x' = 10002
Late == x # 10002
Early == x # 10001
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Late\nINVARIANT Early\nCHECK_DEADLOCK FALSE\n";
    for (run, code, v) in check_every_run(spec, cfg, &[], &["--continue", "--threads", "4"]) {
        let at = format!("{run:?}: {v}");
        assert_eq!(code, Some(12), "{at}");
        let names: Vec<_> = v["violations"]
            .as_array()
            .expect("violations")
            .iter()
            .map(|e| e["name"].as_str().expect("name"))
            .collect();
        assert_eq!(names, ["Early", "Late"], "{at}");
        assert_eq!(v["violation"]["property"], "Early", "{at}");
    }
}

/// A SPECIFICATION with no `[][Next]_v` and a mixed `PROPERTY` (`[](x # 0) /\ <><<x' = 1>>_x`)
/// still rejects with exit 151 (TLC_CONFIG_MISSING_NEXT) even under `--skip-liveness` (TLC
/// 2026.11.28: exit 151)
#[test]
fn missing_next_with_mixed_property_under_skip_liveness_exits_151() {
    let spec = r#"---- MODULE M ----
VARIABLE x
Spec == x = 0
P == [](x # 0) /\ <><<x' = 1>>_x
====
"#;
    let cfg = "SPECIFICATION Spec\nPROPERTY P\n";
    for (run, code, v) in check_every_run(
        spec,
        cfg,
        &[],
        &["--skip-liveness", "--continue", "--threads", "1"],
    ) {
        let at = format!("{run:?}: {v}");
        assert_eq!(code, Some(151), "{at}");
        assert!(
            v["error"]["message"]
                .as_str()
                .unwrap_or_default()
                .contains("did not specify the next state predicate"),
            "{at}"
        );
    }
}

/// `--no-trace --json` on a liveness violation with a POSTCONDITION hides both `lasso_trace`
/// and the raw `runner.counterexample` payload
#[test]
fn no_trace_json_liveness_with_postcondition_hides_runner_counterexample() {
    let spec = r#"---- MODULE M ----
EXTENDS Naturals, TLC, TLCExt
VARIABLE x
Init == x = 0
Next == x' = x
Live == <>(x = 1)
Post == PrintT(<<"POST", TLCGet("stats").distinct>>)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Live\nPOSTCONDITION Post\n";
    for (run, code, v) in check_every_run(spec, cfg, &[], &["--no-trace", "--threads", "1"]) {
        let at = format!("{run:?}: {v}");
        assert_eq!(code, Some(13), "{at}");
        assert_eq!(
            v["postcondition"]["printed"],
            json!(["<<\"POST\", 1>>"]),
            "{at}"
        );
        assert!(v["trace"].is_null(), "{at}");
        assert!(v["lasso_trace"].is_null(), "{at}");
        if let Some(runner) = v["runner"].as_object() {
            assert!(runner.get("trace").is_none_or(|t| t.is_null()), "{at}");
            assert!(
                runner.get("counterexample").is_none_or(|t| t.is_null()),
                "{at}"
            );
        }
    }
}

/// An error checking the first initial state, `x = 0`, whose exception TLC raises as an
/// `EvalException` or as its own, and what TLC reports of it breadth first
struct InitialCheckError {
    what: &'static str,
    check: &'static str,
    expr: &'static str,
    names_state: bool,
    totals: [u64; 3],
    /// Whether the compiled backends answer it too
    compiles: bool,
}

const INITIAL_CHECK_ERRORS: &[InitialCheckError] = &[
    InitialCheckError {
        what: "a module's error",
        check: "INVARIANT",
        expr: "1 \\div x = 1",
        names_state: false,
        totals: [1, 1, 1],
        compiles: true,
    },
    InitialCheckError {
        what: "a module's error in a filter's predicate",
        check: "INVARIANT",
        expr: "1 \\in {y \\in {1} : 1 \\div x = 1}",
        names_state: false,
        totals: [1, 1, 1],
        compiles: true,
    },
    InitialCheckError {
        what: "a module's error in a function a product tests",
        check: "INVARIANT",
        expr: "[y \\in {1} |-> 1 \\div x] \\in {1} \\X {2}",
        names_state: false,
        totals: [1, 2, 1],
        compiles: true,
    },
    InitialCheckError {
        what: "module sets sorted as members",
        check: "INVARIANT",
        expr: "{Nat, STRING} = {}",
        names_state: false,
        totals: [1, 2, 1],
        compiles: false,
    },
    InitialCheckError {
        what: "module sets compared inside tuples",
        check: "INVARIANT",
        expr: "<<Nat>> = <<STRING>>",
        names_state: false,
        totals: [1, 2, 1],
        compiles: false,
    },
    InitialCheckError {
        what: "a module set against a value of another kind",
        check: "INVARIANT",
        expr: "{<<1>>, STRING} = {}",
        names_state: true,
        totals: [1, 2, 1],
        compiles: false,
    },
    InitialCheckError {
        what: "members of two kinds",
        check: "INVARIANT",
        expr: "{1, \"a\"} = {}",
        names_state: true,
        totals: [1, 2, 1],
        compiles: false,
    },
    InitialCheckError {
        what: "module sets TLCEval sorts, whose errors it replaces with its own",
        check: "INVARIANT",
        expr: "TLCEval({Nat, STRING}) = {}",
        names_state: true,
        totals: [1, 1, 1],
        compiles: false,
    },
    InitialCheckError {
        what: "module sets ToString sorts, whose errors it lets through",
        check: "INVARIANT",
        expr: "ToString({Nat, STRING}) = \"a\"",
        names_state: false,
        totals: [1, 1, 1],
        compiles: false,
    },
    InitialCheckError {
        what: "module sets in a property",
        check: "PROPERTY",
        expr: "{Nat, STRING} = {}",
        names_state: false,
        totals: [1, 2, 1],
        compiles: false,
    },
    InitialCheckError {
        what: "module sets in a constraint",
        check: "CONSTRAINT",
        expr: "{Nat, STRING} = {}",
        names_state: false,
        totals: [0, 2, 0],
        compiles: false,
    },
    InitialCheckError {
        what: "a module's error in a function a constraint compares",
        check: "CONSTRAINT",
        expr: "[y \\in {x} |-> 1 \\div y] = [y \\in {x} |-> 2]",
        names_state: false,
        totals: [0, 2, 0],
        compiles: true,
    },
];

impl InitialCheckError {
    fn model(&self) -> (String, String) {
        (
            format!(
                "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in {{0, 1}}\nNext == x' = x\nChecked == {}\n====\n",
                self.expr
            ),
            format!("INIT Init\nNEXT Next\n{} Checked\n", self.check),
        )
    }
}

/// Breadth first, TLC names the initial state it was checking except for an `EvalException`,
/// which reaches its report unwrapped however deep in a value it was raised, as only the
/// diagnostic pass gives values a source. `-continue` stops on the error the same way
#[test]
fn an_initial_check_error_names_its_state_only_where_tlc_does() {
    for c in INITIAL_CHECK_ERRORS {
        let (tla, cfg) = c.model();
        for continued in [false, true] {
            if continued && c.check == "PROPERTY" {
                continue;
            }
            let flags: &[&str] = match continued {
                true => &["--threads", "1", "--continue"],
                false => &["--threads", "1"],
            };
            for (run, code, v) in check_every_run(&tla, &cfg, &[], flags) {
                let at = format!("{} under {flags:?} on {run:?}: {v}", c.what);
                if compiled(run) && !c.compiles {
                    assert_eq!(code, Some(1), "{at}");
                    assert_eq!(v["result"], "stopped", "{at}");
                    assert!(v["trace"].is_null(), "{at}");
                    continue;
                }
                assert_eq!(code, Some(75), "{at}");
                assert_eq!(v["result"], "error", "{at}");
                assert_eq!(totals(&at, &v), c.totals, "{at}");
                let named = c.names_state.then(|| vec![json!({ "x": 0 })]);
                assert_eq!(trace(&v), named, "{at}");
            }
        }
    }
}

/// Under `-continue`, TLC reports x = 0, which violates First, then stops checking x = 1. It
/// names x = 1 by the same rule as where nothing failed before it (TLC 2026.11.28,
/// `-workers 1 -continue`, exit 75 each time)
#[test]
fn a_continued_initial_error_names_its_state_as_a_first_one_does() {
    struct Case {
        check: &'static str,
        expr: &'static str,
        names_state: bool,
        totals: [u64; 3],
        compiles: bool,
    }
    let case = |check, expr, names_state, totals, compiles| Case {
        check,
        expr,
        names_state,
        totals,
        compiles,
    };
    for c in [
        case(
            "CONSTRAINT",
            "x = 0 \\/ {1, \"a\"} = {}",
            true,
            [1, 2, 1],
            false,
        ),
        case(
            "CONSTRAINT",
            "IF x = 0 THEN TRUE ELSE 7",
            true,
            [1, 2, 1],
            true,
        ),
        case(
            "CONSTRAINT",
            "x = 0 \\/ {Nat, STRING} = {}",
            false,
            [1, 2, 1],
            false,
        ),
        case(
            "CONSTRAINT",
            "x = 0 \\/ 1 \\div (x - 1) = 1",
            false,
            [1, 2, 1],
            true,
        ),
        case(
            "INVARIANT",
            "x = 0 \\/ {1, \"a\"} = {}",
            true,
            [2, 2, 2],
            false,
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in {{0, 1}}\nNext == x' = x\nFirst == x # 0\nChecked == {}\n====\n",
            c.expr
        );
        let cfg = format!(
            "INIT Init\nNEXT Next\nINVARIANT First\n{} Checked\nCHECK_DEADLOCK FALSE\n",
            c.check
        );
        for (run, code, v) in check_every_run(&tla, &cfg, &[], &["--threads", "1", "--continue"]) {
            let at = format!("{} {} on {run:?}: {v}", c.check, c.expr);
            if compiled(run) && !c.compiles {
                assert_eq!(code, Some(1), "{at}");
                assert_eq!(v["result"], "stopped", "{at}");
                continue;
            }
            assert_eq!(code, Some(75), "{at}");
            assert_eq!(totals(&at, &v), c.totals, "{at}");
            let found = v["violations"].as_array().expect("violations");
            assert_eq!(found.len(), 2, "{at}");
            assert_eq!(found[0]["name"], "First", "{at}");
            assert_eq!(trace(&found[0]), Some(vec![json!({ "x": 0 })]), "{at}");
            let named = c.names_state.then(|| vec![json!({ "x": 1 })]);
            assert_eq!(trace(&found[1]), named, "{at}");
        }
    }
}

/// TLC keeps a filter over a `SUBSET` lazy whatever exception listing its base would raise, so
/// it meets none until something lists the filter. Its ordinary pass over Init then raises a
/// module's exception as it is, and names no state (TLC 2026.11.28)
#[test]
fn a_lazy_filter_over_a_failing_base_raises_only_when_listed() {
    for error in ["Head(<<>>) = x", "1 \\div x = 1", "Assert(FALSE, \"no\")"] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, FiniteSets, TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nF == {{s \\in SUBSET {{1}} : IF s = {{}} THEN TRUE ELSE {error}}}\nKept == IsFiniteSet({{y \\in SUBSET F : TRUE}})\nListed == Cardinality({{y \\in SUBSET F : TRUE}}) = 1\n====\n"
        );
        for (check, listed) in [("CONSTRAINT", [0, 1, 0]), ("INVARIANT", [1, 1, 1])] {
            for (name, exit, counts) in [("Kept", 0, [1, 2, 0]), ("Listed", 75, listed)] {
                let cfg = format!("INIT Init\nNEXT Next\n{check} {name}\nCHECK_DEADLOCK FALSE\n");
                for (run, code, v) in check_every_run(&tla, &cfg, &[], &["--threads", "1"]) {
                    let at = format!("{check} {name} {error} on {run:?}: {v}");
                    if compiled(run) && v["result"] == "stopped" {
                        assert_eq!(code, Some(1), "{at}");
                        continue;
                    }
                    assert_eq!(code, Some(exit), "{at}");
                    assert_eq!(totals(&at, &v), counts, "{at}");
                    assert_eq!(trace(&v), None, "{at}");
                }
            }
        }
    }
}

/// Depth first, TLC names the initial state whatever exception its CONSTRAINT raised. The
/// compiled backends leave it to the interpreter
#[test]
fn a_depth_first_constraint_error_names_its_initial_state() {
    for expr in ["1 \\div x = 1", "{Nat, STRING} = {}", "{1, \"a\"} = {}"] {
        let case = InitialCheckError {
            what: "depth first",
            check: "CONSTRAINT",
            expr,
            names_state: true,
            totals: [0, 2, 0],
            compiles: false,
        };
        let (tla, cfg) = case.model();
        for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
            let dir = tempfile::tempdir().expect("temp dir");
            let (spec, conf) = write_spec(dir.path(), "M", &tla, &cfg);
            let out = run(&[
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                backend,
                "--dfid",
                "3",
                "--json",
            ]);
            let v = parse(&out);
            let at = format!("{expr} on {backend}: {v}");
            if matches!(backend, "jit" | "rustc") {
                assert_eq!(out.status.code(), Some(1), "{at}");
                assert_eq!(v["result"], "stopped", "{at}");
                assert!(v["trace"].is_null(), "{at}");
                continue;
            }
            assert_eq!(out.status.code(), Some(75), "{at}");
            assert_eq!(v["result"], "error", "{at}");
            assert_eq!(trace(&v), Some(vec![json!({ "x": 0 })]), "{at}");
        }
    }
}
