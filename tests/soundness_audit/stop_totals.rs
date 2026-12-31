//! A plain, `--compact`, `--spill` or liveness-pass action-property search that stopped
//! mid-level printed the totals it held as the failing level started or finished, where TLC
//! prints its own wherever its one worker stopped, and its trace ended in the first kept
//! successor that failed even when a pruned one Next built before it failed first. The labeled
//! search now places the stop again, with no effects, and gives TLC's totals there, and the
//! trace takes the first failing successor in Next's order. When TLC meets another failure
//! first, both `warpspec check` and `warpspec tlc` refuse (exit 1) before rendering trace
//! dumps or running postcondition finalizers

use serde_json::{Value, json};

use crate::gen_error_class::{Answer, Decline, EVERY_BACKEND, transcript};
use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, stop_totals, tlc, write_spec};

/// TLC (2026.12.05): C prunes x = 1, which Next builds before x = 2 and which still fails
/// Inv, so the trace ends in it, exit 12, 2 / 1 / 0 at depth 1
const PRUNED_FIRST: &str = "---- MODULE PrunedFirst ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = 1 \\/ x' = 2
C == x # 1
Inv == x = 0
====
";

/// TLC (2026.12.05): x = 4, the third successor of x = 1, breaks Inv while x = 2 and x = 3
/// still wait their turn, exit 12, 7 / 5 / 2 at depth 3
const MID_LEVEL: &str = "---- MODULE MidLevel ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \\E i \\in 1..3 : x' = x + i
Inv == x # 4
====
";

/// TLC (2026.12.05): Check raises an Assert on x = 4, which Next built from x = 1, so TLC
/// counts it and its trace ends there, exit 14, 7 / 4 / 2 at depth 2
const CONSTRAINT_FAULT: &str = "---- MODULE ConstraintFault ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == \\E i \\in 1..3 : x' = x + i
Check == IF x = 4 THEN Assert(FALSE, \"constraint failed\") ELSE x < 6
====
";

/// TLC (2026.12.05): A raises an Assert on the step to x = 1, the only successor, exit 14,
/// 2 / 1 / 0 at depth 1
const ACTION_FAULT: &str = "---- MODULE ActionFault ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1
A == IF x' = 1 THEN Assert(FALSE, \"action constraint failed\") ELSE TRUE
====
";

/// TLC (2026.12.05): as `MID_LEVEL`, with Next printing each state it expands, so it prints
/// 0 and 1 in the search, then again in each of the two recovery walks before 7 / 5 / 2
const MID_LEVEL_PRINT: &str = "---- MODULE MidLevelPrint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == PrintT(<<\"EXPAND\", x>>) /\\ \\E i \\in 1..3 : x' = x + i
Inv == x # 4
====
";

/// TLC (2026.12.05): as `MID_LEVEL`, with Next writing a register, exit 12 with 7 / 5 / 2;
/// the search placing the stop replays the registers from the start
const MID_LEVEL_SET: &str = "---- MODULE MidLevelSet ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == TLCSet(1, x) /\\ \\E i \\in 1..3 : x' = x + i
Inv == x # 4
====
";

/// TLC (2026.12.05) with `INVARIANTS A B`: x = 1 comes first among x = 0's successors, so B
/// fails first, exit 12, 2 / 2 / 0 at depth 2. Every search warpspec runs ranks the level's
/// failures and reports A at x = 2, so it knows no totals of TLC's for that verdict
const OTHER_FIRST: &str = "---- MODULE OtherFirst ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x' = 1) \\/ (x' = 2)
A == x # 2
B == x # 1
====
";

/// The storage modes each plain case runs under, as the check's further options
fn modes(spill: &str) -> [(&'static str, Vec<&str>); 3] {
    [
        ("exact", vec![]),
        ("compact", vec!["--compact", "64"]),
        (
            "spill",
            vec!["--compact", "64", "--spill", spill, "--spill-ram", "0"],
        ),
    ]
}

/// The exit code and report of checking `tla` with `cfg` on `backend`, one thread, plus `more`
fn check(
    dir: &std::path::Path,
    name: &str,
    (tla, cfg): (&str, &str),
    backend: &str,
    more: &[&str],
) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let mut args = vec![
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        "1",
        "--json",
    ];
    args.extend_from_slice(more);
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// The search's totals where it stopped, as TLC prints them
fn stopped(v: &Value) -> Value {
    let s = stop_totals(v);
    json!([s["generated"], s["distinct"], s["queue"], s["depth"]])
}

/// The trace's states, as the values of `x`, each with whether a CONSTRAINT pruned it
fn trace(v: &Value) -> Vec<(Value, bool)> {
    v["trace"]
        .as_array()
        .map(|t| {
            t.iter()
                .map(|s| (s["vars"]["x"].clone(), s["pruned"] == true))
                .collect()
        })
        .unwrap_or_default()
}

#[test]
fn a_plain_search_stops_with_tlc_s_totals_and_trace() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cases = [
        (
            "PrunedFirst",
            PRUNED_FIRST,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT C\n",
            12,
            json!([2, 1, 0, 1]),
            vec![(json!(0), false), (json!(1), true)],
        ),
        (
            "MidLevel",
            MID_LEVEL,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            12,
            json!([7, 5, 2, 3]),
            vec![(json!(0), false), (json!(1), false), (json!(4), false)],
        ),
        (
            "ConstraintFault",
            CONSTRAINT_FAULT,
            "INIT Init\nNEXT Next\nCONSTRAINT Check\n",
            14,
            json!([7, 4, 2, 2]),
            vec![(json!(0), false), (json!(1), false), (json!(4), true)],
        ),
        (
            "ActionFault",
            ACTION_FAULT,
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT A\n",
            14,
            json!([2, 1, 0, 1]),
            vec![(json!(0), false), (json!(1), true)],
        ),
    ];
    for (name, tla, cfg, code, totals, states) in cases {
        for b in BACKENDS {
            let spill = d.join(format!("spill-{name}-{b}"));
            for (mode, more) in modes(arg(&spill)) {
                let _ = std::fs::remove_dir_all(&spill);
                let at = format!("{name} {b} {mode}");
                let (got, v) = check(d, name, (tla, cfg), b, &more);
                assert_eq!(got, Some(code), "{at}: {v}");
                assert_eq!(stopped(&v), totals, "{at}: {v}");
                assert_eq!(v["runner"]["stopped_bfs_unknown"], Value::Null, "{at}: {v}");
                assert_eq!(trace(&v), states, "{at}: {v}");
            }
        }
    }
}

/// Placing the stop adds no prints to those of the worker, trace and counterexample
#[test]
fn placing_the_stop_again_repeats_no_print() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_spec(
        d,
        "MidLevelPrint",
        MID_LEVEL_PRINT,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for b in BACKENDS {
        let Some((code, text)) = transcript(d, b, &["MidLevelPrint"]) else {
            continue;
        };
        assert_eq!(code, Some(12), "{b}: {text}");
        let expands: Vec<&str> = text
            .lines()
            .filter(|l| l.starts_with("<<\"EXPAND\""))
            .collect();
        assert_eq!(
            expands,
            ["<<\"EXPAND\", 0>>", "<<\"EXPAND\", 1>>"].repeat(3),
            "{b}: {text}"
        );
        assert!(
            text.contains("7 states generated, 5 distinct states found, 2 states left on queue.")
                && text.contains("The depth of the complete state graph search is 3."),
            "{b}: {text}"
        );
    }
}

/// A model that writes TLC's registers is searched again from the registers' start, so its
/// stop gets TLC's totals too
#[test]
fn a_register_writer_s_stop_is_placed() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for b in EVERY_BACKEND {
        let (code, v) = check(d, "MidLevelSet", (MID_LEVEL_SET, cfg), b, &[]);
        let Some((tlc_code, text)) = transcript(d, b, &["MidLevelSet"]) else {
            Decline::Effects.assert(b, code, &v);
            continue;
        };
        assert_eq!(tlc_code, Some(12), "{b}: {text}");
        assert!(
            text.contains("7 states generated, 5 distinct states found, 2 states left on queue."),
            "{b}: {text}"
        );
        let answer = Answer::new(12, (5, 7, 3)).trace(&["x = 0", "x = 1", "x = 4"]);
        answer.assert(b, code, &v);
        assert_eq!(
            trace(&v),
            [(json!(0), false), (json!(1), false), (json!(4), false)],
            "{b}: {v}"
        );
        assert_eq!(stopped(&v), json!([7, 5, 2, 3]), "{b}: {v}");
    }
}

/// Where Next generates a successor failing a later invariant before one failing an earlier
/// invariant, the one-worker replay stops where TLC does, in every storage mode, and only then
/// writes `-dumpTrace` and runs the `POSTCONDITION` (TLC 2026.12.01: OtherFirst violates B at
/// x = 1, StopWrites violates Second there, each with 2 generated, 2 distinct, 0 queued at
/// depth 2, and StopWrites' POSTCONDITION writes `[{"x":0},{"x":1}]`)
#[test]
fn a_later_invariant_tlc_meets_first_stops_the_run_before_dumps_or_postconditions() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS A B\n";
    let stop_writes = "---- MODULE StopWrites ----
EXTENDS Integers, TLC, TLCExt, Json
VARIABLE x
Init == x = 0
Next == x' \\in 1..2
First == x # 2
Second == x # 1
Post == JsonSerialize(\"witness.json\", ToTrace(CounterExample))
====
";
    let stop_writes_cfg = "INIT Init\nNEXT Next\nINVARIANTS First Second\nPOSTCONDITION Post\n";
    write_spec(d, "StopWrites", stop_writes, stop_writes_cfg);
    for b in BACKENDS {
        let spill = d.join(format!("spill-other-{b}"));
        let mut modes = modes(arg(&spill)).to_vec();
        modes.push(("no-trace", vec!["--no-trace"]));
        for (mode, more) in modes {
            let _ = std::fs::remove_dir_all(&spill);
            let at = format!("{b} {mode}");
            let (code, v) = check(d, "OtherFirst", (OTHER_FIRST, cfg), b, &more);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "B", "{at}: {v}");
            assert_eq!(stopped(&v), json!([2, 2, 0, 2]), "{at}: {v}");
            if mode != "no-trace" {
                assert_eq!(
                    trace(&v),
                    [(json!(0), false), (json!(1), false)],
                    "{at}: {v}"
                );
            }
        }

        let trace_file = d.join(format!("trace-{b}.json"));
        let _ = std::fs::remove_file(&trace_file);
        let (code, text) = tlc(
            d,
            b,
            &["-dumpTrace", "json", arg(&trace_file), "OtherFirst"],
        );
        assert_eq!(code, Some(12), "{b}: {text}");
        assert!(
            text.contains("Error: Invariant B is violated.")
                && text.contains(
                    "2 states generated, 2 distinct states found, 0 states left on queue."
                ),
            "{b}: {text}"
        );
        assert!(trace_file.exists(), "{b}: no -dumpTrace file");

        let witness = d.join("witness.json");
        let _ = std::fs::remove_file(&witness);
        let (code, text) = tlc(d, b, &["StopWrites"]);
        assert_eq!(code, Some(12), "{b} StopWrites: {text}");
        assert!(
            text.contains("Error: Invariant Second is violated."),
            "{b} StopWrites: {text}"
        );
        assert_eq!(
            std::fs::read_to_string(&witness).ok().as_deref(),
            Some("[{\"x\":0},{\"x\":1}]"),
            "{b} StopWrites"
        );
    }
}

/// TLC (2026.11.28): plain BFS action-property stops report TLC's mid-level counts, not the
/// expanded level's: ActionEarly stops at 2 / 2 / 0 / 2 (exit 13), ActionDup at 4 / 2 / 0 / 2
/// (exit 13), and ActionEarlyError at 2 / 2 / 0 / 2 (exit 14), including with liveness spill
#[test]
fn plain_bfs_action_property_stops_report_tlc_totals() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let action_early = "---- MODULE ActionEarly ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' \\in 1..2
P == [][x' # 1]_x
====
";
    let action_dup = "---- MODULE ActionDup ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ x' = 0) \\/ UNCHANGED x
A == x' >= x
P == [][A]_x
====
";
    let action_err = "---- MODULE ActionEarlyErr ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' \\in 1..2
P == [][Assert(x' # 1, \"action fault\")]_x
====
";
    let cases = [
        (
            "ActionEarly",
            action_early,
            "Error: Action property P is violated.",
            13,
            json!([2, 2, 0, 2]),
            "2 states generated, 2 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 2.",
            vec![json!(0), json!(1)],
        ),
        (
            "ActionDup",
            action_dup,
            "Error: Action property P is violated.",
            13,
            json!([4, 2, 0, 2]),
            "4 states generated, 2 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 2.",
            vec![json!(0), json!(1), json!(0)],
        ),
        (
            "ActionEarlyErr",
            action_err,
            "Error: Evaluating action property P failed.",
            14,
            json!([2, 2, 0, 2]),
            "2 states generated, 2 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 2.",
            vec![json!(0), json!(1)],
        ),
    ];
    let cfg = "INIT Init\nNEXT Next\nPROPERTY P\n";
    for (name, tla, error, code, totals, counts_line, depth_line, xs) in cases {
        write_spec(d, name, tla, cfg);
        for b in BACKENDS {
            let spill = d.join(format!("live-spill-{name}-{b}"));
            for (mode, more) in [
                ("exact", vec![]),
                ("spill", vec!["--spill", arg(&spill), "--spill-ram", "0"]),
            ] {
                let _ = std::fs::remove_dir_all(&spill);
                let at = format!("{name} {b} {mode}");
                let (got, v) = check(d, name, (tla, cfg), b, &more);
                assert_eq!(got, Some(code), "{at}: {v}");
                assert_eq!(stopped(&v), totals, "{at}: {v}");
                assert_eq!(v["runner"]["stopped_bfs_unknown"], Value::Null, "{at}: {v}");
                let got_xs: Vec<Value> = trace(&v).into_iter().map(|(x, _)| x).collect();
                assert_eq!(got_xs, xs, "{at}: {v}");
            }
            // the property's action is checked as the search runs, which every backend does
            let (got, text) = tlc(d, b, &[name]);
            assert_eq!(got, Some(code), "{name} {b} tlc: {text}");
            assert!(
                text.contains(error) && text.contains(counts_line) && text.contains(depth_line),
                "{name} {b} tlc: {text}"
            );
            let shown: Vec<&str> = text.lines().filter(|l| l.starts_with("x = ")).collect();
            let want: Vec<String> = xs.iter().map(|x| format!("x = {x}")).collect();
            assert_eq!(shown, want, "{name} {b} tlc: {text}");
        }
    }
}
