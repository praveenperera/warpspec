//! A plain, `--compact`, `--spill` or liveness-pass action-property search that stopped
//! mid-level printed the totals it held as the failing level started or finished, where TLC
//! prints its own wherever its one worker stopped, and its trace ended in the first kept
//! successor that failed even when a pruned one Next built before it failed first. The labeled
//! search now places the stop again, with no effects, and gives TLC's totals there, and the
//! trace takes the first failing successor in Next's order. When TLC meets another failure
//! first, both `warpspec check` and `warpspec tlc` refuse (exit 1) before rendering trace
//! dumps or running postcondition finalizers

use serde_json::{Value, json};

use crate::harness::{json, run};
use crate::support::{BACKENDS, arg, tlc, write_spec};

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
/// 0 and 1 once each before 7 / 5 / 2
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
    let s = &v["runner"]["stopped_bfs"];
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

/// The search run again to place the stop prints nothing, so Next's prints appear once each,
/// as TLC's do, and TLC's closing totals follow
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
        let (code, text) = tlc(d, b, &["MidLevelPrint"]);
        assert_eq!(code, Some(12), "{b}: {text}");
        let search = text
            .split("Error: The behavior up to this point is:")
            .next()
            .unwrap_or_default();
        let expands: Vec<&str> = search
            .lines()
            .filter(|l| l.starts_with("<<\"EXPAND\""))
            .collect();
        assert_eq!(
            expands,
            ["<<\"EXPAND\", 0>>", "<<\"EXPAND\", 1>>"],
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
    for b in BACKENDS {
        let (code, v) = check(d, "MidLevelSet", (MID_LEVEL_SET, cfg), b, &[]);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(stopped(&v), json!([7, 5, 2, 3]), "{b}: {v}");
        assert_eq!(
            trace(&v),
            [(json!(0), false), (json!(1), false), (json!(4), false)],
            "{b}: {v}"
        );

        let (code, text) = tlc(d, b, &["MidLevelSet"]);
        assert_eq!(code, Some(12), "{b}: {text}");
        assert!(
            text.contains("7 states generated, 5 distinct states found, 2 states left on queue."),
            "{b}: {text}"
        );
    }
}

/// Where TLC meets another failure first, both `warpspec check` (exact, `--compact`,
/// `--spill`, `--no-trace`) and `warpspec tlc` stop with exit 1 BEFORE writing any
/// `-dumpTrace` file or evaluating any `POSTCONDITION` side effect
#[test]
fn a_stop_tlc_does_not_make_is_refused_before_dumps_or_postconditions() {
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
        for (mode, more) in modes(arg(&spill)) {
            let _ = std::fs::remove_dir_all(&spill);
            let at = format!("{b} {mode}");
            let (code, v) = check(d, "OtherFirst", (OTHER_FIRST, cfg), b, &more);
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["violation"], Value::Null, "{at}: {v}");
            assert_eq!(v["trace"], Value::Null, "{at}: {v}");
            assert!(
                v["error"]["message"]
                    .as_str()
                    .is_some_and(|w| w.contains("TLC meets another failure first")),
                "{at}: {v}"
            );
        }
        // `--no-trace` also refuses cleanly rather than reporting the wrong invariant
        let (code, v) = check(d, "OtherFirst", (OTHER_FIRST, cfg), b, &["--no-trace"]);
        assert_eq!(code, Some(1), "{b} no-trace: {v}");
        assert_eq!(v["result"], "stopped", "{b} no-trace: {v}");

        let trace_file = d.join(format!("trace-{b}.json"));
        let _ = std::fs::remove_file(&trace_file);
        let (code, text) = tlc(
            d,
            b,
            &["-dumpTrace", "json", arg(&trace_file), "OtherFirst"],
        );
        assert_eq!(code, Some(1), "{b}: {text}");
        assert!(
            text.contains("Invariant A is violated, but warpspec cannot give TLC's totals")
                && !text.contains("states generated,")
                && !text.contains("The behavior up to this point is"),
            "{b}: {text}"
        );
        assert!(
            !trace_file.exists(),
            "{b}: trace dump was written before refusal"
        );

        let witness = d.join("witness.json");
        let _ = std::fs::remove_file(&witness);
        let (code, text) = tlc(d, b, &["StopWrites"]);
        assert_eq!(code, Some(1), "{b} StopWrites: {text}");
        assert!(
            text.contains("Invariant First is violated, but warpspec cannot give TLC's totals"),
            "{b} StopWrites: {text}"
        );
        assert!(
            !witness.exists(),
            "{b} StopWrites: POSTCONDITION wrote witness.json before refusal"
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
            13,
            json!([2, 2, 0, 2]),
            "2 states generated, 2 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 2.",
            vec![json!(0), json!(1)],
        ),
        (
            "ActionDup",
            action_dup,
            13,
            json!([4, 2, 0, 2]),
            "4 states generated, 2 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 2.",
            vec![json!(0), json!(1), json!(0)],
        ),
        (
            "ActionEarlyErr",
            action_err,
            14,
            json!([2, 2, 0, 2]),
            "2 states generated, 2 distinct states found, 0 states left on queue.",
            "The depth of the complete state graph search is 2.",
            vec![json!(0), json!(1)],
        ),
    ];
    let cfg = "INIT Init\nNEXT Next\nPROPERTY P\n";
    for (name, tla, code, totals, counts_line, depth_line, xs) in cases {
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
            let (got, text) = tlc(d, b, &[name]);
            assert_eq!(got, Some(code), "{name} {b} tlc: {text}");
            assert!(
                text.contains(counts_line) && text.contains(depth_line),
                "{name} {b} tlc: {text}"
            );
        }
    }
}
