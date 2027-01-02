//! An option that says how a compiled search keeps its states takes no answer away. Where the
//! compiler declines a spec, the interpreter answers under `--compact`, `--spill`, `--auto-ram`,
//! `--slots` and `--frontier` as it does without them, within the limit the option states, and a
//! limit too small for the spec stops the check with no part of an answer. The specs written
//! here print, which the compiler declines

use std::path::Path;

use serde_json::{Value, json};

use crate::evaluation_order::{Answer, assert_answer};
use crate::harness::{AUTO_COLD, active_backends, json, run};
use crate::support::{Ends, arg, ends_as, write_spec};

/// The backends that may leave a check to the interpreter
const AUTOMATIC: [&str; 2] = ["auto", AUTO_COLD];

/// `tla` checked on `backend` under `extra`, with a spill directory of its own
fn check(
    (tla, cfg): (&str, &str),
    backend: &str,
    threads: &str,
    extra: &[&str],
) -> (Option<i32>, Value) {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
    let spill = dir.path().join("spill");
    let mut args = vec![
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--threads",
        threads,
        "--json",
    ];
    args.extend(
        extra
            .iter()
            .map(|&a| if a == SPILL { arg(&spill) } else { a }),
    );
    let out = run(&args);
    assert!(
        !holds_files(&spill),
        "the interpreter writes no spill file: {extra:?}"
    );
    (out.status.code(), json(&out))
}

/// Stands for the spill directory of the run
const SPILL: &str = "@spill";

fn holds_files(dir: &Path) -> bool {
    std::fs::read_dir(dir).is_ok_and(|mut files| files.next().is_some())
}

/// Each storage option alone, and the pairs that change what the other bounds
const OPTIONS: [&[&str]; 10] = [
    &[],
    &["--compact", "64"],
    &["--compact", "64", "--slots", "64"],
    &["--compact", "64", "--spill", SPILL, "--spill-ram", "0"],
    &["--spill", SPILL],
    &["--spill", SPILL, "--spill-ram", "0"],
    &["--auto-ram", "1"],
    &["--slots", "1024"],
    &["--frontier", "64"],
    &["--frontier", "64", "--auto-ram", "1"],
];

/// Asserts `want` of every option on one worker and on four
fn answers(spec: (&str, &str), want: &Answer) {
    for backend in AUTOMATIC {
        for extra in OPTIONS {
            for threads in ["1", "4"] {
                let (code, v) = check(spec, backend, threads, extra);
                let at = format!("{backend} {extra:?} {threads} workers");
                assert_answer(&at, code, &v, want);
                assert_eq!(v["cpu_backend"], "interp", "{at}: {v}");
            }
        }
    }
}

/// Asserts the check stopped at a limit it names, with no part of an answer, and says to raise
/// `option`. Prints made before a table filled stay
fn stops_short(at: &str, (code, v): (Option<i32>, Value), option: &str) {
    ends_as(at, code, &v, Ends::Stops);
    assert_eq!(v["error"]["kind"], "capacity", "{at}: {v}");
    let hint = v["error"]["hint"].as_str().unwrap_or_default();
    assert!(hint.contains(option), "{at}: {v}");
    for part in ["stopped_bfs", "violation", "trace", "lasso_trace"] {
        assert!(v[part].is_null(), "{part}: {at}: {v}");
    }
}

/// A chain whose Init, steps and invariant print
fn chain(last: u32) -> String {
    format!(
        "---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\\ PrintT(\"init\")
Next == x < {last} /\\ PrintT(<<\"step\", x>>) /\\ x' = x + 1
Inv == PrintT(<<\"inv\", x>>) /\\ x # 3
====
"
    )
}

const CHAIN_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// TLC passes with 3 generated, 3 distinct and depth 3, and the same prints with one worker and
/// with four
#[test]
fn a_passing_spec_that_prints_answers_under_every_option() {
    let prints = [
        "\"init\"",
        "<<\"inv\", 0>>",
        "<<\"step\", 0>>",
        "<<\"inv\", 1>>",
        "<<\"step\", 1>>",
        "<<\"inv\", 2>>",
    ];
    answers(
        (&chain(2), CHAIN_CFG),
        &Answer::passed((3, 3, 3)).printing(&prints),
    );
}

/// TLC stops on `x = 3` with 4 generated, 4 distinct and depth 4, with one worker and with
/// four. It prints each step once as it searches and again on both walks that rebuild the trace
#[test]
fn a_violated_spec_that_prints_answers_under_every_option() {
    let searched = [
        "\"init\"",
        "<<\"inv\", 0>>",
        "<<\"step\", 0>>",
        "<<\"inv\", 1>>",
        "<<\"step\", 1>>",
        "<<\"inv\", 2>>",
        "<<\"step\", 2>>",
        "<<\"inv\", 3>>",
    ];
    let rebuilt = [
        "\"init\"",
        "<<\"step\", 0>>",
        "<<\"step\", 1>>",
        "<<\"step\", 2>>",
    ];
    let prints = [&searched[..], &rebuilt, &rebuilt].concat();
    let trace = ["0", "1", "2", "3"].map(|x| json!({ "x": x }));
    answers(
        (&chain(9), CHAIN_CFG),
        &Answer::violated("Inv", (4, 4, 4), &trace).printing(&prints),
    );
}

/// The state graph and the coverage of a spec the compiler declines come from the interpreter's
/// own search, so an option on the compiled search's storage changes neither
#[test]
fn a_dump_of_a_spec_that_prints_is_the_same_under_every_option() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "M", &chain(2), CHAIN_CFG);
    let (file, spill) = (dir.path().join("states"), dir.path().join("spill"));
    for dump in ["--dump-states", "--dump-dot", "--coverage"] {
        let mut plain = None;
        for extra in [
            &[][..],
            &["--spill", arg(&spill)],
            &["--spill", arg(&spill), "--spill-ram", "0"],
            &["--frontier", "64"],
        ] {
            let at = format!("{dump} {extra:?}");
            let mut args = vec!["check", arg(&spec), arg(&conf), "--cpu", "--json", dump];
            if dump != "--coverage" {
                args.push(arg(&file));
            }
            args.extend(extra);
            let v = json(&run(&args));
            assert_eq!(v["cpu_backend"], "interp", "{at}: {v}");
            let stats = ["generated", "distinct", "depth"].map(|k| v["stats"][k].as_u64());
            assert_eq!(stats, [3, 3, 3].map(Some), "{at}: {v}");
            assert_eq!(v["prints"].as_array().map(Vec::len), Some(6), "{at}: {v}");
            let wrote = match dump {
                "--coverage" => v["coverage"].to_string(),
                _ => std::fs::read_to_string(&file).expect("the dump"),
            };
            assert!(wrote.len() > 20, "{at}: {wrote}");
            assert_eq!(*plain.get_or_insert_with(|| wrote.clone()), wrote, "{at}");
            let _ = std::fs::remove_file(&file);
        }
    }
}

/// Each step writes a register and reads it back on the worker that wrote it, so TLC prints the
/// same values with one worker and with four. A compact set that dropped or repeated a state
/// would drop or repeat its print
#[test]
fn register_writes_and_reads_answer_under_every_option() {
    let tla = "---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\\ TLCSet(1, 7)
Next == x < 3 /\\ TLCSet(1, 10 * x) /\\ x' = TLCGet(1) \\div 10 + 1 /\\ PrintT(<<x, TLCGet(1)>>)
====
";
    answers(
        (tla, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n"),
        &Answer::passed((4, 4, 4)).printing(&["<<0, 0>>", "<<1, 10>>", "<<2, 20>>"]),
    );
}

/// `x = 0` steps to `width` states, and each of those to `width` more
fn fans(width: u32, levels: u32) -> String {
    format!(
        "---- MODULE M ----
EXTENDS Integers, TLC
VARIABLES level, x
Init == level = 0 /\\ x = 0 /\\ PrintT(\"fans\")
Next == level < {levels} /\\ level' = level + 1 /\\ \\E i \\in 1..{width} : x' = x * {width} + i
====
"
    )
}

const FANS_CFG: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

/// The limit that is one too small stops the check, and the one that fits its states gives
/// TLC's answer. `--slots` counts the whole search, a level of a compact one, and one state's
/// successors in a compact search that spills, as the compiled search counts each
#[test]
fn a_limit_on_states_stops_one_state_short_of_an_answer() {
    let compact_spill = |slots| {
        vec![
            "--compact",
            "64",
            "--slots",
            slots,
            "--spill",
            SPILL,
            "--spill-ram",
            "0",
        ]
    };
    // (width, levels), the options with room and with one state less, and the option to raise
    let cases = [
        ((511, 1), vec!["--compact", "64"], None, "--compact"),
        ((512, 1), vec![], Some(vec!["--compact", "64"]), "--compact"),
        (
            (4, 1),
            vec!["--slots", "5"],
            Some(vec!["--slots", "4"]),
            "--slots",
        ),
        (
            (4, 1),
            vec!["--compact", "64", "--slots", "4"],
            Some(vec!["--compact", "64", "--slots", "3"]),
            "--slots",
        ),
        (
            (4, 2),
            compact_spill("4"),
            Some(compact_spill("3")),
            "--slots",
        ),
        (
            (4, 1),
            vec!["--frontier", "4"],
            Some(vec!["--frontier", "3"]),
            "--frontier",
        ),
    ];
    for backend in AUTOMATIC {
        for threads in ["1", "4"] {
            for ((width, levels), room, short, option) in &cases {
                let tla = fans(*width, *levels);
                let at = format!("{backend} {threads} workers, {width} by {levels}");
                let (code, v) = check((&tla, FANS_CFG), backend, threads, room);
                let states = (0..=*levels).map(|l| u64::from(*width).pow(l)).sum();
                let want = Answer::passed((states, states, u64::from(*levels) + 1));
                assert_answer(&at, code, &v, &want.printing(&["\"fans\""]));
                if let Some(short) = short {
                    let stopped = check((&tla, FANS_CFG), backend, threads, short);
                    assert_eq!(stopped.1["prints"], json!(["\"fans\""]), "{at}");
                    stops_short(&format!("{at} {short:?}"), stopped, option);
                }
            }
        }
    }
}

/// `states` states that hold a function of 20,000 values each
fn heavy(states: u32) -> String {
    format!(
        "---- MODULE M ----
EXTENDS Integers, TLC
VARIABLES x, f
Init == x = 1 /\\ f = [i \\in 1..20000 |-> i] /\\ PrintT(\"heavy\")
Next == x < {states} /\\ x' = x + 1 /\\ f' = [i \\in 1..20000 |-> i + x]
====
"
    )
}

/// An option that states bytes holds the interpreter to them, and to no less than 64 MiB. Four
/// workers share the one limit: `heavy` of 500 states needs about three times it
#[test]
fn a_limit_on_bytes_bounds_the_whole_search_and_not_each_worker() {
    let options: [(&[&str], &str); 3] = [
        (&["--spill", SPILL, "--spill-ram", "0"], "--spill-ram"),
        (
            &["--compact", "64", "--spill", SPILL, "--spill-ram", "0"],
            "--spill-ram",
        ),
        (&["--auto-ram", "1"], "--auto-ram"),
    ];
    for (extra, option) in options {
        for threads in ["1", "4"] {
            let at = format!("{extra:?} {threads} workers");
            let (code, v) = check((&heavy(20), FANS_CFG), "auto", threads, extra);
            let want = Answer::passed((20, 20, 20));
            assert_answer(&at, code, &v, &want.printing(&["\"heavy\""]));
            let stopped = check((&heavy(500), FANS_CFG), "auto", threads, extra);
            stops_short(&at, stopped, option);
        }
    }
    // no option: the plain check's limit has room for it
    let (code, v) = check((&heavy(500), FANS_CFG), "auto", "4", &[]);
    let want = Answer::passed((500, 500, 500));
    assert_answer("no limit", code, &v, &want.printing(&["\"heavy\""]));
}

/// A compact set drops the states a temporal check's graph needs. The compiled search keeps its
/// own graph, so a spec it has still answers, while one it declines stops before Init prints
#[test]
fn a_compact_temporal_check_needs_the_compiler() {
    let spec = |effect: &str| {
        format!(
            "---- MODULE M ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0{effect}
Next == x' = IF x < 2 THEN x + 1 ELSE x
Spec == Init /\\ [][Next]_x /\\ WF_x(Next)
Ends == <>(x = 2)
====
"
        )
    };
    let cfg = "SPECIFICATION Spec\nPROPERTY Ends\n";
    for backend in AUTOMATIC {
        let compact = ["--compact", "64"];
        let (code, v) = check((&spec(""), cfg), backend, "1", &compact);
        assert_answer(backend, code, &v, &Answer::passed((3, 4, 3)));
        assert_eq!(v["cpu_backend"], "jit", "{backend}: {v}");

        let printing = spec(" /\\ PrintT(\"init\")");
        let (code, v) = check((&printing, cfg), backend, "1", &compact);
        ends_as(backend, code, &v, Ends::Stops);
        assert_eq!(v["prints"], json!([]), "{backend}: {v}");
        let why = v["error"]["message"].as_str().unwrap_or_default();
        assert!(
            why.contains("--compact with temporal properties"),
            "{backend}: {v}"
        );

        // the graph of a check that spills has the states
        let spill = ["--spill", SPILL];
        let (code, v) = check((&printing, cfg), backend, "1", &spill);
        let want = Answer::passed((3, 4, 3)).printing(&["\"init\""]);
        assert_answer(backend, code, &v, &want);
    }
}

/// The interpreter named as the engine has no compact table, spill tier or fixed frontier, so
/// the command refuses them before the spec loads. Its table can be `--slots` states
#[test]
fn the_named_interpreter_still_refuses_a_compiled_search_s_storage() {
    for extra in OPTIONS {
        let (code, v) = check((&chain(2), CHAIN_CFG), "interp", "1", extra);
        if extra.is_empty() || extra[0] == "--slots" {
            assert_eq!(code, Some(0), "{extra:?}: {v}");
            continue;
        }
        ends_as(&format!("{extra:?}"), code, &v, Ends::Stops);
        assert_eq!(v["prints"], json!([]), "{extra:?}: {v}");
    }
}

/// A temporal check keeps every state in its graph, so a fixed table bounds none of them: TLC
/// passes the spec with 1763 generated, 860 distinct and depth 9. The compiled search traps on
/// it once it is past the table's 3 states, and the interpreter's search of the states a
/// SYMMETRY merges keeps 956
#[test]
fn a_fixed_table_bounds_no_temporal_check() {
    let root = env!("CARGO_MANIFEST_DIR");
    let (spec, cfg) = ["tla", "cfg"]
        .map(|ext| format!("{root}/specs/regress/SnapshotFold.{ext}"))
        .into();
    for backend in ["auto", AUTO_COLD, "interp"] {
        for slots in ["3", "860"] {
            let args = ["check", &spec, &cfg, "--cpu", "--cpu-backend", backend];
            let out = run(&[&args[..], &["--slots", slots, "--json"]].concat());
            let (at, v) = (format!("{backend} --slots {slots}"), json(&out));
            assert_answer(&at, out.status.code(), &v, &Answer::passed((860, 1763, 9)));
            assert!(v["storage"].is_null(), "{at}: {v}");
        }
    }
}

/// The compiled liveness pass is not bounded either. TLC passes with 5 generated, 4 distinct
/// and depth 4
#[test]
fn a_fixed_table_bounds_no_compiled_temporal_check() {
    let root = env!("CARGO_MANIFEST_DIR");
    let (spec, cfg) = ["tla", "cfg"]
        .map(|ext| format!("{root}/specs/regress/LiveCounter.{ext}"))
        .into();
    for backend in active_backends(&["jit", "rustc", "auto", AUTO_COLD, "interp"]) {
        let args = ["check", &spec, &cfg, "--cpu", "--cpu-backend", backend];
        let out = run(&[&args[..], &["--slots", "2", "--json"]].concat());
        let (at, v) = (format!("{backend} --slots 2"), json(&out));
        assert_answer(&at, out.status.code(), &v, &Answer::passed((4, 5, 4)));
    }
}
