//! A VIEW changes admission, not the concrete states checked or shown in a trace

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, closing, counts, json, run};
use serde_json::{Value, json};
use std::fs;

fn check(backend: &str, body: &str, config: &str, exit: i32) -> Value {
    check_with(backend, body, config, exit, &[])
}

fn check_with(backend: &str, body: &str, config: &str, exit: i32, extra: &[&str]) -> Value {
    check_module(
        backend,
        &format!("EXTENDS Integers, Sequences, TLC\nVARIABLES x, y\n{body}"),
        &format!("VIEW V\n{config}"),
        exit,
        extra,
    )
}

fn check_module(backend: &str, module: &str, config: &str, exit: i32, extra: &[&str]) -> Value {
    let report = report_of(backend, module, config, exit, extra);
    if backend != AUTO_COLD && exit != 1 {
        assert_eq!(report["cpu_backend"], backend, "{report}");
    }
    report
}

/// Checks a model whose initial states fail where a forced compiler declines it: the interpreter
/// checks those states and gives TLC's answer
fn check_initially(backend: &str, body: &str, config: &str, exit: i32) -> Value {
    let module = format!("EXTENDS Integers, Sequences, TLC\nVARIABLES x, y\n{body}");
    let report = report_of(backend, &module, &format!("VIEW V\n{config}"), exit, &[]);
    if matches!(backend, "jit" | "rustc") {
        assert!(report["cpu_backend"].is_null(), "{report}");
        assert_eq!(report["compile"]["outcome"], "declined", "{report}");
    }
    report
}

fn report_of(backend: &str, module: &str, config: &str, exit: i32, extra: &[&str]) -> Value {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Projected.tla");
    fs::write(
        &spec,
        format!("---- MODULE Projected ----\n{module}\n====\n"),
    )
    .unwrap();
    fs::write(
        spec.with_extension("cfg"),
        format!("INIT Init\nNEXT Next\n{config}\n"),
    )
    .unwrap();
    let mut args = vec![
        "check",
        spec.to_str().unwrap(),
        "--json",
        "--cpu",
        "--cpu-backend",
        backend,
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    let report = json(&out);
    assert_eq!(
        out.status.code(),
        Some(exit),
        "{backend}: {module}: {report}"
    );
    assert_eq!(report["exit_code"], exit);
    report
}

fn stops_unsupported(report: &Value) {
    stops_for("unsupported", report);
}

fn stops_for(reason: &str, report: &Value) {
    assert_eq!(report["result"], "stopped", "{report}");
    assert_eq!(report["error"]["reason"], reason, "{report}");
    for answer in ["stats", "stopped_bfs", "compiled_bfs", "violation", "trace"] {
        assert!(report[answer].is_null(), "{answer}: {report}");
    }
}

const STORAGES: [Storage; 3] = [Storage::Exact, Storage::Compact, Storage::Spill];

#[derive(Clone, Copy, Debug, PartialEq)]
enum Storage {
    Exact,
    Compact,
    Spill,
}

/// What the compiled backends make of a model TLC answers
#[derive(Clone, Copy, Debug, PartialEq)]
enum Compiled {
    Answers,
    Declines,
}
use Compiled::{Answers, Declines};

/// Runs `module`, which TLC ends with `tlc_exit` after two states, on every backend in every
/// storage mode it has. `interpreted` is the interpreter's exit, and `auto`'s where nothing
/// asks for a compiled search. A compact run declines every VIEW
fn answers_as_tlc_or_stops(
    module: &str,
    config: &str,
    tlc_exit: i32,
    interpreted: i32,
    compiled: Compiled,
) {
    let viewed = config.contains("VIEW");
    // each backend builds its own model, so they run side by side
    std::thread::scope(|scope| {
        for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
            scope.spawn(move || {
                let dir = tempfile::tempdir().unwrap();
                let spill = dir.path().join("spill");
                for storage in STORAGES {
                    let extra = match storage {
                        Storage::Exact => &[][..],
                        Storage::Compact => &["--compact", "1024"],
                        Storage::Spill => &["--spill", spill.to_str().unwrap(), "--spill-ram", "0"],
                    };
                    let exit = match (backend, storage) {
                        (AUTO_COLD | "interp", Storage::Exact) => interpreted,
                        ("interp", _) => 1,
                        (_, Storage::Compact) if viewed => 1,
                        _ if compiled == Answers => tlc_exit,
                        _ => 1,
                    };
                    let report = check_module(backend, module, config, exit, extra);
                    if exit == 1 {
                        stops_for("unsupported", &report);
                    } else {
                        assert_eq!(
                            counts(&report),
                            (2, 2, 2),
                            "{backend} {storage:?}: {module}: {report}"
                        );
                    }
                }
            });
        }
    });
}

fn rows(report: &Value) -> Vec<&Value> {
    report["trace"]
        .as_array()
        .unwrap()
        .iter()
        .map(|r| &r["vars"])
        .collect()
}

fn representatives(backend: &str) {
    representative_rows(backend, &[]);
}

fn representative_rows(backend: &str, extra: &[&str]) {
    let report = check_with(
        backend,
        r#"Init == x = 0 /\ y \in {8, 9}
Next == x' = (x + 1) % 3 /\ y' \in {6, 7}
Inv == y # 9 /\ y # 7 /\ x < 2
V == x"#,
        "INVARIANT Inv",
        12,
        extra,
    );
    assert_eq!(counts(&report), (3, 5, 3));
    assert_eq!(report["violation"]["property"], "Inv");
    assert_eq!(
        rows(&report),
        [
            &json!({"x":0,"y":8}),
            &json!({"x":1,"y":6}),
            &json!({"x":2,"y":6})
        ]
    );
}

#[test]
fn spill_keeps_the_same_representatives_and_compact_declines_a_view() {
    let body = "Init == x = 0 /\\ y = 9\nNext == UNCHANGED <<x, y>>\nV == x";
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("spill");
        stops_unsupported(&check_with(backend, body, "", 1, &["--compact", "1024"]));
        representative_rows(
            backend,
            &["--spill", path.to_str().unwrap(), "--spill-ram", "0"],
        );
    }
}

fn compound(backend: &str) {
    let report = check(
        backend,
        r#"CONSTANTS A, B
Init == x = 0 /\ y = 9
Next == x' = (x + 1) % 3 /\ y' = (y + 1) % 10
V == [z |-> <<x, x = 1, IF x = 0 THEN "a" ELSE "z", IF x = 0 THEN A ELSE B>>,
      a |-> {100000, x}, f |-> IF x = 0 THEN [i \in {4,5} |-> 1] ELSE [i \in {4,5} |-> 2]]"#,
        "CONSTANTS A = A B = B",
        0,
    );
    assert_eq!(counts(&report), (3, 4, 3));
    assert!(report["trace"].is_null());
}

fn handles(backend: &str) {
    let report = check(
        backend,
        r#"Init == (x = 0 \/ x = TRUE) /\ y = 0
Next == UNCHANGED x /\ y' = 1
V == x"#,
        "",
        0,
    );
    assert_eq!(counts(&report), (2, 4, 1));
}

fn successor(backend: &str) {
    let body = r#"Init == x = 0 /\ y = 9
Next == x' = 1 /\ y' = 8
V == 1 \div (x - 1)
Keep == x # 1
Step == x' # 1
Inv == x # 1"#;
    for constraint in ["CONSTRAINT Keep", "ACTION_CONSTRAINT Step"] {
        let report = check(backend, body, &format!("{constraint}\nINVARIANT Inv"), 12);
        assert_eq!(counts(&report), (1, 2, 1));
        assert_eq!(report["trace"][1]["pruned"], true);
        assert_eq!(report["violation"]["property"], "Inv");
        assert_eq!(
            rows(&report),
            [&json!({"x":0,"y":9}), &json!({"x":1,"y":8})]
        );
    }
    let report = check(backend, body, "INVARIANT Inv", 255);
    assert_eq!(report["error"]["kind"], "next_evaluation");
    assert_eq!(counts(&report), (1, 2, 1));
    assert_eq!(rows(&report), [&json!({"x":0,"y":9})]);
}

fn initial(backend: &str) {
    let body = r#"Init == x \in 0..2 /\ y = 9
Next == x' = 3 /\ y' = 8
V == 1 \div (x - 1)
Keep == x # 1
Inv == x # 1"#;
    let report = check(backend, body, "INVARIANT Inv", 75);
    assert_eq!(counts(&report), (1, 2, 1));
    assert_eq!(closing(&report)["queue"], 1);
    assert_eq!(report["error"]["kind"], "init_evaluation");
    assert!(report["trace"].is_null());
    let report = check(backend, body, "CONSTRAINT Keep\nINVARIANT Inv", 12);
    assert_eq!(report["violation"]["property"], "Inv");
    assert_eq!(report["trace"][0]["pruned"], true);
    assert_eq!(rows(&report), [&json!({"x":1,"y":9})]);
    let report = check(backend, &body.replace(r"x \in 0..2", "x = 1"), "", 75);
    assert_eq!(counts(&report), (0, 1, 1));
}

fn fault_order(backend: &str) {
    let report = check_initially(
        backend,
        r#"Init == x \in 0..2 /\ y = 9
Next == UNCHANGED <<x,y>>
V == IF x = 1 THEN Assert(FALSE, "bad") ELSE x
Keep == x # 0"#,
        "CONSTRAINT Keep",
        75,
    );
    assert_eq!(counts(&report), (0, 2, 1));
    assert_eq!(closing(&report)["queue"], 0);
    assert_eq!(report["error"]["kind"], "init_evaluation");

    let report = check(
        backend,
        r#"Init == x = 1 /\ y = 9
Next == x' = 1 /\ y' = 8
V == 1 \div (x - 1)
Keep == x # 1
Inv == x # 1"#,
        "CONSTRAINT Keep\nINVARIANT Inv",
        12,
    );
    assert_eq!(report["trace"][0]["pruned"], true);
    assert_eq!(rows(&report), [&json!({"x":1,"y":9})]);

    let report = check(
        backend,
        r#"Init == x = 0 /\ y = 9
Next == x' = (x + 1) % 4 /\ y' \in {7,8}
V == 10 \div (x - 2)"#,
        "",
        255,
    );
    assert_eq!(counts(&report), (2, 4, 2));
    assert_eq!(closing(&report)["queue"], 0);
    assert_eq!(
        rows(&report),
        [&json!({"x":0,"y":9}), &json!({"x":1,"y":7})]
    );
}

/// A successor already found from another state is no discovery when TLC recomputes the
/// failing step, so it stays out of the counts
fn repeats_before_a_failure(backend: &str) {
    for (module, config, generated, first) in [
        (
            r#"EXTENDS Integers
VARIABLES x
Init == x \in 0..3
Next == x' \in {1,4}
V == IF x = 4 THEN 6 \div (x-4) ELSE x"#,
            "VIEW V",
            6,
            json!({"x":0}),
        ),
        (
            r#"EXTENDS Integers
VARIABLES x, y
Init == x \in 0..1 /\ y \in 0..1
Next == x' \in 0..2 /\ y' = 0
V == {6 \div (x-2), y}"#,
            "VIEW V",
            7,
            json!({"x":0,"y":0}),
        ),
        (
            r#"EXTENDS Integers, Sequences, FiniteSets
CONSTANTS A, B
VARIABLES y, s, t, m
Init == y \in 0..1 /\ s = <<>> /\ t \in {{}, {1}} /\ m \in {A, B}
Next == m = A /\ y' \in 0..2 /\ s' = <<y>> /\ t' = t /\ m' = A
V == {6 \div (y - 2), Cardinality(t)}"#,
            "VIEW V\nCONSTANTS A = A B = B",
            11,
            json!({"y":0,"s":[],"t":[],"m":"A"}),
        ),
        (
            r#"EXTENDS Integers
VARIABLES x
Init == x \in 0..3
Next == \/ x' \in 0..2 \/ x' = 6 \div (x-x)"#,
            "",
            7,
            json!({"x":0}),
        ),
    ] {
        let report = check_module(backend, module, config, 255, &[]);
        assert_eq!(report["error"]["kind"], "next_evaluation");
        assert_eq!(counts(&report), (4, generated, 1), "{backend}: {module}");
        assert_eq!(closing(&report)["queue"], 3, "{backend}: {module}");
        assert_eq!(rows(&report), [&first], "{backend}: {module}");
    }
}

/// TLC evaluates a VIEW with its plain tool even while it rebuilds a call stack, so a
/// function the VIEW builds never wraps the error raised inside it
fn function_faults(backend: &str) {
    for (error, exit, kind) in [
        ("Head(x)", 255, "next_evaluation"),
        ("x[1]", 75, "next_evaluation"),
        (r#"Assert(x # <<>>, "empty")"#, 14, "assert"),
    ] {
        let module = format!(
            r#"EXTENDS Integers, Sequences, TLC
VARIABLES x
Init == x = <<1>>
Next == x' = Tail(x)
V == [i \in 1..2 |-> {error}]"#
        );
        let report = check_module(backend, &module, "VIEW V", exit, &[]);
        assert_eq!(report["error"]["kind"], kind);
        assert_eq!(counts(&report), (1, 2, 1), "{backend}: {error}");
        assert_eq!(closing(&report)["queue"], 0);
        assert_eq!(rows(&report), [&json!({"x":[1]})]);
    }
    // the states after the failing one stay uncounted, and only the index names the state
    let named = json!([{"state":1, "action":"Initial predicate", "vars":{"x":1}, "tla":{"x":"1"}}]);
    for (init, error, trace) in [
        ("0..1", r"6 \div (x-1)", Value::Null),
        ("0..3", r"6 \div (x-1)", Value::Null),
        ("0..3", r#"Assert(x # 1, "one")"#, Value::Null),
        ("0..3", "<<1>>[IF x = 1 THEN 3 ELSE 1]", named),
    ] {
        let module = format!(
            r#"EXTENDS Integers, Sequences, TLC
VARIABLES x
Init == x \in {init}
Next == UNCHANGED x
V == [i \in 1..2 |-> {error}]"#
        );
        let report = check_module(backend, &module, "VIEW V", 75, &[]);
        assert_eq!(report["error"]["kind"], "init_evaluation");
        assert_eq!(counts(&report), (1, 2, 1), "{backend}: {init}: {error}");
        assert_eq!(closing(&report)["queue"], 1);
        assert_eq!(report["trace"], trace, "{backend}: {init}: {error}");
    }
    // a value Init built keeps its source in the VIEW, so TLC counts every state after it, and
    // one inside it has a source the interpreter does not track
    let module = |y: &str, view: &str| {
        format!(
            "EXTENDS Integers\nVARIABLES x, y\nInit == y = {y} /\\ x \\in 0..1\n\
             Next == UNCHANGED <<x,y>>\nV == {view}"
        )
    };
    let report = check_module(backend, &module("<<1>>", "y[2]"), "VIEW V", 75, &[]);
    assert_eq!(report["error"]["kind"], "init_evaluation");
    assert_eq!(counts(&report), (0, 2, 1), "{backend}");
    let report = check_module(
        backend,
        &module("[a |-> <<1>>]", "y.a[2]"),
        "VIEW V",
        1,
        &[],
    );
    assert_eq!(report["error"]["reason"], "unsupported", "{backend}");
    assert!(report["stats"].is_null(), "{backend}: {report}");
}

/// TLC's random depth-first order picks the state that stands for a merged class, which can
/// hide the violation behind another one
fn depth_first_merges(backend: &str) {
    let merged_step = r#"Init == x = 0 /\ y = 0
Next == \/ x = 0 /\ x' = 1 /\ y' \in 0..3
        \/ x = 1 /\ x' = (IF y = 0 THEN 2 ELSE 9) /\ y' = y
I == x # 9"#;
    let merged_init = r#"Init == x = 0 /\ y \in 0..1
Next == x = 0 /\ x' = (IF y = 0 THEN 2 ELSE 9) /\ y' = y
I == x # 9"#;
    let config = "INVARIANT I\nCHECK_DEADLOCK FALSE";
    for storage in [&[][..], &["--fp128"], &["--no-dense-bitmap"]] {
        let extra = [&["--dfid", "8"], storage].concat();
        for body in [merged_step, merged_init] {
            let report = check_with(backend, &format!("{body}\nV == x"), config, 1, &extra);
            assert_eq!(report["result"], "stopped");
            assert_eq!(report["error"]["reason"], "unsupported");
            assert!(report["stats"].is_null() && report["violation"].is_null());
            assert!(report["trace"].is_null());
        }
        let body = merged_step.replace("ELSE 9", "ELSE 3");
        let report = check_with(backend, &format!("{body}\nV == <<x,y>>"), config, 0, &extra);
        assert_eq!(report["stats"]["distinct"], 9, "{backend}: {report}");
        assert_eq!(report["stats"]["dfid"]["complete"], true);
    }
}

macro_rules! backend_tests {
    ($module:ident, $backend:expr, $($case:ident),+) => {
        mod $module {
            $(
                #[test]
                fn $case() {
                    for backend in crate::harness::active_backends(&[$backend]) {
                        super::$case(backend);
                    }
                }
            )+
        }
    };
}
backend_tests!(
    auto_cold,
    super::AUTO_COLD,
    representatives,
    compound,
    handles,
    successor,
    initial,
    fault_order,
    repeats_before_a_failure,
    function_faults,
    depth_first_merges
);
backend_tests!(
    interp,
    "interp",
    representatives,
    compound,
    handles,
    successor,
    initial,
    fault_order,
    repeats_before_a_failure,
    function_faults,
    depth_first_merges
);
backend_tests!(
    jit,
    "jit",
    representatives,
    compound,
    handles,
    successor,
    initial,
    fault_order,
    repeats_before_a_failure,
    function_faults,
    depth_first_merges
);
backend_tests!(
    cases_on_rustc,
    "rustc",
    representatives,
    compound,
    handles,
    successor,
    initial,
    fault_order,
    repeats_before_a_failure,
    function_faults,
    depth_first_merges
);

#[test]
fn a_projection_cannot_repeat_effects() {
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for expr in ["Print(x,x)", "PrintT(x)", "TLCSet(1,x)"] {
            let report = check(
                backend,
                &format!("Init == x = 0 /\\ y = 9\nNext == UNCHANGED <<x,y>>\nV == {expr}"),
                "",
                1,
            );
            assert_eq!(report["result"], "stopped");
            assert_eq!(report["error"]["reason"], "unsupported");
            assert!(report["stats"].is_null() && report["trace"].is_null());
            assert_eq!(report["prints"], json!([]));
        }
    }
}

#[test]
fn ambiguous_handle_equality_has_no_compiled_verdict() {
    for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        let report = check_initially(
            backend,
            r#"Init == (x = 0 \/ x = TRUE) /\ y = 0
Next == UNCHANGED x /\ y' = 1
V == x = 0"#,
            "",
            75,
        );
        assert_eq!(report["error"]["kind"], "init_evaluation");
        assert_eq!(counts(&report), (1, 2, 1));
    }
}

#[test]
fn a_stored_filter_answers_where_tlc_has_listed_it_or_the_candidate_is_known() {
    for view in ["<<x,y>>", "x"] {
        // TLC passes with the pair and exits 76 with x alone, where the interpreter stops
        let (model_value, interpreted) = if view == "x" { (76, 1) } else { (0, 0) };
        for (test, tlc_exit, interpreted, compiled) in [
            (r"{1} \in y", 0, 0, Answers),
            (r"m \notin y", model_value, interpreted, Declines),
        ] {
            answers_as_tlc_or_stops(
                &format!(
                    r"EXTENDS Integers
CONSTANT m
VARIABLES x, y
Init == x = 0 /\ y = {{i \in SUBSET {{1}} : TRUE}}
Next == x = 0 /\ x' = 1 /\ y' = y
Inv == IF x = 0 THEN TRUE ELSE {test}
V == {view}"
                ),
                "INVARIANT Inv\nCHECK_DEADLOCK FALSE\nVIEW V\nCONSTANT m = m",
                tlc_exit,
                interpreted,
                compiled,
            );
        }
    }
}

#[test]
fn stored_powersets_keep_their_membership_errors() {
    let power = "SUBSET {1}";
    let filter = r"{s \in SUBSET {1} : s # {}}";
    let union = r"(SUBSET {1}) \cup {{2}}";
    let member = r"m \notin y";
    for (set, view, test, tlc_exit, compiled) in [
        (power, "x", member, 76, Answers),
        (power, "<<x,y>>", member, 76, Answers),
        (power, "", member, 76, Answers),
        (union, "x", member, 76, Answers),
        (union, "", member, 76, Answers),
        (power, "", r#"{"a", 2} \notin y"#, 76, Answers),
        (power, "x", r"~({m} \subseteq y)", 76, Answers),
        ("{{}, {1}}", "x", member, 0, Answers),
        (filter, "<<x,y>>", member, 0, Declines),
        (filter, "x", member, 76, Declines),
    ] {
        let mut module = format!(
            r"EXTENDS Integers
CONSTANT m
VARIABLES x, y
Init == x = 0 /\ y = {set}
Next == x = 0 /\ x' = 1 /\ y' = y
Inv == IF x = 0 THEN TRUE ELSE {test}"
        );
        let mut cfg = "INVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m".to_owned();
        if !view.is_empty() {
            module.push_str(&format!("\nV == {view}"));
            cfg.push_str("\nVIEW V");
        }
        // the interpreter stops on a stored filter whose answer turns on whether TLC has listed it
        let interpreted = if set == filter && view == "x" {
            1
        } else {
            tlc_exit
        };
        answers_as_tlc_or_stops(&module, &cfg, tlc_exit, interpreted, compiled);
    }
}

/// Runs `module` on every backend, and on each compiled one in every storage mode where `stored`
/// is set, requiring TLC's pass with TLC's distinct and generated counts
fn passes_with_tlc_counts(module: &str, config: &str, tlc: (u64, u64), stored: bool) {
    let config = format!("INVARIANT Inv\nCHECK_DEADLOCK FALSE\n{config}");
    for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        let dir = tempfile::tempdir().unwrap();
        let spill = dir.path().join("spill");
        let modes = [
            &[][..],
            &["--compact", "1024"],
            &["--spill", spill.to_str().unwrap(), "--spill-ram", "0"],
        ];
        // compact and spill require a compiled search
        let used = if stored && backend != "interp" { 3 } else { 1 };
        for extra in &modes[..used] {
            let report = check_module(backend, module, &config, 0, extra);
            let (distinct, generated, _) = counts(&report);
            assert_eq!(
                (distinct, generated),
                tlc,
                "{backend} {extra:?}: {module}: {report}"
            );
        }
    }
}

/// Type checks against powersets inside other lazy sets, whose candidates are sets of the
/// base's own kind. The counts are TLC 2026.11.28's
#[test]
fn powerset_type_checks_compile_in_every_storage_mode() {
    let two = "CONSTANT Node = {1, 2}";
    let models = "CONSTANT Node = {n1, n2}";
    let grows = r"Next == \E n \in Node : s' = s \cup {n}";
    let quorum = r"Quorum == {Q \in SUBSET Node : 2 * Cardinality(Q) > 2}";
    let cases = [
        (
            two,
            r"VARIABLE s
Init == s = <<>>
Next == \E n \in Node : Len(s) < 2 /\ s' = Append(s, {n})
Inv == s \in Seq(SUBSET Node)"
                .to_owned(),
            (7, 7),
            true,
        ),
        (
            two,
            r"VARIABLE p
Init == p = <<1, {}>>
Next == \E n \in Node : p' = <<n, p[2] \cup {n}>>
Inv == p \in Node \X SUBSET Node"
                .to_owned(),
            (5, 11),
            true,
        ),
        (
            two,
            r"VARIABLE f
Init == f = [i \in Node |-> [j \in Node |-> {}]]
Next == \E i, j \in Node : f' = [f EXCEPT ![i][j] = {j}]
Inv == f \in [Node -> [Node -> SUBSET Node]]"
                .to_owned(),
            (16, 65),
            true,
        ),
        (
            two,
            format!(
                "VARIABLE s\nInit == s = {{}}\n{grows}\nInv == s \\in (SUBSET Node) \\cup {{{{7}}}}"
            ),
            (4, 9),
            true,
        ),
        (
            two,
            format!(
                "VARIABLE s\n{quorum}\nInit == s \\in {{{{}}, {{1}}}}\n{grows}\nInv == (s \\in Quorum) = (s = Node)"
            ),
            (4, 10),
            true,
        ),
        (
            "CONSTANT Node = {1, 2, 3}",
            format!(
                "VARIABLE s\nInit == s = {{}}\n{grows}\nInv == (s \\in {{Q \\in SUBSET Node : 2 * Cardinality(Q) > 3}}) = (Cardinality(s) > 1)"
            ),
            (8, 25),
            false,
        ),
        (
            two,
            r"VARIABLES x, p
Init == x = 0 /\ p \in Node \X SUBSET Node
Next == x = 0 /\ x' = 1 /\ p' = <<1, p[2]>>
Inv == (p[1] \in p[2]) = ({p[1]} \subseteq p[2])"
                .to_owned(),
            (12, 16),
            false,
        ),
        // untyped model values as the base, the usual way to write a set of nodes
        (
            models,
            r"VARIABLE p
Init == p \in {<<n, {}>> : n \in Node}
Next == \E n \in Node : p' = <<n, {n}>>
Inv == p \in Node \X SUBSET Node"
                .to_owned(),
            (4, 10),
            true,
        ),
        (
            models,
            format!(
                "VARIABLE s\n{quorum}\nInit == s = {{}}\n{grows}\nInv == (s \\in Quorum) = (s = Node)"
            ),
            (4, 9),
            true,
        ),
    ];
    for (config, body, tlc, stored) in cases {
        let module = format!("EXTENDS Integers, Sequences, FiniteSets\nCONSTANT Node\n{body}");
        passes_with_tlc_counts(&module, config, tlc, stored);
    }
}

/// Each candidate meets a powerset TLC keeps lazily. A compiled backend declines a stored filter
/// whose listing does not show the kinds of the members it drops, and the interpreter stops where
/// TLC's answer turns on whether it has listed a stored filter. The exits are TLC 2026.11.28's
#[test]
fn powerset_candidates_answer_as_tlc_or_stop() {
    let power = "SUBSET {1}";
    let nested = "SUBSET (SUBSET {1})";
    let pairs = r"{1, 2} \X SUBSET {1, 2}";
    let kept_empty = r"{Q \in SUBSET {1, 2} : Q = {}}";
    let hidden_base = r#"{Q \in SUBSET {"a"} : Q = {}} \cup SUBSET {1}"#;
    let unlisted = [
        (kept_empty, r#"{"a"} \notin y"#),
        (hidden_base, r"{1} \in y"),
    ];
    for (set, test, tlc_exit, compiled) in [
        (power, r"{m} \notin y", 0, Answers),
        (power, r"{m} \notin SUBSET y", 76, Answers),
        (power, r"[i \in y |-> TRUE][{1}]", 0, Answers),
        (power, r"[i \in y |-> TRUE][m]", 76, Answers),
        (nested, r"{m} \notin y", 76, Answers),
        (nested, r"{{m}} \notin y", 0, Answers),
        (pairs, r"<<1, {1}>> \in y", 0, Answers),
        (pairs, r"<<1, m>> \notin y", 76, Answers),
        (pairs, r#"<<1, {"a", 2}>> \notin y"#, 76, Answers),
        (kept_empty, r"{m} \notin y", 0, Declines),
        (kept_empty, r#"{"a"} \notin y"#, 76, Declines),
        // a filter written in the test is never listed first either
        (
            "{}",
            r#"{"a"} \notin {Q \in SUBSET {1, 2} : Q = {}}"#,
            76,
            Answers,
        ),
        (r"(SUBSET {1}) \X {}", r"<<m, 1>> \notin y", 76, Answers),
        (hidden_base, r"{1} \in y", 76, Declines),
        (r"UNION {SUBSET {1}, {{2}}}", r"{1} \in y", 0, Answers),
        (r"UNION {SUBSET {1}, {{2}}}", r"m \notin y", 76, Answers),
    ] {
        let module = format!(
            r"EXTENDS Integers
CONSTANT m
VARIABLES x, y
Init == x = 0 /\ y = {set}
Next == x = 0 /\ x' = 1 /\ y' = y
Inv == IF x = 0 THEN TRUE ELSE {test}
V == x"
        );
        let cfg = "INVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\nVIEW V";
        let interpreted = if unlisted.contains(&(set, test)) {
            1
        } else {
            tlc_exit
        };
        answers_as_tlc_or_stops(&module, cfg, tlc_exit, interpreted, compiled);
    }
}

/// TLC tests membership in a set it keeps lazily through the sets it was built from, which the
/// listed members may hide: a filter, `\cap` or `\` drops some, and an empty factor drops them
/// all. Comparing the candidate with a hidden member can be TLC's error. A compiled backend
/// raises it for a set with an empty factor and declines a stored filter, `\cap` or `\` whose
/// listing does not show the kinds of what it drops. The exits and counts are TLC 2026.11.28's
#[test]
fn sets_hiding_members_answer_as_tlc_or_stop() {
    let every = ["x"].as_slice();
    let both = ["x", ""].as_slice();
    let listed = ["x", "<<x, y>>"].as_slice();
    let unviewed = [""].as_slice();
    let kept_model = r#"{p \in {m, "a"} \X {1} : p[1] = m}"#;
    let kept_none = r"{p \in {1} \X {1} : p[1] = 2}";
    let kept_function = r#"{f \in [{1} -> {m, "a"}] : f[1] = m}"#;
    let no_edges = r"{e \in {1, 2} \X {1, 2} : FALSE}";
    // listings that show a set with no members, or members of one kind out of several
    let kept_empty = r"{Q \in SUBSET {1, 2} : Q = {}}";
    let kinds = r#"({1} \X {1}) \cup ({2} \X {"a"})"#;
    let kept_kind = format!("{{p \\in {kinds} : p[1] = 1}}");
    let kept_united = r#"{p \in UNION {{1} \X {1}, {2} \X {"a"}} : p[1] = 1}"#;
    let without_kind = format!("({kinds}) \\ {{<<2, \"a\">>}}");
    let common_kind = format!("({kinds}) \\cap ({{1}} \\X {{1, 2}})");
    let (kept_kind, without_kind, common_kind) = (
        kept_kind.as_str(),
        without_kind.as_str(),
        common_kind.as_str(),
    );
    // the interpreter stops on a stored filter whose answer turns on whether TLC has listed it
    let stops = 1;
    for (set, test, views, tlc_exit, interpreted, compiled) in [
        (kept_model, r"<<1, 1>> \notin y", every, 76, stops, Declines),
        (
            kept_model,
            r"~({<<1, 1>>} \subseteq y)",
            every,
            76,
            stops,
            Declines,
        ),
        (
            kept_none,
            r#"<<"a", 1>> \notin y"#,
            every,
            76,
            stops,
            Declines,
        ),
        (
            kept_none,
            r#"~(<<"a", 1>> \in y)"#,
            every,
            76,
            stops,
            Declines,
        ),
        (
            kept_none,
            r#"{<<"a", 1>>} \cap y = {}"#,
            every,
            76,
            stops,
            Declines,
        ),
        (
            kept_none,
            r#"{<<"a", 1>>} \ y # {}"#,
            every,
            76,
            stops,
            Declines,
        ),
        (
            kept_model,
            r"[i \in y |-> TRUE][<<m, 1>>] /\ [i \in y |-> TRUE][<<1, 1>>]",
            every,
            76,
            stops,
            Declines,
        ),
        (
            r"{f \in [{1} -> {1}] : f[1] = 2}",
            r#"<<"a">> \notin y"#,
            every,
            76,
            stops,
            Declines,
        ),
        (kept_function, r"<<1>> \notin y", every, 76, stops, Declines),
        (
            r#"{r \in [a : {m, "a"}] : r.a = m}"#,
            r"[a |-> 1] \notin y",
            every,
            76,
            stops,
            Declines,
        ),
        (
            r"{r \in [a : {1}] : r.a = 2}",
            r#"[a |-> "a"] \notin y"#,
            every,
            76,
            stops,
            Declines,
        ),
        (
            r#"({m, "a"} \X {1}) \cap ({m} \X {1})"#,
            r"<<1, 1>> \notin y",
            every,
            76,
            76,
            Declines,
        ),
        (
            r#"({m, "a"} \X {1}) \ {<<"a", 1>>}"#,
            r"<<1, 1>> \notin y",
            both,
            76,
            76,
            Declines,
        ),
        (
            kept_empty,
            r#"{{"a"}} \cap y = {}"#,
            every,
            76,
            stops,
            Declines,
        ),
        (
            kept_empty,
            r#"~({{"a"}} \subseteq y)"#,
            every,
            76,
            stops,
            Declines,
        ),
        (
            r"{Q \in SUBSET {1, 2} : Q = {}} \cup {{}}",
            r#"{"a"} \notin y"#,
            every,
            76,
            stops,
            Declines,
        ),
        (
            r"(SUBSET {1, 2}) \ {{1}, {2}, {1, 2}}",
            r#"{"a"} \notin y"#,
            every,
            76,
            76,
            Declines,
        ),
        (
            r"{p \in {1, 2} \X SUBSET {1} : p[2] = {}}",
            r#"<<1, {"a"}>> \notin y"#,
            every,
            76,
            stops,
            Declines,
        ),
        (
            r"{f \in [{1} -> SUBSET {1}] : f[1] = {}}",
            r#"<<{"a"}>> \notin y"#,
            every,
            76,
            stops,
            Declines,
        ),
        (kept_kind, r"<<2, 1>> \notin y", every, 76, stops, Declines),
        (
            kept_united,
            r"<<2, 1>> \notin y",
            every,
            76,
            stops,
            Declines,
        ),
        (without_kind, r"<<2, 1>> \notin y", every, 76, 76, Declines),
        (common_kind, r"<<2, 1>> \notin y", every, 76, 76, Declines),
        (
            r"{1} \X {}",
            r#"<<"a", 1>> \notin y"#,
            both,
            76,
            76,
            Answers,
        ),
        (
            r"[{1} -> {}]",
            r"[a |-> 1] \notin y",
            every,
            76,
            76,
            Answers,
        ),
        (
            r"[a : {1}, b : {}]",
            r#"[a |-> "a", b |-> 1] \notin y"#,
            every,
            76,
            76,
            Answers,
        ),
        (
            r"({1} \X {2}) \cup ({3} \X {})",
            r#"<<"a", 1>> \notin y"#,
            every,
            76,
            76,
            Answers,
        ),
        (kept_model, r"<<m, 1>> \in y", listed, 0, 0, Declines),
        (kept_function, r"<<m>> \in y", listed, 0, 0, Declines),
        (
            r"{p \in {1} \X {2} : p[1] = 1}",
            r"<<1, 2>> \in y",
            listed,
            0,
            0,
            Answers,
        ),
        (
            r"{i \in SUBSET {1} : TRUE}",
            r"{1} \in y",
            listed,
            0,
            0,
            Answers,
        ),
        // the sets behind an empty listing hold pairs of the candidate's own sort, which only
        // the run without a VIEW, having listed the set, does not ask
        (no_edges, r"<<1, 2>> \notin y", listed, 0, 0, Declines),
        (no_edges, r"<<1, 2>> \notin y", unviewed, 0, 0, Answers),
        (r"{1, 2} \X {}", r"<<1, 2>> \notin y", both, 0, 0, Answers),
        (
            r"({1} \X {2}) \cup ({3} \X {})",
            r"<<3, 2>> \notin y",
            every,
            0,
            0,
            Answers,
        ),
        // a set written at the test is tested part by part, which reaches what it does not list
        (
            r"{1}",
            r#"<<"a", 1>> \notin (y \X {})"#,
            both,
            76,
            76,
            Answers,
        ),
        (
            r"{1}",
            r#"<<1, "a">> \notin (y \X {})"#,
            both,
            0,
            0,
            Answers,
        ),
        (
            r"{1}",
            r#"<<2, "a">> \notin {p \in {1} \X {1} : p[1] = 2}"#,
            both,
            0,
            0,
            Answers,
        ),
        // a definition holds the set it names, listing and all
        (
            r"{1}",
            r#"LET S == {1} \X {} IN <<"a", 1>> \notin S"#,
            both,
            76,
            76,
            Answers,
        ),
    ] {
        for view in views {
            let mut module = format!(
                r"EXTENDS Integers
CONSTANT m
VARIABLES x, y
Init == x = 0 /\ y = {set}
Next == x = 0 /\ x' = 1 /\ y' = y
Inv == IF x = 0 THEN TRUE ELSE {test}"
            );
            let mut cfg = "INVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m".to_owned();
            if !view.is_empty() {
                module.push_str(&format!("\nV == {view}"));
                cfg.push_str("\nVIEW V");
            }
            answers_as_tlc_or_stops(&module, &cfg, tlc_exit, interpreted, compiled);
        }
    }
}

/// A variable's steps may hide members of different sorts, which TLC compares a candidate with
/// only while the filter is unlisted. The interpreter answers wherever TLC does, and a compiled
/// backend answers from a stored filter only once a fingerprint has listed it. The exits are TLC
/// 2026.11.28's, every one with its two states generated and distinct
#[test]
fn steps_hiding_joinable_members_answer_as_tlc_or_stop() {
    let ints = r"{1} \X {1}";
    let empty = r"{1} \X {}";
    let model = r"{1} \X {m}";
    let triple = r"{1} \X {1} \X {1}";
    let strings = r#"{"a"} \X {1}"#;
    let pair = r"<<1, 1>> \notin y";
    let string = r#"<<"a", 1>> \notin y"#;
    for (first, second, test, view, tlc_exit) in [
        (empty, ints, pair, false, 0),
        (ints, empty, pair, false, 0),
        (model, ints, pair, false, 0),
        (ints, model, pair, false, 0),
        (triple, ints, pair, false, 0),
        (ints, triple, pair, false, 0),
        // fingerprinting lists the filter, so TLC answers from the listing alone
        (ints, strings, pair, false, 0),
        (strings, ints, pair, false, 0),
        (empty, ints, string, false, 0),
        (ints, empty, string, false, 0),
        // a VIEW that leaves the filter unlisted has TLC compare with the hidden members
        (empty, ints, string, true, 76),
        (ints, empty, string, true, 76),
        (model, ints, string, true, 76),
        (ints, strings, pair, true, 76),
    ] {
        let guard = if view { "IF x = 0 THEN TRUE ELSE " } else { "" };
        let module = format!(
            r"EXTENDS Integers
CONSTANT m
VARIABLES x, y
Init == x = 0 /\ y = {{p \in {first} : FALSE}}
Next == x = 0 /\ x' = 1 /\ y' = {{p \in {second} : FALSE}}
Inv == {guard}{test}
V == x"
        );
        let compiled = if view { Declines } else { Answers };
        let view = if view { "\nVIEW V" } else { "" };
        let cfg = format!("INVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m{view}");
        // the interpreter stops on a stored filter whose answer turns on whether TLC has listed it
        let interpreted = if tlc_exit == 0 { 0 } else { 1 };
        answers_as_tlc_or_stops(&module, &cfg, tlc_exit, interpreted, compiled);
    }
}
