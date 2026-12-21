//! A VIEW changes admission, not the concrete states checked or shown in a trace

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run};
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
    if backend != AUTO_COLD && exit != 1 {
        assert_eq!(report["cpu_backend"], backend, "{report}");
    }
    report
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
fn compact_and_spill_keep_the_same_representatives() {
    for backend in ["jit", "rustc"] {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("spill");
        representative_rows(backend, &["--compact", "1024"]);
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
    assert_eq!(report["stats"]["queue"], 1);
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
    let report = check(
        backend,
        r#"Init == x \in 0..2 /\ y = 9
Next == UNCHANGED <<x,y>>
V == IF x = 1 THEN Assert(FALSE, "bad") ELSE x
Keep == x # 0"#,
        "CONSTRAINT Keep",
        75,
    );
    assert_eq!(counts(&report), (0, 2, 1));
    assert_eq!(report["stats"]["queue"], 0);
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
    assert_eq!(report["stats"]["queue"], 0);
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
        assert_eq!(report["stats"]["queue"], 3, "{backend}: {module}");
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
        assert_eq!(report["stats"]["queue"], 0);
        assert_eq!(rows(&report), [&json!({"x":[1]})]);
    }
    // the states after the failing one stay uncounted
    for (init, error) in [
        ("0..1", r"6 \div (x-1)"),
        ("0..3", r"6 \div (x-1)"),
        ("0..3", r#"Assert(x # 1, "one")"#),
        ("0..3", "<<1>>[IF x = 1 THEN 3 ELSE 1]"),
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
        assert_eq!(report["stats"]["queue"], 1);
        assert!(report["trace"].is_null());
    }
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
            $(#[test] fn $case() { super::$case($backend); })+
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
    rustc,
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
    for backend in ["jit", "rustc"] {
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
    for backend in ["jit", "rustc"] {
        let report = check(
            backend,
            r#"Init == (x = 0 \/ x = TRUE) /\ y = 0
Next == UNCHANGED x /\ y' = 1
V == x = 0"#,
            "",
            1,
        );
        assert_eq!(report["result"], "stopped");
        assert_eq!(report["error"]["reason"], "unsupported");
        assert!(report["stats"].is_null() && report["trace"].is_null());
    }
}

#[test]
fn a_filter_must_be_in_the_key_to_use_its_listed_membership() {
    let body = r#"CONSTANT m
Init == x = 0 /\ y = {i \in SUBSET {1} : TRUE}
Next == x = 0 /\ x' = 1 /\ y' = y
Inv == IF x = 0 THEN TRUE ELSE m \notin y
Pair(a,b) == <<a,b>>"#;
    let cfg = "INVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m";
    for backend in ["jit", "rustc"] {
        let report = check(backend, &format!("{body}\nV == Pair(x,y)"), cfg, 0);
        assert_eq!(counts(&report), (2, 2, 2));
        // TLC raises on the unlisted filter instead of reporting a pass
        let report = check(backend, &format!("{body}\nV == x"), cfg, 1);
        assert_eq!(report["result"], "stopped");
        assert_eq!(report["error"]["reason"], "unsupported");
        assert!(report["stats"].is_null() && report["trace"].is_null());
    }
}

#[test]
fn stored_powersets_keep_their_membership_errors() {
    let power = "SUBSET {1}";
    let union = r"(SUBSET {1}) \cup {{2}}";
    let member = r"m \notin y";
    for (set, view, test, tlc_exit) in [
        (power, "x", member, 76),
        (power, "<<x,y>>", member, 76),
        (power, "", member, 76),
        (union, "x", member, 76),
        (union, "", member, 76),
        (power, "", r#"{"a", 2} \notin y"#, 76),
        (power, "x", r"~({m} \subseteq y)", 76),
        ("{{}, {1}}", "x", member, 0),
        (r"{s \in SUBSET {1} : s # {}}", "<<x,y>>", member, 0),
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
        for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
            let dir = tempfile::tempdir().unwrap();
            let spill = dir.path().join("spill");
            for extra in [
                &[][..],
                &["--compact", "1024"],
                &["--spill", spill.to_str().unwrap(), "--spill-ram", "0"],
            ] {
                // compact and spill require a compiled search, including under auto
                let exit = match backend {
                    "interp" if !extra.is_empty() => 1,
                    "interp" => tlc_exit,
                    AUTO_COLD if extra.is_empty() => tlc_exit,
                    _ if tlc_exit == 76 => 1,
                    _ => 0,
                };
                let report = check_module(backend, &module, &cfg, exit, extra);
                if exit == 1 {
                    assert_eq!(report["result"], "stopped");
                    assert_eq!(report["error"]["reason"], "unsupported");
                    assert!(report["stats"].is_null() && report["trace"].is_null());
                } else {
                    assert_eq!(counts(&report), (2, 2, 2), "{report}");
                }
            }
        }
    }
}
