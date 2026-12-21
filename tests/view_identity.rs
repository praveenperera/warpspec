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
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("Projected.tla");
    fs::write(&spec, format!(
        "---- MODULE Projected ----\nEXTENDS Integers, Sequences, TLC\nVARIABLES x, y\n{body}\n====\n"
    )).unwrap();
    fs::write(
        spec.with_extension("cfg"),
        format!("INIT Init\nNEXT Next\nVIEW V\n{config}\n"),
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
    assert_eq!(out.status.code(), Some(exit), "{backend}: {body}: {report}");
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
    fault_order
);
backend_tests!(
    interp,
    "interp",
    representatives,
    compound,
    handles,
    successor,
    initial,
    fault_order
);
backend_tests!(
    jit,
    "jit",
    representatives,
    compound,
    handles,
    successor,
    initial,
    fault_order
);
backend_tests!(
    rustc,
    "rustc",
    representatives,
    compound,
    handles,
    successor,
    initial,
    fault_order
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
