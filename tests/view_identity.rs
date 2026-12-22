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
fn compiled_filter_membership_requires_a_proven_candidate_in_either_view() {
    for view in ["<<x,y>>", "x"] {
        let module = format!(
            r"EXTENDS Integers
CONSTANT m
VARIABLES x, y
Init == x = 0 /\ y = {{i \in SUBSET {{1}} : TRUE}}
Next == x = 0 /\ x' = 1 /\ y' = y
V == {view}"
        );
        let cfg = "VIEW V\nCONSTANT m = m";
        let valid = format!(
            r"{module}
Inv == IF x = 0 THEN TRUE ELSE {{1}} \in y"
        );
        passes_with_tlc_counts(&valid, cfg, (2, 2), true);

        let invalid = format!(
            r"{module}
Inv == IF x = 0 THEN TRUE ELSE m \notin y"
        );
        let cfg = format!("INVARIANT Inv\nCHECK_DEADLOCK FALSE\n{cfg}");
        for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
            // TLC passes with the pair and exits 76 with x alone, where the interpreter stops
            let exit = match backend {
                AUTO_COLD | "interp" if view == "<<x,y>>" => 0,
                _ => 1,
            };
            let report = check_module(backend, &invalid, &cfg, exit, &[]);
            if exit == 1 {
                assert_eq!(report["result"], "stopped");
                assert_eq!(report["error"]["reason"], "unsupported");
                assert!(report["stats"].is_null() && report["trace"].is_null());
            } else {
                assert_eq!(counts(&report), (2, 2, 2));
            }
        }
    }
}

#[test]
fn stored_powersets_keep_their_membership_errors() {
    let power = "SUBSET {1}";
    let filter = r"{s \in SUBSET {1} : s # {}}";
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
        (filter, "<<x,y>>", member, 0),
        (filter, "x", member, 76),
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
                    _ if set == filter && view == "x" => 1,
                    "interp" if !extra.is_empty() => 1,
                    "interp" => tlc_exit,
                    AUTO_COLD if extra.is_empty() => tlc_exit,
                    _ if set == filter || tlc_exit == 76 => 1,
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

/// Runs `module` on every backend, and on each compiled one in every storage mode where `stored`
/// is set, requiring TLC's pass with TLC's distinct and generated counts
fn passes_with_tlc_counts(module: &str, config: &str, tlc: (u64, u64), stored: bool) {
    let config = format!("INVARIANT Inv\nCHECK_DEADLOCK FALSE\n{config}");
    for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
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

/// Each candidate meets a powerset TLC keeps lazily. Where TLC's rule may raise or differ from
/// a comparison with the listed members, only the interpreter answers, and it stops too where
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
    for (set, test, tlc_exit) in [
        (power, r"{m} \notin y", 0),
        (power, r"{m} \notin SUBSET y", 76),
        (power, r"[i \in y |-> TRUE][{1}]", 0),
        (power, r"[i \in y |-> TRUE][m]", 76),
        (nested, r"{m} \notin y", 76),
        (nested, r"{{m}} \notin y", 0),
        (pairs, r"<<1, {1}>> \in y", 0),
        (pairs, r"<<1, m>> \notin y", 76),
        (pairs, r#"<<1, {"a", 2}>> \notin y"#, 76),
        (kept_empty, r"{m} \notin y", 0),
        (kept_empty, r#"{"a"} \notin y"#, 76),
        // a filter written in the test is never listed first either
        ("{}", r#"{"a"} \notin {Q \in SUBSET {1, 2} : Q = {}}"#, 76),
        (r"(SUBSET {1}) \X {}", r"<<m, 1>> \notin y", 76),
        (hidden_base, r"{1} \in y", 76),
        (r"UNION {SUBSET {1}, {{2}}}", r"{1} \in y", 0),
        (r"UNION {SUBSET {1}, {{2}}}", r"m \notin y", 76),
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
        for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
            let exit = match backend {
                "jit" | "rustc" if tlc_exit == 76 => 1,
                _ if unlisted.contains(&(set, test)) => 1,
                _ => tlc_exit,
            };
            let report = check_module(backend, &module, cfg, exit, &[]);
            if exit == 1 {
                assert_eq!(report["result"], "stopped");
                assert_eq!(report["error"]["reason"], "unsupported");
                assert!(report["stats"].is_null() && report["trace"].is_null());
            } else {
                assert_eq!(
                    counts(&report),
                    (2, 2, 2),
                    "{backend}: {set}, {test}: {report}"
                );
            }
        }
    }
}

/// TLC tests membership in a set it keeps lazily through the sets it was built from, which the
/// listed members may hide: a filter, `\cap` or `\` drops some, and an empty factor drops them
/// all. Where comparing the candidate with a hidden member is TLC's error, no compiled backend
/// answers in any storage mode, and where its sort proves it comparable with all of them,
/// every one does. The exits and counts are TLC 2026.11.28's
#[test]
fn sets_hiding_members_answer_as_tlc_or_stop() {
    let every = ["x"].as_slice();
    let both = ["x", ""].as_slice();
    let listed = ["x", "<<x, y>>"].as_slice();
    let all = ["x", "<<x, y>>", ""].as_slice();
    let kept_model = r#"{p \in {m, "a"} \X {1} : p[1] = m}"#;
    let kept_none = r"{p \in {1} \X {1} : p[1] = 2}";
    let kept_function = r#"{f \in [{1} -> {m, "a"}] : f[1] = m}"#;
    let no_edges = r"{e \in {1, 2} \X {1, 2} : FALSE}";
    // the interpreter stops on a stored filter whose answer turns on whether TLC has listed it
    let stops = 1;
    for (set, test, views, tlc_exit, interp_exit) in [
        (kept_model, r"<<1, 1>> \notin y", every, 76, stops),
        (kept_model, r"~({<<1, 1>>} \subseteq y)", every, 76, stops),
        (kept_none, r#"<<"a", 1>> \notin y"#, every, 76, stops),
        (kept_none, r#"~(<<"a", 1>> \in y)"#, every, 76, stops),
        (kept_none, r#"{<<"a", 1>>} \cap y = {}"#, every, 76, stops),
        (kept_none, r#"{<<"a", 1>>} \ y # {}"#, every, 76, stops),
        (
            kept_model,
            r"[i \in y |-> TRUE][<<m, 1>>] /\ [i \in y |-> TRUE][<<1, 1>>]",
            every,
            76,
            stops,
        ),
        (
            r"{f \in [{1} -> {1}] : f[1] = 2}",
            r#"<<"a">> \notin y"#,
            every,
            76,
            stops,
        ),
        (kept_function, r"<<1>> \notin y", every, 76, stops),
        (
            r#"{r \in [a : {m, "a"}] : r.a = m}"#,
            r"[a |-> 1] \notin y",
            every,
            76,
            stops,
        ),
        (
            r"{r \in [a : {1}] : r.a = 2}",
            r#"[a |-> "a"] \notin y"#,
            every,
            76,
            stops,
        ),
        (
            r#"({m, "a"} \X {1}) \cap ({m} \X {1})"#,
            r"<<1, 1>> \notin y",
            every,
            76,
            76,
        ),
        (
            r#"({m, "a"} \X {1}) \ {<<"a", 1>>}"#,
            r"<<1, 1>> \notin y",
            both,
            76,
            76,
        ),
        (r"{1} \X {}", r#"<<"a", 1>> \notin y"#, both, 76, 76),
        (r"[{1} -> {}]", r"[a |-> 1] \notin y", every, 76, 76),
        (
            r"[a : {1}, b : {}]",
            r#"[a |-> "a", b |-> 1] \notin y"#,
            every,
            76,
            76,
        ),
        (
            r"({1} \X {2}) \cup ({3} \X {})",
            r#"<<"a", 1>> \notin y"#,
            every,
            76,
            76,
        ),
        (kept_model, r"<<m, 1>> \in y", listed, 0, 0),
        (kept_function, r"<<m>> \in y", listed, 0, 0),
        (
            r"{p \in {1} \X {2} : p[1] = 1}",
            r"<<1, 2>> \in y",
            listed,
            0,
            0,
        ),
        (r"{i \in SUBSET {1} : TRUE}", r"{1} \in y", listed, 0, 0),
        // the sets behind an empty listing hold pairs of the candidate's own sort
        (no_edges, r"<<1, 2>> \notin y", all, 0, 0),
        (r"{1, 2} \X {}", r"<<1, 2>> \notin y", both, 0, 0),
        (
            r"({1} \X {2}) \cup ({3} \X {})",
            r"<<3, 2>> \notin y",
            every,
            0,
            0,
        ),
        // a set written at the test is tested part by part, which reaches what it does not list
        (r"{1}", r#"<<"a", 1>> \notin (y \X {})"#, both, 76, 76),
        (r"{1}", r#"<<1, "a">> \notin (y \X {})"#, both, 0, 0),
        (
            r"{1}",
            r#"<<2, "a">> \notin {p \in {1} \X {1} : p[1] = 2}"#,
            both,
            0,
            0,
        ),
        // a definition holds the set it names, listing and all
        (
            r"{1}",
            r#"LET S == {1} \X {} IN <<"a", 1>> \notin S"#,
            both,
            76,
            76,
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
            // each backend builds its own model, so they run side by side
            std::thread::scope(|scope| {
                for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
                    let (module, cfg) = (&module, &cfg);
                    scope.spawn(move || {
                        let dir = tempfile::tempdir().unwrap();
                        let spill = dir.path().join("spill");
                        let modes = [
                            &[][..],
                            &["--compact", "1024"],
                            &["--spill", spill.to_str().unwrap(), "--spill-ram", "0"],
                        ];
                        // compact and spill require a compiled search, including under auto
                        let used = if backend == "interp" { 1 } else { 3 };
                        for extra in &modes[..used] {
                            let exit = match (tlc_exit, backend, extra.is_empty()) {
                                (0, _, _) => 0,
                                (_, AUTO_COLD | "interp", true) => interp_exit,
                                _ => 1,
                            };
                            let report = check_module(backend, module, cfg, exit, extra);
                            if exit == 1 {
                                assert_eq!(report["result"], "stopped");
                                assert_eq!(report["error"]["reason"], "unsupported");
                                assert!(report["stats"].is_null() && report["trace"].is_null());
                            } else {
                                assert_eq!(
                                    counts(&report),
                                    (2, 2, 2),
                                    "{backend} {extra:?}: {report}"
                                );
                            }
                        }
                    });
                }
            });
        }
    }
}

/// A variable's steps may hide members of different sorts. Where the sorts join, a candidate
/// comparable with all of them has TLC's answer on every backend in every storage mode; where
/// they do not, or the candidate meets a hidden member TLC cannot compare it with, no compiled
/// backend answers. The exits are TLC 2026.11.28's, every one with its two states generated
/// and distinct
#[test]
fn steps_hiding_joinable_members_answer_as_tlc_or_stop() {
    let ints = r"{1} \X {1}";
    let empty = r"{1} \X {}";
    let model = r"{1} \X {m}";
    let triple = r"{1} \X {1} \X {1}";
    let strings = r#"{"a"} \X {1}"#;
    let pair = r"<<1, 1>> \notin y";
    let string = r#"<<"a", 1>> \notin y"#;
    // TLC's exit, then whether the compiled backends answer
    for (first, second, test, view, tlc_exit, compiles) in [
        (empty, ints, pair, false, 0, true),
        (ints, empty, pair, false, 0, true),
        (model, ints, pair, false, 0, true),
        (ints, model, pair, false, 0, true),
        (triple, ints, pair, false, 0, true),
        (ints, triple, pair, false, 0, true),
        // fingerprinting lists the filter, so TLC answers from the listing alone
        (ints, strings, pair, false, 0, false),
        (strings, ints, pair, false, 0, false),
        (empty, ints, string, false, 0, false),
        (ints, empty, string, false, 0, false),
        // a VIEW that leaves the filter unlisted has TLC compare with the hidden members
        (empty, ints, string, true, 76, false),
        (ints, empty, string, true, 76, false),
        (model, ints, string, true, 76, false),
        (ints, strings, pair, true, 76, false),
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
        let view = if view { "\nVIEW V" } else { "" };
        let cfg = format!("INVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m{view}");
        std::thread::scope(|scope| {
            for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
                let (module, cfg) = (&module, &cfg);
                scope.spawn(move || {
                    let dir = tempfile::tempdir().unwrap();
                    let spill = dir.path().join("spill");
                    let modes = [
                        &[][..],
                        &["--compact", "1024"],
                        &["--spill", spill.to_str().unwrap(), "--spill-ram", "0"],
                    ];
                    // compact and spill require a compiled search, including under auto
                    let used = if backend == "interp" { 1 } else { 3 };
                    for extra in &modes[..used] {
                        let exit = match (backend, extra.is_empty()) {
                            _ if compiles => tlc_exit,
                            // the interpreter stops on a stored filter whose answer turns on
                            // whether TLC has listed it
                            (AUTO_COLD | "interp", true) if tlc_exit == 0 => 0,
                            _ => 1,
                        };
                        let report = check_module(backend, module, cfg, exit, extra);
                        if exit == 1 {
                            assert_eq!(report["result"], "stopped");
                            assert_eq!(report["error"]["reason"], "unsupported");
                            assert!(report["stats"].is_null() && report["trace"].is_null());
                        } else {
                            assert_eq!(
                                counts(&report),
                                (2, 2, 2),
                                "{backend} {extra:?}: {module}: {report}"
                            );
                        }
                    }
                });
            }
        });
    }
}
