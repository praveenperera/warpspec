//! Compare startup action boundaries, labels and counts with single-worker TLC

use crate::harness::{AUTO_COLD, counts};
use crate::support::{check, left_to_interpreter, modes, stopped_counts, tlc, write_spec};
use std::path::Path;
use std::process::Command;

const ENGINES: [&str; 4] = [AUTO_COLD, "interp", "jit", "rustc"];
const ORDER: &str = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A(i) == x' = 4
B(i) == x' = i
Step(i,j) == x' = 10*i+j
Empty == \E i \in {} : A(i)
Next == \/ L:: LET Do(i,j) == Step(i,j) IN \E i,j \in {1,2} : Do(i,j)
        \/ A(3)
        \/ A(x)
        \/ Empty
Inv == x # 21 /\ x # 12
====
"#;
const CFG: &str = "INIT Init\nNEXT Next\nCONSTANT A <- B\n";

fn java(d: &Path, args: &[&str], exit: i32, expected: &[&str]) {
    let jar = Path::new(env!("CARGO_MANIFEST_DIR")).join("tools/tla2tools.jar");
    if !jar.is_file() {
        return;
    }
    let out = Command::new("java")
        .current_dir(d)
        .arg("-cp")
        .arg(jar)
        .args(["tlc2.TLC", "-workers", "1", "-fp", "0"])
        .args(args)
        .arg("M")
        .output()
        .unwrap();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.status.code(), Some(exit), "{text}");
    for want in expected {
        assert!(text.contains(want), "{want}: {text}");
    }
}

#[test]
fn order_and_coverage() {
    let scoped = tempfile::tempdir().unwrap();
    let (spec, cfg) = write_spec(
        scoped.path(),
        "M",
        r"---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Spec == LET N == Next IN Init /\ [][N]_x
====
",
        "SPECIFICATION Spec\n",
    );
    java(
        scoped.path(),
        &[],
        0,
        &["3 states generated, 2 distinct states found"],
    );
    for b in [AUTO_COLD, "jit", "rustc"] {
        let (code, v) = check(&spec, &cfg, b, &[]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (2, 3, 2), "{b}: {v}");
    }

    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let (spec, cfg) = write_spec(d, "M", ORDER, CFG);
    java(
        d,
        &["-coverage", "1"],
        0,
        &[
            "37 states generated, 6 distinct states found",
            "<Step line 7, col 1 to line 7, col 9 of module M>: 4:24",
            "<Empty line 8, col 1 to line 8, col 5 of module M>: 0:0",
            "<B line 6, col 1 to line 6, col 4 of module M>: 1:6",
            "<A line 5, col 1 to line 5, col 4 of module M (11 12 11 15)>: 0:6",
        ],
    );
    for b in ENGINES {
        let (code, v) = check(&spec, &cfg, b, &["--coverage".into()]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (6, 37, 2), "{b}: {v}");
        let rows = v["coverage"].as_array().unwrap();
        for (name, distinct, generated) in
            [("Step", 4, 24), ("A", 0, 6), ("B", 1, 6), ("Empty", 0, 0)]
        {
            assert!(
                rows.iter().any(|r| r["action"] == name
                    && r["generated"] == generated
                    && r["distinct"] == distinct),
                "{b} {name}: {v}"
            );
        }
    }
    write_spec(d, "M", ORDER, &format!("{CFG}INVARIANT Inv\n"));
    java(
        d,
        &[],
        12,
        &[
            "State 2: <Step(2,1)",
            "x = 21",
            "3 states generated, 3 distinct states found",
        ],
    );
    for b in ENGINES {
        for extra in modes(d, b)
            .iter()
            .take(if matches!(b, "jit" | "rustc") { 3 } else { 1 })
        {
            let (code, v) = check(&spec, &cfg, b, extra);
            assert_eq!(code, Some(12), "{b} {extra:?}: {v}");
            assert_eq!(v["trace"][1]["action"], "Step", "{b}: {v}");
            assert_eq!(v["trace"][1]["tla"]["x"], "21", "{b}: {v}");
        }
    }
}

#[test]
fn same_name_separate_actions() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let spec = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x' = 1) \/ (x' = 1 \div x)
Inv == x = 0
====
"#;
    write_spec(d, "M", spec, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let want = [
        "State 2: <Next",
        "x = 1",
        "2 states generated, 2 distinct states found",
    ];
    java(d, &[], 12, &want);
    for b in ENGINES {
        let (code, text) = tlc(d, b, &["M"]);
        assert_eq!(code, Some(12), "{b}: {text}");
        for s in want {
            assert!(text.contains(s), "{b}: {text}");
        }
    }
    let dfid = [
        "Invariant Inv is violated",
        "x = 1",
        "2 states generated, 2 distinct states found",
    ];
    java(d, &["-dfid", "3"], 12, &dfid);
    for b in ["jit", "rustc"] {
        let (code, text) = tlc(d, b, &["-dfid", "3", "M"]);
        assert_eq!(code, Some(12), "{b}: {text}");
        for s in dfid {
            assert!(text.contains(s), "{b}: {text}");
        }
    }
}

#[test]
fn call_retains_prefix_and_quantifier_rolls_back() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let spec = r#"---- MODULE M ----
VARIABLE x
Init == x = 0
A == x' = 1
K(i) == FALSE
Twice(F(_)) == A \/ F(x)
Once == \E b \in {FALSE} : A \/ b
Next == Twice(K) \/ Once
====
"#;
    let (spec, cfg) = write_spec(d, "M", spec, "INIT Init\nNEXT Next\n");
    java(
        d,
        &["-coverage", "1"],
        0,
        &[
            "7 states generated, 2 distinct states found",
            "<A line",
            "<Twice line",
            "<Once line",
        ],
    );
    for b in ENGINES {
        let (code, v) = check(&spec, &cfg, b, &["--coverage".into()]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (2, 7, 2), "{b}: {v}");
        for name in ["A", "Twice", "Once"] {
            assert!(
                v["coverage"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|r| r["action"] == name && r["generated"] == 2),
                "{b}: {v}"
            );
        }
    }
}

#[test]
fn instance_wrappers_infix_and_predefined_replacements() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    std::fs::write(
        d.join("P.tla"),
        r#"---- MODULE P ----
VARIABLE x
Inner == x' = 2
Outer == Inner \/ x' = 3
====
"#,
    )
    .unwrap();
    std::fs::write(
        d.join("Pure.tla"),
        r#"---- MODULE Pure ----
PA == FALSE
PB(n) == n = 0
Both(n) == PA \/ PB(n)
====
"#,
    )
    .unwrap();
    let spec = r#"---- MODULE M ----
VARIABLE x
J == INSTANCE P
I == INSTANCE Pure
Init == x = 0
a ++ b == x' = a \/ x' = b
Skip == x' = 6
Next == (1 ++ 4) \/ J!Outer \/ I!Both(1) \/ Skip
====
"#;
    let (spec, cfg) = write_spec(
        d,
        "M",
        spec,
        "INIT Init\nNEXT Next\nCONSTANT Skip <- FALSE\n",
    );
    java(
        d,
        &["-coverage", "1"],
        0,
        &[
            "21 states generated, 5 distinct states found",
            "<J!Outer line",
            "<++ line",
            "<PB line",
            "<PA line",
            "<Skip line",
        ],
    );
    for b in ENGINES {
        let (code, v) = check(&spec, &cfg, b, &["--coverage".into()]);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (5, 21, 2), "{b}: {v}");
        for (name, n) in [
            ("++", 10),
            ("J!Outer", 10),
            ("PA", 0),
            ("PB", 0),
            ("Skip", 0),
        ] {
            assert!(
                v["coverage"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|r| r["action"] == name && r["generated"] == n),
                "{b}: {v}"
            );
        }
    }
}

#[test]
fn startup_domains_follow_tlc_value_order() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    for (init, domain, inv, value, totals) in [
        (
            r#""""#,
            r#"{"zzzunique","aaaunique"}"#,
            r#"x = """#,
            r#"x = "zzzunique""#,
            "2 states generated, 2 distinct states found",
        ),
        (
            "{}",
            "SUBSET {1,2,3}",
            r"x # {1,2} /\ x # {3}",
            "x = {3}",
            "5 states generated, 4 distinct states found",
        ),
    ] {
        let spec = format!(
            r#"---- MODULE M ----
VARIABLE x
Init == x = {init}
Next == \E m \in {domain} : x' = m
Inv == {inv}
====
"#
        );
        write_spec(d, "M", &spec, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
        let want = ["State 2: <Next", value, totals];
        java(d, &[], 12, &want);
        for b in ENGINES {
            let (code, text) = tlc(d, b, &["M"]);
            assert_eq!(code, Some(12), "{b}: {text}");
            for s in want {
                assert!(text.contains(s), "{b}: {text}");
            }
        }
    }
}

#[test]
fn recovery_limits_each_action_separately() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let spec = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (x' \in 1..2) \/ (x' \in 3..4)
Inv == x = 0
====
"#;
    write_spec(d, "M", spec, "INIT Init\nNEXT Next\nINVARIANT Inv\n");
    let want = [
        "State 2: <Next",
        "x = 1",
        "2 states generated, 2 distinct states found",
    ];
    java(d, &["-maxSetSize", "2"], 12, &want);
    for b in ENGINES {
        let (code, text) = tlc(d, b, &["-maxSetSize", "2", "M"]);
        assert_eq!(code, Some(12), "{b}: {text}");
        for s in want {
            assert!(text.contains(s), "{b}: {text}");
        }
    }
}

#[test]
fn operator_arguments_and_startup_failure_order() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    let spec = r#"---- MODULE M ----
VARIABLE x
Init == x = 0
K(i) == i
Do(F(_)) == x' = F(1)
Next == Do(K)
Inv == x = 0
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    write_spec(d, "M", spec, cfg);
    let want = [
        "State 2: <Do(<Operator K>)",
        "x = 1",
        "2 states generated, 2 distinct states found",
    ];
    java(d, &[], 12, &want);
    let (code, text) = tlc(d, AUTO_COLD, &["M"]);
    assert_eq!(code, Some(12), "{text}");
    for s in want {
        assert!(text.contains(s), "{text}");
    }
    // the action captures level one, not the definition used again by ASSUME and Inv
    for next in [r#"Do(PrintT(<<"arg", C>>))"#, r"\E i \in {C} : Do(i)"] {
        let source = format!(
            r#"---- MODULE M ----
EXTENDS TLC
VARIABLE x
C == TLCGet("level")
ASSUME PrintT(<<"assume", C>>)
Init == x = 0
Do(v) == x' = 1
Next == {next}
Inv == PrintT(<<"inv", C>>) /\ x = 0
====
"#
        );
        let (p, c) = write_spec(d, "M", &source, cfg);
        let mut prints = vec![r#"<<"assume", 0>>"#, r#"<<"inv", 1>>"#, r#"<<"inv", 2>>"#];
        if next.starts_with("Do") {
            prints.insert(0, r#"<<"arg", 1>>"#);
        }
        java(d, &[], 12, &prints);
        for b in ENGINES {
            let (code, v) = check(&p, &c, b, &[]);
            if matches!(b, "jit" | "rustc") {
                assert_eq!(code, Some(1), "{v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{v}");
                assert_eq!(v["prints"], serde_json::json!(&prints[..prints.len() - 2]));
                continue;
            }
            assert_eq!(code, Some(12), "{b} {next}: {v}");
            assert_eq!(v["prints"], serde_json::json!(prints), "{b} {next}: {v}");
            assert_eq!(v["trace"][1]["vars"]["x"], 1, "{b} {next}: {v}");
        }
    }
    let bad = spec.replace("Next == Do(K)", "ASSUME FALSE\nNext == x \\/ Do(K)");
    let (p, c) = write_spec(d, "M", &bad, cfg);
    java(d, &[], 255, &["ClassCastException"]);
    for b in ENGINES {
        let (code, v) = check(&p, &c, b, &[]);
        assert_eq!(code, Some(1), "{b}: {v}");
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
        assert_eq!(v["result"], "stopped", "{v}");
        assert!(v["stats"].is_null(), "{v}");
    }
}

#[test]
fn eager_argument_reads_state_before_selection() {
    let dir = tempfile::tempdir().unwrap();
    let d = dir.path();
    for arg in ["<<0, x>>[1]", "[a |-> 0, b |-> x].a"] {
        let spec = format!(
            r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
K == 0
Arg == {arg}
Step(p) == x' = 1 \/ x' = 1 \div x
Next == Step(K)
Inv == x = 0
====
"#
        );
        write_spec(
            d,
            "M",
            &spec,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT K <- Arg\n",
        );
        java(d, &["-dfid", "2"], 255, &["State 1:", "x = 0"]);
        for b in [AUTO_COLD, "jit", "rustc"] {
            let (code, text) = tlc(d, b, &["-dfid", "2", "M"]);
            assert_eq!(code, Some(255), "{b}: {text}");
            assert!(
                text.contains("x = 0") && !text.contains("State 2:"),
                "{b}: {text}"
            );
        }
    }
}

#[test]
fn recursive_disjunction_walks_until_the_last_assignment() {
    let dir = tempfile::tempdir().unwrap();
    for (init, n, first) in [("b = TRUE", 1, true), (r"b \in BOOLEAN", 2, false)] {
        for (next, exit) in [
            (r"Test /\ x' = x + 1 /\ b' = b", 75),
            (r"x' = x + 1 /\ Test /\ b' = b", 75),
            (r"x' = x + 1 /\ b' = b /\ Test", 0),
        ] {
            let source = format!(
                r"---- MODULE M ----
EXTENDS Integers
VARIABLES b, x
RECURSIVE AllPos(_)
AllPos(S) == S = {{}} \/ (LET e == CHOOSE y \in S : TRUE IN e > 0 /\ AllPos(S \ {{e}}))
Init == {init} /\ x = 0
Next == x < 2 /\ {next}
===="
            )
            .replace("Test", "AllPos(IF b THEN {1} ELSE {2})");
            let (spec, cfg) = write_spec(
                dir.path(),
                "M",
                &source,
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            );
            for backend in ENGINES {
                let (code, v) = check(&spec, &cfg, backend, &[]);
                assert_eq!(code, Some(exit), "{backend} {next}: {v}");
                assert_eq!(crate::harness::closing(&v)["init"], n);
                assert_eq!(crate::harness::closing(&v)["init_generated"], n);
                if exit == 75 {
                    assert_eq!(counts(&v), (n + 1, n + 1, 2));
                    assert_eq!(v["error"]["kind"], "next_evaluation");
                    assert_eq!(v["error"]["action"], "Next");
                    assert_eq!(v["trace"].as_array().unwrap().len(), 1);
                    assert_eq!(v["trace"][0]["vars"], serde_json::json!({"x":0, "b":first}));
                } else {
                    assert_eq!(counts(&v), (3 * n, 3 * n, 3));
                    assert!(v["trace"].is_null() && v["error"].is_null());
                }
            }
        }
    }
}

/// A constant definition whose startup fold fails (or is still pending), an unbuilt function
/// whose body forks in an action, and an instantiated module whose definitions TLC reads as
/// written must all match TLC 2026.11.28 across default and forced CPU backends
#[test]
fn constant_def_fold_unbuilt_function_and_instance_action_walks() {
    let dir = tempfile::tempdir().unwrap();

    // 1. Constant definition whose startup fold hits 1 \div 0: in action position TLC walks
    //    `\A i \in {1,2,3}` in 1, 3, 2 order and stops at false i = 3 -> exit 0, (3, 3, 3).
    //    In value position `(W = TRUE)` TLC evaluates 1, 2, 3 -> exit 255, (2, 2, 2).
    //    A pure constant `P == TRUE \/ TRUE` collapses to one transition -> exit 0, (2, 2, 2).
    let (spec, cfg) = write_spec(
        dir.path(),
        "ActionFoldFail",
        r"---- MODULE ActionFoldFail ----
EXTENDS Naturals
VARIABLE x
W == \A i \in {1,2,3} : IF i = 2 THEN (1 \div 0) = 1 ELSE i # 3
Init == x = 0
Next == \/ x < 2 /\ x' = x + 1
        \/ W /\ x' = x + 10
====",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ENGINES {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        let what = format!("ActionFoldFail {backend}: {v}");
        if left_to_interpreter(&what, (backend, &[]), true, code, &v) {
            continue;
        }
        assert_eq!(code, Some(0), "{what}");
        assert_eq!(counts(&v), (3, 3, 3), "{what}");
    }

    let (spec, cfg) = write_spec(
        dir.path(),
        "ValueFoldFail",
        r"---- MODULE ValueFoldFail ----
EXTENDS Naturals
VARIABLE x
W == \A i \in {1,2,3} : IF i = 2 THEN (1 \div 0) = 1 ELSE i # 3
Init == x = 0
Next == \/ x < 2 /\ x' = x + 1
        \/ (W = TRUE) /\ x' = x + 10
====",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ENGINES {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        let what = format!("ValueFoldFail {backend}: {v}");
        assert_eq!(code, Some(255), "{what}");
        assert_eq!(v["error"]["kind"], "next_evaluation", "{what}");
        assert_eq!(stopped_counts(&v), (2, 2, 2), "{what}");
    }

    let (spec, cfg) = write_spec(
        dir.path(),
        "PureConstAction",
        r"---- MODULE PureConstAction ----
EXTENDS Naturals
VARIABLE x
P == TRUE \/ TRUE
Init == x = 0
Next == x = 0 /\ P /\ x' = 1
====",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ENGINES {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        let what = format!("PureConstAction {backend}: {v}");
        assert_eq!(code, Some(0), "{what}");
        assert_eq!(counts(&v), (2, 2, 2), "{what}");
    }

    // 2. Unbuilt function over a non-reducible domain that forks in an action: TLC walks
    //    `TRUE \/ TRUE` -> 3 generated, 1 distinct, depth 1 (exit 0)
    let (spec, cfg) = write_spec(
        dir.path(),
        "UnbuiltFork",
        r"---- MODULE UnbuiltFork ----
EXTENDS Naturals
VARIABLE x
F == [S \in SUBSET {1} |-> TRUE \/ TRUE]
Init == x = 0
Next == F[{}] /\ x' = 0
====",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ENGINES {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        let what = format!("UnbuiltFork {backend}: {v}");
        if left_to_interpreter(&what, (backend, &[]), true, code, &v) {
            continue;
        }
        assert_eq!(code, Some(0), "{what}");
        assert_eq!(counts(&v), (1, 3, 1), "{what}");
    }

    // 3. Instantiated module definitions read as written vs root copy kept at startup
    std::fs::write(
        dir.path().join("Reads.tla"),
        r"---- MODULE Reads ----
CONSTANT C
VARIABLE y
Z == TRUE \/ TRUE
F == [i \in {1} |-> Z]
Own == Z /\ y' = y
Entry == F[1] /\ y' = y
Substituted == C /\ y' = y
====",
    )
    .unwrap();
    for (name, next, generated) in [
        ("ReadsOwn", "I!Own", 3),
        ("ReadsEntry", "I!Entry", 3),
        ("ReadsSubstituted", "I!Substituted", 3),
        ("ReadsCopy", r"I!Z /\ x' = x", 2),
        ("ReadsCopyEntry", r"I!F[1] /\ x' = x", 2),
    ] {
        let (spec, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\n\
                 Init == x = 0\nI == INSTANCE Reads WITH C <- TRUE \\/ TRUE, y <- x\n\
                 Next == {next}\n====\n"
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ENGINES {
            let (code, v) = check(&spec, &cfg, backend, &[]);
            let what = format!("{name} {backend}: {v}");
            assert_eq!(code, Some(0), "{what}");
            assert_eq!(counts(&v), (1, generated, 1), "{what}");
        }
    }
}

/// Updated unbuilt functions in actions refuse cleanly instead of contradicting TLC's action
/// walk; lazy functions built in place by `=` stop forking for later action applications; and
/// instantiated modules that inherit parameters through `EXTENDS` read their own definitions
/// as written while extended modules keep their startup-folded values (TLC 2026.11.28)
#[test]
fn unbuilt_function_except_build_in_place_and_inherited_instance_walks() {
    let dir = tempfile::tempdir().unwrap();

    // 1. Updated unbuilt functions in actions: TLC ignores EXCEPT during action walks (exit 0,
    //    1 state for FALSE->TRUE; exit 0, 3 generated / 2 distinct for TRUE->FALSE). WarpSpec
    //    must refuse cleanly (exit 1, "stopped", no answer) rather than give a false verdict.
    for (name, body, extra_cfg) in [
        (
            "ExceptF2T",
            "P == {1, 2}\nF == [S \\in SUBSET P |-> FALSE]\nInit == x = 0\nNext == [F EXCEPT ![{1}] = TRUE][{1}] /\\ x' = x + 1\nInv == x < 3",
            "INVARIANT Inv\n",
        ),
        (
            "ExceptT2F",
            "P == {1, 2}\nF == [S \\in SUBSET P |-> TRUE]\nInit == x = 0\nNext == [F EXCEPT ![{1}] = FALSE][{1}] /\\ x' = (x + 1) % 2",
            "",
        ),
        (
            "ConstExceptF2T",
            "P == {1, 2}\nF == [S \\in SUBSET P |-> FALSE]\nG == [F EXCEPT ![{1}] = TRUE]\nInit == x = 0\nNext == G[{1}] /\\ x' = x + 1\nInv == x < 3",
            "INVARIANT Inv\n",
        ),
        (
            "InlineExceptF2T",
            "Init == x = 0\nNext == [[i \\in {1, 2} |-> FALSE] EXCEPT ![1] = TRUE][1] /\\ x' = (x + 1) % 2",
            "",
        ),
    ] {
        let (spec, cfg) = write_spec(
            dir.path(),
            name,
            &format!("---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\n{body}\n====\n"),
            &format!("INIT Init\nNEXT Next\n{extra_cfg}CHECK_DEADLOCK FALSE\n"),
        );
        for backend in ENGINES {
            let (code, v) = check(&spec, &cfg, backend, &[]);
            let what = format!("{name} {backend}: {v}");
            assert_eq!(code, Some(1), "{what}");
            assert_eq!(v["result"], "stopped", "{what}");
            for field in ["stats", "violation", "trace", "lasso_trace"] {
                assert!(
                    v[field].is_null(),
                    "{field} leaked on stopped report: {what}"
                );
            }
        }
    }
    // Neighboring supported case: a constant function over a reducible domain is built at
    // startup, so `[F EXCEPT ![1] = TRUE][1]` matches TLC (3 generated, 2 distinct)
    let (spec, cfg) = write_spec(
        dir.path(),
        "ConstReducibleExcept",
        "---- MODULE ConstReducibleExcept ----\nEXTENDS Naturals\nVARIABLE x\n\
         F == [i \\in {1, 2} |-> FALSE]\nInit == x = 0\n\
         Next == [F EXCEPT ![1] = TRUE][1] /\\ x' = (x + 1) % 2\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ENGINES {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        let what = format!("ConstReducibleExcept {backend}: {v}");
        if left_to_interpreter(&what, (backend, &[]), true, code, &v) {
            continue;
        }
        assert_eq!(code, Some(0), "{what}");
        assert_eq!(counts(&v), (2, 3, 2), "{what}");
    }

    // 2. Lazy function built in place by `r.f = r.f` stops forking on subsequent applications
    for (name, action_body, next_expr, generated) in [
        (
            "BuiltMid",
            r"r.f[{}] /\ r.f = r.f /\ r.f[{}] /\ x' = 0",
            r"x = 0 /\ A([f |-> [S \in SUBSET {1} |-> TRUE \/ TRUE]])",
            3,
        ),
        (
            "BuiltNoEq",
            r"r.f[{}] /\ r.f[{}] /\ x' = 0",
            r"x = 0 /\ A([f |-> [S \in SUBSET {1} |-> TRUE \/ TRUE]])",
            5,
        ),
    ] {
        let (spec, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\n\
                 A(r) == {action_body}\nInit == x = 0\nNext == {next_expr}\n====\n"
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ENGINES {
            let (code, v) = check(&spec, &cfg, backend, &[]);
            let what = format!("{name} {backend}: {v}");
            if left_to_interpreter(&what, (backend, &[]), true, code, &v) {
                continue;
            }
            assert_eq!(code, Some(0), "{what}");
            assert_eq!(counts(&v), (1, generated, 1), "{what}");
        }
    }
    // Comparison before application or startup-captured unbuilt function must never give a
    // wrong answer (refuse cleanly with no leaked answer)
    for (name, action_body, next_expr) in [
        (
            "BuiltBefore",
            r"r.f = r.f /\ r.f[{}] /\ x' = 0",
            r"x = 0 /\ A([f |-> [S \in SUBSET {1} |-> TRUE \/ TRUE]])",
        ),
        (
            "BuiltStartupSplit",
            r"r.f[{}] /\ r.f = r.f /\ r.f[{}] /\ x' = 0",
            r"A([f |-> [S \in SUBSET {1} |-> TRUE \/ TRUE]])",
        ),
    ] {
        let (spec, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\n\
                 A(r) == {action_body}\nInit == x = 0\nNext == {next_expr}\n====\n"
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ENGINES {
            let (code, v) = check(&spec, &cfg, backend, &[]);
            let what = format!("{name} {backend}: {v}");
            assert_eq!(code, Some(1), "{what}");
            assert_eq!(v["result"], "stopped", "{what}");
            for field in ["stats", "violation", "trace", "lasso_trace"] {
                assert!(
                    v[field].is_null(),
                    "{field} leaked on stopped report: {what}"
                );
            }
        }
    }

    // 3. Instantiated module `N` inheriting `VARIABLE y` via `EXTENDS E`: `N`'s own definitions
    //    (`ZN`, `PN`) are read as written, while `E`'s (`ZE`, `PE`) keep their startup values
    std::fs::write(
        dir.path().join("InhE.tla"),
        "---- MODULE InhE ----\nVARIABLE y\nZE == TRUE \\/ TRUE\n====\n",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("InhN.tla"),
        "---- MODULE InhN ----\nEXTENDS InhE\nZN == TRUE \\/ TRUE\n\
         AN == ZN /\\ y' = y\nAE == ZE /\\ y' = y\n====\n",
    )
    .unwrap();
    for (name, next, generated) in [("ExtAN", "I!AN", 3), ("ExtAE", "I!AE", 2)] {
        let (spec, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLE x\n\
                 I == INSTANCE InhN WITH y <- x\nInit == x = 0\nNext == {next}\n====\n"
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in ENGINES {
            let (code, v) = check(&spec, &cfg, backend, &[]);
            let what = format!("{name} {backend}: {v}");
            assert_eq!(code, Some(0), "{what}");
            assert_eq!(counts(&v), (1, generated, 1), "{what}");
        }
    }
    std::fs::write(
        dir.path().join("InhPE.tla"),
        "---- MODULE InhPE ----\nVARIABLE y\n====\n",
    )
    .unwrap();
    std::fs::write(
        dir.path().join("InhPN.tla"),
        "---- MODULE InhPN ----\nEXTENDS InhPE, TLC\nPN == PrintT(\"hi\")\n\
         APN == PN /\\ y' = y\n====\n",
    )
    .unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "ExtAPN",
        "---- MODULE ExtAPN ----\nEXTENDS Naturals\nVARIABLE x\n\
         I == INSTANCE InhPN WITH y <- x\nInit == x = 0\nNext == I!APN\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ENGINES {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        let what = format!("ExtAPN {backend}: {v}");
        if left_to_interpreter(&what, (backend, &[]), true, code, &v) {
            continue;
        }
        assert_eq!(code, Some(0), "{what}");
        assert_eq!(counts(&v), (1, 2, 1), "{what}");
        let prints = v["prints"].as_array().expect("prints array");
        assert_eq!(prints, &vec![serde_json::json!("\"hi\""); 2], "{what}");
    }
}
