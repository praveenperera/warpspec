//! Local copies keep their own bodies while internal calls follow the root declaration

use crate::harness::repo;
use crate::support::{BACKENDS, check, write_spec};

#[test]
fn qualified_operator_and_higher_order_reference_have_distinct_bindings() {
    let base = r"
---- MODULE Base ----
EXTENDS Naturals
VARIABLE x
F(a) == a + x
Apply(Op(_), a) == Op(a)
G(a) == Apply(F, a)
Fair == WF_x(x' = x + 1)
====
";
    let main = r"
---- MODULE M ----
EXTENDS Base
Replacement(a) == LET I == INSTANCE Base IN I!F(a) + 4
Init == x = 0
Next == x' = (x + 1) % 2
Inv == LET J(p) == INSTANCE Base WITH x <- p
       IN /\ F(1) = x + 5
          /\ J(2)!F(1) = 3
          /\ (LET K == INSTANCE Base IN K!G(1) = x + 5)
====
";
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("Base.tla"), base).unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "M",
        main,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F <- Replacement\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(crate::harness::counts(&v), (2, 3, 2), "{backend}: {v}");
    }
}

#[test]
fn checkpoint_coordination_failure() {
    let dir = repo().join("corpus/examples/specifications/CheckpointCoordination");
    let spec = dir.join("MCCheckpointCoordination.tla");
    if !dir.parent().unwrap().is_dir() {
        return;
    }
    let cfg = dir.join("MCCheckpointCoordinationFailure.cfg");
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, v) = check(&spec, &cfg, backend, &["--threads".into(), "1".into()]);
        assert_eq!(code, Some(12), "{v}");
        assert_eq!(v["violation"]["property"], "SafetyInvariant", "{v}");
        let totals = &v["compiled_bfs"];
        assert_eq!(totals["generated"], 1_302_999, "{v}");
        assert_eq!(totals["distinct"], 88_152, "{v}");
        assert_eq!(totals["depth"], 12, "{v}");
        assert_eq!(totals["queue"], 39_290, "{v}");
        let actions: Vec<_> = v["trace"]
            .as_array()
            .unwrap()
            .iter()
            .map(|s| {
                s["call"]
                    .as_str()
                    .unwrap_or_else(|| s["action"].as_str().unwrap())
            })
            .collect();
        assert_eq!(
            actions,
            [
                "Initial predicate",
                "ElectLeader(n1)",
                "SendReplicatedRequest(n2)",
                "NodeFailure(n1)",
                "ProcessReplicatedRequest(n2)",
                "ElectLeader(n2)",
                "SendReplicatedRequest(n3)",
                "NodeFailure(n2)",
                "NodeRecovery(n2)",
                "ProcessReplicatedRequest(n2)",
                "ProcessReplicatedRequest(n3)",
                "ProcessReplicatedRequest(n3)",
            ]
        );
    }
}

#[test]
fn cfg_replacement_escapes_caller_parameters_and_instance_definitions() {
    let dir = tempfile::tempdir().unwrap();
    for (name, body) in [
        ("Base", "F(a) == a + 1\nG(a) == F(a)"),
        ("X", "Foo(F(_)) == LET I == INSTANCE Base IN I!G(1)"),
        (
            "Y",
            "F(a) == a * 100\nFoo == LET I == INSTANCE Base IN I!G(1)",
        ),
    ] {
        crate::support::write_module(dir.path(), name, &format!("EXTENDS Naturals\n{body}"));
    }
    let (spec, cfg) = write_spec(
        dir.path(),
        "M",
        r"---- MODULE M ----
EXTENDS Base, X
VARIABLE y
J == INSTANCE Y
Repl(a) == a + 2
Init == y = 0
Next == UNCHANGED y
Inv == y = 0 /\ Foo(LAMBDA a : a * 100) = 3 /\ J!Foo = 3
====
",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F <- Repl\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(&spec, &cfg, backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(crate::harness::counts(&v), (1, 2, 1), "{backend}: {v}");
    }
}

#[test]
fn enclosing_substitutions_cannot_be_lost_in_a_local_replacement() {
    let dir = tempfile::tempdir().unwrap();
    crate::support::write_module(
        dir.path(),
        "Base",
        "EXTENDS Integers\nVARIABLE x\nF(a) == a + x\nG(a) == F(a)",
    );
    crate::support::write_module(
        dir.path(),
        "Y",
        "EXTENDS Base\nFoo == LET I == INSTANCE Base IN I!G(1)",
    );
    for (outer, inv) in [
        ("J == INSTANCE Y WITH x <- 10", "J!Foo = 111"),
        ("", "LET J == INSTANCE Y WITH x <- 10 IN J!Foo = 111"),
    ] {
        let (spec, cfg) = write_spec(
            dir.path(),
            "M",
            &format!(
                "---- MODULE M ----\nEXTENDS Base\n{outer}\nRepl(a) == a + x + 100\nInit == x = 0\nNext == UNCHANGED x\nInv == {inv}\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT F <- Repl\n",
        );
        // TLC reads 10 in Repl and passes with two generated states. A root call
        // would read zero, report 101 and violate Inv in the initial state
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(&spec, &cfg, backend, &[]);
            assert_eq!(code, Some(1), "{backend}: {v}");
            assert_eq!(v["result"], "stopped", "{backend}: {v}");
            assert!(v["violation"].is_null(), "{backend}: {v}");
        }
    }
}
