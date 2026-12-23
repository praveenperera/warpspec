//! A `TLCGet` argument that is no string or nonnegative integer, whether a constant such as
//! `TRUE` or a value the state gives it such as `{x}`, is the error TLC's `TLCGetEval`
//! override throws before it reads anything the checker keeps: its core EvalException, which
//! a breadth-first search exits 75 on. The generator once took a constant one for a register
//! read and refused an invariant holding it beside a CONSTRAINT, and refused a runtime one
//! everywhere

use crate::gen_error_class::{Answer, Decline, forced};
use crate::support::{BACKENDS, check, modes, stopped_counts, write_spec};

/// The module `name` whose definitions `defs` read `TLCGet(key)`, where `@K@` stands
fn spec(name: &str, defs: &str, key: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\n{}\n====\n",
        defs.replace("@K@", key)
    )
}

/// TLC 2026.11.28's exit codes (`-workers 1`, breadth-first and `-dfid 3`) for each key at
/// each site that raises it on the state `x = 1`. Every compiled search, which `--compact` and
/// `--spill` need, declines to read a register
#[test]
fn an_invalid_key_raises_tlcs_error_at_every_site() {
    let dir = tempfile::tempdir().expect("a temp dir");
    // (site, definitions, cfg, error kind, breadth-first exit, its counts, -dfid exit, its
    // distinct and generated states, trace)
    let sites = [
        (
            "Kept",
            "Init == x = 0\nNext == x' = x + 1\nKeep == x < 3\nInv == x = 0 \\/ TLCGet(@K@) = 0",
            "CONSTRAINT Keep\nINVARIANT Inv",
            "evaluation",
            76,
            (2, 2, 2),
            76,
            (2, 3),
            &["x = 0", "x = 1"][..],
        ),
        (
            "Pruned",
            "Init == x = 0\nNext == x' = x + 1\nKeep == x = 0\nInv == x = 0 \\/ TLCGet(@K@) = 0",
            "CONSTRAINT Keep\nINVARIANT Inv",
            "evaluation",
            75,
            (1, 2, 1),
            76,
            (1, 3),
            &["x = 0", "x = 1"],
        ),
        (
            "Constraint",
            "Init == x = 0\nNext == x' = x + 1\nKeep == x = 0 \\/ TLCGet(@K@) = 0",
            "CONSTRAINT Keep",
            "next_evaluation",
            75,
            (1, 2, 1),
            255,
            (1, 3),
            &["x = 0", "x = 1"],
        ),
        (
            "ActionConstraint",
            "Init == x = 0\nNext == x' = x + 1\nKeep == x < 3\nAct == x = 0 \\/ TLCGet(@K@) = 0",
            "CONSTRAINT Keep\nACTION_CONSTRAINT Act",
            "next_evaluation",
            75,
            (2, 3, 2),
            255,
            (2, 4),
            &["x = 0", "x = 1", "x = 2"],
        ),
        (
            "Init",
            "Init == x \\in {0, 1} /\\ (x = 0 \\/ TLCGet(@K@) = 0)\nNext == UNCHANGED x",
            "",
            "init_evaluation",
            75,
            (1, 1, 1),
            75,
            (0, 0),
            &[],
        ),
    ];
    let keys = [
        ("Bool", "TRUE"),
        ("Tuple", "<<1>>"),
        ("Negative", "-1"),
        ("StateBool", "(x = 1)"),
        ("StateSet", "{x}"),
    ];
    for (site, defs, cfg, error, bfs, counts, dfid, dfid_counts, trace) in sites {
        for (kind, key) in keys {
            let name = format!("Get{kind}{site}");
            let (tla, cfg) = write_spec(
                dir.path(),
                &name,
                &spec(&name, defs, key),
                &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n"),
            );
            for backend in BACKENDS {
                for mode in modes(dir.path(), &name) {
                    let (code, v) = check(&tla, &cfg, backend, &mode);
                    let at = format!("{name} {mode:?} {backend}");
                    if forced(backend) || !mode.is_empty() {
                        Decline::RegisterOrder.assert(&at, code, &v);
                        continue;
                    }
                    Answer::new(bfs, counts).trace(trace).assert(&at, code, &v);
                    assert_eq!(v["error"]["kind"], error, "{at}: {v}");
                }
                let (code, v) = check(&tla, &cfg, backend, &["--dfid".into(), "3".into()]);
                let at = format!("{name} dfid {backend}");
                if forced(backend) {
                    Decline::RegisterOrder.assert(&at, code, &v);
                    continue;
                }
                // TLC prints no depth here
                let (distinct, generated, depth) = stopped_counts(&v);
                assert_eq!((distinct, generated), dfid_counts, "{at}: {v}");
                let answer = Answer::new(dfid, (distinct, generated, depth)).trace(trace);
                answer.assert(&at, code, &v);
            }
        }
    }
}

/// A key whose evaluation prints is evaluated once: TLC 2026.11.28 prints `<<"c", 1>>` once
/// for the CONSTRAINT on the successor `x = 1` and passes, where the generator once evaluated
/// a constant key again after it named no register
#[test]
fn a_key_that_prints_is_evaluated_once() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let name = "GetPrintedKey";
    let (tla, cfg) = write_spec(
        dir.path(),
        name,
        &spec(
            name,
            "Init == x = 0\nNext == x' = x + 1\nKeep == x = 0 \\/ TLCGet(@K@) = \"x\"",
            "Print(<<\"c\", x>>, \"-Dnope\")",
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\n",
    );
    for backend in BACKENDS {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        if forced(backend) {
            Decline::RegisterOrder.assert(backend, code, &v);
        } else {
            let answer = Answer::new(0, (1, 2, 1)).prints(&["<<\"c\", 1>>  \"-Dnope\""]);
            answer.assert(backend, code, &v);
        }
    }
}

/// A POSTCONDITION reading an invalid key fails as TLC 2026.11.28 fails it (exit 10), where
/// the generator once refused it as a read of TLC's registers
#[test]
fn an_invalid_key_fails_a_postcondition() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for (kind, key) in [("Bool", "TRUE"), ("Negative", "-1")] {
        let name = format!("GetPost{kind}");
        let (tla, cfg) = write_spec(
            dir.path(),
            &name,
            &spec(
                &name,
                "Init == x = 0\nNext == x' = x\nPost == TLCGet(@K@) = 0",
                key,
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n",
        );
        for backend in BACKENDS {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            assert_eq!(code, Some(10), "{name} {backend}: {v}");
            assert_eq!(
                v["violation"]["kind"], "postcondition",
                "{name} {backend}: {v}"
            );
            assert_eq!(v["violation"]["property"], "Post", "{name} {backend}: {v}");
        }
    }
}

/// Selecting a simulate-only `TLCGet("config")` field such as `sched` in BFS fails assumption
/// evaluation with exit 10 (matching TLC) rather than refusing generation, and `POSTCONDITION`
/// calling `TLCSet(42, TLCGet("generated"))` passes with exit 0 across backends
#[test]
fn tlcget_config_nonexistent_field_and_postcondition_tlcset() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (sched_tla, sched_cfg) = write_spec(
        dir.path(),
        "CfgSched",
        r#"---- MODULE CfgSched ----
EXTENDS TLC
VARIABLE x
ASSUME TLCGet("config").sched = "random"
Init == x = 0
Next == UNCHANGED x
====
"#,
        "INIT Init\nNEXT Next\n",
    );
    let (post_tla, post_cfg) = write_spec(
        dir.path(),
        "PostTlcSet",
        r#"---- MODULE PostTlcSet ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Post == TLCSet(42, TLCGet("generated"))
====
"#,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nPOSTCONDITION Post\n",
    );
    let extra = ["--tlc-ints".to_string()];
    for backend in BACKENDS {
        let (code, v) = check(&sched_tla, &sched_cfg, backend, &extra);
        let at = format!("CfgSched {backend}: {v}");
        assert_eq!(code, Some(10), "{at}");
        assert_eq!(v["result"], "error", "{at}");
        assert_eq!(v["error"]["kind"], "assumption", "{at}");

        let (code, v) = check(&post_tla, &post_cfg, backend, &extra);
        let at = format!("PostTlcSet {backend}: {v}");
        assert_eq!(code, Some(0), "{at}");
        assert_eq!(v["result"], "ok", "{at}");
        assert_eq!(v["stats"]["distinct"], 3, "{at}");
        assert_eq!(v["stats"]["generated"], 3, "{at}");
    }

    // Named-register writes in POSTCONDITION must be immediately visible to TLCGet("all:named")
    // in the same POSTCONDITION (both overwriting an ASSUME register and creating a new key),
    // matching TLC's AbstractChecker.setAllValues across all CPU backends
    let (post_named_tla, post_named_cfg) = write_spec(
        dir.path(),
        "PostNamedAll",
        r#"---- MODULE PostNamedAll ----
EXTENDS Naturals, TLC
ASSUME TLCSet("s:k", 0)
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Post == TLCSet("s:k", 1) /\ TLCSet("s:new", 7) /\ TLCGet("all:named")["s:k"][1] = 1 /\ TLCGet("all:named")["s:new"][1] = 7
====
"#,
        "INIT Init\nNEXT Next\nPOSTCONDITION Post\n",
    );
    for backend in BACKENDS {
        let (code, v) = check(&post_named_tla, &post_named_cfg, backend, &extra);
        let at = format!("PostNamedAll {backend}: {v}");
        assert_eq!(code, Some(0), "{at}");
        assert_eq!(v["result"], "ok", "{at}");
        assert_eq!(v["stats"]["distinct"], 1, "{at}");
        assert_eq!(v["stats"]["generated"], 2, "{at}");
    }
}
