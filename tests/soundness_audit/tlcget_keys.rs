//! A `TLCGet` argument that is no string or nonnegative integer, whether a constant such as
//! `TRUE` or a value the state gives it such as `{x}`, is the error TLC's `TLCGetEval`
//! override throws before it reads anything the checker keeps: its core EvalException, which
//! a breadth-first search exits 75 on. The generator once took a constant one for a register
//! read and refused an invariant holding it beside a CONSTRAINT, and refused a runtime one
//! everywhere

use crate::evaluation_order::{Decline, assert_declined};
use crate::gen_error_class::{Answer, EVERY_BACKEND, forced};
use crate::support::{BACKENDS, check, modes, write_spec};

/// The module `name` whose definitions `defs` read `TLCGet(key)`, where `@K@` stands
fn spec(name: &str, defs: &str, key: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\n{}\n====\n",
        defs.replace("@K@", key)
    )
}

/// TLC 2026.11.28's exit codes (`-workers 1`, breadth-first and `-dfid 3`) for each key at
/// each site that raises it on the state `x = 1`, on every backend under exact, `--compact` and
/// `--spill`, which the interpreter lacks. TLC raises it before it reads any register, so no
/// search may take it for a read whose order it does not know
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
            for backend in EVERY_BACKEND {
                for mode in modes(dir.path(), &name) {
                    if backend == "interp" && !mode.is_empty() {
                        continue;
                    }
                    let (code, v) = check(&tla, &cfg, backend, &mode);
                    let at = format!("{name} {mode:?} {backend}");
                    Answer::new(bfs, counts).trace(trace).assert(&at, code, &v);
                    assert_eq!(v["error"]["kind"], error, "{at}: {v}");
                }
                let (code, v) = check(&tla, &cfg, backend, &["--dfid".into(), "3".into()]);
                let at = format!("{name} dfid {backend}");
                if forced(backend) && site == "Init" {
                    assert_declined(&at, code, &v, Decline::Runner("incomplete Init batch"));
                    continue;
                }
                // TLC prints no depth here
                let depth = v["stats"]["depth"].as_u64().expect(&at);
                let answer = Answer::new(dfid, (dfid_counts.0, dfid_counts.1, depth))
                    .trace(trace)
                    .depth_first();
                answer.assert(&at, code, &v);
            }
        }
    }
}

/// An invariant reads a Java property on a successor CONSTRAINT prunes, which the check evaluates
/// again for its witness. TLC 2026.11.28 raises Java's error for the empty name (exit 75), and
/// gives the key itself for a name the JVM does not have, which breaks the invariant (exit 12)
#[test]
fn a_property_is_read_again_on_a_pruned_successor() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let defs = "Init == x = 0\nNext == x' = x + 1\nKeep == x < 1\n\
                Inv == x = 0 \\/ TLCGet(@K@) = \"\"";
    for (name, key, exit) in [
        ("PrunedEmptyKey", "\"-D\"", 75),
        ("PrunedUnknownKey", "\"-Dnope\"", 12),
    ] {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(name, defs, key),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nINVARIANT Inv\n",
        );
        for backend in EVERY_BACKEND {
            for mode in modes(dir.path(), name) {
                if backend == "interp" && !mode.is_empty() {
                    continue;
                }
                let (code, v) = check(&tla, &cfg, backend, &mode);
                let at = format!("{name} {mode:?} {backend}");
                Answer::new(exit, (1, 2, 1))
                    .trace(&["x = 0", "x = 1"])
                    .assert(&at, code, &v);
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
    for backend in EVERY_BACKEND {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        let answer = Answer::new(0, (1, 2, 1)).prints(&["<<\"c\", 1>>  \"-Dnope\""]);
        answer.assert(backend, code, &v);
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
