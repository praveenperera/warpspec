//! TLC prints a counterexample's earlier states by recovering each from its fingerprint:
//! it expands the state before it, every successor of each action with no CONSTRAINT, and
//! fingerprints each until one matches, under VIEW the view of a successor the search
//! pruned too, and fails when an action there generates more than `-maxSetSize`. warpspec's
//! trace rebuilt the states from the search's own successors, so it printed a trace, ran the
//! POSTCONDITION and wrote `-dumpTrace` where TLC raises an error after the first state.
//! Every step TLC recovers by fingerprint is now checked, and a recovery whose outcome is
//! not known is refused

use crate::support::{BACKENDS, tlc, write_spec};

/// TLC (2026.11.28) exits 12 with 4 generated and 3 distinct, prints x = 0, then raises V's
/// division by zero on the pruned x = 1 and skips After and the trace dump
const VIEW: &str = "---- MODULE TraceViewPruned ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' \\in IF x = 0 THEN 1..2 ELSE {3}
Inv == x # 3
C == x # 1
V == IF x = 1 THEN 1 \\div 0 ELSE x
After == PrintT(<<\"AFTER-VIEW-TRACE\", TLCGet(\"level\")>>)
====
";

/// TLC with `-maxSetSize 4` exits 12 with 2 generated and 2 distinct, prints x = 0, raises
/// "Too many possible next states for the last state in the trace." and skips After and the
/// trace dump
const MAX_SET: &str = "---- MODULE TraceMaxSet ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == /\\ x = 0
        /\\ x' \\in 1..8
Inv == x = 0
After == PrintT(<<\"AFTER-MAXSET-TRACE\", TLCGet(\"level\")>>)
====
";

#[test]
fn an_earlier_step_tlc_cannot_recover_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_spec(
        d,
        "TraceViewPruned",
        VIEW,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION After\nCONSTRAINT C\nVIEW V\n",
    );
    for b in BACKENDS {
        let json = format!("view-{b}.json");
        let (code, text) = tlc(d, b, &["-dumpTrace", "json", &json, "TraceViewPruned"]);
        // the JIT refuses the VIEW before it searches, rustc once the trace's earlier step
        // turns out to need a successor the CONSTRAINT pruned
        assert_eq!(code, Some(1), "{b}: {text}");
        assert!(
            !text.contains("AFTER-VIEW-TRACE") && !text.contains("State 2:"),
            "{b}: {text}"
        );
        assert!(!d.join(&json).exists(), "{b}: {text}");
    }
}

#[test]
fn max_set_size_bounds_the_trace_s_recovery() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_spec(
        d,
        "TraceMaxSet",
        MAX_SET,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION After\n",
    );
    for b in BACKENDS {
        let json = format!("max-{b}.json");
        let (code, text) = tlc(
            d,
            b,
            &[
                "-maxSetSize",
                "4",
                "-dumpTrace",
                "json",
                &json,
                "TraceMaxSet",
            ],
        );
        assert_eq!(code, Some(12), "{b}: {text}");
        assert!(
            text.contains("State 1: <Initial predicate>")
                && text.contains("Too many possible next states for the last state in the trace.")
                && text.contains("2 states generated, 2 distinct states found")
                && !text.contains("State 2:")
                && !text.contains("AFTER-MAXSET-TRACE")
                && !text.contains("-maxSetSize is ignored"),
            "{b}: {text}"
        );
        assert!(!d.join(&json).exists(), "{b}: {text}");
        // TLC's default of 1,000,000 recovers the trace: x = 0 then x = 1, and After runs
        let (code, text) = tlc(d, b, &["-dumpTrace", "json", &json, "TraceMaxSet"]);
        assert_eq!(code, Some(12), "{b}: {text}");
        assert!(
            text.contains("State 2:") && text.contains("AFTER-MAXSET-TRACE"),
            "{b}: {text}"
        );
        assert!(d.join(&json).exists(), "{b}: {text}");
    }
}
