//! TLC checks simulated successors before applying state and action constraints

use crate::support::{BACKENDS, tlc, write_spec};

/// TLC (2026.12.05) under `-simulate num=1 -depth 3`: x = 1 breaks Inv before C or A raise
/// their Assert (exit 12); with an invariant that holds or with no invariant the Assert is an
/// unexpected exception (exit 255)
const SPEC: &str = "---- MODULE SimOrder ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = 1
Inv == x = 0
Ok == x \\in 0..1
C == IF x = 1 THEN Assert(FALSE, \"LATER-CONSTRAINT\") ELSE TRUE
A == IF x' = 1 THEN Assert(FALSE, \"LATER-ACTION-CONSTRAINT\") ELSE TRUE
====
";

#[test]
fn simulation_checks_invariants_before_constraint_errors() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cases = [
        ("SimStateInv", "INVARIANT Inv\nCONSTRAINT C\n"),
        ("SimActionInv", "INVARIANT Inv\nACTION_CONSTRAINT A\n"),
    ];
    for (name, cfg) in cases {
        let tla = SPEC.replace("SimOrder", name);
        write_spec(d, name, &tla, &format!("INIT Init\nNEXT Next\n{cfg}"));
        for b in ["interp"].into_iter().chain(BACKENDS) {
            let (code, text) = tlc(
                d,
                b,
                &["-simulate", "num=1", "-depth", "3", "-seed", "1", name],
            );
            if matches!(b, "jit" | "rustc") {
                assert_eq!(code, Some(1), "{name} {b}: {text}");
                assert!(
                    text.contains("requires the interpreter")
                        && !text.contains("The number of states generated:"),
                    "{text}"
                );
                continue;
            }
            assert_eq!(code, Some(12), "{name} {b}: {text}");
            assert!(
                text.contains("Invariant Inv is violated.")
                    && text.contains("x = 0")
                    && text.contains("x = 1")
                    && text.contains("The number of states generated: 2")
                    && !text.contains("LATER-"),
                "{name} {b}: {text}"
            );
        }
    }
    for (name, cfg) in [
        ("SimStateHolds", "INVARIANT Ok\nCONSTRAINT C\n"),
        ("SimStateAlone", "CONSTRAINT C\n"),
        ("SimActionAlone", "ACTION_CONSTRAINT A\n"),
    ] {
        let tla = SPEC.replace("SimOrder", name);
        write_spec(d, name, &tla, &format!("INIT Init\nNEXT Next\n{cfg}"));
        for b in ["interp"].into_iter().chain(BACKENDS) {
            let (code, text) = tlc(
                d,
                b,
                &["-simulate", "num=1", "-depth", "3", "-seed", "1", name],
            );
            if matches!(b, "jit" | "rustc") {
                assert_eq!(code, Some(1), "{name} {b}: {text}");
                assert!(
                    text.contains("requires the interpreter")
                        && !text.contains("The number of states generated:"),
                    "{text}"
                );
                continue;
            }
            assert_eq!(code, Some(255), "{name} {b}: {text}");
            assert!(
                text.contains("TLC threw an unexpected exception.")
                    && text.contains("The first argument of Assert evaluated to FALSE")
                    && text.contains("The behavior up to this point is")
                    && !text.contains("cannot answer as TLC does"),
                "{name} {b}: {text}"
            );
        }
    }
}

/// TLC (2026.11.28) under `-simulate num=2 -depth 4 -seed 1`:
/// - TLC's `Simulator` omits checking initial-state `PROPERTY` predicates (a known TLC soundness
///   bug where `SimInitialProperty` silently exits 0 despite `InitProp == x = 1` failing on
///   `x = 0`); warpspec refuses to publish that missed violation and reports exit 13 instead;
/// - `SimRank` checks successors in generation order (`x = 1`, then `x = 2`) and exits 12 on
///   `Second` (`x = 0, 1`), rather than ranking `First` (`x = 2`) above it by invariant index
#[test]
fn simulation_skips_initial_property_and_checks_successors_in_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let init_prop = "---- MODULE SimInitialProperty ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1
InitProp == x = 1
====
";
    write_spec(
        d,
        "SimInitialProperty",
        init_prop,
        "INIT Init\nNEXT Next\nPROPERTY InitProp\n",
    );
    let sim_rank = "---- MODULE SimRank ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' \\in 1..2
First == x # 2
Second == x # 1
====
";
    write_spec(
        d,
        "SimRank",
        sim_rank,
        "INIT Init\nNEXT Next\nINVARIANTS First Second\n",
    );
    for b in ["interp"].into_iter().chain(BACKENDS) {
        let (code, text) = tlc(
            d,
            b,
            &[
                "-simulate",
                "num=2",
                "-depth",
                "4",
                "-seed",
                "1",
                "SimInitialProperty",
            ],
        );
        if matches!(b, "jit" | "rustc") {
            assert_eq!(code, Some(1), "{b}: {text}");
            assert!(text.contains("requires the interpreter"), "{text}");
        } else {
            assert_eq!(code, Some(13), "SimInitialProperty {b}: {text}");
            assert!(
                text.contains("InitProp") && !text.contains("No error has been found"),
                "SimInitialProperty {b}: {text}"
            );
        }

        let (code, text) = tlc(d, b, &["-simulate", "num=2", "-depth", "4", "SimRank"]);
        assert_eq!(code, Some(12), "SimRank {b}: {text}");
        assert!(
            text.contains("Error: Invariant Second is violated.")
                && text.contains("x = 1")
                && !text.contains("Error: Invariant First is violated."),
            "SimRank {b}: {text}"
        );
    }
}

/// TLC (2026.11.28) under `-simulate num=1 -depth 2`: the simulator sorts its initial states
/// before it walks, so a set whose members do not compare raises there (exit 255), though no
/// expression reads it
#[test]
fn simulation_raises_on_an_initial_set_it_cannot_sort() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    for (name, set, exit) in [
        ("SimUnsortable", "{1, \"a\"}", 255),
        ("SimSortable", "{\"b\", \"a\"}", 0),
    ] {
        let tla = format!(
            "---- MODULE {name} ----
EXTENDS Naturals
VARIABLES x, n
Init == n = 0 /\\ x = {set}
Next == n < 2 /\\ n' = n + 1 /\\ UNCHANGED x
====
"
        );
        write_spec(d, name, &tla, "INIT Init\nNEXT Next\n");
        for b in ["interp"].into_iter().chain(BACKENDS) {
            let (code, text) = tlc(d, b, &["-simulate", "num=1", "-depth", "2", name]);
            // a compiled walk has no layout for the set
            let forced = exit != 0 && matches!(b, "jit" | "rustc");
            assert_eq!(
                code,
                Some(if forced { 1 } else { exit }),
                "{name} {b}: {text}"
            );
            assert_eq!(
                text.contains("Attempted to compare string \"a\" with non-string:\n1"),
                exit != 0 && !forced,
                "{name} {b}: {text}"
            );
            assert_eq!(
                text.contains("The number of states generated: 3"),
                exit == 0,
                "{name} {b}: {text}"
            );
        }
    }
}
