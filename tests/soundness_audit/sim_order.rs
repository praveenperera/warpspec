//! TLC's simulator checks a successor's invariants and action properties before its
//! CONSTRAINT and ACTION_CONSTRAINT, where warpspec's walk checks the constraints first, as
//! TLC's search does. A constraint that raised an error on a successor whose invariant fails
//! was reported as the constraint's error, which TLC never meets; such a stop is now refused
//! rather than answered in the wrong order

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
fn a_simulated_constraint_error_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    let cases = [
        ("SimStateInv", "INVARIANT Inv\nCONSTRAINT C\n", "CONSTRAINT"),
        (
            "SimActionInv",
            "INVARIANT Inv\nACTION_CONSTRAINT A\n",
            "ACTION_CONSTRAINT",
        ),
        (
            "SimStateHolds",
            "INVARIANT Ok\nCONSTRAINT C\n",
            "CONSTRAINT",
        ),
    ];
    for (name, cfg, constraint) in cases {
        let tla = SPEC.replace("SimOrder", name);
        write_spec(d, name, &tla, &format!("INIT Init\nNEXT Next\n{cfg}"));
        for b in BACKENDS {
            let (code, text) = tlc(
                d,
                b,
                &["-simulate", "num=1", "-depth", "3", "-seed", "1", name],
            );
            assert_eq!(code, Some(1), "{name} {b}: {text}");
            assert!(
                text.contains(&format!(
                    "the simulation stopped on an error the {constraint} raised on a successor of action Next"
                )) && text.contains("so warpspec cannot answer as TLC does")
                    && !text.contains("Invariant")
                    && !text.contains("LATER-")
                    && !text.contains("The behavior up to this point is"),
                "{name} {b}: {text}"
            );
        }
    }
    for (name, cfg) in [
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
/// - `SimInitialProperty` skips initial-state `PROPERTY InitProp` (`x = 1`) and exits 0;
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
    for b in BACKENDS {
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
        assert_eq!(code, Some(0), "SimInitialProperty {b}: {text}");
        assert!(
            !text.contains("InitProp is violated"),
            "SimInitialProperty {b}: {text}"
        );

        let (code, text) = tlc(
            d,
            b,
            // warpspec's own walk: TLC's answer holds for any seed, as x = 1 comes first, but
            // under -seed the step's two slots are refused as two of TLC's actions may be
            &["-simulate", "num=2", "-depth", "4", "SimRank"],
        );
        assert_eq!(code, Some(12), "SimRank {b}: {text}");
        assert!(
            text.contains("Error: Invariant Second is violated.")
                && text.contains("x = 1")
                && !text.contains("Error: Invariant First is violated."),
            "SimRank {b}: {text}"
        );
    }
}
