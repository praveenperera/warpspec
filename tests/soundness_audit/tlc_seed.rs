//! warpspec's simulator draws from SplitMix64, where TLC's draws an action and then one of
//! its successors from Java's generator, so the same `-seed` walks other behaviors. A seeded
//! walk that reached a draw TLC would make differently answered TLC's run with a behavior
//! TLC never walks, missing a violation TLC finds or finding one TLC never reaches; such a
//! walk is now refused. A walk that never draws, and a run without `-seed`, still answer, and
//! TLC's signed seed prints as TLC prints it

use crate::harness::AUTO_COLD;
use crate::support::{BACKENDS, tlc, write_spec};

/// TLC (2026.11.28) `-simulate num=1 -depth 2 -seed 5` walks 0 -> 1 -> 3 and exits 12 on Inv
const DRAW: &str = "---- MODULE SimDraw ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' \\in (IF x = 0 THEN 1..2 ELSE {IF x = 1 THEN 3 ELSE 2})
Inv == x # 3
====
";

/// TLC `-simulate num=1 -depth 2 -seed 2` picks Safe and exits 0
const BRANCH: &str = "---- MODULE SimBranch ----
VARIABLE x
Init == x = 0
Safe == x' = 1
Bad == x' = 2
Next == Safe \\/ Bad
Inv == x # 2
====
";

/// One successor a step: TLC `-simulate num=1 -depth 3 -seed -3` exits 12 on Inv at x = 2 with
/// 3 states generated, and prints `seed -3` opening and closing
const SIGNED: &str = "---- MODULE SimSigned ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Inv == x # 2
====
";

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

/// B's guard raises an error at x = 0 where A builds x = 1: TLC (2026.11.28) `-simulate num=1
/// -depth 3` exits 255 on the error with seeds 1 and 6, and 11 on a deadlock at x = 1 with
/// seeds 2 to 5, as its draws try A or B first
const GUARD: &str = "---- MODULE GuardErr ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x = 0 /\\ x' = 1
B == 1 \\div x > 0 /\\ x' = 2
Next == A \\/ B
====
";

#[test]
fn a_seeded_walk_that_draws_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_spec(d, "SimDraw", DRAW, CFG);
    write_spec(d, "SimBranch", BRANCH, CFG);
    write_spec(d, "GuardErr", GUARD, "INIT Init\nNEXT Next\n");
    for b in ["interp", AUTO_COLD] {
        for (name, seed) in [("SimDraw", "5"), ("SimBranch", "2")] {
            let (code, text) = tlc(
                d,
                b,
                &["-simulate", "num=1", "-depth", "2", "-seed", seed, name],
            );
            assert_eq!(code, Some(1), "{name} {b}: {text}");
            assert!(
                text.contains("warpspec does not reproduce the draws of TLC's simulator for -seed")
                    && !text.contains("is violated")
                    && !text.contains("The behavior up to this point is"),
                "{name} {b}: {text}"
            );
        }
        // an action's error beside another action's successor is a draw too
        let (code, text) = tlc(
            d,
            b,
            &[
                "-simulate",
                "num=1",
                "-depth",
                "3",
                "-seed",
                "1",
                "GuardErr",
            ],
        );
        assert_eq!(code, Some(1), "GuardErr {b}: {text}");
        assert!(
            text.contains(
                "a step where action order determines whether a fault or successor is observed"
            ),
            "GuardErr {b}: {text}"
        );
    }
    for b in BACKENDS {
        // without -seed the walk is warpspec's own, and SimDraw's walks reach x = 3 or stay
        // at 2, either a verdict TLC gives for some seed
        let (code, text) = tlc(d, b, &["-simulate", "num=1", "-depth", "2", "SimDraw"]);
        assert!(matches!(code, Some(0 | 12)), "{b}: {text}");
    }
}

/// TLC picks the initial state with its own draw too; `-simulate num=1 -depth 2 -seed 1`
/// exits 0 with 4 states generated, and an Inv that fails on an initial state fails before any
/// draw (exit 12)
const TWO_INIT: &str = "---- MODULE SimTwoInit ----
VARIABLE x
Init == x \\in {0, 1}
Next == x' = x
Inv == x \\in {0, 1}
====
";

#[test]
fn a_seeded_walk_from_one_of_several_initial_states_is_refused() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_spec(d, "SimTwoInit", TWO_INIT, CFG);
    let failing = TWO_INIT
        .replace("SimTwoInit", "SimTwoInitInv")
        .replace("Inv == x \\in {0, 1}", "Inv == x # 1");
    write_spec(d, "SimTwoInitInv", &failing, CFG);
    let args = |name| ["-simulate", "num=1", "-depth", "2", "-seed", "1", name];
    for b in ["interp", AUTO_COLD] {
        let (code, text) = tlc(d, b, &args("SimTwoInit"));
        assert_eq!(code, Some(1), "{b}: {text}");
        assert!(text.contains("multiple initial states"), "{b}: {text}");
        let (code, text) = tlc(d, b, &args("SimTwoInitInv"));
        assert_eq!(code, Some(12), "{b}: {text}");
        assert!(
            text.contains("Invariant Inv is violated by the initial state"),
            "{b}: {text}"
        );
    }
}

#[test]
fn a_signed_seed_prints_as_tlc_prints_it() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_spec(d, "SimSigned", SIGNED, CFG);
    for b in ["interp", AUTO_COLD] {
        let (code, text) = tlc(
            d,
            b,
            &[
                "-simulate",
                "num=1",
                "-depth",
                "3",
                "-seed",
                "-3",
                "SimSigned",
            ],
        );
        assert_eq!(code, Some(12), "{b}: {text}");
        assert!(
            text.contains("Running Random Simulation with seed -3 ")
                && text.contains("Simulation using seed -3 ")
                && text.contains("The number of states generated: 3")
                && !text.contains("18446744073709551613"),
            "{b}: {text}"
        );
    }
}
