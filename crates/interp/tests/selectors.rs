//! Subexpression names (`D!2`, `D!lab(a)`, `Q!(1)`, `D!:!y`, `F(1)!2!1`, `f!1`) evaluated as
//! TLC evaluates them, with each count taken from TLC's run in `specs/regress/manifest.json`

use std::path::{Path, PathBuf};

use warpspec_interp::{Limits, Options, Verdict, check};

fn regress() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("crates/interp/ sits under the repository root")
        .join("specs/regress")
}

fn run(name: &str) -> warpspec_interp::Report {
    let dir = regress();
    check(
        &dir.join(format!("{name}.tla")),
        &dir.join(format!("{name}.cfg")),
        &Options::default(),
        Limits::default(),
    )
    .unwrap_or_else(|e| panic!("the interpreter declined {name}: {e:?}"))
}

/// Each fixture asserts its selected values in its invariant, so passing with TLC's counts
/// means every selection resolved to the subexpression TLC picks
#[test]
fn every_selector_form_reaches_tlc_verdict_and_counts() {
    for (name, counts) in [
        ("Selectors", (5, 11, 3)),
        ("SelectorFn", (1, 2, 1)),
        ("SelectorLambda", (1, 2, 1)),
        ("SelectorChain", (1, 2, 1)),
    ] {
        let r = run(name);
        assert!(
            matches!(r.verdict, Verdict::Passed),
            "{name}: {:?}",
            r.verdict
        );
        assert_eq!(
            (r.stats.distinct, r.stats.generated, r.stats.depth),
            counts,
            "{name}"
        );
    }
}

/// A selection TLC resolves to a value the invariant does not equal fails that invariant
#[test]
fn a_wrong_selection_violates_the_invariant_as_in_tlc() {
    for name in ["SelectorsViolated", "SelectorBadChain"] {
        match run(name).verdict {
            Verdict::Violated { invariant } => assert_eq!(invariant, "Inv", "{name}"),
            other => panic!("{name}: expected Inv violated, got {other:?}"),
        }
    }
}
