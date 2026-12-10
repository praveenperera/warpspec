//! `--skip-liveness` keeps every `[]P` conjunct of a PROPERTY as an invariant, as TLC checks
//! it, beside a conjunct it leaves unchecked: `[]Safe /\ [][]Other` once dropped `[]Safe`
//! with `[][]Other`, and passed where TLC fails Safe at x = 1 (exit 12, TLC 2026.11.28)

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run};

#[test]
fn a_boxed_conjunct_stays_checked_beside_one_left_unchecked() {
    let step = [json!({ "x": 0 }), json!({ "x": 1 })];
    let want = Expect::everywhere(Tlc::Violated("Safe", &step));
    assert_every_run("MixedSafetySkipped", &["--skip-liveness"], &want);
    // with liveness on, `[][]Other` is now checked through its tableau and `[]Safe` still fails
    // first at x = 1 (matching TLC), while `--compact` refuses liveness without `--skip-liveness`
    assert_every_run(
        "MixedSafetySkipped",
        &[],
        &Expect {
            compact: Tlc::Stopped("runner"),
            ..want
        },
    );
}
