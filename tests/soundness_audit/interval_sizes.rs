//! Comparing an interval of more than 2^31 - 1 members (TLC 2026.11.28). TLC's
//! `IntervalValue.equals` takes its own size first, which stops it on such an interval
//! whatever it is compared with, and sizes the other interval only when its own is empty, so
//! `(0..5) = (0..2147483647)` is FALSE while the reverse stops TLC. The generator once
//! compared two intervals by their bounds alone, so every compiled tier and the default
//! backend passed `(0..2147483647) = (0..2147483647)`, where TLC stops with exit 75

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run};

#[test]
fn an_interval_tlc_cannot_size_stops_the_comparison_on_every_run() {
    let first = [json!({"x": 0})];
    // tier 0 raises TLC's error where the generator, which folds the comparison while it
    // compiles, refuses the spec
    let stops = Expect {
        tier0: Tlc::Successor(75, "next_evaluation", &first),
        compiled: Tlc::Refused,
        compact: Tlc::Refused,
    };
    for module in ["OversizeEq", "OversizeNeq"] {
        assert_every_run(module, &["--tlc-ints"], &stops);
    }
    // the left interval's size is TLC's to take, so a small one is unequal without error
    let unequal = Expect {
        tier0: Tlc::Deadlock(&first),
        compiled: Tlc::Refused,
        compact: Tlc::Refused,
    };
    assert_every_run("OversizeRight", &["--tlc-ints"], &unequal);
    // an interval inside a tuple is sized as TLC compares the tuples, which both tiers refuse
    assert_every_run(
        "OversizeTuple",
        &["--tlc-ints"],
        &Expect::everywhere(Tlc::Refused),
    );
}
