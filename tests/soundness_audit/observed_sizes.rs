//! Set sizes as TLC observes them (TLC 2026.11.28). TLC's `Cardinality` is its `size()`, which
//! asks each part of a set of functions or tuples its size or emptiness first, failing on an
//! interval of more than 2^31 - 1 members although the set it counts has one member, as
//! `[0..2147483647 -> {0}]` does. The interpreter and the generator once counted such a set
//! mathematically, returning 1 where TLC stops

use crate::support::{Expect, Tlc, assert_every_run, assert_report, check_fixture_env};

#[test]
fn a_part_whose_size_overflows_is_tlcs_error_before_any_shortcut() {
    for module in [
        "FunSetDomainOverflow",
        "FunSetDomainOverflowWide",
        "FunSetRangeOverflow",
        "ProductOverflowFirst",
    ] {
        assert_every_run(
            module,
            &["--tlc-ints"],
            &Expect::everywhere(Tlc::Evaluation),
        );
        let args = ["--cpu-backend", crate::harness::AUTO_COLD, "--tlc-ints"].map(String::from);
        let (code, v) = check_fixture_env(module, &args, &[("WARPSPEC_TIER0_MAX_STATES", "0")]);
        assert_report(module, code, v, &Tlc::Evaluation);
    }
    // TLC stops at an empty factor or domain before it asks the interval its size
    assert_every_run(
        "ProductEmptyFirst",
        &["--tlc-ints"],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
}
