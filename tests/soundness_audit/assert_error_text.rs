//! `TLCExt!AssertError(msg, e)` is TRUE exactly when evaluating `e` fails with TLC's text
//! `msg`. The interpreter worded an overflow past TLC's 32-bit integers its own way and
//! answered FALSE on any text that differed, so an ASSUME of TLC's own
//! `ModuleSemanticsAssume` model failed where TLC passes (TLC 2026.11.28). Startup now words
//! the overflow as TLC does and refuses a text that differs, which TLC may still word as
//! `msg`, so every backend passes the ASSUME and matches TLC's counts

use crate::support::{Expect, Tlc, assert_every_run};

#[test]
fn assert_error_matches_tlcs_overflow_text() {
    assert_every_run(
        "OverflowText",
        &["--tlc-ints"],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
}
