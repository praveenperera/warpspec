//! A value TLC computes once that warpspec once computed at each read: the set that the names
//! of `\A x, y \in S` share, and an operator argument an expression call reads more than once
//! (TLC's `LazyValue` caches it at its first read). A set or argument that draws at random
//! told the two apart, so `\A x, y \in RandomSubset(1, S) : x = y` and
//! `Twice(RandomElement(S))[1] = Twice(RandomElement(S))[2]`, both TRUE in TLC 2026.11.28,
//! came out FALSE, failing an ASSUME of TLC's own `ModuleSemanticsAssume` model. TLC also
//! draws from an interval without listing it, so one past -maxSetSize, which warpspec
//! refused, is drawn from

use crate::support::{Expect, Tlc, assert_every_run};

#[test]
fn shared_sets_and_call_arguments_draw_once() {
    // the ASSUMEs, the constant definitions computed at startup and the constant-level
    // invariant each read the draw twice; TLC passes them all
    assert_every_run(
        "SharedDraw",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
}

#[test]
fn an_interval_past_max_set_size_is_drawn_from_unlisted() {
    assert_every_run(
        "IntervalDraw",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
}
