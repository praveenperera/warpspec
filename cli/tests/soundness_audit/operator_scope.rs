//! An operator argument names a definition in the caller's module: `Apply(F, x)` in a spec
//! that defines F passes the spec's F, though the module defining `Apply` has a LOCAL F of
//! its own, which its `Helper(x)` passes. Tier 0, which holds one namespace, refuses a name
//! two loaded modules define differently, an operator argument's too, rather than pass the
//! first module's (TLC 2026.11.28)

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run};

#[test]
fn an_operator_argument_is_the_callers_definition() {
    let step = [json!({ "x": 0 }), json!({ "x": 1 })];
    let first = [json!({ "x": 0 })];
    let cases = [
        // TLC: exit 12, Safe at x = 1
        ("HigherScope", Tlc::Violated("Safe", &step)),
        // the helper's own `Apply(F, v)` passes its LOCAL F: Bad fails at once
        ("HigherScopeOwn", Tlc::Violated("Bad", &first)),
    ];
    for (module, want) in cases {
        let want = Expect {
            tier0: Tlc::Refused,
            ..Expect::everywhere(want)
        };
        assert_every_run(module, &[], &want);
    }
}
