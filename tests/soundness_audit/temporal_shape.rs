//! The shape of a SPECIFICATION or PROPERTY: a recursive definition, on which TLC overflows
//! its stack (exit 255), is refused rather than overflow warpspec's; `[][]P`, which TLC checks
//! through its tableau as it expands each state, so a deadlock there comes first (exit 11), is
//! refused rather than checked as the invariant `[]P`; and a violated `[]P` is named by P
//! whenever P is a bare name, TRUE and FALSE among them (TLC 2026.11.28)

use serde_json::json;

use crate::support::{Tlc, assert_tlc};

#[test]
fn a_recursive_specification_or_property_is_refused_on_every_backend() {
    for module in ["RecSpec", "RecSpecBox", "RecProp"] {
        for backend in ["auto", "interp", "jit"] {
            assert_tlc(module, backend, &Tlc::Refused);
        }
    }
}

#[test]
fn a_box_of_a_box_is_liveness_and_a_box_of_a_name_is_named_by_it() {
    for backend in ["auto", "interp", "jit"] {
        let v = assert_tlc("BoxBox", backend, &Tlc::Refused);
        if backend != "interp" {
            let m = v["error"]["message"].as_str().unwrap_or_default();
            assert!(m.contains("[]Q with Q a [] formula"), "{backend}: {m}");
        }
    }

    let x0 = [json!({ "x": 0 })];
    let flip = [json!({ "b": true }), json!({ "b": false })];
    let cases = [
        ("BoxFalse", Tlc::Violated("FALSE", &x0)),
        ("BoxVar", Tlc::Violated("b", &flip)),
        ("BoxConst", Tlc::Violated("C", &x0)),
    ];
    for (module, want) in &cases {
        for backend in ["auto", "interp", "jit"] {
            assert_tlc(module, backend, want);
        }
    }
}
