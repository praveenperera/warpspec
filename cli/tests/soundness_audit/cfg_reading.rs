//! How TLC reads the cfg before the search: a constant conjunct of the SPECIFICATION by its
//! value, between the INVARIANTs' values and the PROPERTYs', a cfg value in place of the
//! definition it names, PROPERTIES in the cfg's order, and only names the root module can see
//! (TLC 2026.12.01)

use serde_json::json;

use crate::support::{Expect, Tlc, assert_every_run};

#[test]
fn a_false_constant_conjunct_of_the_specification_is_tlcs_cfg_error() {
    // `CF /\ x = 0 /\ [][..]_x` with `CF == 1 = 2` and a typed invariant, which the compiled
    // model read as an Init with no state and passed
    let want = Expect {
        compiled: Tlc::Refused,
        compact: Tlc::Refused,
        ..Expect::everywhere(Tlc::Config(
            "The spec is trivially false because CF is false.",
        ))
    };
    assert_every_run("SpecFalseTyped", &[], &want);
    // TLC reads the SPECIFICATION before the FALSE PROPERTY's value
    let want = Expect {
        compiled: Tlc::Refused,
        compact: Tlc::Refused,
        ..Expect::everywhere(Tlc::Config(
            "The spec is trivially false because FALSE is false.",
        ))
    };
    assert_every_run("SpecOrderProp", &[], &want);
}

#[test]
fn a_cfg_value_outranks_the_definition_it_names() {
    // `CONSTANT Inv = TRUE` over `Inv == x = 1` drops the invariant (TLC: exit 0)
    assert_every_run(
        "CfgValuedDef",
        &[],
        &Expect::everywhere(Tlc::Passed((1, 2, 1))),
    );
}

#[test]
fn the_first_failed_property_is_the_cfgs_first() {
    // `PROPERTIES P Q` with `P == []A /\ x = 0` and `Q == []B`, both failing at x = 0
    let init = [json!({ "x": 0 })];
    let want = Expect {
        // the liveness pass checks `x = 0` on its own graph, which --compact does not keep
        compact: Tlc::Stopped("runner"),
        ..Expect::everywhere(Tlc::Violated("A", &init))
    };
    assert_every_run("PropOrderNamed", &[], &want);
}

#[test]
fn the_cfg_never_names_another_modules_local_definition() {
    assert_every_run(
        "LocalCfg",
        &[],
        &Expect::everywhere(Tlc::Config(
            "the INVARIANT Hidden named in the cfg is not defined in the spec",
        )),
    );
}
