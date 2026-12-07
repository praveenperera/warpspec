//! A cfg replacement of a standard operator by another (`Nat <- Int`, `Head <- Len`) takes
//! the place of the operator's own Java in TLC, wherever the spec names it: alone, applied,
//! or passed to an operator parameter. Tier 0 once dispatched the replaced name as its own
//! builtin before it read the cfg's replacement, so `x \notin Nat` held on `x = -1`

use crate::support::{Verdict, assert_verdict, check, write_spec};

/// TLC 2026.11.28 (`-workers 1`) on `CONSTANT Nat <- Int` with `x = -1`: `Inv == x \notin
/// Nat` is violated by the initial state (exit 12), whose trace is `x = -1`
const ALIAS: &str = "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nInit == x = -1\nNext == UNCHANGED x\nInv == x \\notin Nat\n====\n";
const ALIAS_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Nat <- Int\n";

/// TLC 2026.11.28 (`-workers 1`) on `CONSTANT Nat <- Int` and `Head <- Len`: `Head` applied
/// and passed to `F` is `Len`, 2 on `<<1, 2>>`, and `-1 \in Nat` is TRUE, so `Inv` is violated
/// by the initial state `a = 2, b = 2, c = TRUE` (exit 12)
const FORMS: &str = "---- MODULE M ----\nEXTENDS Integers, Sequences\nVARIABLES a, b, c\nF(op(_)) == op(<<1, 2>>)\nInit == a = Head(<<1, 2>>) /\\ b = F(Head) /\\ c = (-1 \\in Nat)\nNext == UNCHANGED <<a, b, c>>\nInv == a = 1 /\\ b = 1 /\\ ~c\n====\n";
const FORMS_CFG: &str =
    "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Nat <- Int\nCONSTANT Head <- Len\n";

#[test]
fn a_replaced_standard_operator_is_its_replacement_on_every_backend() {
    assert_verdict(
        "StdAlias",
        ALIAS,
        ALIAS_CFG,
        &[],
        Verdict::Violated(12, "Inv"),
    );
    assert_verdict(
        "StdForms",
        FORMS,
        FORMS_CFG,
        &[],
        Verdict::Violated(12, "Inv"),
    );
    // forced onto the interpreter, which a cold check's tier 0 may promote away from
    for (what, tla, cfg, state) in [
        ("StdAlias", ALIAS, ALIAS_CFG, &[("x", "-1")][..]),
        (
            "StdForms",
            FORMS,
            FORMS_CFG,
            &[("a", "2"), ("b", "2"), ("c", "TRUE")][..],
        ),
    ] {
        let dir = tempfile::tempdir().expect("temp dir");
        let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
        let (code, v) = check(&spec, &conf, "interp", &["--no-cache".to_string()]);
        assert_eq!(code, Some(12), "{what} on interp: {v}");
        assert_eq!(v["cpu_backend"], "interp", "{what}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{what}: {v}");
        let trace = v["trace"].as_array().expect("a trace");
        assert_eq!(trace.len(), 1, "{what}: {v}");
        for (var, val) in state {
            assert_eq!(trace[0]["tla"][var], *val, "{what} {var}: {v}");
        }
    }
}
