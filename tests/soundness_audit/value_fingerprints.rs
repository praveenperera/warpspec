//! `TLCExt!TLCFP`: TLC deep-normalizes its argument and fingerprints the members of each set,
//! function, record and tuple in its own order, however it holds the value, so an interval,
//! a lazy set or a function over an interval has the fingerprint of the enumeration, tuple or
//! record it equals. The generator computes it on constants and tier 0 on states, and
//! the compiled tiers refuse a state's rather than guess it

use crate::harness::AUTO_COLD;
use crate::support::{Verdict, assert_verdict, assert_verdict_past, check_modes};

const CFG: &str = "INIT Init\nNEXT Next\n";

/// The module `M` with one variable `x` that stays 0, beside `body`
fn spec(body: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, FiniteSets, Sequences, TLC, TLCExt\nVARIABLE x\n{body}\nInit == x = 0\nNext == UNCHANGED x\n====\n"
    )
}

/// TLC 2026.11.28 passes every ASSUME (exit 0, 1 distinct and 2 generated states): equal
/// values held in different forms share a fingerprint, and unequal ones differ
#[test]
fn equal_values_in_any_form_share_a_fingerprint() {
    let body = r#"ASSUME TLCFP(1..3) = TLCFP({3, 1, 2})
ASSUME TLCFP(2..1) = TLCFP({})
ASSUME TLCFP(SUBSET {1, 2}) = TLCFP({{}, {1}, {2}, {1, 2}})
ASSUME TLCFP(UNION {{1}, {2, 3}}) = TLCFP(1..3)
ASSUME TLCFP({y \in 1..4 : y % 2 = 0}) = TLCFP({2, 4})
ASSUME TLCFP((1..4) \ {2}) = TLCFP({1, 3, 4})
ASSUME TLCFP(Nat \cap {1, 2}) = TLCFP({1, 2})
ASSUME TLCFP(BOOLEAN) = TLCFP({FALSE, TRUE})
ASSUME TLCFP([i \in {"a", "b"} |-> i]) = TLCFP([b |-> "b", a |-> "a"])
ASSUME TLCFP([i \in 1..2 |-> i * 10]) = TLCFP(<<10, 20>>)
ASSUME TLCFP([i \in 2..1 |-> i]) = TLCFP(<<>>)
ASSUME TLCFP([i \in {} |-> i]) = TLCFP(<<>>)
ASSUME TLCFP({[i \in 2..1 |-> i], <<>>}) = TLCFP({<<>>})
ASSUME TLCFP([{"a"} -> {1, 2}]) = TLCFP({[a |-> 1], [a |-> 2]})
ASSUME TLCFP([a : {1, 2}]) = TLCFP({[a |-> 2], [a |-> 1]})
ASSUME TLCFP({1, 2} \X {3}) = TLCFP({<<2, 3>>, <<1, 3>>})
ASSUME TLCFP(<<"b", "a">>) # TLCFP({"a", "b"})
ASSUME TLCFP({1}) # TLCFP({2})
ASSUME TLCFP(<<1, 2>>) # TLCFP(<<2, 1>>)"#;
    assert_verdict("equal forms", &spec(body), CFG, &[], Verdict::Ok(1, 2));
}

/// TLC 2026.11.28: an ASSUME that tells an interval's fingerprint from its enumeration's is
/// false (exit 10), and fingerprinting a set whose members TLC cannot compare fails (exit 10)
#[test]
fn a_fingerprint_assumption_fails_as_in_tlc() {
    assert_verdict(
        "interval against enumeration",
        &spec(r"ASSUME TLCFP(1..3) # TLCFP({3, 2, 1})"),
        CFG,
        &[],
        Verdict::Error(10),
    );
    assert_verdict(
        "incomparable members",
        &spec(r#"ASSUME TLCFP({1, "a"}) # 0"#),
        CFG,
        &[],
        Verdict::Error(10),
    );
}

/// TLC fingerprints a model value by the number SANY gave its name (TLC 2026.11.28 passes,
/// exit 0) and fails on `Nat` (exit 10, before any state); the compiled tiers know neither,
/// so they refuse both, and tier 0 refuses the model value but fails the `Nat` ASSUME as TLC
/// does
#[test]
fn a_fingerprint_warpspec_cannot_compute_is_refused() {
    assert_verdict(
        "model value",
        "---- MODULE M ----\nEXTENDS TLC, TLCExt\nCONSTANT m\nVARIABLE x\nASSUME TLCFP({m}) = TLCFP({m})\nInit == x = 0\nNext == UNCHANGED x\n====\n",
        "CONSTANT m = m\nINIT Init\nNEXT Next\n",
        &[],
        Verdict::Refused,
    );
    let nat = spec("ASSUME TLCFP(Nat) # 0");
    assert_verdict_past("Nat", &nat, CFG, &[], Verdict::Refused, Verdict::Error(10));
    for (at, (code, v)) in check_modes(&nat, CFG, &[], AUTO_COLD) {
        assert_eq!(code, Some(10), "{at}: {v}");
        assert_eq!(v["error"]["kind"], "assumption", "{at}: {v}");
        // TLC stops checking the ASSUMEs before it computes any state
        assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}: {v}");
    }
}

/// A state's fingerprint: `1..2`, then `{2}`, which TLC 2026.11.28 reports violating Inv in
/// the second state (exit 12). Tier 0 gives that; the compiled tiers refuse the spec
#[test]
fn a_states_fingerprint_is_tier0s() {
    let tla = "---- MODULE M ----\nEXTENDS Integers, TLC, TLCExt\nVARIABLE s\nInit == s = 1..2\nNext == s' = IF s = {} THEN {} ELSE {y \\in s : y > 1}\nInv == TLCFP(s) # TLCFP({2})\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    assert_verdict_past(
        "state",
        tla,
        cfg,
        &[],
        Verdict::Refused,
        Verdict::Violated(12, "Inv"),
    );
    for (at, (code, v)) in check_modes(tla, cfg, &[], AUTO_COLD) {
        assert_eq!(code, Some(12), "{at}: {v}");
        let trace: Vec<&str> = v["trace"]
            .as_array()
            .unwrap_or_else(|| panic!("{at}: no trace: {v}"))
            .iter()
            .map(|s| s["tla"]["s"].as_str().unwrap_or_default())
            .collect();
        assert_eq!(trace, ["1..2", "{2}"], "{at}: {v}");
    }
}
