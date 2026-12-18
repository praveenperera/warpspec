//! A function's domain against TLC's (TLC 2026.11.28). TLC keeps the domain a function was
//! built on, an interval as `a..b` and any other set listed, and tier 0 once held every
//! function on `1..n` as a tuple, so `ToString(DOMAIN x)` printed `1..2` for
//! `[i \in {1, 2} |-> 0]` and passed an invariant TLC fails; the compiled tiers refuse
//! `ToString` of an integer set

use serde_json::json;

use crate::harness::{AUTO_COLD, counts, json, run};
use crate::support::{BACKENDS, Expect, Tlc, arg, assert_every_run, assert_promoted, write_spec};

#[test]
fn a_function_keeps_the_form_of_the_domain_it_was_built_on() {
    let tier0_only = |want| Expect {
        tier0: want,
        compiled: Tlc::Refused,
        compact: Tlc::Refused,
    };
    // x = <<0, 0>> built on {1, 2}, whose domain TLC prints as {1, 2}
    let init = [json!({ "x": [0, 0] })];
    let cases = [
        ("DomainFalsePass", Tlc::Violated("Inv", &init)),
        ("DomainStyle", Tlc::Passed((1, 2, 1))),
        // every form TLC gives a domain, in constants and across a state's steps
        ("DomainForms", Tlc::Passed((4, 5, 4))),
    ];
    for (module, want) in cases {
        assert_every_run(module, &[], &tier0_only(want));
        assert_promoted(module, &want);
    }
}

/// TLC's `RandomElement` on a `SetOfFcnsValue` lists its domain keys (`{1, 2}` rather than
/// `1..2`), normalizes drawn `SetOfRcdsValue` fields in intern order, and preserves interval
/// domains when drawing from products or unions (`1..2`). Tier 0 and `interp` match TLC (exit 0,
/// `(1, 2, 1)`); explicit compiled backends stop cleanly with an unsupported generation refusal
#[test]
fn random_element_function_domain_is_listed_across_backends() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE RandFunDomAudit ----\n\
EXTENDS Integers, TLC\n\
ASSUME\n\
  /\\ ToString(DOMAIN RandomElement([1..2 -> {0}])) = \"{1, 2}\"\n\
  /\\ ToString(DOMAIN RandomElement([1..0 -> {0}])) = \"{}\"\n\
  /\\ ToString(DOMAIN (RandomElement([1..2 -> [1..2 -> {0}]]))[1]) = \"{1, 2}\"\n\
  /\\ ToString(DOMAIN (RandomElement([a: [1..2 -> {0}]])).a) = \"{1, 2}\"\n\
  /\\ ToString(DOMAIN (RandomElement([1..2 -> {0}] \\X {1}))[1]) = \"{1, 2}\"\n\
  /\\ ToString(RandomElement([b: {1}, a: {2}])) = \"[a |-> 2, b |-> 1]\"\n\
  /\\ ToString(DOMAIN RandomElement({0} \\X {1})) = \"1..2\"\n\
  /\\ ToString(DOMAIN RandomElement([1..2 -> {0}] \\cup [1..2 -> {1}])) = \"1..2\"\n\
VARIABLE x\n\
Init == x = 0\n\
Next == x' = x\n\
====\n";
    let cfg = "INIT Init\nNEXT Next\n";
    let (spec, conf) = write_spec(dir.path(), "RandFunDomAudit", tla, cfg);
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        if b == AUTO_COLD || b == "interp" {
            assert_eq!(out.status.code(), Some(0), "{b}: {v}");
            assert_eq!(v["result"], "ok", "{b}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "{b}: {v}");
        } else {
            assert_eq!(out.status.code(), Some(1), "{b}: {v}");
            assert_eq!(v["result"], "stopped", "{b}: {v}");
            assert_eq!(v["error"]["kind"], "generation", "{b}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{b}: {v}");
            assert!(v["stats"].is_null(), "{b}: {v}");
            assert_eq!(v["prints"], json!([]), "{b}: {v}");
        }
    }
}

/// TLC prints `DOMAIN <<x, 2>>` and `1..2` as `1..2`, never `{1, 2}`. Tier 0 and `interp` match
/// TLC's exact prints and counts (`(2, 3, 2)`), while explicit compiled backends either match TLC
/// or stop cleanly with an unsupported generation refusal
#[test]
fn print_of_domain_and_interval_never_diverges_from_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE PrintIntSetFormAudit ----\n\
EXTENDS Integers, TLC\n\
VARIABLE x\n\
Init == x = 0\n\
Next == x' = 1 - x /\\ PrintT(DOMAIN <<x, 2>>) /\\ PrintT(1..2) /\\ PrintT({1, 2})\n\
====\n";
    let cfg = "INIT Init\nNEXT Next\n";
    let (spec, conf) = write_spec(dir.path(), "PrintIntSetFormAudit", tla, cfg);
    let want_prints = json!(["1..2", "1..2", "{1, 2}", "1..2", "1..2", "{1, 2}"]);
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        if b == AUTO_COLD || b == "interp" {
            assert_eq!(out.status.code(), Some(0), "{b}: {v}");
            assert_eq!(v["result"], "ok", "{b}: {v}");
            assert_eq!(counts(&v), (2, 3, 2), "{b}: {v}");
            assert_eq!(v["prints"], want_prints, "{b}: {v}");
        } else if v["result"] == "ok" {
            assert_eq!(out.status.code(), Some(0), "{b}: {v}");
            assert_eq!(counts(&v), (2, 3, 2), "{b}: {v}");
            assert_eq!(v["prints"], want_prints, "{b}: {v}");
        } else {
            assert_eq!(out.status.code(), Some(1), "{b}: {v}");
            assert_eq!(v["result"], "stopped", "{b}: {v}");
            assert_eq!(v["error"]["kind"], "generation", "{b}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{b}: {v}");
            assert!(v["stats"].is_null(), "{b}: {v}");
            assert_eq!(v["prints"], json!([]), "{b}: {v}");
        }
    }
}
