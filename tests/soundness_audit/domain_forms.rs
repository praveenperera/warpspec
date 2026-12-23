//! A function's domain against TLC's (TLC 2026.11.28). TLC keeps the domain a function was
//! built on, an interval as `a..b` and any other set listed, and tier 0 once held every
//! function on `1..n` as a tuple, so `ToString(DOMAIN x)` printed `1..2` for
//! `[i \in {1, 2} |-> 0]` and passed an invariant TLC fails; the compiled tiers refuse
//! `ToString` of an integer set

use serde_json::json;

use crate::gen_error_class::{Answer, Decline, forced};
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

/// TLC distinguishes interval (`1..2`) and listed (`{1, 2}`) integer sets in `PrintT`, `Print`,
/// and `ToString` across `1..2`, `{1, 2}`, `TLCEval(1..2)`, `DOMAIN` of tuples and functions,
/// unions with `{}`, tuples, records, and singleton sets of sets (`(2, 3, 2)`). Proven forms
/// match TLC on every backend (`AUTO_COLD`, `jit`, `rustc`, `interp`), while ambiguous forms
/// (`IF x = 0 THEN 1..2 ELSE {1, 2}` and `TLCEval({1..2})`) match TLC on `AUTO_COLD` and
/// `interp` and refuse cleanly with an unsupported generation stop on explicit compiled backends
#[test]
fn print_of_domain_and_interval_never_diverges_from_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "---- MODULE PrintIntSetFormAudit ----\n\
EXTENDS Integers, TLC\n\
VARIABLE x\n\
Init == x = 0\n\
Next ==\n\
  /\\ x' = 1 - x\n\
  /\\ PrintT(DOMAIN <<x, 2>>)\n\
  /\\ PrintT(1..2)\n\
  /\\ PrintT({1, 2})\n\
  /\\ PrintT(TLCEval(1..2))\n\
  /\\ PrintT(DOMAIN [i \\in 1..2 |-> x])\n\
  /\\ PrintT(DOMAIN [i \\in {1, 2} |-> x])\n\
  /\\ PrintT({} \\cup (1..2))\n\
  /\\ PrintT((1..2) \\cup {})\n\
  /\\ PrintT(<<1..2, {1, 2}, DOMAIN <<x, 2>>, TLCEval(1..2)>>)\n\
  /\\ PrintT([a |-> 1..2, b |-> {1, 2}])\n\
  /\\ PrintT({1..2})\n\
  /\\ PrintT({{1, 2}})\n\
  /\\ Print(1..2, {1, 2}) = {1, 2}\n\
  /\\ ToString(TLCEval(1..2)) = \"{1, 2}\"\n\
  /\\ ToString(1..2) = \"1..2\"\n\
  /\\ ToString(DOMAIN <<x, 2>>) = \"1..2\"\n\
  /\\ ToString(DOMAIN [i \\in 1..2 |-> x]) = \"1..2\"\n\
  /\\ ToString(DOMAIN [i \\in {1, 2} |-> x]) = \"{1, 2}\"\n\
====\n";
    let cfg = "INIT Init\nNEXT Next\n";
    let (spec, conf) = write_spec(dir.path(), "PrintIntSetFormAudit", tla, cfg);
    let step = [
        "1..2",
        "1..2",
        "{1, 2}",
        "{1, 2}",
        "1..2",
        "{1, 2}",
        "1..2",
        "{1, 2}",
        "<<1..2, {1, 2}, 1..2, {1, 2}>>",
        "[a |-> 1..2, b |-> {1, 2}]",
        "{1..2}",
        "{{1, 2}}",
        "1..2  {1, 2}",
    ];
    let want_prints: Vec<&str> = step.iter().chain(step.iter()).copied().collect();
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
        if forced(b) {
            Decline::JavaText.assert(b, out.status.code(), &v);
            continue;
        }
        let answer = Answer::new(0, (2, 3, 2)).prints(&want_prints);
        answer.assert(b, out.status.code(), &v);
        assert_eq!(v["result"], "ok", "{b}: {v}");
    }

    let amb_tla = "---- MODULE PrintAmbiguousIntSetAudit ----\n\
EXTENDS Integers, TLC\n\
VARIABLE x\n\
Init == x = 0\n\
Next == x' = 1 - x /\\ PrintT(IF x = 0 THEN 1..2 ELSE {1, 2}) /\\ PrintT(TLCEval({1..2}))\n\
====\n";
    let (amb_spec, amb_conf) = write_spec(dir.path(), "PrintAmbiguousIntSetAudit", amb_tla, cfg);
    let amb_prints = json!(["1..2", "{1..2}", "{1, 2}", "{1..2}"]);
    for b in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            arg(&amb_spec),
            arg(&amb_conf),
            "--cpu",
            "--cpu-backend",
            b,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        if b == AUTO_COLD || b == "interp" {
            assert_eq!(out.status.code(), Some(0), "ambiguous {b}: {v}");
            assert_eq!(v["result"], "ok", "ambiguous {b}: {v}");
            assert_eq!(counts(&v), (2, 3, 2), "ambiguous {b}: {v}");
            assert_eq!(v["prints"], amb_prints, "ambiguous {b}: {v}");
        } else {
            assert_eq!(out.status.code(), Some(1), "ambiguous {b}: {v}");
            assert_eq!(v["result"], "stopped", "ambiguous {b}: {v}");
            assert_eq!(v["error"]["kind"], "generation", "ambiguous {b}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "ambiguous {b}: {v}");
            assert!(v["stats"].is_null(), "ambiguous {b}: {v}");
            assert_eq!(v["prints"], json!([]), "ambiguous {b}: {v}");
        }
    }
}
