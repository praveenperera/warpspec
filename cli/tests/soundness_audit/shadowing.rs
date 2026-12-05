//! A local copy of a standard or proof module, found before the built-in one as SANY finds
//! it, which the generator would skip though TLC loads it: a modified copy is refused, and an
//! unmodified or theorem-only one checks as the built-in module does

use std::path::Path;

use serde_json::Value;

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// Counts to 3 and stops: TLC finds 4 distinct states, 4 generated, depth 4
const COUNTER: &str = "---- MODULE Counter ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == x <= 3\n====\n";

/// `COUNTER` extending TLAPS as well
const COUNTER_TLAPS: &str = "---- MODULE Counter ----\nEXTENDS Naturals, TLAPS\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == x <= 3\n====\n";

/// The default backend, whose tier 0 runs only on a cold check, which hands what it refuses
/// to the compiled model, so its refusals are the generator's
const AUTO: &str = "auto";

/// The tier-0 interpreter alone, which refuses a local copy it would ignore with its own
/// message
const INTERP: &str = "interp";

/// `warpspec check` of the spec in `dir` on `backend`, with its exit code and JSON report;
/// cold, so the default backend runs tier 0 first
fn check(dir: &Path, tla: &str, backend: &str) -> (Option<i32>, Value) {
    let (p, c) = write_spec(dir, "Counter", tla, CFG);
    let mut args = vec!["check", arg(&p), arg(&c), "--cpu", "--cpu-backend", backend];
    args.extend(["--json"]);
    if matches!(backend, AUTO | INTERP) {
        args.push("--no-cache");
    }
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// A check the interpreter refused for the local copy of `module`
fn assert_interp_refused(module: &str, (code, v): (Option<i32>, Value)) {
    assert_eq!(code, Some(1), "{module}: {v}");
    assert_eq!(v["error"]["kind"], "generation", "{module}: {v}");
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(
        message.contains(&format!("the local copy of the standard module {module}")),
        "{module}: {message}"
    );
}

/// The spec `tla` checked beside the local module `module` with text `text`
fn beside(module: &str, text: &str, tla: &str, backend: &str) -> (Option<i32>, Value) {
    let dir = tempfile::tempdir().expect("a temporary directory");
    std::fs::write(dir.path().join(format!("{module}.tla")), text).expect("write the module");
    check(dir.path(), tla, backend)
}

/// A check the generator refused, with a message naming the local file and the reason
fn assert_refused(module: &str, (code, v): (Option<i32>, Value), reason: &str, backend: &str) {
    assert_eq!(code, Some(1), "{module} on {backend}: {v}");
    assert_eq!(v["result"], "stopped", "{module} on {backend}: {v}");
    assert_eq!(
        v["error"]["kind"], "generation",
        "{module} on {backend}: {v}"
    );
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(
        message.contains(&format!("{module}.tla: {reason}")),
        "{module} on {backend}: {message}"
    );
}

/// The built-in text of standard module `module` with `from` replaced by `to`
fn modified(module: &str, from: &str, to: &str) -> String {
    let text = warpspec_syntax::standard_source(module).expect("a built-in module");
    assert!(text.contains(from), "{module} defines {from}");
    text.replacen(from, to, 1)
}

/// A modified local Naturals or Sequences is loaded by TLC, but the generator would evaluate
/// the built-in module natively in its place: TLC still binds its Java `+` and `Len` by
/// module name, yet fails on the copy's `ASSUME FALSE` (exit 10) where the built-in Naturals
/// passes
#[test]
fn modified_local_standard_modules_are_refused() {
    let sequences = "---- MODULE Counter ----\nEXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = Len(<<>>)\nNext == x < 3 /\\ x' = x + 1\nInv == x <= 7\n====\n";
    let cases = [
        (
            "Naturals",
            modified("Naturals", "a+b       == {a, b}", "a+b       == 0"),
            COUNTER,
        ),
        (
            "Naturals",
            modified(
                "Naturals",
                "a .. b    ==  {a, b}",
                "a .. b    ==  {a, b}\nASSUME FALSE",
            ),
            COUNTER,
        ),
        (
            "Sequences",
            modified(
                "Sequences",
                "Len(s) == CHOOSE n \\in Nat : DOMAIN s = 1..n",
                "Len(s) == 7",
            ),
            sequences,
        ),
    ];
    for backend in BACKENDS.into_iter().chain([AUTO]) {
        for (module, text, tla) in &cases {
            assert_refused(
                module,
                beside(module, text, tla, backend),
                &format!(
                    "local copy of standard module {module} differs from the built-in one; the generator evaluates the built-in {module} natively and would ignore the copy"
                ),
                backend,
            );
        }
    }
    for (module, text, tla) in &cases {
        assert_interp_refused(module, beside(module, text, tla, INTERP));
    }
}

/// A local proof module's ASSUME, an operator it defines that the generator evaluates itself,
/// or a print TLC makes at startup would be skipped with the module: TLC fails on the ASSUME
/// (exit 10), with TLAPS's `a + b == 0` finds 1 distinct state where the built-in `+` counts
/// on, with its `Range(s) == {0}` finds `Range(<<1>>) # {0}` FALSE (exit 151), and prints
/// "hi" for its uncalled `Hello == PrintT("hi")`
#[test]
fn local_proof_modules_with_assumptions_or_standard_operators_are_refused() {
    let cases = [
        (
            "---- MODULE TLAPS ----\nASSUME FALSE\n====\n",
            COUNTER_TLAPS,
            "local proof module TLAPS contains an ASSUME, which the generator skips",
        ),
        (
            "---- MODULE TLAPS ----\na + b == 0\n====\n",
            "---- MODULE Counter ----\nEXTENDS TLAPS\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1\nInv == TRUE\n====\n",
            "local proof module TLAPS defines operator +, which the generator only evaluates as a standard operator",
        ),
        (
            "---- MODULE TLAPS ----\nRange(s) == {0}\n====\n",
            "---- MODULE Counter ----\nEXTENDS Naturals, TLAPS\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == Range(<<1>>) # {0}\n====\n",
            "local proof module TLAPS defines Range, which shadows an operator the generator evaluates itself",
        ),
        (
            "---- MODULE TLAPS ----\nEXTENDS TLC\nHello == PrintT(\"hi\")\n====\n",
            COUNTER_TLAPS,
            "local proof module TLAPS EXTENDS TLC, and TLC evaluates its definitions at startup",
        ),
    ];
    for backend in BACKENDS.into_iter().chain([AUTO]) {
        for (text, tla, reason) in cases {
            assert_refused(
                "TLAPS",
                beside("TLAPS", text, tla, backend),
                reason,
                backend,
            );
        }
    }
    for (text, tla, _) in cases {
        assert_interp_refused("TLAPS", beside("TLAPS", text, tla, INTERP));
    }
}

/// The built-in Naturals copied beside the spec, or a TLAPS holding only a theorem, leaves
/// nothing for the generator to ignore: the check finds what it finds without them
#[test]
fn unmodified_or_theorem_only_local_copies_check_as_the_built_in_modules() {
    let naturals = warpspec_syntax::standard_source("Naturals").expect("the built-in Naturals");
    let theorems = "---- MODULE TLAPS ----\nTHEOREM T == TRUE = TRUE\nOBVIOUS\n====\n";
    for backend in BACKENDS.into_iter().chain([AUTO, INTERP]) {
        for (module, text, tla) in [
            ("Naturals", naturals, COUNTER),
            ("TLAPS", theorems, COUNTER_TLAPS),
        ] {
            // the interpreter refuses any copy that is not the built-in text, which the
            // default backend then hands to the compiled model
            if backend == INTERP && module == "TLAPS" {
                assert_interp_refused(module, beside(module, text, tla, backend));
                continue;
            }
            let alone = tempfile::tempdir().expect("a temporary directory");
            let (code, base) = check(alone.path(), tla, backend);
            assert_eq!(code, Some(0), "{module} on {backend}: {base}");
            assert_eq!(base["result"], "ok", "{module} on {backend}: {base}");
            assert_eq!(counts(&base), (4, 4, 4), "{module} on {backend}: {base}");
            let (code, v) = beside(module, text, tla, backend);
            assert_eq!(code, Some(0), "{module} on {backend}: {v}");
            assert_eq!(v["result"], base["result"], "{module} on {backend}: {v}");
            assert_eq!(counts(&v), counts(&base), "{module} on {backend}: {v}");
        }
    }
}

/// A LOCAL definition is its own module's: `LOCAL Len(s) == 0` in a helper the spec extends
/// leaves the spec's Len Sequences', so x = Len(<<1>>) is 1 and violates Inv on the initial
/// state (exit 12), where one namespace once read the helper's Len everywhere and passed.
/// The interpreter, which holds one namespace, refuses it, and the default backend hands it
/// to the compiled model
#[test]
fn a_local_definition_stays_in_its_module() {
    let helper = "---- MODULE Helper ----\nLOCAL Len(s) == 0\nH == Len(<<1, 2>>)\n====\n";
    let tla = "---- MODULE Counter ----\nEXTENDS Sequences, Helper\nVARIABLE x\nInit == x = Len(<<1>>)\nNext == UNCHANGED x\nInv == x = 0\n====\n";
    for backend in BACKENDS.into_iter().chain([AUTO, INTERP]) {
        let (code, v) = beside("Helper", helper, tla, backend);
        if backend == INTERP {
            assert_eq!(code, Some(1), "{backend}: {v}");
            let message = v["error"]["message"].as_str().expect("a message");
            assert!(
                message.contains("Len, which a module defines LOCALly"),
                "{message}"
            );
            continue;
        }
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
        assert_eq!(v["trace"][0]["vars"]["x"], 1, "{backend}: {v}");
    }
}

/// A spec's own definition named after an operator the evaluator computes, which no module it
/// extends defines, is the one TLC evaluates: `Range(s) == {0}` makes the invariant FALSE
/// once x = 1, and `Len(s) == s[1] + 1` is 2 there, each violated with trace x = 0, 1, where
/// the evaluator's own Range and Len once passed
#[test]
fn a_spec_s_own_definition_of_a_native_name_is_evaluated() {
    let range = "---- MODULE Counter ----\nEXTENDS Naturals\nVARIABLE x\nRange(s) == {0}\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == Range(<<x + 1>>) = {0} => x < 1\n====\n";
    let len = "---- MODULE Counter ----\nEXTENDS Naturals\nVARIABLE x\nLen(s) == s[1] + 1\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\nInv == Len(<<x>>) # 2\n====\n";
    for backend in BACKENDS {
        for tla in [range, len] {
            let dir = tempfile::tempdir().expect("a temporary directory");
            let (code, v) = check(dir.path(), tla, backend);
            assert_eq!(code, Some(12), "{backend}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
            let xs: Vec<i64> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| s["vars"]["x"].as_i64().expect("x"))
                .collect();
            assert_eq!(xs, [0, 1], "{backend}: {v}");
        }
    }
}

/// A CommunityModules module the spec supplies itself, as a local `Functions.tla` or a nested
/// module, is the one TLC evaluates, not the evaluator's native Range: with `Range(s) == {0}`
/// the local file violates Inv on the initial state x = 0 (exit 12), since TLC evaluates
/// `Range(<<x + 1>>)` on states though Range ignores its argument, and the nested module makes
/// the constant invariant FALSE at startup (exit 151)
#[test]
fn a_spec_s_own_community_module_is_evaluated() {
    let functions = "---- MODULE Functions ----\nRange(s) == {0}\n====\n";
    let local = "---- MODULE Counter ----\nEXTENDS Naturals, Functions\nVARIABLE x\nInit == x = 0\nNext == x < 1 /\\ x' = x + 1\nInv == Range(<<x + 1>>) # {0}\n====\n";
    let inner = "---- MODULE Counter ----\nEXTENDS Naturals\n---- MODULE Functions ----\nRange(s) == {0}\n====\nINSTANCE Functions\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == Range(<<1>>) # {0}\n====\n";
    for backend in BACKENDS {
        let (code, v) = beside("Functions", functions, local, backend);
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
        let xs: Vec<i64> = v["trace"]
            .as_array()
            .expect("a trace")
            .iter()
            .map(|s| s["vars"]["x"].as_i64().expect("x"))
            .collect();
        assert_eq!(xs, [0], "{backend}: {v}");

        let dir = tempfile::tempdir().expect("a temporary directory");
        let (code, v) = check(dir.path(), inner, backend);
        assert_eq!(code, Some(151), "{backend}: {v}");
        assert_eq!(v["error"]["kind"], "config", "{backend}: {v}");
    }
}

/// TLC computes a definition once at startup only when a bound on its level that counts every
/// name and argument is constant. A spec's own TLCGet or TLCSet, without EXTENDS TLC, is
/// constant, so a FALSE invariant through it is TLC's startup error (exit 151) even with no
/// initial state, while ENABLED, a temporal operator, a prime, UNCHANGED or `\cdot` in an
/// argument Range ignores raises the bound, so the invariant is checked on x = 0 (exit 12),
/// or on no state at all when Init has none (exit 0)
#[test]
fn startup_constants_follow_tlcs_level_bound() {
    let spec = |defs: &str, inv: &str, init: &str| {
        format!(
            "---- MODULE Counter ----\nEXTENDS Naturals\nVARIABLE x\n{defs}\nTypeOK == x \\in 0..1\nInv == {inv}\nInit == {init}\nNext == UNCHANGED x\n====\n"
        )
    };
    let typed = "INIT Init\nNEXT Next\nINVARIANT Inv\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let range = "Range(s) == {0}";
    let cases = [
        (spec("TLCGet(s) == FALSE", "TLCGet(0)", r"x \in {}"), 151),
        (
            spec("TLCSet(s, t) == FALSE", "TLCSet(0, 0)", r"x \in {}"),
            151,
        ),
        (spec("TLCGet(s) == FALSE", "TLCGet(0)", "x = 0"), 151),
        (spec(range, "Range(ENABLED TRUE) # {0}", "x = 0"), 12),
        (spec(range, "Range(<>TRUE) # {0}", "x = 0"), 12),
        (spec(range, "Range(TRUE') # {0}", "x = 0"), 12),
        (spec(range, "Range(UNCHANGED 1) # {0}", "x = 0"), 12),
        (spec(range, r"Range(TRUE \cdot TRUE) # {0}", "x = 0"), 12),
        (spec(range, "Range(ENABLED TRUE) # {0}", r"x \in {}"), 0),
        (spec(range, "Range(1) # {0}", "x = 0"), 151),
    ];
    for backend in BACKENDS {
        for (tla, exit) in &cases {
            let dir = tempfile::tempdir().expect("a temporary directory");
            let (p, c) = write_spec(dir.path(), "Counter", tla, typed);
            let out = run(&[
                "check",
                arg(&p),
                arg(&c),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(*exit), "{tla} on {backend}: {v}");
            match exit {
                151 => assert_eq!(v["error"]["kind"], "config", "{tla} on {backend}: {v}"),
                12 => {
                    assert_eq!(v["violation"]["property"], "Inv", "{tla} on {backend}: {v}");
                    assert_eq!(v["trace"][0]["vars"]["x"], 0, "{tla} on {backend}: {v}");
                    assert_eq!(
                        v["trace"].as_array().map(Vec::len),
                        Some(1),
                        "{tla} on {backend}: {v}"
                    );
                }
                _ => assert_eq!(counts(&v), (0, 0, 0), "{tla} on {backend}: {v}"),
            }
        }
    }
}
