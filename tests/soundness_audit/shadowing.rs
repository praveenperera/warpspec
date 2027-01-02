//! A local copy of a standard or proof module, found before the built-in one as SANY finds
//! it, which the generator would skip though TLC loads it: a modified copy is refused, and an
//! unmodified or theorem-only one checks as the built-in module does

use std::path::Path;

use serde_json::Value;

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, Tlc, arg, assert_report, write_spec};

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
    assert_eq!(
        v["error"]["reason"], "unsupported",
        "{module} on {backend}: {v}"
    );
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(
        message.contains(&format!(
            "the local copy of the standard module {module}: {reason}"
        )),
        "{module} on {backend}: {message}"
    );
}

/// A check refused for the local copy of `module`, some of whose operators TLC computes in Java
fn assert_java_copy_refused(module: &str, (code, v): (Option<i32>, Value), backend: &str) {
    let at = format!("{module} on {backend}");
    let v = assert_report(&at, code, v, &Tlc::Unsupported);
    assert_eq!(v["error"]["kind"], "generation", "{at}: {v}");
    let message = v["error"]["message"].as_str().expect("a message");
    assert!(
        message.contains(&format!("the local copy of the module {module}, ")),
        "{at}: {message}"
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

/// A local copy that differs from the built-in module only in its comments, as the
/// Examples' `ewd998/Folds.tla` drops CommunityModules' header comment, or in the spaces
/// between two tokens of no junction list is the module TLC loads either way, so it checks as
/// the built-in one does: Counter finds 4 distinct of 4 generated states, depth 4, and
/// `IsInjective` holds (1 distinct of 2 generated, depth 1)
#[test]
fn comment_only_local_copies_check_as_the_built_in_modules() {
    let naturals = warpspec_syntax::standard_source("Naturals").expect("the built-in Naturals");
    let header = naturals.find('\n').expect("the module header") + 1;
    let commented = format!(
        "{}(* a note on the copy *)\n\\* and another\n{}",
        &naturals[..header],
        &naturals[header..]
    );
    let functions = std::fs::read_to_string(
        crate::harness::repo().join("third_party/CommunityModules/modules/Functions.tla"),
    )
    .expect("CommunityModules' Functions");
    let start = functions.find("(****").expect("the header comment");
    let end = functions.find("EXTENDS").expect("the EXTENDS");
    let trimmed = format!("{}{}", &functions[..start], &functions[end..]);
    let func_spec = "---- MODULE Counter ----\nEXTENDS Naturals, Functions\nVARIABLE x\nInit == x = [i \\in 1..2 |-> i]\nNext == UNCHANGED x\nInv == IsInjective(x)\n====\n";
    let shifted = modified("Naturals", "a+b       == {a, b}", "a+b        == {a, b}");
    for backend in BACKENDS.into_iter().chain([AUTO, INTERP]) {
        let (code, v) = beside("Naturals", &commented, COUNTER, backend);
        assert_eq!(code, Some(0), "commented Naturals on {backend}: {v}");
        assert_eq!(
            counts(&v),
            (4, 4, 4),
            "commented Naturals on {backend}: {v}"
        );
        let (code, v) = beside("Functions", &trimmed, func_spec, backend);
        assert_eq!(code, Some(0), "trimmed Functions on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "trimmed Functions on {backend}: {v}");
        let (code, v) = beside("Naturals", &shifted, COUNTER, backend);
        assert_eq!(code, Some(0), "shifted Naturals on {backend}: {v}");
        assert_eq!(counts(&v), (4, 4, 4), "shifted Naturals on {backend}: {v}");
    }
}

/// A LOCAL definition is its own module's: `LOCAL Len(s) == 0` in a helper the spec extends
/// leaves the spec's Len Sequences', so x = Len(<<1>>) is 1 and violates Inv on the initial
/// state (exit 12), where one namespace once read the helper's Len everywhere and passed
#[test]
fn a_local_definition_stays_in_its_module() {
    let helper = "---- MODULE Helper ----\nLOCAL Len(s) == 0\nH == Len(<<1, 2>>)\n====\n";
    let tla = "---- MODULE Counter ----\nEXTENDS Sequences, Helper\nVARIABLE x\nInit == x = Len(<<1>>)\nNext == UNCHANGED x\nInv == x = 0\n====\n";
    for backend in BACKENDS.into_iter().chain([AUTO, INTERP]) {
        let (code, v) = beside("Helper", helper, tla, backend);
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

/// A local copy of a module whose operators TLC replaces with Java, `Bags` from tla2tools or
/// `Functions` from CommunityModules: TLC binds the Java by module and operator name, so it
/// ignores the copy's definitions. A copy that changes one is refused. An unmodified copy checks
/// as TLC does, and so does one that keeps every built-in definition and adds its own, whether
/// the spec leaves them alone or calls them (exit 12 on the initial state)
#[test]
fn local_copies_of_java_modules_keep_tlcs_operators() {
    let functions = std::fs::read_to_string(
        crate::harness::repo().join("third_party/CommunityModules/modules/Functions.tla"),
    )
    .expect("CommunityModules' Functions");
    let bags = warpspec_syntax::standard_source("Bags").expect("the built-in Bags");
    // TLC's Java SetToBag gives each element one copy, whatever the copy says: violated by
    // the initial state (exit 12)
    let bag_spec = "---- MODULE Counter ----\nEXTENDS Naturals, Bags\nVARIABLE x\nInit == x = SetToBag({1, 2})\nNext == UNCHANGED x\nInv == x[1] = 2\n====\n";
    // TLC's Java IsInjective holds on [i \in 1..2 |-> i]: no error (exit 0), 1 distinct of 2
    // generated states, depth 1
    let func_spec = "---- MODULE Counter ----\nEXTENDS Naturals, Functions\nVARIABLE x\nInit == x = [i \\in 1..2 |-> i]\nNext == UNCHANGED x\nInv == IsInjective(x)\n====\n";
    let refused = [
        (
            "Bags",
            bags.replacen(
                "SetToBag(S) == [e \\in S |-> 1]",
                "SetToBag(S) == [e \\in S |-> 2]",
                1,
            ),
            bag_spec,
        ),
        (
            "Functions",
            functions.replacen(
                "IsInjective(f) == \\A a,b \\in DOMAIN f : f[a] = f[b] => a = b",
                "IsInjective(f) == FALSE",
                1,
            ),
            func_spec,
        ),
    ];
    for backend in BACKENDS {
        for (module, text, tla) in &refused {
            let base = if *module == "Bags" {
                bags
            } else {
                functions.as_str()
            };
            assert_ne!(text, base, "{module} defines the replaced operator");
            assert_java_copy_refused(module, beside(module, text, tla, backend), backend);
        }
        let end = bags.find("\n====").expect("the module's end");
        let extended = format!(
            "{}\nOwnHelper == 1\nOwnSize(B) == BagCardinality(B) + OwnHelper{}",
            &bags[..end],
            &bags[end..]
        );
        let calling = bag_spec.replace("x[1] = 2", "OwnSize(x) # 3");
        for tla in [bag_spec, &calling] {
            let (code, v) = beside("Bags", &extended, tla, backend);
            assert_eq!(code, Some(12), "extended Bags on {backend}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
            // TLC prints no totals where an initial state violates an invariant
            for totals in ["stats", "stopped_bfs", "compiled_bfs"] {
                assert!(v[totals].is_null(), "{totals} on {backend}: {v}");
            }
            let trace = v["trace"].as_array().expect("a trace");
            assert_eq!(trace.len(), 1, "{backend}: {v}");
            assert_eq!(trace[0]["tla"]["x"], "<<1, 1>>", "{backend}: {v}");
        }
        let (code, v) = beside("Functions", &functions, func_spec, backend);
        assert_eq!(code, Some(0), "unmodified Functions on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{backend}: {v}");
    }
}

/// A local `Bags.tla` whose tokens are spaced another way is the built-in module. TLC answers
/// each copy with no error (exit 0), 2 states generated, 1 distinct, depth 1. The copy whose
/// second conjunct moves into the first reads as another text and is refused
#[test]
fn a_java_module_copy_may_space_its_tokens_another_way() {
    let bags = warpspec_syntax::standard_source("Bags").expect("the built-in Bags");
    let tla = "---- MODULE Counter ----\nEXTENDS Naturals, Bags\nVARIABLE x\nASSUME BagToSet(SetToBag({1, 2})) = {1, 2}\nInit == x = 0\nNext == x' = x\nInv == SetToBag({1}) \\sqsubseteq SetToBag({1, 2})\n====\n";
    let first = "\n  /\\ (DOMAIN B1) \\subseteq (DOMAIN B2)";
    let second = "\n  /\\ \\A e \\in DOMAIN B1 : B1[e] \\leq B2[e]";
    let moved = |text: &str, conjunct: &str| {
        assert_eq!(text.matches(conjunct).count(), 1, "{conjunct}");
        text.replace(conjunct, &conjunct.replace("\n  ", "\n    "))
    };
    let one_space = bags.replacen("IsABag(B) ==", "IsABag(B)  ==", 1);
    assert_ne!(one_space, bags);
    let whole_list = moved(&moved(bags, first), second);
    for backend in BACKENDS {
        for text in [&one_space, &whole_list] {
            let (code, v) = beside("Bags", text, tla, backend);
            assert_eq!(code, Some(0), "{backend}: {v}");
            assert_eq!(v["result"], "ok", "{backend}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "{backend}: {v}");
        }
        let split = moved(bags, second);
        assert_java_copy_refused("Bags", beside("Bags", &split, tla, backend), backend);
    }
}

/// A Java-backed module whose `EXTENDS`/`INSTANCE` imports change (such as `Functions.tla`
/// importing `ReviewFolds` instead of `Folds`), whose imported dependency (`Folds.tla`) is
/// locally modified, or a local `SequencesExt.tla` overriding `@Evaluation` Java operators
/// (`ReplaceFirstSubSeq`, `ReplaceAllSubSeqs`) must be refused with exit 1 instead of
/// silently evaluating a different TLA+ definition from TLC's Java override
#[test]
fn java_module_with_changed_imports_or_modified_dependency_is_refused() {
    let functions = std::fs::read_to_string(
        crate::harness::repo().join("third_party/CommunityModules/modules/Functions.tla"),
    )
    .expect("CommunityModules' Functions");
    let rewired = functions.replacen(
        "EXTENDS Integers, Folds",
        "EXTENDS Integers, ReviewFolds",
        1,
    );
    assert_ne!(rewired, functions);
    let review_folds = "---- MODULE ReviewFolds ----\nMapThenFoldSet(op(_,_), base, f(_), choose(_), S) == base\n====\n";
    let fake_folds =
        "---- MODULE Folds ----\nMapThenFoldSet(op(_,_), base, f(_), choose(_), S) == base\n====\n";
    let fold_spec = "---- MODULE Counter ----\nEXTENDS Integers, Functions\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == x = 0 /\\ FoldFunction(+, 0, <<1, 2>>) = 0\n====\n";
    let seq_first_spec = "---- MODULE Counter ----\nEXTENDS SequencesExt\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == ReplaceFirstSubSeq(\"b\", \"a\", \"a\") = \"a\"\n====\n";
    let seq_all_spec = "---- MODULE Counter ----\nEXTENDS SequencesExt\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == ReplaceAllSubSeqs(\"b\", \"a\", \"a\") = \"a\"\n====\n";
    let seq_first_mod = "---- MODULE SequencesExt ----\nReplaceFirstSubSeq(r, s, t) == t\n====\n";
    let seq_all_mod = "---- MODULE SequencesExt ----\nReplaceAllSubSeqs(r, s, t) == t\n====\n";

    for backend in BACKENDS {
        // changed EXTENDS in local Functions.tla
        let dir = tempfile::tempdir().unwrap();
        std::fs::write(dir.path().join("Functions.tla"), &rewired).unwrap();
        std::fs::write(dir.path().join("ReviewFolds.tla"), review_folds).unwrap();
        assert_java_copy_refused("Functions", check(dir.path(), fold_spec, backend), backend);

        // bundled Functions.tla with modified local Folds.tla
        assert_java_copy_refused(
            "Folds",
            beside("Folds", fake_folds, fold_spec, backend),
            backend,
        );

        // SequencesExt @Evaluation Java overrides
        for (mod_text, spec) in [(seq_first_mod, seq_first_spec), (seq_all_mod, seq_all_spec)] {
            assert_java_copy_refused(
                "SequencesExt",
                beside("SequencesExt", mod_text, spec, backend),
                backend,
            );
        }
    }
}

/// A local pure-TLA+ copy of `Relation.tla` (which has no Java overrides in TLC) is evaluated
/// from its own source rather than refused or replaced with the built-in text, and `AXIOM`
/// statements are skipped during TLC's `checkAssumptions` across all CPU backends
#[test]
fn local_pure_tla_relation_and_axiom_match_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        dir.path().join("Relation.tla"),
        "---- MODULE Relation ----\nEXTENDS Naturals\nLocalRel(a) == a + 10\n====\n",
    )
    .unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "UseRelAxiom",
        r#"---- MODULE UseRelAxiom ----
EXTENDS Naturals, Relation
VARIABLE x
AXIOM Unbounded == \A f : f = f
Init == x = LocalRel(0)
Next == x < 12 /\ x' = x + 1
Inv == x >= 10
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    for b in BACKENDS {
        let out = crate::harness::run(&[
            "check",
            arg(&spec),
            arg(&cfg),
            "--cpu",
            "--tlc-ints",
            "--threads",
            "1",
            "--cpu-backend",
            b,
            "--json",
        ]);
        let v = crate::harness::json(&out);
        let at = format!("UseRelAxiom {b}: {v}");
        assert_eq!(out.status.code(), Some(0), "{at}");
        assert_eq!(v["result"], "ok", "{at}");
        assert_eq!(v["stats"]["distinct"], 3, "{at}");
        assert_eq!(v["stats"]["generated"], 3, "{at}");
    }
}

/// `FiniteSetsExt!kSubset` is overridden by TLC in Java with a lazy `KSubsetValue` whose
/// behavior on infinite bases (`kSubset(0, Nat)`), `ToString`, and argument errors differs
/// from its TLA+ definition, so both compiled and interpreter engines refuse it (exit 1)
/// rather than misreporting TLC's passing ASSUME as exit 10. A user module defining its own
/// local `kSubset` without `FiniteSetsExt` still checks as written (TLC: exit 0, 1 distinct,
/// 2 generated, depth 1)
#[test]
fn finitesetsext_ksubset_is_refused_and_local_ksubset_passes() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (ksub_spec, ksub_cfg) = write_spec(
        dir.path(),
        "KSubRefuse",
        "---- MODULE KSubRefuse ----\nEXTENDS FiniteSets, FiniteSetsExt, Integers\nASSUME Cardinality(kSubset(0, Nat)) = 1\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    for b in crate::harness::active_backends(&[crate::harness::AUTO_COLD, "interp", "jit", "rustc"])
    {
        let (code, v) = crate::support::check(&ksub_spec, &ksub_cfg, b, &[]);
        assert_eq!(code, Some(1), "KSubRefuse on {b}: {v}");
        assert_eq!(v["result"], "stopped", "KSubRefuse on {b}: {v}");
    }

    let (local_spec, local_cfg) = write_spec(
        dir.path(),
        "KSubLocal",
        "---- MODULE KSubLocal ----\nEXTENDS FiniteSets, Integers\nkSubset(k, S) == { s \\in SUBSET S : Cardinality(s) = k }\nASSUME Cardinality(kSubset(2, 1..3)) = 3\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    for b in BACKENDS {
        let (code, v) = crate::support::check(&local_spec, &local_cfg, b, &[]);
        assert_eq!(code, Some(0), "KSubLocal on {b}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "KSubLocal on {b}: {v}");
    }
}

/// A local `<Module>.class` file beside the root or an imported module, or a local
/// `tlc2/overrides/TLCOverrides.class`, is loaded by TLC's `TLAClass.loadClass` in place of
/// the TLA+ operator definitions. Both engines refuse with exit 1 instead of silently
/// answering from the overridden TLA+ body, and adding `<Module>.class` invalidates any
/// cached compiled model
#[test]
fn local_java_module_override_class_is_refused_and_invalidates_cache() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, cfg) = write_spec(
        dir.path(),
        "UserOverride",
        "---- MODULE UserOverride ----\nEXTENDS Naturals\nVARIABLE x\nGet == TRUE\nInit == x = Get\nNext == UNCHANGED x\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    // warm the cache cleanly before any .class file exists (run() supplies the cache dir)
    let out = run(&[
        "check",
        arg(&spec),
        arg(&cfg),
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "warm before .class: {v}");
    assert_eq!(counts(&v), (1, 2, 1), "warm before .class: {v}");
    // confirm a second run hits the cache before the .class file is added
    let hit = run(&[
        "check",
        arg(&spec),
        arg(&cfg),
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
    ]);
    let hv = json(&hit);
    assert_eq!(hit.status.code(), Some(0), "cache hit before .class: {hv}");
    assert_eq!(hv["cache"]["hit"], true, "expected warm cache hit: {hv}");

    // adding UserOverride.class must invalidate the warm cache and refuse on every backend
    let class_file = dir.path().join("UserOverride.class");
    std::fs::write(&class_file, b"\xca\xfe\xba\xbe").unwrap();
    let warm = run(&[
        "check",
        arg(&spec),
        arg(&cfg),
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
    ]);
    let wv = json(&warm);
    assert_eq!(
        warm.status.code(),
        Some(1),
        "warm jit after UserOverride.class: {wv}"
    );
    assert_eq!(
        wv["result"], "stopped",
        "warm jit after UserOverride.class: {wv}"
    );
    for b in crate::harness::active_backends(&[crate::harness::AUTO_COLD, "interp", "jit", "rustc"])
    {
        let (code, v) = crate::support::check(&spec, &cfg, b, &[]);
        assert_eq!(code, Some(1), "UserOverride.class on {b}: {v}");
        assert_eq!(v["result"], "stopped", "UserOverride.class on {b}: {v}");
    }
    std::fs::remove_file(&class_file).unwrap();

    // an extended module with a sibling .class file is refused too
    std::fs::write(
        dir.path().join("HelperMod.tla"),
        "---- MODULE HelperMod ----\nH == 1\n====\n",
    )
    .unwrap();
    std::fs::write(dir.path().join("HelperMod.class"), b"\xca\xfe\xba\xbe").unwrap();
    let (ext_spec, ext_cfg) = write_spec(
        dir.path(),
        "UseHelper",
        "---- MODULE UseHelper ----\nEXTENDS HelperMod\nVARIABLE x\nInit == x = H\nNext == UNCHANGED x\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    for b in crate::harness::active_backends(&[crate::harness::AUTO_COLD, "interp", "jit", "rustc"])
    {
        let (code, v) = crate::support::check(&ext_spec, &ext_cfg, b, &[]);
        assert_eq!(code, Some(1), "HelperMod.class on {b}: {v}");
        assert_eq!(v["result"], "stopped", "HelperMod.class on {b}: {v}");
    }
    std::fs::remove_file(dir.path().join("HelperMod.class")).unwrap();

    // tlc2/overrides/TLCOverrides.class in the spec directory is refused too
    let overrides_dir = dir.path().join("tlc2").join("overrides");
    std::fs::create_dir_all(&overrides_dir).unwrap();
    std::fs::write(
        overrides_dir.join("TLCOverrides.class"),
        b"\xca\xfe\xba\xbe",
    )
    .unwrap();
    for b in crate::harness::active_backends(&[crate::harness::AUTO_COLD, "interp", "jit", "rustc"])
    {
        let (code, v) = crate::support::check(&spec, &cfg, b, &[]);
        assert_eq!(code, Some(1), "TLCOverrides.class on {b}: {v}");
        assert_eq!(v["result"], "stopped", "TLCOverrides.class on {b}: {v}");
    }
    std::fs::remove_file(overrides_dir.join("TLCOverrides.class")).unwrap();

    // -Dtlc2.overrides.TLCOverrides=ReviewOverrides is refused via `warpspec java` even when
    // no `<Module>.class` or default `TLCOverrides.class` exists
    let custom_out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "java",
            "-Dtlc2.overrides.TLCOverrides=ReviewOverrides",
            "tlc2.TLC",
            "-config",
            arg(&cfg),
            arg(&spec),
        ])
        .output()
        .expect("run warpspec java");
    assert_eq!(
        custom_out.status.code(),
        Some(1),
        "custom -Dtlc2.overrides.TLCOverrides should be refused: stdout={} stderr={}",
        String::from_utf8_lossy(&custom_out.stdout),
        String::from_utf8_lossy(&custom_out.stderr),
    );
    let combined = format!(
        "{}{}",
        String::from_utf8_lossy(&custom_out.stdout),
        String::from_utf8_lossy(&custom_out.stderr)
    );
    assert!(
        combined.contains("tlc2.overrides.TLCOverrides"),
        "expected override property in refusal message: {combined}"
    );
}

/// TLC loads `_TLCTrace.tla` at startup by default (interning `"state"` before the spec's
/// `"open"`), and skips it under `-noGenerateSpecTE`, `-noTE`, `-noGenerateSpecTEBin`, `-noTEBin`,
/// `-tool`, `-continue`, or `*_TTrace*` spec files (interning `"open"` before `"state"`).
/// Cache keys must distinguish the two modes so switching flags never reuses a stale model.
#[test]
fn no_generate_spec_te_controls_tlc_trace_intern_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, cfg) = write_spec(
        dir.path(),
        "StrOrder",
        "---- MODULE StrOrder ----\nVARIABLE x\nInit == x = \"open\"\nNext == x' = x\nInv == (CHOOSE v \\in {x, \"state\"} : TRUE) = \"state\"\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );

    // Default `warpspec check` loads `_TLCTrace.tla` (TLC default: exit 0)
    for b in crate::harness::active_backends(&[crate::harness::AUTO_COLD, "interp", "jit", "rustc"])
    {
        let (code, v) = crate::support::check(&spec, &cfg, b, &[]);
        assert_eq!(code, Some(0), "StrOrder default on {b}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "StrOrder default on {b}: {v}");
    }

    let run_tlc = |extra: &[&str]| {
        std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .env("WARPSPEC_CACHE_DIR", crate::harness::cache_dir())
            .arg("tlc")
            .args(extra)
            .args(["-config", arg(&cfg), arg(&spec)])
            .output()
            .expect("run warpspec tlc")
    };

    // `warpspec tlc` default passes (exit 0), while `-noGenerateSpecTE`, `-noTE`, `-note`,
    // `-noGenerateSpecTEBin`, and `-tool` all skip `_TLCTrace.tla` and violate Inv (exit 12)
    let default_out = run_tlc(&[]);
    assert_eq!(
        default_out.status.code(),
        Some(0),
        "warpspec tlc default: stdout={} stderr={}",
        String::from_utf8_lossy(&default_out.stdout),
        String::from_utf8_lossy(&default_out.stderr),
    );
    for flag in [
        "-noGenerateSpecTE",
        "-noTE",
        "-note",
        "-noGenerateSpecTEBin",
        "-tool",
    ] {
        let out = run_tlc(&[flag]);
        assert_eq!(
            out.status.code(),
            Some(12),
            "warpspec tlc {flag}: stdout={} stderr={}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
    }

    // Re-running default after `-noGenerateSpecTE` must still pass (distinct cache keys)
    let again_out = run_tlc(&[]);
    assert_eq!(
        again_out.status.code(),
        Some(0),
        "warpspec tlc default after -noGenerateSpecTE: stdout={} stderr={}",
        String::from_utf8_lossy(&again_out.stdout),
        String::from_utf8_lossy(&again_out.stderr),
    );
}

/// A modified local `_TLCTrace.tla` in the spec directory or module search path is loaded by TLC
/// by default (failing with exit 255) and ignored under `-noGenerateSpecTE` / `-noTE` (exit 0).
/// Every backend must refuse a modified local `_TLCTrace.tla` (exit 1) when SpecTE loading is
/// active, invalidate warm caches when one is added, accept an unmodified comment-only copy, and
/// ignore an unused local `_TLCTrace.tla` when `-noGenerateSpecTE` / `-noTE` is passed.
#[test]
fn local_tlctrace_shadowing_is_refused_unless_spec_te_disabled() {
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, cfg) = write_spec(
        dir.path(),
        "Shadow",
        "---- MODULE Shadow ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x = 0\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );

    // Warm the jit cache cleanly before any local `_TLCTrace.tla` exists
    let warm1 = run(&[
        "check",
        arg(&spec),
        arg(&cfg),
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
    ]);
    let w1 = json(&warm1);
    assert_eq!(warm1.status.code(), Some(0), "warm before _TLCTrace: {w1}");
    assert_eq!(counts(&w1), (1, 2, 1), "warm before _TLCTrace: {w1}");
    let warm2 = run(&[
        "check",
        arg(&spec),
        arg(&cfg),
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
    ]);
    let w2 = json(&warm2);
    assert_eq!(warm2.status.code(), Some(0), "cache hit: {w2}");
    assert_eq!(w2["cache"]["hit"], true, "expected warm cache hit: {w2}");

    // Adding a modified local `_TLCTrace.tla` must invalidate the warm cache and refuse across
    // all backends and `warpspec tlc` default
    let trace_file = dir.path().join("_TLCTrace.tla");
    std::fs::write(
        &trace_file,
        "---- MODULE _TLCTrace ----\nASSUME FALSE\n====\n",
    )
    .unwrap();

    let warm3 = run(&[
        "check",
        arg(&spec),
        arg(&cfg),
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
    ]);
    let w3 = json(&warm3);
    assert_eq!(
        warm3.status.code(),
        Some(1),
        "warm jit after _TLCTrace.tla: {w3}"
    );
    assert_eq!(
        w3["result"], "stopped",
        "warm jit after _TLCTrace.tla: {w3}"
    );
    for b in crate::harness::active_backends(&[crate::harness::AUTO_COLD, "interp", "jit", "rustc"])
    {
        let (code, v) = crate::support::check(&spec, &cfg, b, &[]);
        assert_eq!(code, Some(1), "modified _TLCTrace.tla on {b}: {v}");
        assert_eq!(v["result"], "stopped", "modified _TLCTrace.tla on {b}: {v}");
    }
    let run_tlc = |extra: &[&str]| {
        std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .env("WARPSPEC_CACHE_DIR", crate::harness::cache_dir())
            .arg("tlc")
            .args(extra)
            .args(["-config", arg(&cfg), arg(&spec)])
            .output()
            .expect("run warpspec tlc")
    };
    let tlc_default = run_tlc(&[]);
    assert_eq!(
        tlc_default.status.code(),
        Some(1),
        "warpspec tlc default with modified _TLCTrace.tla: stdout={} stderr={}",
        String::from_utf8_lossy(&tlc_default.stdout),
        String::from_utf8_lossy(&tlc_default.stderr),
    );

    // `-noGenerateSpecTE` and `-noTE` do not load `_TLCTrace.tla`, so they pass (TLC: exit 0)
    for flag in ["-noGenerateSpecTE", "-noTE"] {
        let tlc_note = run_tlc(&[flag]);
        assert_eq!(
            tlc_note.status.code(),
            Some(0),
            "warpspec tlc {flag} with modified _TLCTrace.tla: stdout={} stderr={}",
            String::from_utf8_lossy(&tlc_note.stdout),
            String::from_utf8_lossy(&tlc_note.stderr),
        );
    }

    // Re-running default after `-noGenerateSpecTE` must still refuse (distinct cache keys)
    let tlc_default_again = run_tlc(&[]);
    assert_eq!(
        tlc_default_again.status.code(),
        Some(1),
        "warpspec tlc default after -noGenerateSpecTE must still refuse",
    );

    // A comment-only copy of built-in `_TLCTrace.tla` matches `same_module_text` and passes
    let builtin = warpspec_syntax::standard_source("_TLCTrace").expect("built-in _TLCTrace");
    let header = builtin.find('\n').expect("module header") + 1;
    let commented = format!(
        "{}\\* comment-only local copy\n{}",
        &builtin[..header],
        &builtin[header..]
    );
    std::fs::write(&trace_file, commented).unwrap();
    for b in crate::harness::active_backends(&[crate::harness::AUTO_COLD, "interp", "jit", "rustc"])
    {
        let (code, v) = crate::support::check(&spec, &cfg, b, &[]);
        assert_eq!(code, Some(0), "unmodified _TLCTrace.tla on {b}: {v}");
        assert_eq!(
            counts(&v),
            (1, 2, 1),
            "unmodified _TLCTrace.tla on {b}: {v}"
        );
    }
    std::fs::remove_file(&trace_file).unwrap();

    // A modified `_TLCTrace.tla` in a `--lib` / `-DTLA-Library` directory is also refused when
    // SpecTE is active and ignored under `-noGenerateSpecTE`
    let lib_dir = tempfile::tempdir().expect("lib dir");
    std::fs::write(
        lib_dir.path().join("_TLCTrace.tla"),
        "---- MODULE _TLCTrace ----\nASSUME FALSE\n====\n",
    )
    .unwrap();
    for b in crate::harness::active_backends(&[crate::harness::AUTO_COLD, "interp", "jit", "rustc"])
    {
        let (code, v) = crate::support::check(
            &spec,
            &cfg,
            b,
            &["--lib".to_string(), arg(lib_dir.path()).to_string()],
        );
        assert_eq!(code, Some(1), "lib _TLCTrace.tla on {b}: {v}");
    }
    let java_default = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .env("WARPSPEC_CACHE_DIR", crate::harness::cache_dir())
        .args([
            "java",
            &format!("-DTLA-Library={}", lib_dir.path().display()),
            "tlc2.TLC",
            "-config",
            arg(&cfg),
            arg(&spec),
        ])
        .output()
        .expect("run warpspec java");
    assert_eq!(
        java_default.status.code(),
        Some(1),
        "warpspec java with -DTLA-Library _TLCTrace.tla should refuse",
    );
    let java_note = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .env("WARPSPEC_CACHE_DIR", crate::harness::cache_dir())
        .args([
            "java",
            &format!("-DTLA-Library={}", lib_dir.path().display()),
            "tlc2.TLC",
            "-noGenerateSpecTE",
            "-config",
            arg(&cfg),
            arg(&spec),
        ])
        .output()
        .expect("run warpspec java -noGenerateSpecTE");
    assert_eq!(
        java_note.status.code(),
        Some(0),
        "warpspec java -noGenerateSpecTE with -DTLA-Library _TLCTrace.tla should pass: stdout={} stderr={}",
        String::from_utf8_lossy(&java_note.stdout),
        String::from_utf8_lossy(&java_note.stderr),
    );
}

/// `_TLCTrace.tla` transitively loads `Integers` through `TLCExt`'s `LOCAL INSTANCE Integers`.
/// Even when the user spec has no `EXTENDS` or `INSTANCE`, a broken local `Integers.tla` fails in
/// TLC by default (exit 150) and passes under `-noGenerateSpecTE` / `-noTE` (exit 0).
#[test]
fn local_integers_shadowing_tlc_trace_dependency_is_refused() {
    let dir = tempfile::tempdir().expect("tempdir");
    let spec = dir.path().join("NoImports.tla");
    let cfg = dir.path().join("NoImports.cfg");
    let integers_file = dir.path().join("Integers.tla");
    std::fs::write(
        &spec,
        "---- MODULE NoImports ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x = 0\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();

    // Warm the cache cleanly before placing a broken local Integers.tla
    let warm = run(&[
        "check",
        arg(&spec),
        arg(&cfg),
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
    ]);
    assert_eq!(warm.status.code(), Some(0), "warm jit before Integers.tla");

    std::fs::write(
        &integers_file,
        "---- MODULE Integers ----\nASSUME FALSE\n====\n",
    )
    .unwrap();

    for b in crate::harness::active_backends(&[crate::harness::AUTO_COLD, "interp", "jit", "rustc"])
    {
        let (code, v) = crate::support::check(&spec, &cfg, b, &[]);
        assert_eq!(code, Some(150), "broken local Integers.tla on {b}: {v}");
        assert_eq!(v["error"]["kind"], "spec", "{v}");
        assert_eq!(
            v["result"], "stopped",
            "broken local Integers.tla on {b}: {v}"
        );
    }

    let run_tlc = |extra: &[&str]| {
        std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .env("WARPSPEC_CACHE_DIR", crate::harness::cache_dir())
            .arg("tlc")
            .args(extra)
            .args(["-config", arg(&cfg), arg(&spec)])
            .output()
            .expect("run warpspec tlc")
    };
    let tlc_default = run_tlc(&[]);
    assert_eq!(
        tlc_default.status.code(),
        Some(150),
        "warpspec tlc default with broken local Integers.tla: stdout={} stderr={}",
        String::from_utf8_lossy(&tlc_default.stdout),
        String::from_utf8_lossy(&tlc_default.stderr),
    );
    for flag in ["-noGenerateSpecTE", "-noTE"] {
        let tlc_note = run_tlc(&[flag]);
        assert_eq!(
            tlc_note.status.code(),
            Some(0),
            "warpspec tlc {flag} with broken local Integers.tla: stdout={} stderr={}",
            String::from_utf8_lossy(&tlc_note.stdout),
            String::from_utf8_lossy(&tlc_note.stderr),
        );
    }
}

#[test]
fn bundled_modules_load_without_lib_and_local_module_wins() {
    let beh = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let bundled = "---- MODULE Main ----\nEXTENDS Naturals, FiniteSetsExt, Functions, DyadicRationals, TLCExt\nASSUME Max({1, 3}) = 3\nASSUME Half(One) = [num |-> 1, den |-> 2]\nASSUME TLCNoOp(2) = 2\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n";
    let own_main = "---- MODULE Main ----\nEXTENDS Functions\nASSUME Marker = 7\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n";
    let own_functions = "---- MODULE Functions ----\nMarker == 7\n====\n";
    let missing = "---- MODULE Main ----\nEXTENDS NoSuchModule\nASSUME TRUE\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n";

    for backend in ["interp", crate::harness::AUTO_COLD, "jit"] {
        let dir = tempfile::tempdir().expect("tempdir");
        let (p, c) = write_spec(dir.path(), "Main", bundled, beh);
        let (code, v) = crate::support::check(&p, &c, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(0), "bundled on {backend}: {v}");
        assert_eq!(v["result"], "ok", "bundled on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "bundled on {backend}: {v}");

        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::write(dir.path().join("Functions.tla"), own_functions).unwrap();
        let (p, c) = write_spec(dir.path(), "Main", own_main, beh);
        let (code, v) = crate::support::check(&p, &c, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(0), "local Functions on {backend}: {v}");
        assert_eq!(v["result"], "ok", "local Functions on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "local Functions on {backend}: {v}");

        let dir = tempfile::tempdir().expect("tempdir");
        let (p, c) = write_spec(dir.path(), "Main", missing, beh);
        let (code, v) = crate::support::check(&p, &c, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(150), "missing module on {backend}: {v}");
        assert_eq!(v["error"]["kind"], "spec", "missing on {backend}: {v}");
        let msg = v["error"]["message"].as_str().expect("error message");
        assert!(
            msg.contains("cannot find source file for module NoSuchModule"),
            "missing on {backend}: {msg}"
        );
    }
}

#[test]
fn local_standard_and_proof_copy_refusals_and_layout_copies() {
    let tlc_mod = modified("TLC", "PrintT(out) == TRUE", "PrintT(out) == FALSE");
    let tlc_main = "---- MODULE Counter ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == x <= 3\n====\n";
    let natind_main = "---- MODULE Counter ----\nEXTENDS Naturals, NaturalsInduction\nVARIABLE x\nInit == x = 0\nNext == x < 3 /\\ x' = x + 1\nInv == x <= 3\n====\n";
    let helper = "---- MODULE Helper ----\nASSUME FALSE\n====\n";
    let refused: &[(&str, &str, &str, &str)] = &[
        (
            "TLC",
            &tlc_mod,
            tlc_main,
            "local copy of standard module TLC differs from the built-in one",
        ),
        (
            "TLAPS",
            "---- MODULE TLAPS ----\nAXIOM FALSE\n====\n",
            COUNTER_TLAPS,
            "local proof module TLAPS contains an ASSUME",
        ),
        (
            "NaturalsInduction",
            "---- MODULE NaturalsInduction ----\nASSUME FALSE\n====\n",
            natind_main,
            "local proof module NaturalsInduction contains an ASSUME",
        ),
        (
            "TLAPS",
            "---- MODULE TLAPS ----\nLen(s) == 999\n====\n",
            COUNTER_TLAPS,
            "local proof module TLAPS defines Len, which shadows an operator the generator evaluates itself",
        ),
        (
            "TLAPS",
            "---- MODULE TLAPS ----\nINSTANCE Helper\n====\n",
            COUNTER_TLAPS,
            "local proof module TLAPS contains an INSTANCE, which the generator skips",
        ),
        (
            "TLAPS",
            "---- MODULE TLAPS ----\nH == INSTANCE Helper\n====\n",
            COUNTER_TLAPS,
            "local proof module TLAPS contains an INSTANCE",
        ),
        (
            "TLAPS",
            "---- MODULE TLAPS ----\nEXTENDS Helper\n====\n",
            COUNTER_TLAPS,
            "local proof module TLAPS EXTENDS Helper, which the generator skips",
        ),
        (
            "TLAPS",
            "---- MODULE TLAPS ----\n---- MODULE Inner ----\nASSUME FALSE\n====\n====\n",
            COUNTER_TLAPS,
            "local proof module TLAPS contains a nested module, which the generator skips",
        ),
        (
            "TLAPS",
            "---- MODULE TLAPS ----\nCONSTANT C\n====\n",
            COUNTER_TLAPS,
            "local proof module TLAPS declares C, which the generator skips",
        ),
        (
            "TLAPS",
            "---- MODULE TLAPS ----\nVARIABLE y\n====\n",
            COUNTER_TLAPS,
            "local proof module TLAPS declares y",
        ),
    ];

    for backend in [INTERP, crate::harness::AUTO_COLD, "jit"] {
        for &(module, text, tla, reason) in refused {
            let dir = tempfile::tempdir().expect("tempdir");
            std::fs::write(dir.path().join("Helper.tla"), helper).unwrap();
            std::fs::write(dir.path().join(format!("{module}.tla")), text).unwrap();
            let (code, v) = check(dir.path(), tla, backend);
            assert_refused(module, (code, v), reason, backend);
        }
    }

    let naturals = warpspec_syntax::standard_source("Naturals").expect("built-in Naturals");
    let tlaps_builtin = warpspec_modules::source("TLAPS").expect("built-in TLAPS");
    let tlaps_min = "EXTENDS TLAPS\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x";
    let beh_min = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    let min_std: &[(&str, &str, &str, &str)] = &[
        (
            "Naturals",
            "Nat == {0}\na + b == 0",
            "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x + 1",
            "local copy of standard module Naturals differs from the built-in one",
        ),
        (
            "Sequences",
            "Len(s) == 7",
            "EXTENDS Sequences\nVARIABLE x\nInit == x = Len(<<>>)\nNext == UNCHANGED x",
            "local copy of standard module Sequences differs from the built-in one",
        ),
        (
            "TLC",
            "PrintT(v) == FALSE",
            "EXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x",
            "local copy of standard module TLC differs from the built-in one",
        ),
    ];
    for &(module, body, main, reason) in min_std {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::write(
            dir.path().join(format!("{module}.tla")),
            format!("---- MODULE {module} ----\n{body}\n====\n"),
        )
        .unwrap();
        let (p, c) = write_spec(
            dir.path(),
            "Main",
            &format!("---- MODULE Main ----\n{main}\n====\n"),
            beh_min,
        );
        for backend in [INTERP, crate::harness::AUTO_COLD, "jit"] {
            let (code, v) = crate::support::check(&p, &c, backend, &["--no-cache".to_string()]);
            assert_eq!(code, Some(150), "{module} default on {backend}: {v}");
            assert_eq!(
                v["error"]["kind"], "spec",
                "{module} default on {backend}: {v}"
            );

            let tlc_backend = if backend == crate::harness::AUTO_COLD {
                "auto"
            } else {
                backend
            };
            let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .env("WARPSPEC_CACHE_DIR", crate::harness::cache_dir())
                .env("WARPSPEC_CPU_BACKEND", tlc_backend)
                .env("WARPSPEC_NO_GPU", "1")
                .args([
                    "tlc",
                    "-workers",
                    "1",
                    "-noGenerateSpecTE",
                    "-config",
                    arg(&c),
                    arg(&p),
                ])
                .output()
                .expect("run warpspec tlc -noGenerateSpecTE");
            let text = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            assert_eq!(
                out.status.code(),
                Some(1),
                "{module} -noGenerateSpecTE on {tlc_backend}: {text}"
            );
            assert!(
                text.contains(reason),
                "{module} -noGenerateSpecTE on {tlc_backend}: {text}"
            );
        }
    }

    let min_proof: &[(&str, &str, &str, &str)] = &[
        (
            "NaturalsInduction",
            "ASSUME FALSE",
            "EXTENDS NaturalsInduction\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x",
            "local proof module NaturalsInduction contains an ASSUME",
        ),
        (
            "TLAPS",
            "Range(s) == {0}",
            "EXTENDS TLAPS\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == Range(<<1>>) # {0}",
            "local proof module TLAPS defines Range, which shadows an operator the generator evaluates itself",
        ),
    ];
    for &(module, body, main, reason) in min_proof {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::write(
            dir.path().join(format!("{module}.tla")),
            format!("---- MODULE {module} ----\n{body}\n====\n"),
        )
        .unwrap();
        let (p, c) = write_spec(
            dir.path(),
            "Main",
            &format!("---- MODULE Main ----\n{main}\n====\n"),
            beh_min,
        );
        for backend in [INTERP, crate::harness::AUTO_COLD, "jit"] {
            let (code, v) = crate::support::check(&p, &c, backend, &["--no-cache".to_string()]);
            assert_refused(module, (code, v), reason, backend);
        }
    }

    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(
        dir.path().join("TLAPS.tla"),
        "---- MODULE TLAPS ----\nTHEOREM T == TRUE = TRUE\nOBVIOUS\nZenon == TRUE\n====\n",
    )
    .unwrap();
    let (p, c) = write_spec(
        dir.path(),
        "Main",
        &format!("---- MODULE Main ----\n{tlaps_min}\n====\n"),
        beh_min,
    );
    for backend in [INTERP, crate::harness::AUTO_COLD, "jit"] {
        let (code, v) = crate::support::check(&p, &c, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(0), "local-theorems on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "local-theorems on {backend}: {v}");
    }

    let accepted = [
        ("Naturals", naturals.replace('\n', "\r\n"), COUNTER),
        ("Naturals", naturals.replacen('\n', " \n", 1), COUNTER),
        (
            "Naturals",
            naturals.replacen('\n', "\n(* a note *)\n", 1),
            COUNTER,
        ),
        ("TLAPS", tlaps_builtin.to_string(), COUNTER_TLAPS),
    ];
    for backend in [INTERP, crate::harness::AUTO_COLD, "jit"] {
        for (module, text, tla) in &accepted {
            let (code, v) = beside(module, text, tla, backend);
            assert_eq!(code, Some(0), "{module} layout copy on {backend}: {v}");
            assert_eq!(v["result"], "ok", "{module} layout copy on {backend}: {v}");
            assert_eq!(
                counts(&v),
                (4, 4, 4),
                "{module} layout copy on {backend}: {v}"
            );
        }
    }
}

#[test]
fn nested_module_parameters_locals_and_standard_name_stay_apart() {
    let beh = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let leaf = "---- MODULE Leaf ----\nEXTENDS Naturals\nCONSTANTS a, b, C\nValue == a + C\n====\n";
    let middle = "---- MODULE Middle ----\nCONSTANT C\nP(a, b) == INSTANCE Leaf\nOuter == P(2, 3)!Value\n====\n";
    let main_param = |want: u32| {
        format!(
            "---- MODULE Main ----\nVARIABLE x\nP(a) == INSTANCE Middle WITH C <- a\nASSUME P(1)!Outer = {want}\nInit == x = 0\nNext == UNCHANGED x\n====\n"
        )
    };
    let param_ok = main_param(3);
    let param_bad = main_param(4);
    let shared_a =
        "---- MODULE Inner ----\nValue == 1\n====\nIA == INSTANCE Inner\nValA == IA!Value";
    let shared_b =
        "---- MODULE Inner ----\nValue == 2\n====\nIB == INSTANCE Inner\nValB == IB!Value";
    let shared_main = "EXTENDS A, B\nVARIABLE x\nASSUME ValA = 1 /\\ ValB = 2\nInit == x = 0\nNext == UNCHANGED x";
    let mod_a =
        "---- MODULE A ----\nLOCAL C == 1\n---- MODULE Inner ----\nValue == C\n====\n====\n";
    let nested_local = "---- MODULE Main ----\nEXTENDS A\nVARIABLE x\nC == 2\nI == INSTANCE Inner\nASSUME I!Value = 1\nInit == x = 0\nNext == UNCHANGED x\n====\n";
    let nested_nat = "---- MODULE Main ----\n---- MODULE Naturals ----\nNat == {42}\n====\nINSTANCE Naturals\nVARIABLE x\nASSUME 42 \\in Nat\nInit == x = 0\nNext == UNCHANGED x\n====\n";

    for backend in [INTERP, crate::harness::AUTO_COLD, "jit"] {
        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::write(dir.path().join("Leaf.tla"), leaf).unwrap();
        std::fs::write(dir.path().join("Middle.tla"), middle).unwrap();
        let (p, c) = write_spec(dir.path(), "Main", &param_ok, beh);
        let (code, v) = crate::support::check(&p, &c, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(0), "nestedparam ok on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "nestedparam ok on {backend}: {v}");

        let (p, c) = write_spec(dir.path(), "Main", &param_bad, beh);
        let (code, v) = crate::support::check(&p, &c, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(10), "nestedparam bad on {backend}: {v}");
        assert_eq!(
            v["error"]["kind"], "assumption",
            "nestedparam bad on {backend}: {v}"
        );
        let msg = v["error"]["message"].as_str().expect("error message");
        assert!(
            msg.contains("Assumption line 4, col 8 to line 4, col 21 of module Main is false"),
            "nestedparam bad on {backend}: {msg}"
        );

        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::write(
            dir.path().join("A.tla"),
            format!("---- MODULE A ----\n{shared_a}\n====\n"),
        )
        .unwrap();
        std::fs::write(
            dir.path().join("B.tla"),
            format!("---- MODULE B ----\n{shared_b}\n====\n"),
        )
        .unwrap();
        let (p, c) = write_spec(
            dir.path(),
            "Main",
            &format!("---- MODULE Main ----\n{shared_main}\n====\n"),
            beh,
        );
        let (code, v) = crate::support::check(&p, &c, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(1), "nestedname on {backend}: {v}");
        assert_eq!(v["result"], "stopped", "nestedname on {backend}: {v}");
        assert_eq!(
            v["error"]["reason"], "unsupported",
            "nestedname on {backend}: {v}"
        );
        let msg = v["error"]["message"].as_str().expect("error message");
        assert!(
            msg.contains("a nested module is named Inner"),
            "nestedname on {backend}: {msg}"
        );

        let dir = tempfile::tempdir().expect("tempdir");
        std::fs::write(dir.path().join("A.tla"), mod_a).unwrap();
        let (p, c) = write_spec(dir.path(), "Main", nested_local, beh);
        let (code, v) = crate::support::check(&p, &c, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(0), "nestedlocal on {backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "nestedlocal on {backend}: {v}");

        let dir = tempfile::tempdir().expect("tempdir");
        let (p, c) = write_spec(dir.path(), "Main", nested_nat, beh);
        let (code, v) = crate::support::check(&p, &c, backend, &["--no-cache".to_string()]);
        assert_eq!(code, Some(150), "nestednat default on {backend}: {v}");
        assert_eq!(
            v["error"]["kind"], "spec",
            "nestednat default on {backend}: {v}"
        );
        let msg = v["error"]["message"].as_str().expect("error message");
        assert!(
            msg.contains("Multiply-defined module 'Naturals'"),
            "nestednat default on {backend}: {msg}"
        );

        let tlc_backend = if backend == crate::harness::AUTO_COLD {
            "auto"
        } else {
            backend
        };
        let tlc_out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .env("WARPSPEC_CACHE_DIR", crate::harness::cache_dir())
            .env("WARPSPEC_CPU_BACKEND", tlc_backend)
            .env("WARPSPEC_NO_GPU", "1")
            .args([
                "tlc",
                "-workers",
                "1",
                "-noGenerateSpecTE",
                "-config",
                arg(&c),
                arg(&p),
            ])
            .output()
            .expect("run warpspec tlc -noGenerateSpecTE");
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&tlc_out.stdout),
            String::from_utf8_lossy(&tlc_out.stderr)
        );
        assert_eq!(
            tlc_out.status.code(),
            Some(1),
            "nestednat -noGenerateSpecTE on {tlc_backend}: {text}"
        );
        assert!(
            text.contains("a nested module is named Naturals"),
            "nestednat -noGenerateSpecTE on {tlc_backend}: {text}"
        );
    }
}
