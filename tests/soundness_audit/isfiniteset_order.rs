//! `IsFiniteSet` evaluation order, `isEmpty()` forcing, and 32-bit `size()` overflow checks
//! across `SetOfFcnsValue`, `SetOfTuplesValue`, `SetOfRcdsValue`, `Sequences`, `SubsetValue`,
//! and `SetPredValue`, matching TLC's Java rules across `interp`, `auto-cold`, `jit`, and `rustc`

use crate::harness::AUTO_COLD;
use crate::support::{Tlc, assert_report, check, write_spec};

const ALL_BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &["interp", AUTO_COLD, "jit", "rustc"],
    fast: &["interp", AUTO_COLD, "jit"],
};

#[test]
fn isfiniteset_forces_setpred_emptiness_in_funcset_domain() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "FinSetPredInfRange",
            "~IsFiniteSet([{a \\in SUBSET {x} : 1 \\div 0 = 0} -> Nat])",
        ),
        (
            "FinSetPredFinRange",
            "IsFiniteSet([{a \\in SUBSET {x} : 1 \\div 0 = 0} -> {x}])",
        ),
    ];
    for (name, inv) in cases {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 1\nNext == x' = x\nInv == {inv}\n====\n"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for backend in ALL_BACKENDS {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} {backend}: {v}");
            if matches!(backend, "interp" | AUTO_COLD) {
                assert_eq!(code, Some(75), "{at}");
                assert_eq!(v["result"], "error", "{at}");
                assert!(
                    matches!(
                        v["error"]["kind"].as_str(),
                        Some("evaluation" | "init_evaluation")
                    ),
                    "{at}"
                );
            } else {
                // compiled tiers either reproduce exit 75 or refuse cleanly (never false pass)
                assert!(
                    matches!(code, Some(75) | Some(1)),
                    "expected TLC exit 75 or clean refusal, got {code:?}: {at}"
                );
            }
        }
    }
}

#[test]
fn isfiniteset_enforces_32bit_size_and_empty_product_semantics() {
    let dir = tempfile::tempdir().expect("temp dir");

    // Cases where TLC exits 75 (32-bit interval/subset size overflow or Seq({}) size error),
    // each with the exit the default 64-bit integers give: every size but `Seq({})`'s, whose
    // error no integer width removes, then counts and the invariant has a value
    let eval_err_cases = [
        (
            "FinFuncRangeIntvOverflow",
            "EXTENDS Naturals, FiniteSets",
            "x = 1",
            "~IsFiniteSet([Nat -> 0..2147483647])",
            0,
        ),
        (
            "FinFuncRangeSubsetOverflow",
            "EXTENDS Naturals, FiniteSets",
            "x = 1",
            "~IsFiniteSet([Nat -> SUBSET (1..31)])",
            0,
        ),
        (
            "FinFuncDomIntvOverflow",
            "EXTENDS Naturals, FiniteSets",
            "x = 1",
            "IsFiniteSet([0..2147483647 -> {x}])",
            0,
        ),
        (
            "FinFuncRangeSeqEmpty",
            "EXTENDS Integers, Sequences, FiniteSets",
            "x = 0",
            "x = 0 /\\ ~IsFiniteSet([Nat -> Seq({})])",
            75,
        ),
        (
            "FinSeqIntvOverflow",
            "EXTENDS Naturals, Sequences, FiniteSets",
            "x = 1",
            "IsFiniteSet(Seq(0..2147483647))",
            151,
        ),
    ];
    for (name, ext, init, inv, math) in eval_err_cases {
        let tla = format!(
            "---- MODULE {name} ----\n{ext}\nVARIABLE x\nInit == {init}\nNext == x' = x\nInv == {inv}\n====\n"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for backend in ALL_BACKENDS {
            let compiled = matches!(backend, "jit" | "rustc");
            for (flags, want) in [(&["--tlc-ints".to_string()][..], 75), (&[][..], math)] {
                let (code, v) = check(&tla, &cfg, backend, flags);
                let at = format!("{name} {backend} {flags:?}: {v}");
                // a compiled backend may decline a set of functions it does not hold exactly
                if compiled && code == Some(1) {
                    let refusal = if v["error"]["kind"] == "capacity" {
                        Tlc::TooLarge
                    } else {
                        Tlc::Unsupported
                    };
                    assert_report(&at, code, v, &refusal);
                    continue;
                }
                assert_eq!(code, Some(want), "{at}");
                match want {
                    0 => assert_eq!(v["result"], "ok", "{at}"),
                    // TLC refuses an invariant that is FALSE before the search
                    151 => assert_eq!(v["error"]["kind"], "config", "{at}"),
                    _ => {
                        assert_eq!(v["result"], "error", "{at}");
                        assert!(
                            matches!(
                                v["error"]["kind"].as_str(),
                                Some("evaluation" | "init_evaluation")
                            ),
                            "{at}"
                        );
                    }
                }
            }
        }
    }

    // Nat \X {} is empty and finite, so [Nat -> (Nat \X {})] is finite -> ~IsFiniteSet violates Inv
    let (viol_tla, viol_cfg) = write_spec(
        dir.path(),
        "FinFuncRangeEmptyProd",
        "---- MODULE FinFuncRangeEmptyProd ----\nEXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 1\nNext == x' = x\nInv == ~IsFiniteSet([Nat -> (Nat \\X {})]) /\\ x = 1\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in ALL_BACKENDS {
        let (code, v) = check(&viol_tla, &viol_cfg, backend, &[]);
        let at = format!("FinFuncRangeEmptyProd {backend}: {v}");
        if matches!(backend, "jit" | "rustc") && code == Some(1) {
            assert_eq!(v["error"]["reason"], "unsupported", "{at}");
            assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}");
            continue;
        }
        assert_eq!(code, Some(12), "{at}");
        assert_eq!(v["violation"]["property"], "Inv", "{at}");
        assert_eq!(v["trace"][0]["vars"]["x"], 1, "{at}");
    }

    // Domain-side twin: [(Nat \X {}) -> Nat] is finite (empty domain) -> passes with exit 0;
    // [{1} -> SUBSET (1..31)] short-circuits at `dFin && rFin` before calling `range.size()` -> exit 0
    let ok_cases = [
        ("FinFuncDomEmptyProd", "IsFiniteSet([(Nat \\X {}) -> Nat])"),
        (
            "FinFuncBothFinLargeRange",
            "IsFiniteSet([{1} -> SUBSET (1..31)])",
        ),
    ];
    for (name, inv) in ok_cases {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x = 1\nNext == x' = x\nInv == {inv}\n====\n"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        for backend in ALL_BACKENDS {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} {backend}: {v}");
            assert_eq!(code, Some(0), "{at}");
            assert_eq!(v["result"], "ok", "{at}");
            assert_eq!(v["stats"]["distinct"], 1, "{at}");
            assert_eq!(v["stats"]["generated"], 2, "{at}");
        }
    }
}

#[test]
fn lazy_set_constructors_do_not_trigger_isfiniteset_errors() {
    let dir = tempfile::tempdir().expect("temp dir");
    // Building a lazy union, difference, or empty-domain function set over Seq(0..2147483647)
    // or (Nat \ Int) must not invoke TLC's IsFiniteSet / isEmpty checks before anything reads it
    let assume_cases = [
        (
            "LazyCupSeqIntvCapEmpty",
            "EXTENDS Naturals, Sequences",
            "ASSUME ((Seq(0..2147483647) \\cup {0}) \\cap {}) = {}",
        ),
        (
            "LazyDiffSeqIntvCapEmpty",
            "EXTENDS Naturals, Sequences",
            "ASSUME ((Seq(0..2147483647) \\ {0}) \\cap {}) = {}",
        ),
        (
            "LazyCupInfDiffCapEmpty",
            "EXTENDS Naturals, Integers",
            "ASSUME (((Nat \\ Int) \\cup {0}) \\cap {}) = {}",
        ),
    ];
    for (name, ext, assume) in assume_cases {
        let tla = format!(
            "---- MODULE {name} ----\n{ext}\nVARIABLE x\n{assume}\nInit == x = 1\nNext == UNCHANGED x\n====\n"
        );
        let (tla, cfg) = write_spec(dir.path(), name, &tla, "INIT Init\nNEXT Next\n");
        for backend in ALL_BACKENDS {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} {backend}: {v}");
            assert_eq!(code, Some(0), "{at}");
            assert_eq!(v["result"], "ok", "{at}");
            assert_eq!(v["stats"]["distinct"], 1, "{at}");
            assert_eq!(v["stats"]["generated"], 2, "{at}");
        }
    }

    // Runtime empty domain with Seq(0..2147483647) codomain must evaluate to {<<>>}
    let (fn_tla, fn_cfg) = write_spec(
        dir.path(),
        "LazyFuncEmptyDomSeqIntv",
        "---- MODULE LazyFuncEmptyDomSeqIntv ----\nEXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = {}\nNext == UNCHANGED x\nInv == [x -> Seq(0..2147483647)] = {<<>>}\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in ALL_BACKENDS {
        let (code, v) = check(&fn_tla, &fn_cfg, backend, &[]);
        let at = format!("LazyFuncEmptyDomSeqIntv {backend}: {v}");
        // a compiled backend holds no infinite set as a value
        if matches!(backend, "jit" | "rustc") {
            assert_report(&at, code, v, &Tlc::Unsupported);
            continue;
        }
        assert_eq!(code, Some(0), "{at}");
        assert_eq!(v["result"], "ok", "{at}");
        assert_eq!(v["stats"]["distinct"], 1, "{at}");
        assert_eq!(v["stats"]["generated"], 2, "{at}");
    }
}
