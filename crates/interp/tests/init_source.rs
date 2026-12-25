//! Init evaluation error provenance: TLC never calls `setSource` on built `FcnRcdValue`s, so
//! errors raised on scalars or built `FcnRcdValue`s whose keys and values hold no source stay
//! nested (stopping on the failing initial state), while sourced values and `FcnLambdaValue`s
//! remain untracked where Init has more states after the failure

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};

use warpspec_interp::{
    InitTotals, IntegerPolicy, InvariantErrorAt, Limits, Options, Report, Stop, Verdict, check,
};

static SEQ: AtomicUsize = AtomicUsize::new(0);

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("crates/interp/ sits under the repository root")
        .to_path_buf()
}

fn check_regress(spec: &str, cfg: &str) -> Result<Report, Stop> {
    let dir = repo().join("specs/regress");
    let opts = Options {
        integers: IntegerPolicy::Tlc32,
        ..Options::default()
    };
    check(
        &dir.join(format!("{spec}.tla")),
        &dir.join(format!("{cfg}.cfg")),
        &opts,
        Limits::default(),
    )
}

fn check_inline(name: &str, tla: &str, cfg: &str) -> Result<Report, Stop> {
    check_inline_with_modules(name, tla, cfg, &[])
}

fn check_inline_with_modules(
    name: &str,
    tla: &str,
    cfg: &str,
    extras: &[(&str, &str)],
) -> Result<Report, Stop> {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-interp-init-source-{name}-{}-{}",
        std::process::id(),
        SEQ.fetch_add(1, Ordering::Relaxed)
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("temp dir");
    for (mod_name, mod_tla) in extras {
        std::fs::write(dir.join(format!("{mod_name}.tla")), mod_tla).expect("write helper module");
    }
    let spec_path = dir.join(format!("{name}.tla"));
    let cfg_path = dir.join(format!("{name}.cfg"));
    std::fs::write(&spec_path, tla).expect("write spec");
    std::fs::write(&cfg_path, cfg).expect("write cfg");
    let opts = Options {
        integers: IntegerPolicy::Tlc32,
        ..Options::default()
    };
    let result = check(&spec_path, &cfg_path, &opts, Limits::default());
    let _ = std::fs::remove_dir_all(&dir);
    result
}

#[test]
fn built_fcn_rcd_init_errors_match_tlc_nested_totals() {
    // Each model below was verified against tla2tools.jar: TLC throws a nested runtime
    // exception (not FingerprintException) and stops on the failing initial state
    for (spec, cfg, inv, generated, distinct) in [
        ("MapApplyInv", "MapApplyInv", "Inv", 1, 1),
        ("MapQuant", "MapQuantErr", "Err", 1, 1),
        ("MapClash", "MapClashCmpKeys", "CmpKeys", 3, 3),
        ("MapClash", "MapClashExceptKey", "ExceptKey", 3, 3),
        ("MapClash", "MapClashCmpValues", "CmpValues", 3, 3),
        ("MapTupleModel", "MapTupleModelTuple", "Tuple", 1, 1),
        ("MapTypedSure", "MapTypedSure", "Inv", 1, 1),
        ("MapTupleSource", "MapTupleSourceInterval", "Interval", 1, 1),
    ] {
        let report = check_regress(spec, cfg)
            .unwrap_or_else(|e| panic!("{spec}/{cfg} should evaluate cleanly, got {e:?}"));
        match &report.verdict {
            Verdict::InvariantError {
                invariant,
                at: InvariantErrorAt::Initial(InitTotals::SoFar),
                ..
            } => assert_eq!(invariant, inv, "{spec}/{cfg}"),
            other => panic!("{spec}/{cfg}: expected initial InvariantError(SoFar), got {other:?}"),
        }
        assert_eq!(
            (report.stats.generated, report.stats.distinct),
            (generated, distinct),
            "{spec}/{cfg}"
        );
    }
}

#[test]
fn built_interval_and_string_domain_functions_stay_unsourced() {
    let cases = [
        (
            "IntervalDomainFcnApp",
            "---- MODULE IntervalDomainFcnApp ----\nEXTENDS Integers\nVARIABLE f, x\nInit == f = [i \\in 1..2 |-> 0] /\\ x \\in {0, 1}\nNext == UNCHANGED <<f, x>>\nInv == f[3] = 0\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "StringDomainFcnApp",
            "---- MODULE StringDomainFcnApp ----\nEXTENDS Integers\nVARIABLE f, x\nInit == f = [i \\in {\"a\"} |-> 1] /\\ x \\in {0, 1}\nNext == UNCHANGED <<f, x>>\nInv == f[\"b\"] = 0\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "ScalarCmpLazy",
            "---- MODULE ScalarCmpLazy ----\nEXTENDS Integers\nVARIABLE x\nInit == x \\in {0, 1}\nNext == UNCHANGED x\nInv == LET g == [i \\in {0} |-> x] IN g[0] = x /\\ x = g\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "ScalarCmpUnsortable",
            "---- MODULE ScalarCmpUnsortable ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x \\in {0, 1}\nNext == UNCHANGED x\nInv == x = (([a |-> x] :> 0) @@ (<<1, 2>> :> 0))\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
    ];
    for (name, tla, cfg) in cases {
        let report = check_inline(name, tla, cfg)
            .unwrap_or_else(|e| panic!("{name} should evaluate cleanly, got {e:?}"));
        assert!(
            matches!(
                &report.verdict,
                Verdict::InvariantError {
                    invariant,
                    at: InvariantErrorAt::Initial(InitTotals::SoFar),
                    ..
                } if invariant == "Inv"
            ),
            "{name}: {:?}",
            report.verdict
        );
        assert_eq!(
            (report.stats.generated, report.stats.distinct),
            (1, 1),
            "{name}"
        );
    }
}

#[test]
fn sourced_nested_values_and_unbuilt_functions_remain_refused() {
    // Each case except UnbuiltFcnLambdaEq throws FingerprintException in TLC (counting past the
    // failing state to 2 generated) because a tuple, set, unsortable function key, or cached
    // lazy lambda domain carries a source; UnbuiltFcnLambdaEq stays conservatively refused for
    // unbuilt FcnLambdaValue domains
    let cases = [
        (
            "FunExceptBadRhs",
            "---- MODULE FunExceptBadRhs ----\nEXTENDS Integers\nVARIABLE f, x\nInit == f = [i \\in {0} |-> 1] /\\ x \\in {0, 1}\nNext == UNCHANGED <<f, x>>\nInv == [f EXCEPT ![0] = {1, \"a\"}] = f\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "FunExceptTupleKey",
            "---- MODULE FunExceptTupleKey ----\nEXTENDS Integers\nVARIABLE f, x\nInit == f = [i \\in {<<0>>} |-> 1] /\\ x \\in {0, 1}\nNext == UNCHANGED <<f, x>>\nInv == [f EXCEPT ![1] = 2] = f\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "FunTupleValEq",
            "---- MODULE FunTupleValEq ----\nEXTENDS Integers\nVARIABLE f, x\nInit == f = [i \\in {0} |-> <<0>>] /\\ x \\in {0, 1}\nNext == UNCHANGED <<f, x>>\nInv == f = [i \\in {0} |-> 1]\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "FunEqUnsortedSet",
            "---- MODULE FunEqUnsortedSet ----\nEXTENDS Integers\nVARIABLE f, x\nInit == f = [i \\in {0} |-> 1] /\\ x \\in {0, 1}\nNext == UNCHANGED <<f, x>>\nInv == f = {1, \"a\"}\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "UnbuiltFcnLambdaEq",
            "---- MODULE UnbuiltFcnLambdaEq ----\nEXTENDS Integers\nVARIABLE f, x\nInit == f = [s \\in SUBSET {1} |-> 0] /\\ x \\in {0, 1}\nNext == UNCHANGED <<f, x>>\nInv == f = 1\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "UnsortableFunEq",
            "---- MODULE UnsortableFunEq ----\nEXTENDS Integers, TLC\nVARIABLE f, x\nInit == f = [i \\in {5, 6} |-> 0] /\\ x \\in {0, 1}\nNext == UNCHANGED <<f, x>>\nInv == f = (([a |-> x] :> 0) @@ (<<1, 2>> :> 0))\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "UnsortableFunAppKey",
            "---- MODULE UnsortableFunAppKey ----\nEXTENDS Integers, TLC\nVARIABLE f, x\nInit == f = [i \\in {5, 6} |-> 0] /\\ x \\in {0, 1}\nNext == UNCHANGED <<f, x>>\nInv == f[(([a |-> x] :> 0) @@ (<<1, 2>> :> 0))] = 0\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "CachedLazyLetExcept",
            "---- MODULE CachedLazyLetExcept ----\nEXTENDS Integers\nVARIABLE x\nInit == x \\in {0, 1}\nNext == UNCHANGED x\nInv == LET g == [i \\in {0} |-> x] IN g[0] = x /\\ [g EXCEPT ![\"a\"] = 2] = g\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "CachedLazyArgExcept",
            "---- MODULE CachedLazyArgExcept ----\nEXTENDS Integers\nVARIABLE x\nInit == x \\in {0, 1}\nNext == UNCHANGED x\nOp(g) == g[0] = x /\\ [g EXCEPT ![\"a\"] = 2] = g\nInv == Op([i \\in {0} |-> x])\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "RecFunExcept",
            "---- MODULE RecFunExcept ----\nEXTENDS Integers\nVARIABLE x\nF[i \\in {0}] == IF i = 0 THEN x ELSE F[0]\nInit == x \\in {0, 1}\nNext == UNCHANGED x\nInv == [F EXCEPT ![\"a\"] = 2] = F\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "LetRecFunExcept",
            "---- MODULE LetRecFunExcept ----\nEXTENDS Integers\nVARIABLE x\nInit == x \\in {0, 1}\nNext == UNCHANGED x\nInv == LET F[i \\in {0}] == IF i = 0 THEN x ELSE F[0] IN [F EXCEPT ![\"a\"] = 2] = F\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "StateMemoApply",
            "---- MODULE StateMemoApply ----\nEXTENDS Integers\nVARIABLES x, y\nr == [i \\in {0} |-> x]\nInit == x \\in {0, 1} /\\ y = 0\nNext == UNCHANGED <<x, y>>\nInv == r = r /\\ r[\"a\"] = 0\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        ),
        (
            "ConstraintRecFun",
            "---- MODULE ConstraintRecFun ----\nEXTENDS Integers\nVARIABLES f, x\nF[i \\in {0}] == IF i = 0 THEN x ELSE F[0]\nInit == x \\in {0, 1} /\\ f = F\nNext == UNCHANGED <<f, x>>\nC == [f EXCEPT ![\"a\"] = 2] = f\n====\n",
            "INIT Init\nNEXT Next\nCONSTRAINT C\n",
        ),
    ];
    for (name, tla, cfg) in cases {
        let res = check_inline(name, tla, cfg);
        assert!(
            matches!(
                res,
                Err(Stop::Unsupported(ref msg)) if msg.contains("whose source the interpreter does not track")
            ),
            "{name}: expected UnknownSource refusal, got {res:?}"
        );
    }

    for (name, tla, cfg, extras) in [
        (
            "SubstLazyExcept",
            "---- MODULE SubstLazyExcept ----\nEXTENDS Integers\nVARIABLE x\nInit == x \\in {0, 1}\nNext == UNCHANGED x\nI == INSTANCE Inner WITH r <- [i \\in {0} |-> x]\nInv == I!Use\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            &[(
                "Inner",
                "---- MODULE Inner ----\nEXTENDS Integers\nCONSTANT r\nUse == r[0] = 0 /\\ [r EXCEPT ![\"a\"] = 2] = r\n====\n",
            )],
        ),
        (
            "SubstRecFunExcept",
            "---- MODULE SubstRecFunExcept ----\nEXTENDS Integers\nVARIABLE x\nF[i \\in {0}] == IF i = 0 THEN x ELSE F[0]\nInit == x \\in {0, 1}\nNext == UNCHANGED x\nI == INSTANCE Inner WITH r <- F\nInv == I!Use\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            &[(
                "Inner",
                "---- MODULE Inner ----\nEXTENDS Integers\nCONSTANT r\nUse == [r EXCEPT ![\"a\"] = 2] = r\n====\n",
            )],
        ),
    ] {
        let subst_res = check_inline_with_modules(name, tla, cfg, extras);
        assert!(
            matches!(
                subst_res,
                Err(Stop::Unsupported(ref msg)) if msg.contains("whose source the interpreter does not track")
            ),
            "{name}: expected UnknownSource refusal, got {subst_res:?}"
        );
    }
}

#[test]
fn subst_and_state_memo_apply_replays_match_tlc_without_pass_divergence() {
    // Verified against tla2tools.jar: all four cases throw a nested runtime exception stopping
    // on the first initial state (1 generated, 1 distinct). Pass 1 and Pass 2 must agree on the
    // exact failure message (never Fault::Internal from Pass-1/Pass-2 cache divergence)
    let inner =
        "---- MODULE Inner ----\nEXTENDS Integers\nCONSTANT r\nUse == r = r /\\ r[5] = 0\n====\n";
    for (name, tla, cfg, extras, want_msg) in [
        (
            "SubstApply5One",
            "---- MODULE SubstApply5One ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nI == INSTANCE Inner WITH r <- [i \\in {0} |-> x]\nInv == I!Use\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            vec![("Inner", inner)],
            "Attempted to apply function",
        ),
        (
            "SubstApply5Two",
            "---- MODULE SubstApply5Two ----\nEXTENDS Integers\nVARIABLE x\nInit == x \\in {0, 1}\nNext == UNCHANGED x\nI == INSTANCE Inner WITH r <- [i \\in {0} |-> x]\nInv == I!Use\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            vec![("Inner", inner)],
            "Attempted to apply function",
        ),
        (
            "StateMemoApply5One",
            "---- MODULE StateMemoApply5One ----\nEXTENDS Integers\nVARIABLES x, y\nr == [i \\in {0} |-> x]\nInit == x = 0 /\\ y = 0\nNext == UNCHANGED <<x, y>>\nInv == r = r /\\ r[5] = 0\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            vec![],
            "In applying the function",
        ),
        (
            "StateMemoApply5Two",
            "---- MODULE StateMemoApply5Two ----\nEXTENDS Integers\nVARIABLES x, y\nr == [i \\in {0} |-> x]\nInit == x \\in {0, 1} /\\ y = 0\nNext == UNCHANGED <<x, y>>\nInv == r = r /\\ r[5] = 0\n====\n",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            vec![],
            "In applying the function",
        ),
    ] {
        let report = check_inline_with_modules(name, tla, cfg, &extras)
            .unwrap_or_else(|e| panic!("{name} should match TLC nested error, got {e:?}"));
        match &report.verdict {
            Verdict::InvariantError {
                invariant,
                message,
                at: InvariantErrorAt::Initial(InitTotals::SoFar),
                ..
            } => {
                assert_eq!(invariant, "Inv", "{name}");
                assert!(
                    message.contains(want_msg),
                    "{name}: expected {want_msg:?} in {message:?}"
                );
            }
            other => panic!("{name}: expected initial InvariantError(SoFar), got {other:?}"),
        }
        assert_eq!(
            (report.stats.generated, report.stats.distinct),
            (1, 1),
            "{name}"
        );
    }
}
