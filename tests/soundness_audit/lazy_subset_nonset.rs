//! TLC's `new SubsetValue(val)` does not check whether `val` is a set at construction time:
//! `{} \in SUBSET x` and `(SUBSET x) = (SUBSET x)` succeed even when `x = 1`, while
//! `{1} \in SUBSET x`, `IsFiniteSet(SUBSET x)`, or enumerating `SUBSET x` raises exit 75

use crate::harness::AUTO_COLD;
use crate::support::{check, modes, write_spec};

const ALL_BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &["interp", AUTO_COLD, "jit", "rustc"],
    fast: &["interp", AUTO_COLD, "jit"],
};

#[test]
fn lazy_subset_on_nonset_matches_tlc_across_backends() {
    let dir = tempfile::tempdir().expect("temp dir");

    // Constant-value variable x = 1: {} \in SUBSET x and (SUBSET x) = (SUBSET x) pass (exit 0)
    let (ok_tla, ok_cfg) = write_spec(
        dir.path(),
        "LazySubsetNonSetOk",
        "---- MODULE LazySubsetNonSetOk ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 1\nNext == x' = x\nInv1 == {} \\in SUBSET x\nInv2 == (SUBSET x) = (SUBSET x)\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv1\nINVARIANT Inv2\n",
    );
    for backend in ALL_BACKENDS {
        for mode in modes(dir.path(), "LazySubsetNonSetOk") {
            if matches!(backend, "interp" | AUTO_COLD) && !mode.is_empty() {
                continue;
            }
            let (code, v) = check(&ok_tla, &ok_cfg, backend, &mode);
            let at = format!("LazySubsetNonSetOk {backend} {mode:?}: {v}");
            assert_eq!(code, Some(0), "{at}");
            assert_eq!(v["result"], "ok", "{at}");
            assert_eq!(v["stats"]["distinct"], 1, "{at}");
            assert_eq!(v["stats"]["generated"], 2, "{at}");
        }
    }

    // Runtime integer variable x \in {1, 2}: {} \in SUBSET x and (SUBSET x) = (SUBSET x) pass
    let (rt_tla, rt_cfg) = write_spec(
        dir.path(),
        "LazySubsetRuntimeNonSetOk",
        "---- MODULE LazySubsetRuntimeNonSetOk ----\nEXTENDS Naturals\nVARIABLE x\nInit == x \\in {1, 2}\nNext == x' = x\nInv1 == {} \\in SUBSET x\nInv2 == (SUBSET x) = (SUBSET x)\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv1\nINVARIANT Inv2\n",
    );
    for backend in ALL_BACKENDS {
        let (code, v) = check(&rt_tla, &rt_cfg, backend, &[]);
        let at = format!("LazySubsetRuntimeNonSetOk {backend}: {v}");
        assert_eq!(code, Some(0), "{at}");
        assert_eq!(v["result"], "ok", "{at}");
        assert_eq!(v["stats"]["distinct"], 2, "{at}");
        assert_eq!(v["stats"]["generated"], 4, "{at}");
    }

    // (SUBSET 1) = (SUBSET 2) evaluates to FALSE without enumerating -> Inv violated (exit 12)
    let (neq_tla, neq_cfg) = write_spec(
        dir.path(),
        "LazySubsetNonSetNeq",
        "---- MODULE LazySubsetNonSetNeq ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 1\nNext == x' = x\nInv == (SUBSET x) = (SUBSET 2)\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in ALL_BACKENDS {
        let (code, v) = check(&neq_tla, &neq_cfg, backend, &[]);
        let at = format!("LazySubsetNonSetNeq {backend}: {v}");
        assert_eq!(code, Some(12), "{at}");
        assert_eq!(v["violation"]["property"], "Inv", "{at}");
    }

    // {1} \in SUBSET x and IsFiniteSet(SUBSET x) touch the base -> evaluation error (exit 75)
    let err_cases = [
        ("LazySubsetNonSetMemErr", "{1} \\in SUBSET x"),
        ("LazySubsetNonSetFinErr", "IsFiniteSet(SUBSET x)"),
    ];
    for (name, inv) in err_cases {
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
            assert_eq!(code, Some(75), "{at}");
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
