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

/// TLC binds `tlc2.module.Bags` Java methods directly onto each operator's body, so overriding
/// a sibling operator in `.cfg` (`BagToSet <- Override`, `BagToSet = {1}`, `BagIn <- Override`)
/// does not affect un-overridden Java operators like `BagIn` or `CopiesIn`, while a direct
/// override (`BagIn <- Override`, `BagIn <-[Bags] Override`) still overrides `BagIn` and a
/// module-scoped constant value (`BagIn = [Bags] TRUE`, `EmptyBag = [Bags] 42`) is overwritten
/// by TLC's `processModuleOverrides`.
#[test]
fn java_module_overrides_ignore_cfg_overrides_on_sibling_operators() {
    let all_backends = [crate::harness::AUTO_COLD, "interp", "jit", "rustc"];
    let compiled_backends = [crate::harness::AUTO_COLD, "jit", "rustc"];

    let bag_to_set_tla = "---- MODULE Bag1 ----\nEXTENDS Bags, TLC\nVARIABLE x\nOverride(b) == {1}\nInit == x = 2\nNext == x' = x\nInv == BagIn(1, x :> 1)\n====\n";
    let bag_to_set_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT BagToSet <- Override\n";
    let dir = tempfile::tempdir().expect("temp dir");
    let (spec, conf) = write_spec(dir.path(), "Bag1", bag_to_set_tla, bag_to_set_cfg);
    for b in all_backends {
        let (code, v) = check(&spec, &conf, b, &[]);
        if matches!(b, "jit" | "rustc") {
            crate::startup_checks::assert_unsupported(code, &v, crate::startup_checks::JAVA, &[]);
            continue;
        }
        assert_eq!(code, Some(12), "BagToSet<-Override on {b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "on {b}: {v}");
        assert_eq!(v["trace"][0]["vars"]["x"], 2, "on {b}: {v}");
    }
    let tlc_out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .env("WARPSPEC_CACHE_DIR", crate::harness::cache_dir())
        .args([
            "tlc",
            "-config",
            crate::support::arg(&conf),
            crate::support::arg(&spec),
        ])
        .output()
        .expect("run warpspec tlc");
    assert_eq!(
        tlc_out.status.code(),
        Some(12),
        "BagToSet<-Override via warpspec tlc: stdout={} stderr={}",
        String::from_utf8_lossy(&tlc_out.stdout),
        String::from_utf8_lossy(&tlc_out.stderr),
    );

    // Unscoped value override on BagToSet also must not affect Bags!BagIn (TLC: exit 12)
    let val_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT BagToSet = {1}\n";
    let (spec_v, conf_v) = write_spec(
        dir.path(),
        "BagVal",
        &bag_to_set_tla.replace("MODULE Bag1", "MODULE BagVal"),
        val_cfg,
    );
    for b in all_backends {
        let (code, v) = check(&spec_v, &conf_v, b, &[]);
        if matches!(b, "jit" | "rustc") {
            crate::startup_checks::assert_unsupported(code, &v, crate::startup_checks::JAVA, &[]);
            continue;
        }
        assert_eq!(code, Some(12), "BagToSet={{1}} on {b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "on {b}: {v}");
    }

    // Direct unscoped override `BagIn <- Override` overrides BagIn (TLC: exit 0)
    let bag_in_tla = "---- MODULE Bag2 ----\nEXTENDS Bags, TLC\nVARIABLE x\nOverride(e, b) == TRUE\nInit == x = 2\nNext == x' = x\nInv == BagIn(1, x :> 1)\n====\n";
    let bag_in_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT BagIn <- Override\n";
    let (spec2, conf2) = write_spec(dir.path(), "Bag2", bag_in_tla, bag_in_cfg);
    for b in all_backends {
        let (code, v) = check(&spec2, &conf2, b, &[]);
        assert_eq!(code, Some(0), "BagIn<-Override on {b}: {v}");
        assert_eq!(crate::harness::counts(&v), (1, 2, 1), "on {b}: {v}");
    }

    // `CopiesIn` runs Java directly and ignores `BagIn <- Override` (TLC: exit 0)
    let copies_tla = "---- MODULE Bag3 ----\nEXTENDS Bags, TLC\nVARIABLE x\nOverride(e, b) == TRUE\nInit == x = 2\nNext == x' = x\nInv == CopiesIn(1, x :> 1) = 0\n====\n";
    let (spec3, conf3) = write_spec(dir.path(), "Bag3", copies_tla, bag_in_cfg);
    for b in all_backends {
        let (code, v) = check(&spec3, &conf3, b, &[]);
        if matches!(b, "jit" | "rustc") {
            crate::startup_checks::assert_unsupported(code, &v, crate::startup_checks::JAVA, &[]);
            continue;
        }
        assert_eq!(code, Some(0), "CopiesIn with BagIn<-Override on {b}: {v}");
        assert_eq!(crate::harness::counts(&v), (1, 2, 1), "on {b}: {v}");
    }

    // Module-scoped `<-` overrides Java (`BagIn <-[Bags] Override`: TLC exit 0), whereas
    // module-scoped `=` is overwritten by `processModuleOverrides` (`BagIn = [Bags] TRUE`: TLC exit 12)
    let scoped_rep_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT BagIn <-[Bags] Override\n";
    let (spec4, conf4) = write_spec(
        dir.path(),
        "Bag4",
        &bag_in_tla.replace("MODULE Bag2", "MODULE Bag4"),
        scoped_rep_cfg,
    );
    for b in compiled_backends {
        let (code, v) = check(&spec4, &conf4, b, &[]);
        assert_eq!(code, Some(0), "BagIn<-[Bags]Override on {b}: {v}");
        assert_eq!(crate::harness::counts(&v), (1, 2, 1), "on {b}: {v}");
    }
    let scoped_val_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT BagIn = [Bags] TRUE\n";
    let (spec5, conf5) = write_spec(
        dir.path(),
        "Bag5",
        &bag_in_tla.replace("MODULE Bag2", "MODULE Bag5"),
        scoped_val_cfg,
    );
    for b in compiled_backends {
        let (code, v) = check(&spec5, &conf5, b, &[]);
        if matches!(b, "jit" | "rustc") {
            crate::startup_checks::assert_unsupported(code, &v, crate::startup_checks::JAVA, &[]);
            continue;
        }
        assert_eq!(code, Some(12), "BagIn=[Bags]TRUE on {b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "on {b}: {v}");
    }

    // 0-arity `EmptyBag = [Bags] 42` is also overwritten by `Bags.EmptyBag` (TLC: exit 75)
    let empty_tla = "---- MODULE BagEmpty ----\nEXTENDS Bags, TLC\nVARIABLE x\nInit == x = 2\nNext == x' = x\nInv == EmptyBag = 42\n====\n";
    let empty_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT EmptyBag = [Bags] 42\n";
    let (spec6, conf6) = write_spec(dir.path(), "BagEmpty", empty_tla, empty_cfg);
    for b in all_backends {
        let (code, v) = check(&spec6, &conf6, b, &[]);
        if matches!(b, "jit" | "rustc") {
            crate::startup_checks::assert_unsupported(
                code,
                &v,
                "startup definition EmptyBag is not canonical: TLC holds this value in a form that matters: a FcnRcd built in a form the canonical value does not keep",
                &[],
            );
            continue;
        }
        assert_eq!(code, Some(75), "EmptyBag=[Bags]42 on {b}: {v}");
    }

    // Partial `@Evaluation` overrides (`SequencesExt!ReplaceFirstSubSeq` falls back to pure TLA+
    // for tuple arguments) must still observe cfg overrides on helper operators like `SubSeqs`
    let repl_tla = "---- MODULE SeqRepl ----\nEXTENDS SequencesExt\nVARIABLE x\nEmpty(s) == {}\nInit == x = ReplaceFirstSubSeq(<<2>>, <<1>>, <<1>>)\nNext == x' = x\nInv == x = <<1>>\n====\n";
    let repl_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT SubSeqs <- Empty\n";
    let (spec7, conf7) = write_spec(dir.path(), "SeqRepl", repl_tla, repl_cfg);
    for b in all_backends {
        let (code, v) = check(&spec7, &conf7, b, &[]);
        if matches!(b, "jit" | "rustc") {
            crate::startup_checks::assert_unsupported(code, &v, crate::startup_checks::JAVA, &[]);
            continue;
        }
        assert_eq!(
            code,
            Some(0),
            "ReplaceFirstSubSeq tuple with SubSeqs<-Empty on {b}: {v}"
        );
        assert_eq!(crate::harness::counts(&v), (1, 2, 1), "on {b}: {v}");
    }
}
