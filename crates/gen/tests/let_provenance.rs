//! Non-lazy `LET` bindings (tuples and `CHOOSE` over products) have no lazy-vs-normalized
//! `FcnLambdaValue` state in TLC and must generate cleanly across conditional branches without
//! spurious normalization ambiguity refusals, while genuinely lazy `LET` function constructors
//! that are conditionally normalized across branches continue to fail closed cleanly.

use std::path::Path;
use std::process::{Command, Output};

fn generate(spec: &Path, cfg: &Path, out: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec-gen"))
        .arg(spec)
        .arg(cfg)
        .arg(out)
        .output()
        .expect("run warpspec-gen")
}

#[test]
fn non_lazy_let_tuple_and_choose_generate_across_branches() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg_text = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";

    let shapes = [
        (
            "LetTupleReport",
            r"IF y = 0 /\ a[1] = 0 THEN y' = 1 ELSE y' = a[1]",
        ),
        (
            "LetTupleSwapped",
            r"IF a[1] = 0 /\ y = 0 THEN y' = 1 ELSE y' = a[1]",
        ),
        ("LetTupleNoCondRead", r"IF y = 0 THEN y' = 1 ELSE y' = a[1]"),
        (
            "LetTupleNoElseRead",
            r"IF y = 0 /\ a[1] = 0 THEN y' = 1 ELSE y' = 0",
        ),
        (
            "LetTupleDisjThen",
            r"IF y = 1 \/ a[1] = 1 THEN y' = a[1] ELSE y' = 1",
        ),
    ];

    for (name, line5) in shapes {
        let tla = dir.path().join(format!("{name}.tla"));
        let cfg = dir.path().join(format!("{name}.cfg"));
        let out = dir.path().join(format!("{name}.rs"));
        std::fs::write(
            &tla,
            format!(
                "---- MODULE {name} ----\nVARIABLE y\nInit == y = 0\nNext == LET a == <<0>> IN\n        {line5}\nTypeOK == y \\in {{0, 1}}\n====\n"
            ),
        )
        .unwrap();
        std::fs::write(&cfg, cfg_text).unwrap();
        let res = generate(&tla, &cfg, &out);
        assert!(
            res.status.success(),
            "{name} should generate cleanly:\n{}",
            String::from_utf8_lossy(&res.stderr)
        );
    }

    // CHOOSE over a Cartesian product of scalars (same pattern as MultiPaxos_MC)
    let tla = dir.path().join("LetChooseTuple.tla");
    let cfg = dir.path().join("LetChooseTuple.cfg");
    let out = dir.path().join("LetChooseTuple.rs");
    std::fs::write(
        &tla,
        "---- MODULE LetChooseTuple ----\nEXTENDS Integers\nVARIABLE y\nInit == y = 0\nNext == LET bc == CHOOSE bc \\in ((0..1) \\X (0..1)) : bc[1] = y /\\ bc[2] = 0 IN\n        IF y = 0 /\\ bc[1] = 0 THEN y' = 1 ELSE y' = bc[2]\nTypeOK == y \\in {0, 1}\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg, cfg_text).unwrap();
    let res = generate(&tla, &cfg, &out);
    assert!(
        res.status.success(),
        "LetChooseTuple should generate cleanly:\n{}",
        String::from_utf8_lossy(&res.stderr)
    );
}

#[test]
fn ambiguous_lazy_let_function_still_refuses_fail_closed() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = dir.path().join("AmbiguousLazyLet.tla");
    let cfg = dir.path().join("AmbiguousLazyLet.cfg");
    let out = dir.path().join("AmbiguousLazyLet.rs");
    std::fs::write(
        &tla,
        "---- MODULE AmbiguousLazyLet ----\nEXTENDS Integers, Sequences\nCONSTANT m\nVARIABLE v\nInit == v = 0\nNext == v = 0 /\\ v' = 1\nInv == IF v = 0 THEN TRUE ELSE\n  LET f == [i \\in SUBSET {1}, j \\in {1} |-> 0]\n  IN (\\E n \\in {f, m, <<1>>} : TRUE) /\\ f[<<{}, 1, 2>>] = 0\n====\n",
    )
    .unwrap();
    std::fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\n",
    )
    .unwrap();
    let res = generate(&tla, &cfg, &out);
    assert!(
        !res.status.success(),
        "genuinely ambiguous lazy LET function must fail closed"
    );
    let stderr = String::from_utf8_lossy(&res.stderr);
    assert!(
        stderr.contains("conditionally normalized"),
        "expected conditional normalization refusal, got:\n{stderr}"
    );
}

#[test]
fn nested_projection_lazy_function_and_wide_key_effect_fallback_generate_cleanly() {
    let dir = tempfile::tempdir().expect("temp dir");

    // Nested projection through a constructor returning a tuple of a lazy function:
    // TLC evaluates only key 0 and never visits i = 1 (which divides by zero).
    let tla = dir.path().join("NestedProjLazy.tla");
    let cfg = dir.path().join("NestedProjLazy.cfg");
    let out = dir.path().join("NestedProjLazy.rs");
    std::fs::write(
        &tla,
        "---- MODULE NestedProjLazy ----\nEXTENDS Integers\nVARIABLE v\nInit == v = 0\nNext == UNCHANGED v\nInv == LET f == [k \\in {1} |-> <<[i \\in {0, 1} |-> 1 \\div (1 - i)]>>][1][1] IN f[0] = 1\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res = generate(&tla, &cfg, &out);
    assert!(
        res.status.success(),
        "NestedProjLazy should stay lazy and generate cleanly:\n{}",
        String::from_utf8_lossy(&res.stderr)
    );

    // Wide key (65 values, past the first 64-key build threshold) where unvisited key 65
    // invokes an effectful Java builtin (FromCBOR): the whole-function pure probe refuses
    // key 65 and must fall through to the wider key-only fallback covering v \in 0..64.
    let tla2 = dir.path().join("WideKeyPureEffectFallback.tla");
    let cfg2 = dir.path().join("WideKeyPureEffectFallback.cfg");
    let out2 = dir.path().join("WideKeyPureEffectFallback.rs");
    std::fs::write(
        &tla2,
        "---- MODULE WideKeyPureEffectFallback ----\nEXTENDS Integers, CBOR\nVARIABLE v\nInit == v \\in 0..64\nNext == UNCHANGED v\nInv == [i \\in 0..65 |-> IF i = 65 THEN FromCBOR(<<0>>) ELSE i][v] = v\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg2, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res2 = generate(&tla2, &cfg2, &out2);
    assert!(
        res2.status.success(),
        "WideKeyPureEffectFallback should fall through past !pure-effect:\n{}",
        String::from_utf8_lossy(&res2.stderr)
    );

    // Wide key with CBORDeserialize (always PURE_EFFECT_REFUSAL in PureBuiltins) on unvisited key 65
    let tla3 = dir.path().join("WideKeyDeserializeFallback.tla");
    let cfg3 = dir.path().join("WideKeyDeserializeFallback.cfg");
    let out3 = dir.path().join("WideKeyDeserializeFallback.rs");
    std::fs::write(
        &tla3,
        "---- MODULE WideKeyDeserializeFallback ----\nEXTENDS Integers, CBOR\nVARIABLE v\nInit == v \\in 0..64\nNext == UNCHANGED v\nInv == [i \\in 0..65 |-> IF i = 65 THEN CBORDeserialize(\"nope.cbor\") ELSE i][v] = v\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg3, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res3 = generate(&tla3, &cfg3, &out3);
    assert!(
        res3.status.success(),
        "WideKeyDeserializeFallback should fall through past !pure-effect:\n{}",
        String::from_utf8_lossy(&res3.stderr)
    );
}

#[test]
fn combine_non_lazy_image_deep_projections_and_effectful_let_domain() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg_text = "INIT Init\nNEXT Next\nINVARIANT TypeOK\n";

    // `@@` of a function constructor whose image is an ordinary tuple (`<<0>>`) produces a
    // normalized function with non-lazy images: reading `a[1]` across branches must not spuriously refuse.
    let tla_combine = dir.path().join("CombineTupleImage.tla");
    let cfg_combine = dir.path().join("CombineTupleImage.cfg");
    let out_combine = dir.path().join("CombineTupleImage.rs");
    std::fs::write(
        &tla_combine,
        "---- MODULE CombineTupleImage ----\nEXTENDS Integers, TLC\nVARIABLE y\nInit == y = 0\nNext == LET a == ([i \\in {1} |-> <<0>>] @@ (2 :> <<0>>))[1] IN\n        IF y = 0 /\\ a[1] = 0 THEN y' = 1 ELSE y' = a[1]\nTypeOK == y \\in {0, 1}\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_combine, cfg_text).unwrap();
    let res_combine = generate(&tla_combine, &cfg_combine, &out_combine);
    assert!(
        res_combine.status.success(),
        "CombineTupleImage should generate cleanly:\n{}",
        String::from_utf8_lossy(&res_combine.stderr)
    );

    // 32 nested `<<t[1]>>` layers must classify in linear time (no exponential blowup).
    let mut expr = "t".to_string();
    for _ in 0..32 {
        expr = format!("<<({expr})[1]>>");
    }
    let tla_deep = dir.path().join("DeepProjLinear.tla");
    let cfg_deep = dir.path().join("DeepProjLinear.cfg");
    let out_deep = dir.path().join("DeepProjLinear.rs");
    std::fs::write(
        &tla_deep,
        format!(
            "---- MODULE DeepProjLinear ----\nVARIABLE y\nInit == y = 0\nNext == LET t == <<0>> IN LET a == {expr} IN\n        IF y = 0 /\\ a[1] = 0 THEN y' = 1 ELSE y' = a[1]\nTypeOK == y \\in {{0, 1}}\n====\n"
        ),
    )
    .unwrap();
    std::fs::write(&cfg_deep, cfg_text).unwrap();
    let res_deep = generate(&tla_deep, &cfg_deep, &out_deep);
    assert!(
        res_deep.status.success(),
        "DeepProjLinear should generate quickly:\n{}",
        String::from_utf8_lossy(&res_deep.stderr)
    );

    // Cached expression LET whose lazy function domain mutates a TLC register must fail closed
    // rather than re-evaluating the domain on each application and reporting a false violation.
    let tla_fx = dir.path().join("EffectfulLetDomain.tla");
    let cfg_fx = dir.path().join("EffectfulLetDomain.cfg");
    let out_fx = dir.path().join("EffectfulLetDomain.rs");
    std::fs::write(
        &tla_fx,
        "---- MODULE EffectfulLetDomain ----\nEXTENDS Integers, TLC\nVARIABLE v\nASSUME TLCSet(1, 0)\nInit == v = 0\nNext == UNCHANGED v\nInv == LET f == [k \\in {1} |-> <<[i \\in {IF TLCSet(1, TLCGet(1) + 1) THEN 0 ELSE 0, 1} |-> 1 \\div (1 - i)]>>][1][1]\n       IN f[0] = 1 /\\ f[0] = 1 /\\ TLCGet(1) = 1\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_fx, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res_fx = generate(&tla_fx, &cfg_fx, &out_fx);
    assert!(
        !res_fx.status.success(),
        "EffectfulLetDomain must fail closed rather than double-evaluating the cached LET domain"
    );

    // CONSTRAINT with FromCBOR before PrintT must still detect PrintT as a runtime operator.
    let tla_cbor = dir.path().join("ConstraintCborPrint.tla");
    let cfg_cbor = dir.path().join("ConstraintCborPrint.cfg");
    let out_cbor = dir.path().join("ConstraintCborPrint.rs");
    std::fs::write(
        &tla_cbor,
        "---- MODULE ConstraintCborPrint ----\nEXTENDS Integers, TLC, CBOR\nVARIABLE v\nInit == v = 0\nNext == v = 0 /\\ v' = 1\nKeep == IF v = FromCBOR(<<1>>) THEN PrintT(v) ELSE v = 0\n====\n",
    )
    .unwrap();
    std::fs::write(
        &cfg_cbor,
        "INIT Init\nNEXT Next\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    let res_cbor = generate(&tla_cbor, &cfg_cbor, &out_cbor);
    assert!(
        res_cbor.status.success(),
        "ConstraintCborPrint should generate cleanly:\n{}",
        String::from_utf8_lossy(&res_cbor.stderr)
    );
    let generated = std::fs::read_to_string(&out_cbor).unwrap();
    assert!(
        generated.contains("pub const RT_PRINTS: bool = true;"),
        "ConstraintCborPrint must emit RT_PRINTS = true so successor PrintT runs"
    );

    // Sibling PrintT in a LET-bound tuple projection must fail closed with the cached-LET guard
    // rather than running PrintT twice across applications.
    let tla_sib = dir.path().join("SiblingTuplePrintLet.tla");
    let cfg_sib = dir.path().join("SiblingTuplePrintLet.cfg");
    let out_sib = dir.path().join("SiblingTuplePrintLet.rs");
    std::fs::write(
        &tla_sib,
        "---- MODULE SiblingTuplePrintLet ----\nEXTENDS Integers, TLC\nVARIABLE v\nInit == v = 0\nNext == UNCHANGED v\nInv == LET f == <<[i \\in {0} |-> 1], PrintT(v)>>[1] IN f[0] = 1 /\\ f[0] = 1\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_sib, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res_sib = generate(&tla_sib, &cfg_sib, &out_sib);
    assert!(
        !res_sib.status.success(),
        "SiblingTuplePrintLet must fail closed rather than double-executing sibling PrintT"
    );
    let sib_err = String::from_utf8_lossy(&res_sib.stderr);
    assert!(
        sib_err.contains("cached LET function with effectful domain or projection"),
        "expected cached LET setup guard diagnostic, got:\n{sib_err}"
    );

    // Volatile TLCGet selector in a cached LET function (both direct and via captured argument
    // scope) must fail closed with the cached-LET guard rather than re-selecting.
    let tla_sel = dir.path().join("VolatileSelectorLet.tla");
    let cfg_sel = dir.path().join("VolatileSelectorLet.cfg");
    let out_sel = dir.path().join("VolatileSelectorLet.rs");
    std::fs::write(
        &tla_sel,
        "---- MODULE VolatileSelectorLet ----\nEXTENDS Integers, TLC\nVARIABLE v\nASSUME TLCSet(1, 0)\nInit == v = 0\nNext == UNCHANGED v\nInv == LET f == IF TLCGet(1) = 0 THEN [i \\in {0} |-> 0] ELSE [i \\in {0} |-> 1] IN f[0] = 0 /\\ TLCSet(1, 1) /\\ f[0] = 0\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_sel, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res_sel = generate(&tla_sel, &cfg_sel, &out_sel);
    assert!(
        !res_sel.status.success(),
        "VolatileSelectorLet must fail closed rather than re-evaluating volatile TLCGet selector"
    );
    let sel_err = String::from_utf8_lossy(&res_sel.stderr);
    assert!(
        sel_err.contains("cached LET function with effectful domain or projection"),
        "expected cached LET setup guard diagnostic, got:\n{sel_err}"
    );

    let tla_cap = dir.path().join("CapturedArgVolatileLet.tla");
    let cfg_cap = dir.path().join("CapturedArgVolatileLet.cfg");
    let out_cap = dir.path().join("CapturedArgVolatileLet.rs");
    std::fs::write(
        &tla_cap,
        "---- MODULE CapturedArgVolatileLet ----\nEXTENDS Integers, TLC\nVARIABLE v\nASSUME TLCSet(1, 0)\nPick(c) == IF c = 0 THEN [i \\in {0} |-> 0] ELSE [i \\in {0} |-> 1]\nInit == v = 0\nNext == UNCHANGED v\nInv == LET Read(k) == TLCGet(k) IN LET f == Pick(Read(1)) IN f[0] = 0 /\\ TLCSet(1, 1) /\\ f[0] = 0\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_cap, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res_cap = generate(&tla_cap, &cfg_cap, &out_cap);
    assert!(
        !res_cap.status.success(),
        "CapturedArgVolatileLet must fail closed when captured argument reads TLCGet"
    );
    let cap_err = String::from_utf8_lossy(&res_cap.stderr);
    assert!(
        cap_err.contains("cached LET function with effectful domain or projection"),
        "expected cached LET setup guard diagnostic, got:\n{cap_err}"
    );

    // Compound cached LET expressions holding runtime TLC operators (such as an unselected
    // sibling with TLCGet, an EXCEPT base with TLCGet read via `@`, or a `.field` sibling with
    // PrintT) fail closed conservatively rather than duplicating effects or re-reading registers.
    let tla_except_at = dir.path().join("ExceptBaseVolatileAt.tla");
    let cfg_except_at = dir.path().join("ExceptBaseVolatileAt.cfg");
    let out_except_at = dir.path().join("ExceptBaseVolatileAt.rs");
    std::fs::write(
        &tla_except_at,
        "---- MODULE ExceptBaseVolatileAt ----\nEXTENDS Integers, TLC\nVARIABLE v\nASSUME TLCSet(1, 0)\nInit == v = 0\nNext == UNCHANGED v\nInv == LET f == [[i \\in {0, 1} |-> TLCGet(1)] EXCEPT ![1] = @ + 1] IN f[1] = 1 /\\ TLCSet(1, 1) /\\ f[1] = 1\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_except_at, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res_except_at = generate(&tla_except_at, &cfg_except_at, &out_except_at);
    assert!(
        !res_except_at.status.success(),
        "ExceptBaseVolatileAt must fail closed rather than re-reading TLCGet(1) via @"
    );
    let except_at_err = String::from_utf8_lossy(&res_except_at.stderr);
    assert!(
        except_at_err.contains("cached LET function with effectful domain or projection"),
        "expected cached LET setup guard diagnostic, got:\n{except_at_err}"
    );

    let tla_field_sib = dir.path().join("FieldSiblingPrintLet.tla");
    let cfg_field_sib = dir.path().join("FieldSiblingPrintLet.cfg");
    let out_field_sib = dir.path().join("FieldSiblingPrintLet.rs");
    std::fs::write(
        &tla_field_sib,
        "---- MODULE FieldSiblingPrintLet ----\nEXTENDS Integers, TLC\nVARIABLE v\nInit == v = 0\nNext == UNCHANGED v\nInv == LET f == <<[i \\in {0} |-> [j \\in {0} |-> 0]], [keep |-> 0, hidden |-> <<[k \\in {0} |-> PrintT(k)]>>].keep>>[1][0] IN f[0] = 0 /\\ f[0] = 0\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_field_sib, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res_field_sib = generate(&tla_field_sib, &cfg_field_sib, &out_field_sib);
    assert!(
        !res_field_sib.status.success(),
        "FieldSiblingPrintLet must fail closed rather than replaying sibling PrintT"
    );
    let field_sib_err = String::from_utf8_lossy(&res_field_sib.stderr);
    assert!(
        field_sib_err.contains("cached LET function with effectful domain or projection"),
        "expected cached LET setup guard diagnostic, got:\n{field_sib_err}"
    );

    // Pure recursive selector F(n) in a cached LET must not hit the reaches_rt_ops visit cap.
    let tla_rec = dir.path().join("PureRecursiveSelector.tla");
    let cfg_rec = dir.path().join("PureRecursiveSelector.cfg");
    let out_rec = dir.path().join("PureRecursiveSelector.rs");
    std::fs::write(
        &tla_rec,
        "---- MODULE PureRecursiveSelector ----\nEXTENDS Integers\nVARIABLE v\nRECURSIVE F(_)\nF(n) == IF n = 0 THEN 0 ELSE F(n - 1)\nInit == v = 0\nNext == UNCHANGED v\nInv == LET f == IF F(0) = 0 THEN [i \\in {0, 1} |-> 1 \\div (1 - i)] ELSE [i \\in {0} |-> 0] IN f[0] = 1\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_rec, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res_rec = generate(&tla_rec, &cfg_rec, &out_rec);
    assert!(
        res_rec.status.success(),
        "PureRecursiveSelector should generate cleanly:\n{}",
        String::from_utf8_lossy(&res_rec.stderr)
    );

    // Local recursive closure capturing different operators (`Run(Pure, 0)` before
    // `Run(Read, 0)`) must NOT conflate the two closures in `reaches_rt_ops`.
    let tla_rec_cap = dir.path().join("RecursiveClosureCapturedOp.tla");
    let cfg_rec_cap = dir.path().join("RecursiveClosureCapturedOp.cfg");
    let out_rec_cap = dir.path().join("RecursiveClosureCapturedOp.rs");
    std::fs::write(
        &tla_rec_cap,
        "---- MODULE RecursiveClosureCapturedOp ----\nEXTENDS Integers, TLC\nVARIABLE v\nASSUME TLCSet(1, 0)\nPure(k) == 0\nRead(k) == TLCGet(k)\nRun(Op(_), n) == LET RECURSIVE F(_) F(m) == IF m = 0 THEN Op(1) ELSE F(m - 1) IN F(n)\nInit == v = 0\nNext == UNCHANGED v\nInv == LET f == IF Run(Pure, 0) = 0 /\\ Run(Read, 0) = 0 THEN [i \\in {0} |-> 0] ELSE [i \\in {0} |-> 1] IN f[0] = 0 /\\ TLCSet(1, 1) /\\ f[0] = 0\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_rec_cap, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res_rec_cap = generate(&tla_rec_cap, &cfg_rec_cap, &out_rec_cap);
    assert!(
        !res_rec_cap.status.success(),
        "RecursiveClosureCapturedOp must fail closed when second closure captures Read/TLCGet"
    );
    let rec_cap_err = String::from_utf8_lossy(&res_rec_cap.stderr);
    assert!(
        rec_cap_err.contains("cached LET function with effectful domain or projection"),
        "expected cached LET setup guard diagnostic, got:\n{rec_cap_err}"
    );

    // Pure local `TLCGet(k) == k` without EXTENDS TLC must NOT be treated as TLC's runtime op.
    let tla_pure_get = dir.path().join("PureLocalTlcGet.tla");
    let cfg_pure_get = dir.path().join("PureLocalTlcGet.cfg");
    let out_pure_get = dir.path().join("PureLocalTlcGet.rs");
    std::fs::write(
        &tla_pure_get,
        "---- MODULE PureLocalTlcGet ----\nEXTENDS Integers\nVARIABLE v\nInit == v = 0\nNext == UNCHANGED v\nInv == LET TLCGet(k) == k IN LET f == IF TLCGet(0) = 0 THEN [i \\in {0} |-> 0] ELSE [i \\in {0} |-> 1] IN f[0] = 0\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_pure_get, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res_pure_get = generate(&tla_pure_get, &cfg_pure_get, &out_pure_get);
    assert!(
        res_pure_get.status.success(),
        "PureLocalTlcGet should generate cleanly:\n{}",
        String::from_utf8_lossy(&res_pure_get.stderr)
    );

    // Higher-order operator parameter invoking TLCGet in a cached LET selector must fail closed.
    let tla_ho = dir.path().join("HigherOrderOpVolatileLet.tla");
    let cfg_ho = dir.path().join("HigherOrderOpVolatileLet.cfg");
    let out_ho = dir.path().join("HigherOrderOpVolatileLet.rs");
    std::fs::write(
        &tla_ho,
        "---- MODULE HigherOrderOpVolatileLet ----\nEXTENDS Integers, TLC\nVARIABLE v\nASSUME TLCSet(1, 0)\nRead(i) == TLCGet(i)\nRun(Op(_)) == Op(1)\nInit == v = 0\nNext == UNCHANGED v\nInv == LET f == IF Run(Read) = 0 THEN [i \\in {0} |-> 0] ELSE [i \\in {0} |-> 1] IN f[0] = 0 /\\ TLCSet(1, 1) /\\ f[0] = 0\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_ho, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res_ho = generate(&tla_ho, &cfg_ho, &out_ho);
    assert!(
        !res_ho.status.success(),
        "HigherOrderOpVolatileLet must fail closed when higher-order op reads TLCGet"
    );
    let ho_err = String::from_utf8_lossy(&res_ho.stderr);
    assert!(
        ho_err.contains("cached LET function with effectful domain or projection"),
        "expected cached LET setup guard diagnostic, got:\n{ho_err}"
    );

    // Unselected tuple member wrapping a FuncCons in IF is eagerly evaluated by apply_picked,
    // so a runtime TLCGet(99) inside it must fail closed rather than emit an undefined-register check.
    let tla_if_sib = dir.path().join("IfWrappedSiblingFn.tla");
    let cfg_if_sib = dir.path().join("IfWrappedSiblingFn.cfg");
    let out_if_sib = dir.path().join("IfWrappedSiblingFn.rs");
    std::fs::write(
        &tla_if_sib,
        "---- MODULE IfWrappedSiblingFn ----\nEXTENDS Integers, TLC\nVARIABLE v\nInit == v \\in {0, 1}\nNext == UNCHANGED v\nInv == LET f == <<[i \\in {0} |-> 1], IF v = 1 THEN [j \\in {0} |-> TLCGet(99)] ELSE [j \\in {0} |-> 0]>>[1] IN f[0] = 1\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_if_sib, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res_if_sib = generate(&tla_if_sib, &cfg_if_sib, &out_if_sib);
    assert!(
        !res_if_sib.status.success(),
        "IfWrappedSiblingFn must fail closed rather than eagerly forcing IF sibling TLCGet(99)"
    );
    let if_sib_err = String::from_utf8_lossy(&res_if_sib.stderr);
    assert!(
        if_sib_err.contains("cached LET function with effectful domain or projection"),
        "expected cached LET setup guard diagnostic, got:\n{if_sib_err}"
    );

    // EXCEPT replacement holding a FuncCons with TLCGet(99) in a cached LET must fail closed
    // rather than materializing the unapplied replacement body on each read of f[0].
    let tla_exc = dir.path().join("ExceptReplacementRtLet.tla");
    let cfg_exc = dir.path().join("ExceptReplacementRtLet.cfg");
    let out_exc = dir.path().join("ExceptReplacementRtLet.rs");
    std::fs::write(
        &tla_exc,
        "---- MODULE ExceptReplacementRtLet ----\nEXTENDS Integers, TLC\nVARIABLE v\nInit == v = 0\nNext == UNCHANGED v\nInv == LET f == [[i \\in {0, 1} |-> 0] EXCEPT ![1] = [j \\in {0} |-> TLCGet(99)]] IN f[0] = 0 /\\ f[0] = 0\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_exc, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res_exc = generate(&tla_exc, &cfg_exc, &out_exc);
    assert!(
        !res_exc.status.success(),
        "ExceptReplacementRtLet must fail closed rather than forcing EXCEPT replacement TLCGet(99)"
    );
    let exc_err = String::from_utf8_lossy(&res_exc.stderr);
    assert!(
        exc_err.contains("cached LET function with effectful domain or projection"),
        "expected cached LET setup guard diagnostic, got:\n{exc_err}"
    );

    // Local user-defined `Tail(x)` returning a lazy function must stay lazy (never misclassified as Sequences!Tail).
    let tla_tail = dir.path().join("LocalTailLazy.tla");
    let cfg_tail = dir.path().join("LocalTailLazy.cfg");
    let out_tail = dir.path().join("LocalTailLazy.rs");
    std::fs::write(
        &tla_tail,
        "---- MODULE LocalTailLazy ----\nEXTENDS Integers\nVARIABLE v\nInit == v = 0\nNext == UNCHANGED v\nInv == LET Tail(x) == [i \\in {0, 1} |-> 1 \\div (1 - i)] IN LET f == Tail(0) IN f[0] = 1\n====\n",
    )
    .unwrap();
    std::fs::write(&cfg_tail, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let res_tail = generate(&tla_tail, &cfg_tail, &out_tail);
    assert!(
        res_tail.status.success(),
        "LocalTailLazy must stay lazy and generate cleanly:\n{}",
        String::from_utf8_lossy(&res_tail.stderr)
    );

    // 24-level parameterized operator diamond must classify within visit budget without hanging.
    let mut defs = String::from("D0(x) == <<x>>\n");
    for k in 1..=24 {
        defs.push_str(&format!(
            "D{k}(x) == IF TRUE THEN D{}(x) ELSE D{}(x)\n",
            k - 1,
            k - 1
        ));
    }
    let tla_dia = dir.path().join("ParamDiamondBounded.tla");
    let cfg_dia = dir.path().join("ParamDiamondBounded.cfg");
    let out_dia = dir.path().join("ParamDiamondBounded.rs");
    std::fs::write(
        &tla_dia,
        format!(
            "---- MODULE ParamDiamondBounded ----\nVARIABLE y\n{defs}Init == y = 0\nNext == LET a == D24(0) IN y' = a[1]\nTypeOK == y \\in {{0}}\n====\n"
        ),
    )
    .unwrap();
    std::fs::write(&cfg_dia, cfg_text).unwrap();
    let res_dia = generate(&tla_dia, &cfg_dia, &out_dia);
    assert!(
        res_dia.status.success(),
        "ParamDiamondBounded should finish within budget:\n{}",
        String::from_utf8_lossy(&res_dia.stderr)
    );
}
