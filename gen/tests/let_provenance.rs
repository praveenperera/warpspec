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
