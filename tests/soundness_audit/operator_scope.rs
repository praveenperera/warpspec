//! An operator argument names a definition in the caller's module: `Apply(F, x)` in a spec
//! that defines F passes the spec's F, though the module defining `Apply` has a LOCAL F of
//! its own, which its `Helper(x)` passes. Tier 0, which holds one namespace, renames the
//! LOCAL F apart in its module, so each call passes its own module's (TLC 2026.11.28)

use serde_json::json;

use crate::harness::counts;
use crate::support::{Expect, Tlc, Verdict, assert_every_run, assert_verdict, check_modes};

fn assert_all_backends(what: &str, tla: &str, cfg: &str, others: &[(&str, &str)], want: Verdict) {
    assert_verdict(what, tla, cfg, others, want);
    for (at, (code, v)) in check_modes(tla, cfg, others, "interp") {
        let at = format!("{what} on {at}");
        match want {
            Verdict::Ok(distinct, generated) => {
                assert_eq!(code, Some(0), "{at}: {v}");
                assert_eq!(v["result"], "ok", "{at}: {v}");
                let (d, g, _) = counts(&v);
                assert_eq!((d, g), (distinct, generated), "{at}: {v}");
            }
            Verdict::Error(exit) => {
                assert_eq!(code, Some(exit), "{at}: {v}");
                assert_eq!(v["violation"], serde_json::Value::Null, "{at}: {v}");
            }
            Verdict::Violated(exit, name) => {
                assert_eq!(code, Some(exit), "{at}: {v}");
                assert_eq!(v["violation"]["property"], name, "{at}: {v}");
            }
            Verdict::ErrorTrace(exit, var, states) => {
                assert_eq!(code, Some(exit), "{at}: {v}");
                assert_eq!(v["violation"], serde_json::Value::Null, "{at}: {v}");
                let trace = v["trace"].as_array().expect("a trace");
                let values: Vec<_> = trace.iter().map(|s| s["tla"][var].as_str()).collect();
                let want: Vec<_> = states.iter().map(|&s| Some(s)).collect();
                assert_eq!(values, want, "{at}: {v}");
            }
            Verdict::Refused | Verdict::Unsupported => {
                unreachable!("unexpected verdict kind for assert_all_backends")
            }
        }
    }
}

#[test]
fn an_operator_argument_is_the_callers_definition() {
    let step = [json!({ "x": 0 }), json!({ "x": 1 })];
    let first = [json!({ "x": 0 })];
    let cases = [
        // TLC: exit 12, Safe at x = 1
        ("HigherScope", Tlc::Violated("Safe", &step)),
        // the helper's own `Apply(F, v)` passes its LOCAL F: Bad fails at once
        ("HigherScopeOwn", Tlc::Violated("Bad", &first)),
    ];
    for (module, want) in cases {
        assert_every_run(module, &[], &Expect::everywhere(want));
    }
}

#[test]
fn unchanged_instance_and_let_boundaries_match_tlc() {
    let leaf = r#"---- MODULE L ----
VARIABLE v
W == v
vars == <<v>>
Keep == UNCHANGED vars
KeepW == UNCHANGED W
KeepSq == [v = 1 /\ v' = 1]_vars
====
"#;
    let mid = r#"---- MODULE Mid ----
VARIABLE a
I == INSTANCE L WITH v <- a
KeepOuter == UNCHANGED I!vars
KeepInner == I!Keep
====
"#;

    // module INSTANCE: written outside vs internal, single var vs tuple vs mixed tuple, [A]_v
    let mod_inst = |next: &str| {
        format!(
            "---- MODULE M ----\nVARIABLE x\nI == INSTANCE L WITH v <- x\nInit == x = 0\nNext == {next}\n====\n"
        )
    };
    let bare_inst = |next: &str| {
        format!(
            "---- MODULE M ----\nVARIABLE x\nINSTANCE L WITH v <- x\nInit == x = 0\nNext == {next}\n====\n"
        )
    };
    let let_inst = |next: &str| {
        format!(
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == LET I == INSTANCE L WITH v <- x IN {next}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\n";

    // cases where UNCHANGED crosses SubstInNode / LET / Label around a tuple before x is assigned -> TLC exit 75
    for (label, tla, others) in [
        (
            "module INSTANCE outside UNCHANGED I!vars",
            mod_inst("UNCHANGED I!vars"),
            vec![("L", leaf)],
        ),
        (
            "module INSTANCE outside mixed <<I!vars, x>>",
            mod_inst("UNCHANGED <<I!vars, x>>"),
            vec![("L", leaf)],
        ),
        (
            "module INSTANCE outside [A]_(I!vars)",
            mod_inst("[x = 1 /\\ x' = 1]_(I!vars)"),
            vec![("L", leaf)],
        ),
        (
            "bare INSTANCE outside UNCHANGED vars",
            bare_inst("UNCHANGED vars"),
            vec![("L", leaf)],
        ),
        (
            "bare INSTANCE outside mixed <<vars, x>>",
            bare_inst("UNCHANGED <<vars, x>>"),
            vec![("L", leaf)],
        ),
        (
            "bare INSTANCE outside [A]_vars",
            bare_inst("[x = 1 /\\ x' = 1]_vars"),
            vec![("L", leaf)],
        ),
        (
            "nested INSTANCE KeepOuter crosses inner SubstInNode",
            "---- MODULE M ----\nVARIABLE x\nK == INSTANCE Mid WITH a <- x\nInit == x = 0\nNext == K!KeepOuter\n====\n"
                .to_owned(),
            vec![("L", leaf), ("Mid", mid)],
        ),
        (
            "nested INSTANCE outside UNCHANGED K!I!vars",
            "---- MODULE M ----\nVARIABLE x\nK == INSTANCE Mid WITH a <- x\nInit == x = 0\nNext == UNCHANGED K!I!vars\n====\n"
                .to_owned(),
            vec![("L", leaf), ("Mid", mid)],
        ),
        (
            "LET INSTANCE outside UNCHANGED I!vars",
            let_inst("UNCHANGED I!vars"),
            vec![("L", leaf)],
        ),
        (
            "LET INSTANCE outside mixed <<I!vars, x>>",
            let_inst("UNCHANGED <<I!vars, x>>"),
            vec![("L", leaf)],
        ),
        (
            "LET INSTANCE nested Mid!KeepOuter",
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == LET K == INSTANCE Mid WITH a <- x IN K!KeepOuter\n====\n"
                .to_owned(),
            vec![("L", leaf), ("Mid", mid)],
        ),
        (
            "UNCHANGED (LET t == <<x>> IN t)",
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED (LET t == <<x>> IN t)\n====\n"
                .to_owned(),
            vec![],
        ),
        (
            "UNCHANGED (Lab :: <<x>>)",
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED (Lab :: <<x>>)\n====\n"
                .to_owned(),
            vec![],
        ),
        (
            "x assigned but second variable y unassigned in UNCHANGED I!vars",
            "---- MODULE M ----\nVARIABLES x, y\n---- MODULE Pair ----\nVARIABLES u, w\nvars == <<u, w>>\n====\nI == INSTANCE Pair WITH u <- x, w <- y\nInit == x = 0 /\\ y = 0\nNext == x' = 0 /\\ UNCHANGED I!vars\n====\n"
                .to_owned(),
            vec![],
        ),
    ] {
        assert_all_backends(label, &tla, cfg, &others, Verdict::Error(75));
    }

    // valid cases: internal UNCHANGED, single-variable alias, mixed tuple assigning x first,
    // and WITH v <- <<x, y>> substitution -> TLC exit 0 (1 distinct, 2 generated)
    for (label, tla, others) in [
        (
            "module INSTANCE internal I!Keep",
            mod_inst("I!Keep"),
            vec![("L", leaf)],
        ),
        (
            "module INSTANCE single-variable alias UNCHANGED I!W",
            mod_inst("UNCHANGED I!W"),
            vec![("L", leaf)],
        ),
        (
            "module INSTANCE mixed tuple <<x, I!vars>>",
            mod_inst("UNCHANGED <<x, I!vars>>"),
            vec![("L", leaf)],
        ),
        (
            "module INSTANCE pre-assigned x' = x /\\ UNCHANGED I!vars",
            mod_inst("x' = x /\\ UNCHANGED I!vars"),
            vec![("L", leaf)],
        ),
        (
            "bare INSTANCE internal Keep",
            bare_inst("Keep"),
            vec![("L", leaf)],
        ),
        (
            "bare INSTANCE internal KeepSq",
            bare_inst("KeepSq"),
            vec![("L", leaf)],
        ),
        (
            "bare INSTANCE single-variable alias UNCHANGED W",
            bare_inst("UNCHANGED W"),
            vec![("L", leaf)],
        ),
        (
            "bare INSTANCE mixed tuple <<x, vars>>",
            bare_inst("UNCHANGED <<x, vars>>"),
            vec![("L", leaf)],
        ),
        (
            "nested INSTANCE internal K!KeepInner",
            "---- MODULE M ----\nVARIABLE x\nK == INSTANCE Mid WITH a <- x\nInit == x = 0\nNext == K!KeepInner\n====\n"
                .to_owned(),
            vec![("L", leaf), ("Mid", mid)],
        ),
        (
            "LET INSTANCE internal I!Keep",
            let_inst("I!Keep"),
            vec![("L", leaf)],
        ),
        (
            "LET INSTANCE single-variable alias UNCHANGED I!W",
            let_inst("UNCHANGED I!W"),
            vec![("L", leaf)],
        ),
        (
            "LET INSTANCE mixed tuple <<x, I!vars>>",
            let_inst("UNCHANGED <<x, I!vars>>"),
            vec![("L", leaf)],
        ),
        (
            "UNCHANGED (LET t == x IN t) single variable",
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED (LET t == x IN t)\n====\n"
                .to_owned(),
            vec![],
        ),
        (
            "UNCHANGED (Lab :: x) single variable",
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED (Lab :: x)\n====\n"
                .to_owned(),
            vec![],
        ),
        (
            "WITH v <- <<x, y>> internal UNCHANGED vars",
            "---- MODULE M ----\nVARIABLES x, y\nI == INSTANCE L WITH v <- <<x, y>>\nInit == x = 0 /\\ y = 0\nNext == I!Keep\n====\n"
                .to_owned(),
            vec![("L", leaf)],
        ),
        (
            "WITH v <- <<x, y>> internal UNCHANGED v",
            "---- MODULE M ----\nVARIABLES x, y\nI == INSTANCE L WITH v <- <<x, y>>\nInit == x = 0 /\\ y = 0\nNext == I!KeepW\n====\n"
                .to_owned(),
            vec![("L", leaf)],
        ),
    ] {
        assert_all_backends(label, &tla, cfg, &others, Verdict::Ok(1, 2));
    }
}

#[test]
fn unchanged_enabled_tuple_order_and_indirections_match_tlc() {
    let leaf = r#"---- MODULE L ----
VARIABLE v
W == v
vars == <<v>>
Keep == UNCHANGED vars
====
"#;

    // TLC's `enabledUnchangedImpl` visits tuple elements in `0, n-1, n-2, ..., 1` stack order,
    // applied recursively to nested tuples
    let enabled_spec = |vars: &str, init: &str, next: &str, inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals\n{vars}\nI == INSTANCE L WITH v <- y\n\
             Init == {init}\nNext == {next}\nInv == {inv}\n====\n"
        )
    };
    let inv_cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

    // 2-variable flat tuple: <<x, I!vars, y>> visits x, y, I!vars -> OK (2 distinct, 3 generated)
    assert_all_backends(
        "ENABLED (UNCHANGED <<x, I!vars, y>>) visits x, y, I!vars",
        &enabled_spec(
            "VARIABLES x, y",
            "x = 0 /\\ y = 0",
            "x' = 1 - x /\\ y' = y",
            "ENABLED (UNCHANGED <<x, I!vars, y>>)",
        ),
        inv_cfg,
        &[("L", leaf)],
        Verdict::Ok(2, 3),
    );
    // 2-variable flat tuple: <<x, y, I!vars>> visits x, I!vars, y -> exit 75
    assert_all_backends(
        "ENABLED (UNCHANGED <<x, y, I!vars>>) visits x, I!vars, y",
        &enabled_spec(
            "VARIABLES x, y",
            "x = 0 /\\ y = 0",
            "x' = 1 - x /\\ y' = y",
            "ENABLED (UNCHANGED <<x, y, I!vars>>)",
        ),
        inv_cfg,
        &[("L", leaf)],
        Verdict::Error(75),
    );
    // nested tuple: <<x, <<y, I!vars>>, z>> visits x, z, y, I!vars -> OK (2 distinct, 3 generated)
    assert_all_backends(
        "ENABLED nested <<x, <<y, I!vars>>, z>> visits x, z, y, I!vars",
        &enabled_spec(
            "VARIABLES x, y, z",
            "x = 0 /\\ y = 0 /\\ z = 0",
            "x' = 1 - x /\\ y' = y /\\ z' = z",
            "ENABLED (UNCHANGED <<x, <<y, I!vars>>, z>>)",
        ),
        inv_cfg,
        &[("L", leaf)],
        Verdict::Ok(2, 3),
    );
    // nested tuple: <<x, <<I!vars, y>>, z>> visits x, z, I!vars, y -> exit 75
    assert_all_backends(
        "ENABLED nested <<x, <<I!vars, y>>, z>> visits x, z, I!vars, y",
        &enabled_spec(
            "VARIABLES x, y, z",
            "x = 0 /\\ y = 0 /\\ z = 0",
            "x' = 1 - x /\\ y' = y /\\ z' = z",
            "ENABLED (UNCHANGED <<x, <<I!vars, y>>, z>>)",
        ),
        inv_cfg,
        &[("L", leaf)],
        Verdict::Error(75),
    );
    // nested tuple: << <<x, z>>, I!vars, y >> visits x, z, y, I!vars -> OK (2 distinct, 3 generated)
    assert_all_backends(
        "ENABLED nested << <<x, z>>, I!vars, y >> visits x, z, y, I!vars",
        &enabled_spec(
            "VARIABLES x, y, z",
            "x = 0 /\\ y = 0 /\\ z = 0",
            "x' = 1 - x /\\ y' = y /\\ z' = z",
            "ENABLED (UNCHANGED << <<x, z>>, I!vars, y >>)",
        ),
        inv_cfg,
        &[("L", leaf)],
        Verdict::Ok(2, 3),
    );

    // ENABLED indirections through LET, operator arguments, and LAMBDA
    let indirect = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE L WITH v <- x
K(A) == ENABLED A
KOp(Op(_)) == ENABLED Op(1)
Bad(n) == UNCHANGED I!vars
Init == x = 0
Next == x < 2 /\ x' = x + 1
InvOk == ENABLED (UNCHANGED I!W) /\ ENABLED (I!Keep)
InvDirect == ENABLED (UNCHANGED I!vars)
InvLetB == x < 2 \/ LET B == UNCHANGED I!vars IN ENABLED B
InvLetT == LET t == I!vars IN ENABLED (UNCHANGED t)
InvK == K(UNCHANGED I!vars)
InvKOp == KOp(Bad)
InvKLam == KOp(LAMBDA n : UNCHANGED I!vars)
InvLetParam == LET B(k) == UNCHANGED I!vars IN ENABLED B(1)
InvLetLab == LET Lbl == Lab :: <<x>> IN ENABLED (UNCHANGED Lbl)
NextLetB == (LET B == UNCHANGED I!vars IN ENABLED B) /\ x' = x
====
"#;
    assert_all_backends(
        "ENABLED (UNCHANGED I!W) and ENABLED (I!Keep) pass on all backends",
        indirect,
        "INIT Init\nNEXT Next\nINVARIANT InvOk\nCHECK_DEADLOCK FALSE\n",
        &[("L", leaf)],
        Verdict::Ok(3, 3),
    );
    assert_all_backends(
        "Inv == x < 2 \\/ LET B == UNCHANGED I!vars IN ENABLED B exits 76",
        indirect,
        "INIT Init\nNEXT Next\nINVARIANT InvLetB\n",
        &[("L", leaf)],
        Verdict::Error(76),
    );
    for (label, inv) in [
        ("ENABLED (UNCHANGED I!vars)", "InvDirect"),
        ("LET t == I!vars IN ENABLED (UNCHANGED t)", "InvLetT"),
        ("K(UNCHANGED I!vars) with K(A) == ENABLED A", "InvK"),
        ("KOp(Bad) with KOp(Op(_)) == ENABLED Op(1)", "InvKOp"),
        ("KOp(LAMBDA n : UNCHANGED I!vars)", "InvKLam"),
        (
            "LET B(k) == UNCHANGED I!vars IN ENABLED B(1)",
            "InvLetParam",
        ),
        (
            "LET Lbl == Lab :: <<x>> IN ENABLED (UNCHANGED Lbl)",
            "InvLetLab",
        ),
    ] {
        assert_all_backends(
            label,
            indirect,
            &format!("INIT Init\nNEXT Next\nINVARIANT {inv}\n"),
            &[("L", leaf)],
            Verdict::Error(75),
        );
    }
    assert_all_backends(
        "Next == (LET B == UNCHANGED I!vars IN ENABLED B) /\\ x' = x",
        indirect,
        "INIT Init\nNEXT NextLetB\n",
        &[("L", leaf)],
        Verdict::ErrorTrace(75, "x", &["0"]),
    );
}

#[test]
fn unchanged_specification_closing_boundaries_match_tlc() {
    let leaf = r#"---- MODULE L ----
VARIABLE v
vars == <<v>>
SpecD1 == v = 0 /\ [][UNCHANGED vars]_v
SpecD2 == v = 0 /\ [][v' = 1 \/ UNCHANGED vars]_v
====
"#;

    // internal UNCHANGED vars inside LET INSTANCE closed by SPECIFICATION -> exit 0 with exact TLC counts
    let spec_d1 = r#"---- MODULE M ----
VARIABLE x
S == LET I2 == INSTANCE L WITH v <- x IN I2!SpecD1
====
"#;
    assert_all_backends(
        "SPECIFICATION S == LET I2 == INSTANCE L IN I2!SpecD1",
        spec_d1,
        "SPECIFICATION S\n",
        &[("L", leaf)],
        Verdict::Ok(1, 2),
    );

    let spec_d2 = r#"---- MODULE M ----
VARIABLE x
S == LET I2 == INSTANCE L WITH v <- x IN I2!SpecD2
====
"#;
    assert_all_backends(
        "SPECIFICATION S == LET I2 == INSTANCE L IN I2!SpecD2",
        spec_d2,
        "SPECIFICATION S\n",
        &[("L", leaf)],
        Verdict::Ok(2, 5),
    );

    // SPECIFICATION closing with unread LET INSTANCE definitions pruned while Keep reads J!vars
    // from outside J -> TLC exit 75
    let pruned_let = r#"---- MODULE M ----
VARIABLE x
S == LET J == INSTANCE L WITH v <- x
         Extra == J!vars
         Keep == UNCHANGED J!vars
     IN x = 0 /\ [][Keep]_x
====
"#;
    assert_all_backends(
        "SPECIFICATION closing prunes Extra while Keep == UNCHANGED J!vars exits 75",
        pruned_let,
        "SPECIFICATION S\n",
        &[("L", leaf)],
        Verdict::Error(75),
    );

    // parameterized SPECIFICATION wrapper triggers hygiene renames during closing
    let hygiene_internal = r#"---- MODULE M ----
VARIABLE x
Wrap(a) == LET I == INSTANCE L WITH v <- a IN I!SpecD1
S == Wrap(x)
====
"#;
    assert_all_backends(
        "parameterized SPECIFICATION Wrap(x) internal UNCHANGED vars",
        hygiene_internal,
        "SPECIFICATION S\n",
        &[("L", leaf)],
        Verdict::Ok(1, 2),
    );

    let hygiene_outside = r#"---- MODULE M ----
VARIABLE x
Wrap(a) == LET J == INSTANCE L WITH v <- a
               Extra == J!vars
               Keep == UNCHANGED J!vars
           IN a = 0 /\ [][Keep]_a
S == Wrap(x)
====
"#;
    assert_all_backends(
        "parameterized SPECIFICATION Wrap(x) outside UNCHANGED J!vars exits 75",
        hygiene_outside,
        "SPECIFICATION S\n",
        &[("L", leaf)],
        Verdict::Error(75),
    );
}

#[test]
fn unchanged_boundary_module_scoped_cfg_overrides_match_tlc() {
    let leaf = r#"---- MODULE L ----
VARIABLE v
alt == <<v>>
single_v == v
vars == <<v>>
W == v
Keep == UNCHANGED vars
KeepW == UNCHANGED <<W>>
====
"#;
    let inst = r#"---- MODULE M ----
VARIABLE x
root_alt == <<x>>
INSTANCE L WITH v <- x
Init == x = 0
N1 == Keep
N2 == KeepW
====
"#;
    let ext = r#"---- MODULE M ----
EXTENDS L
Init == v = 0
N1 == Keep
====
"#;

    // module-scoped cfg override to a tuple operator inside a substituting INSTANCE enters a
    // fresh SubstInNode boundary in TLC (exit 75), across interp, auto, jit, rustc, compact, spill
    for (label, cfg) in [
        (
            "CONSTANT vars <- [L] alt crosses SubstInNode (exit 75)",
            "INIT Init\nNEXT N1\nCHECK_DEADLOCK FALSE\nCONSTANT vars <- [L] alt\n",
        ),
        (
            "CONSTANT W <- [L] alt in UNCHANGED <<W>> crosses SubstInNode (exit 75)",
            "INIT Init\nNEXT N2\nCHECK_DEADLOCK FALSE\nCONSTANT W <- [L] alt\n",
        ),
    ] {
        assert_all_backends(label, inst, cfg, &[("L", leaf)], Verdict::Error(75));
    }

    // root-level tuple override, single-variable module-scoped override, and EXTENDS (no
    // substituting INSTANCE) all resolve cleanly to x' = x (1 distinct, 2 generated)
    for (label, tla, cfg) in [
        (
            "CONSTANT vars <- root_alt unfolds outside INSTANCE",
            inst,
            "INIT Init\nNEXT N1\nCHECK_DEADLOCK FALSE\nCONSTANT vars <- root_alt\n",
        ),
        (
            "CONSTANT vars <- [L] single_v unfolds single-variable alias",
            inst,
            "INIT Init\nNEXT N1\nCHECK_DEADLOCK FALSE\nCONSTANT vars <- [L] single_v\n",
        ),
        (
            "EXTENDS L with CONSTANT vars <- [L] alt has no SubstInNode",
            ext,
            "INIT Init\nNEXT N1\nCHECK_DEADLOCK FALSE\nCONSTANT vars <- [L] alt\n",
        ),
    ] {
        assert_all_backends(label, tla, cfg, &[("L", leaf)], Verdict::Ok(1, 2));
    }
}

#[test]
fn constant_only_parameterized_instances_compile_on_all_backends() {
    let const_mod = r#"---- MODULE C ----
EXTENDS Naturals
CONSTANT n
Double == n * 2
Quad == Double * 2
====
"#;
    let main = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
vars == <<x>>
P(n) == INSTANCE C
Init == x = 0
NextConst == (x < P(3)!Quad /\ x' = x + 1) \/ UNCHANGED vars
NextQuant == (\E y \in 0..3 : y = x /\ P(y)!Quad < 12 /\ x' = y + 1) \/ UNCHANGED vars
====
"#;

    // TLC: NextConst -> 13 distinct, 26 generated; NextQuant -> 4 distinct, 8 generated
    assert_all_backends(
        "constant-only P(3)!Quad beside UNCHANGED vars compiles on all backends",
        main,
        "INIT Init\nNEXT NextConst\nCHECK_DEADLOCK FALSE\n",
        &[("C", const_mod)],
        Verdict::Ok(13, 26),
    );
    assert_all_backends(
        "constant-only P(y)!Quad under existential quantifier compiles on all backends",
        main,
        "INIT Init\nNEXT NextQuant\nCHECK_DEADLOCK FALSE\n",
        &[("C", const_mod)],
        Verdict::Ok(4, 8),
    );
}

#[test]
fn unchanged_deep_alias_and_nested_tuple_chains_match_tlc() {
    use std::fmt::Write as _;

    // 32-hop alias chain to a tuple of variables
    let mut deep_alias = String::from("---- MODULE M ----\nVARIABLES x, y\nd0 == <<x, y>>\n");
    for i in 1..=32 {
        let _ = writeln!(deep_alias, "d{i} == d{}", i - 1);
    }
    deep_alias.push_str("Init == x = 0 /\\ y = 0\nNext == UNCHANGED d32\n====\n");

    // 16-level nested tuple chain (exceeds 32 unfolding steps across hops + tuples)
    let mut nested_tuple = String::from("---- MODULE M ----\nVARIABLE y\nd0 == <<y>>\n");
    for i in 1..=16 {
        let _ = writeln!(nested_tuple, "d{i} == <<d{}>>", i - 1);
    }
    nested_tuple.push_str("Init == y = 0\nNext == UNCHANGED d16\n====\n");

    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    // TLC: 1 distinct, 2 generated for both deep alias and nested tuple chains
    assert_all_backends(
        "UNCHANGED through 32-step alias chain compiles and matches TLC",
        &deep_alias,
        cfg,
        &[],
        Verdict::Ok(1, 2),
    );
    assert_all_backends(
        "UNCHANGED through 16-level nested tuple chain compiles and matches TLC",
        &nested_tuple,
        cfg,
        &[],
        Verdict::Ok(1, 2),
    );
}

/// SANY keeps the first of two definitions with one name and arity and warns of the other, so
/// an operator the root repeats before a bare INSTANCE is the one both modules call (TLC: 4
/// distinct, 5 generated)
#[test]
fn an_operator_repeated_through_a_bare_instance_is_one_operator() {
    let counter = "---- MODULE Counter ----
EXTENDS Naturals, Sequences
CONSTANT Most
VARIABLE x
Step(n) == n + 1
Last(s) == s[Len(s)]
Init == x = Last(<<5, 0>>)
Next == x' = IF x < Most THEN Step(x) ELSE x
Inv == x \\in 0..Most
====
";
    let tla = "---- MODULE M ----
EXTENDS Naturals, Sequences
CONSTANT Most
VARIABLE x
Step(n) == n + 1
Last(s) == s[Len(s)]
INSTANCE Counter
====
";
    assert_all_backends(
        "an operator repeated through a bare INSTANCE",
        tla,
        "CONSTANT Most = 3\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[("Counter", counter)],
        Verdict::Ok(4, 5),
    );
}

/// Startup splits Next and a PROPERTY through an operator that takes an operator, which the
/// compiled engines refused to read from there, though 0.4.0's did. Each kind of operator
/// argument reads the scope it was written in (TLC 2026.11.28). TLC names a boxed operand by the
/// definition around it where the operand is a parameter applied to arguments (`Always`), and
/// the interpreter named it by the parameter
#[test]
fn an_operator_argument_reaches_a_split_action_and_property() {
    let module = |next: &str, rest: &str| {
        format!(
            "---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Inc(n) == n + 1
Use(F(_)) == \\/ x < 2 /\\ x' = F(x)
             \\/ x' = F(0)
Within(G(_)) == \\/ Use(LAMBDA v : G(v))
                \\/ x = 0 /\\ Use(G)
Assign(A(_)) == \\/ x < 2 /\\ A(x + 1)
                \\/ A(0)
Count == x < 2 /\\ x' = x + 1
Always(F(_)) == [](F(x))
Ends(F(_)) == <>(F(x))
Fair(A(_)) == WF_x(x < 2 /\\ A(x + 1))
Init == x = 0
Next == {next}
Inv == x < 3
{rest}
====
"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    for (next, want) in [
        ("Use(Inc)", Verdict::Ok(3, 6)),
        (
            "\\E i \\in 1..2 : Use(LAMBDA v : v + i)",
            Verdict::Violated(12, "Inv"),
        ),
        ("LET k == 1 S(v) == v + k IN Use(S)", Verdict::Ok(3, 6)),
        (
            "\\E i \\in 1..2 : LET S(v) == Inc(v) + i - 1 IN Use(S)",
            Verdict::Violated(12, "Inv"),
        ),
        ("Within(Inc)", Verdict::Ok(3, 8)),
        ("LET S(v) == x' = v IN Assign(S)", Verdict::Ok(3, 6)),
    ] {
        let cfg = format!("{cfg}INVARIANT Inv\n");
        assert_all_backends(next, &module(next, ""), &cfg, &[], want);
    }
    let spec = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\nPROPERTY Prop\n";
    let holds = Verdict::Ok(3, 3);
    for (fair, prop, want) in [
        ("TRUE", "Always(LAMBDA v : v < 3)", holds),
        (
            "TRUE",
            "LET S(v) == v < 2 IN Always(S)",
            Verdict::Violated(12, "Always"),
        ),
        (
            "Fair(LAMBDA v : x' = v)",
            "LET two == 2 S(v) == v = two IN Ends(S)",
            holds,
        ),
        (
            "LET S(v) == x' = v IN Fair(S)",
            "\\A i \\in 1..2 : Ends(LAMBDA v : v = i)",
            holds,
        ),
    ] {
        let what = format!("{prop} under {fair}");
        let rest = format!("Spec == Init /\\ [][Count]_x /\\ {fair}\nProp == {prop}");
        assert_all_backends(&what, &module("Count", &rest), spec, &[], want);
    }
}
