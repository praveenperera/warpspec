//! An operator argument names a definition in the caller's module: `Apply(F, x)` in a spec
//! that defines F passes the spec's F, though the module defining `Apply` has a LOCAL F of
//! its own, which its `Helper(x)` passes. Tier 0, which holds one namespace, renames the
//! LOCAL F apart in its module, so each call passes its own module's (TLC 2026.11.28)

use serde_json::json;

use crate::harness::{AUTO_COLD, counts, json, run};
use crate::support::{
    BACKENDS, Expect, Tlc, Verdict, arg, assert_every_run, assert_verdict, assert_verdict_past,
    check_modes, write_spec,
};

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
fn parameterized_instance_variable_aliases_match_tlc() {
    let m1 = r#"---- MODULE M1 ----
EXTENDS Naturals
VARIABLES v, w
W == v
vars == <<v, w>>
Init == W = 0 /\ w = 0
Step == W < 2 /\ W' = W + 1 /\ UNCHANGED w
Idle == UNCHANGED vars
====
"#;
    let inside = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLES x, y
P(c, d) == INSTANCE M1 WITH v <- c, w <- d
Init == P(x, y)!Init
Next == P(x, y)!Step \/ P(x, y)!Idle
====
"#;
    // TLC: exit 0, 3 distinct, 6 generated, depth 3
    assert_verdict_past(
        "zero-written-arity alias inside parameterized instance",
        inside,
        "INIT Init\nNEXT Next\n",
        &[("M1", m1)],
        Verdict::Refused,
        Verdict::Ok(3, 6),
    );

    // TLC does not unfold an explicit parameterized call from outside the instance as an
    // assignment target: `P(x, y)!W' = x + 1` raises undefined `x` (exit 75)
    let explicit_prime = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLES x, y
P(c, d) == INSTANCE M1 WITH v <- c, w <- d
Init == x = 0 /\ y = 0
Next == P(x, y)!W' = x + 1 /\ UNCHANGED y
====
"#;
    assert_verdict_past(
        "explicit parameterized prime outside instance",
        explicit_prime,
        "INIT Init\nNEXT Next\n",
        &[("M1", m1)],
        Verdict::Refused,
        Verdict::Error(75),
    );

    // non-variable substitutions: priming `f[k]` fails like TLC (exit 75), while `UNCHANGED`
    // after assigning `f'` evaluates `f'[1] = f[1]` (exit 0, 2 distinct, 3 generated)
    let m5 = r#"---- MODULE M5 ----
EXTENDS Naturals
VARIABLE v
Inc == v' = v + 1
Idle == UNCHANGED v
====
"#;
    let non_var_prime = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE f
P(k) == INSTANCE M5 WITH v <- f[k]
Init == f = <<0, 0>>
Next == P(1)!Inc
====
"#;
    assert_verdict_past(
        "non-variable substitution primed",
        non_var_prime,
        "INIT Init\nNEXT Next\n",
        &[("M5", m5)],
        Verdict::Refused,
        Verdict::Error(75),
    );
    let non_var_unchanged = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE f
P(k) == INSTANCE M5 WITH v <- f[k]
Init == f = <<0, 0>>
Next == f' = [f EXCEPT ![2] = 1] /\ P(1)!Idle
====
"#;
    assert_verdict_past(
        "non-variable substitution UNCHANGED",
        non_var_unchanged,
        "INIT Init\nNEXT Next\n",
        &[("M5", m5)],
        Verdict::Refused,
        Verdict::Ok(2, 3),
    );
    let tuple_sub = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLES x, y
P(c) == INSTANCE M5 WITH v <- <<c, y>>
Init == x = 0 /\ y = 0
Next == (x' = 1 - x /\ y' = y /\ P(x)!Idle) \/ (x' = x /\ y' = y /\ P(x)!Idle)
====
"#;
    assert_verdict_past(
        "tuple substitution UNCHANGED",
        tuple_sub,
        "INIT Init\nNEXT Next\n",
        &[("M5", m5)],
        Verdict::Refused,
        Verdict::Ok(1, 2),
    );
}

#[test]
fn parameterized_instance_enabled_and_spec_fairness_match_tlc() {
    let men = r#"---- MODULE MEn ----
EXTENDS Naturals
VARIABLES v, w
CanOne == ENABLED (v < 2 /\ v' = v + 1)
CanApart == ENABLED (v' = 1 /\ w' = 2)
CanUnch == ENABLED (UNCHANGED v /\ v' = v)
CanHigher(A) == ENABLED (w' = 1 /\ A)
SetV(k) == v' = k
====
"#;
    let enabled_basic = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
P(c, d) == INSTANCE MEn WITH v <- c, w <- d
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == /\ P(x, x)!CanOne = (x < 2)
       /\ P(x, x)!CanApart
       /\ P(x, x)!CanUnch
       /\ P(x, x)!CanHigher(P(x, x)!SetV(2))
====
"#;
    assert_verdict_past(
        "ENABLED inside parameterized instance primes variables apart",
        enabled_basic,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &[("MEn", men)],
        Verdict::Refused,
        Verdict::Ok(3, 3),
    );
    let enabled_expr = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
P(c) == INSTANCE MEn WITH v <- c + 1, w <- 0
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == P(x)!CanOne = (x + 1 < 2) /\ P(x)!CanApart /\ P(x)!CanUnch
====
"#;
    assert_verdict_past(
        "ENABLED inside parameterized instance with expression substitution",
        enabled_expr,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &[("MEn", men)],
        Verdict::Refused,
        Verdict::Ok(3, 3),
    );

    // SPECIFICATION with WF inside a parameterized instance (closes parameter names with hygiene)
    let dir = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        dir.path().join("MSpec.tla"),
        r#"---- MODULE MSpec ----
EXTENDS Naturals
VARIABLE v
Step == v < 2 /\ v' = v + 1
Spec == v = 0 /\ [][Step]_v /\ WF_v(Step)
Done == <>(v = 2)
====
"#,
    )
    .expect("write MSpec");
    let (spec, cfg) = write_spec(
        dir.path(),
        "ParamSpec",
        r#"---- MODULE ParamSpec ----
EXTENDS Naturals
VARIABLE x
P(c) == INSTANCE MSpec WITH v <- c
MySpec == P(x)!Spec
Prop == P(x)!Done
====
"#,
        "SPECIFICATION MySpec\nPROPERTY Prop\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ["interp", "auto"] {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        assert_eq!(out.status.code(), Some(0), "{backend}: {:?}", out);
        let v = json(&out);
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(counts(&v), (3, 3, 3), "{backend}: {v}");
    }
    let out = run(&[
        "check",
        arg(&spec),
        arg(&cfg),
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let v = json(&out);
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["reason"], "unsupported", "{v}");
}

#[test]
fn parameterized_instance_shadowing_nesting_and_symmetry_match_tlc() {
    // parameter named like a variable of M, referenced in explicit WITH (`v <- v + 1`)
    let m10 = r#"---- MODULE M10 ----
EXTENDS Naturals
VARIABLE v
Val == v
====
"#;
    let self_ref_with = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
P(v) == INSTANCE M10 WITH v <- v + 1
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == P(x)!Val = x + 1
====
"#;
    assert_verdict(
        "variable parameter referenced in explicit WITH",
        self_ref_with,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &[("M10", m10)],
        Verdict::Ok(3, 3),
    );

    // cross-module shadowing and 3-level LOCAL nesting
    let leaf = r#"---- MODULE Leaf ----
EXTENDS Naturals
VARIABLE v
Step == v < 2 /\ v' = v + 1
====
"#;
    let mid = r#"---- MODULE Mid ----
EXTENDS Naturals
P(v) == INSTANCE Leaf
Go(z) == P(z)!Step
====
"#;
    let cross_shadow = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE v
Inst == INSTANCE Mid
Init == v = 0
Next == Inst!Go(v)
Inv == v <= 2
====
"#;
    assert_verdict_past(
        "cross-module variable parameter shadowing",
        cross_shadow,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        &[("Leaf", leaf), ("Mid", mid)],
        Verdict::Refused,
        Verdict::Ok(3, 3),
    );

    // SYMMETRY + VIEW + CONSTRAINT + ACTION_CONSTRAINT through a parameterized instance
    let m14 = r#"---- MODULE M14 ----
EXTENDS Naturals
VARIABLE f
Init(S) == f = [s \in S |-> 0]
Bump(s) == f[s] < 2 /\ f' = [f EXCEPT ![s] = @ + 1]
Total(S) == \E s \in S : f[s] <= 2
Val(s) == f[s]
Grew(s) == f'[s] >= f[s]
====
"#;
    let sym_spec = r#"---- MODULE M ----
EXTENDS Naturals, TLC
CONSTANT Nodes
VARIABLE m
P(v) == INSTANCE M14 WITH f <- v
Perms == Permutations(Nodes)
Init == P(m)!Init(Nodes)
Next == \E n \in Nodes : P(m)!Bump(n)
Constr == \A n \in Nodes : P(m)!Val(n) <= 1
ActConstr == \A n \in Nodes : P(m)!Grew(n)
View == { n \in Nodes : P(m)!Val(n) = 1 }
Inv == P(m)!Total(Nodes)
====
"#;
    let sym_cfg = "CONSTANT Nodes = {n1, n2}\nSYMMETRY Perms\nINIT Init\nNEXT Next\n\
        CONSTRAINT Constr\nACTION_CONSTRAINT ActConstr\nVIEW View\nINVARIANT Inv\n\
        CHECK_DEADLOCK FALSE\n";
    assert_verdict_past(
        "SYMMETRY VIEW CONSTRAINT ACTION_CONSTRAINT with parameterized instance",
        sym_spec,
        sym_cfg,
        &[("M14", m14)],
        Verdict::Refused,
        Verdict::Ok(3, 7),
    );

    // NestParam must decline cleanly under explicit --cpu-backend jit rather than fault
    let out = run(&[
        "check",
        "specs/regress/NestParam.tla",
        "specs/regress/NestParam.cfg",
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
    ]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let v = json(&out);
    assert_eq!(v["result"], "stopped", "{v}");
    assert_eq!(v["error"]["kind"], "generation", "{v}");
    assert_eq!(v["error"]["reason"], "unsupported", "{v}");
}

#[test]
fn unchanged_across_substituting_instance_and_wrappers_matches_tlc() {
    let leaf = r#"---- MODULE L ----
VARIABLE v
vars == <<v>>
W == v
Keep == UNCHANGED vars
====
"#;
    let mid = r#"---- MODULE Mid ----
VARIABLE a
I == INSTANCE L WITH v <- a
Keep == UNCHANGED I!vars
KeepW == UNCHANGED I!W
EnabledBad == ENABLED (UNCHANGED I!vars)
EnabledGood == ENABLED (UNCHANGED I!W)
====
"#;

    // parameterized UNCHANGED across a substituting INSTANCE for a tuple -> TLC exit 75
    let param_tuple = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
P(c) == INSTANCE Mid WITH a <- c
Init == x = 0
Next == P(x)!Keep
====
"#;
    assert_verdict_past(
        "parameterized UNCHANGED I!vars across instance substitution",
        param_tuple,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf), ("Mid", mid)],
        Verdict::Refused,
        Verdict::Error(75),
    );

    // non-parameterized UNCHANGED across a substituting INSTANCE for a tuple -> TLC exit 75
    let non_param_tuple = r#"---- MODULE M ----
VARIABLE x
I == INSTANCE L WITH v <- x
Init == x = 0
Next == UNCHANGED I!vars
====
"#;
    // non-parameterized UNCHANGED I!vars matches TLC exit 75 directly on ALL backends
    assert_verdict(
        "non-parameterized UNCHANGED I!vars across instance substitution",
        non_param_tuple,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf)],
        Verdict::Error(75),
    );

    // implicit substitution and bare INSTANCE still wrap in SubstInNode -> TLC exit 75
    let implicit_tuple = r#"---- MODULE M ----
VARIABLE v
I == INSTANCE L
Init == v = 0
Next == UNCHANGED I!vars
====
"#;
    assert_verdict(
        "implicit substitution UNCHANGED I!vars",
        implicit_tuple,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf)],
        Verdict::Error(75),
    );
    let bare_tuple = r#"---- MODULE M ----
VARIABLE x
INSTANCE L WITH v <- x
Init == x = 0
Next == UNCHANGED vars
====
"#;
    assert_verdict(
        "bare INSTANCE UNCHANGED vars",
        bare_tuple,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf)],
        Verdict::Error(75),
    );

    // LET INSTANCE tuple across boundary and nested inner INSTANCE inside LET INSTANCE -> exit 75
    let let_inst_tuple = r#"---- MODULE M ----
VARIABLE x
Init == x = 0
Next == LET I == INSTANCE L WITH v <- x IN UNCHANGED I!vars
====
"#;
    assert_verdict(
        "LET INSTANCE UNCHANGED I!vars",
        let_inst_tuple,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf)],
        Verdict::Error(75),
    );
    let let_mid_inner = r#"---- MODULE M ----
VARIABLE x
Init == x = 0
Next == LET I == INSTANCE Mid WITH a <- x IN I!Keep
====
"#;
    assert_verdict(
        "LET INSTANCE Mid with inner UNCHANGED I!vars",
        let_mid_inner,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf), ("Mid", mid)],
        Verdict::Error(75),
    );

    // tuple ordering: assigning x first lets I!vars verify as <<0>> = <<0>>, reverse fails 75
    let x_then_ivars = r#"---- MODULE M ----
VARIABLE x
I == INSTANCE L WITH v <- x
Init == x = 0
Next == UNCHANGED <<x, I!vars>>
====
"#;
    assert_verdict(
        "UNCHANGED <<x, I!vars>> assigns x before verifying I!vars",
        x_then_ivars,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf)],
        Verdict::Ok(1, 2),
    );
    let ivars_then_x = r#"---- MODULE M ----
VARIABLE x
I == INSTANCE L WITH v <- x
Init == x = 0
Next == UNCHANGED <<I!vars, x>>
====
"#;
    assert_verdict(
        "UNCHANGED <<I!vars, x>> fails before x is assigned",
        ivars_then_x,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf)],
        Verdict::Error(75),
    );

    // LET, Label, and [A]_(I!vars) tuple wrappers -> TLC exit 75 on all backends
    let let_tuple = r#"---- MODULE M ----
VARIABLE x
Init == x = 0
Next == UNCHANGED (LET t == <<x>> IN t)
====
"#;
    assert_verdict(
        "UNCHANGED (LET t == <<x>> IN t)",
        let_tuple,
        "INIT Init\nNEXT Next\n",
        &[],
        Verdict::Error(75),
    );
    let label_tuple = r#"---- MODULE M ----
VARIABLE x
Init == x = 0
Next == UNCHANGED (Lab :: <<x>>)
====
"#;
    assert_verdict(
        "UNCHANGED (Lab :: <<x>>)",
        label_tuple,
        "INIT Init\nNEXT Next\n",
        &[],
        Verdict::Error(75),
    );
    let square_ivars = r#"---- MODULE M ----
VARIABLE x
I == INSTANCE L WITH v <- x
Init == x = 0
Next == [x = 1 /\ x' = 1]_(I!vars)
====
"#;
    assert_verdict(
        "square action subscript [A]_(I!vars)",
        square_ivars,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf)],
        Verdict::Error(75),
    );

    // ENABLED (UNCHANGED I!vars) in INVARIANT matches TLC exit 75 on ALL backends; in Next,
    // compiled backends decline ENABLED inside an action while interp/auto exits 75
    let enabled_inv_non_param = r#"---- MODULE M ----
VARIABLE x
I == INSTANCE L WITH v <- x
Init == x = 0
Next == x' = x
Inv == ENABLED (UNCHANGED I!vars)
====
"#;
    assert_verdict(
        "non-parameterized INVARIANT ENABLED (UNCHANGED I!vars)",
        enabled_inv_non_param,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[("L", leaf)],
        Verdict::Error(75),
    );
    let enabled_non_param = r#"---- MODULE M ----
VARIABLE x
I == INSTANCE L WITH v <- x
Init == x = 0
Next == ENABLED (UNCHANGED I!vars) /\ x' = x
====
"#;
    assert_verdict_past(
        "non-parameterized ENABLED (UNCHANGED I!vars)",
        enabled_non_param,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf)],
        Verdict::Refused,
        Verdict::Error(75),
    );
    let enabled_param = r#"---- MODULE M ----
VARIABLE x
P(c) == INSTANCE Mid WITH a <- c
Init == x = 0
Next == P(x)!EnabledBad /\ x' = x
====
"#;
    assert_verdict_past(
        "parameterized ENABLED (UNCHANGED I!vars)",
        enabled_param,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf), ("Mid", mid)],
        Verdict::Refused,
        Verdict::Error(75),
    );

    // nearest valid cases that MUST still pass on ALL backends (including jit and rustc)
    let single_var_alias = r#"---- MODULE M ----
VARIABLE x
I == INSTANCE L WITH v <- x
Init == x = 0
Next == UNCHANGED I!W
====
"#;
    assert_verdict(
        "single-variable alias UNCHANGED I!W passes on all backends",
        single_var_alias,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf)],
        Verdict::Ok(1, 2),
    );
    let inside_leaf = r#"---- MODULE M ----
VARIABLE x
I == INSTANCE L WITH v <- x
Init == x = 0
Next == I!Keep
====
"#;
    assert_verdict(
        "UNCHANGED vars written inside L passes on all backends",
        inside_leaf,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf)],
        Verdict::Ok(1, 2),
    );
    let enabled_inv_valid = r#"---- MODULE M ----
VARIABLE x
I == INSTANCE L WITH v <- x
Init == x = 0
Next == x' = x
Inv == ENABLED (UNCHANGED I!W) /\ ENABLED (I!Keep)
====
"#;
    assert_verdict(
        "INVARIANT ENABLED (UNCHANGED I!W) and ENABLED (I!Keep) pass on all backends",
        enabled_inv_valid,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[("L", leaf)],
        Verdict::Ok(1, 2),
    );
    let enabled_next_valid = r#"---- MODULE M ----
VARIABLE x
I == INSTANCE L WITH v <- x
Init == x = 0
Next == ENABLED (UNCHANGED I!W) /\ ENABLED (I!Keep) /\ x' = x
====
"#;
    assert_verdict_past(
        "Next ENABLED (UNCHANGED I!W) and ENABLED (I!Keep)",
        enabled_next_valid,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf)],
        Verdict::Refused,
        Verdict::Ok(1, 2),
    );
    let let_outside_unchanged = r#"---- MODULE M ----
VARIABLE x
Init == x = 0
Next == LET t == <<x>> IN UNCHANGED t
====
"#;
    assert_verdict(
        "LET t == <<x>> IN UNCHANGED t passes on all backends",
        let_outside_unchanged,
        "INIT Init\nNEXT Next\n",
        &[],
        Verdict::Ok(1, 2),
    );
    let label_single_var = r#"---- MODULE M ----
VARIABLE x
Init == x = 0
Next == UNCHANGED (Lab :: x)
====
"#;
    assert_verdict(
        "UNCHANGED (Lab :: x) passes on all backends",
        label_single_var,
        "INIT Init\nNEXT Next\n",
        &[],
        Verdict::Ok(1, 2),
    );
    let let_single_var = r#"---- MODULE M ----
VARIABLE x
Init == x = 0
Next == UNCHANGED (LET t == x IN t)
====
"#;
    assert_verdict(
        "UNCHANGED (LET t == x IN t) passes on all backends",
        let_single_var,
        "INIT Init\nNEXT Next\n",
        &[],
        Verdict::Ok(1, 2),
    );

    // parameterized nearest valid cases: UNCHANGED I!W and UNCHANGED vars inside L
    let param_single_var = r#"---- MODULE M ----
VARIABLE x
P(c) == INSTANCE Mid WITH a <- c
Init == x = 0
Next == P(x)!KeepW /\ P(x)!EnabledGood
====
"#;
    assert_verdict_past(
        "parameterized UNCHANGED I!W and ENABLED (UNCHANGED I!W)",
        param_single_var,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf), ("Mid", mid)],
        Verdict::Refused,
        Verdict::Ok(1, 2),
    );
    let param_inside_leaf = r#"---- MODULE M ----
VARIABLE x
P(c) == INSTANCE L WITH v <- c
Init == x = 0
Next == P(x)!Keep
====
"#;
    assert_verdict_past(
        "parameterized UNCHANGED vars written inside L",
        param_inside_leaf,
        "INIT Init\nNEXT Next\n",
        &[("L", leaf)],
        Verdict::Refused,
        Verdict::Ok(1, 2),
    );
}

#[test]
fn parameterized_instance_spec_and_property_unfolding_matches_tlc() {
    let leaf = r#"---- MODULE L ----
EXTENDS Naturals
VARIABLE v
vars == <<v>>
Init == v = 0
Up == (v < 2 /\ v' = v + 1) \/ (v = 2 /\ UNCHANGED vars)
Inner == Init /\ [][Up]_vars
LiveSpec == Inner /\ WF_vars(Up)
StepProp == [][Up]_vars
BadAct == [][v' # 2]_vars
Safe == v <= 1
BadInv == []Safe
BadInvLit == [](v <= 1)
BadInvAlias == BadInvLit
StepOf(k) == Init /\ [][Up]_vars /\ (v >= k)
WrapStep == StepOf(0)
====
"#;
    let main = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
P(c) == INSTANCE L WITH v <- c
Spec == P(x)!LiveSpec
SpecInner == P(x)!Inner
SpecWrittenParam == P(x)!WrapStep
PropLive == P(x)!LiveSpec
PropStep == P(x)!StepProp
PropBadAct == P(x)!BadAct
PropBadInv == P(x)!BadInv
PropBadInvLit == P(x)!BadInvLit
PropBadInvAlias == P(x)!BadInvAlias
Init == x = 0
Next == (x < 2 /\ x' = x + 1) \/ (x = 2 /\ UNCHANGED x)
BaseSpec == Init /\ [][Next]_x /\ WF_x(Next)
====
"#;

    // TLC: 3 distinct, 4 generated, exit 0
    assert_verdict_past(
        "SPECIFICATION P(x)!LiveSpec unfolds threaded zero-written-arity Inner",
        main,
        "SPECIFICATION Spec\n",
        &[("L", leaf)],
        Verdict::Refused,
        Verdict::Ok(3, 4),
    );
    assert_verdict_past(
        "SPECIFICATION P(x)!Inner",
        main,
        "SPECIFICATION SpecInner\n",
        &[("L", leaf)],
        Verdict::Refused,
        Verdict::Ok(3, 4),
    );
    // TLC keeps written-parameterized calls inside a substituted instance whole (exit 151)
    assert_verdict_past(
        "SPECIFICATION P(x)!WrapStep keeps StepOf(0) opaque like TLC",
        main,
        "SPECIFICATION SpecWrittenParam\n",
        &[("L", leaf)],
        Verdict::Error(151),
        Verdict::Error(151),
    );

    // TLC: PROPERTY unfolding through threaded zero-written-arity definitions.
    // `--compact` and `--spill` pass `--skip-liveness`, which skips temporal and action
    // properties while still checking BaseSpec (3 distinct, 4 generated)
    let assert_prop_exact_past = |what: &str, cfg: &str, exact_tier0: Verdict| {
        for b in BACKENDS {
            for (at, (code, v)) in check_modes(main, cfg, &[("L", leaf)], b) {
                let want = if !at.ends_with("exact") {
                    Verdict::Ok(3, 4)
                } else if b == AUTO_COLD {
                    exact_tier0
                } else {
                    Verdict::Refused
                };
                let label = format!("{what} on {at}");
                match want {
                    Verdict::Ok(distinct, generated) => {
                        assert_eq!(code, Some(0), "{label}: {v}");
                        assert_eq!(v["result"], "ok", "{label}: {v}");
                        let (d, g, _) = counts(&v);
                        assert_eq!((d, g), (distinct, generated), "{label}: {v}");
                    }
                    Verdict::Violated(exit, name) => {
                        assert_eq!(code, Some(exit), "{label}: {v}");
                        assert_eq!(v["violation"]["property"], name, "{label}: {v}");
                    }
                    Verdict::Refused => assert_eq!(code, Some(1), "{label}: {v}"),
                    other => panic!("unexpected verdict {other:?}"),
                }
            }
        }
    };
    assert_prop_exact_past(
        "PROPERTY P(x)!LiveSpec",
        "SPECIFICATION BaseSpec\nPROPERTY PropLive\n",
        Verdict::Ok(3, 4),
    );
    assert_prop_exact_past(
        "PROPERTY P(x)!StepProp",
        "SPECIFICATION BaseSpec\nPROPERTY PropStep\n",
        Verdict::Ok(3, 4),
    );
    assert_prop_exact_past(
        "PROPERTY P(x)!BadAct violates action property with exit 13",
        "SPECIFICATION BaseSpec\nPROPERTY PropBadAct\n",
        Verdict::Violated(13, "P!BadAct"),
    );
    assert_verdict_past(
        "PROPERTY P(x)!BadInv ([]Safe) violates invariant Safe with exit 12",
        main,
        "SPECIFICATION BaseSpec\nPROPERTY PropBadInv\n",
        &[("L", leaf)],
        Verdict::Refused,
        Verdict::Violated(12, "Safe"),
    );
    assert_verdict_past(
        "PROPERTY P(x)!BadInvLit ([](v <= 1)) violates invariant P!BadInvLit with exit 12",
        main,
        "SPECIFICATION BaseSpec\nPROPERTY PropBadInvLit\n",
        &[("L", leaf)],
        Verdict::Refused,
        Verdict::Violated(12, "P!BadInvLit"),
    );
    assert_verdict_past(
        "PROPERTY P(x)!BadInvAlias violates invariant BadInvLit with exit 12",
        main,
        "SPECIFICATION BaseSpec\nPROPERTY PropBadInvAlias\n",
        &[("L", leaf)],
        Verdict::Refused,
        Verdict::Violated(12, "BadInvLit"),
    );
}

#[test]
fn unchanged_boundary_allows_complete_state_and_preassigned_compiled() {
    let leaf = r#"---- MODULE L ----
EXTENDS Naturals
VARIABLE v
vars == <<v>>
Init == v = 0
Next == (v < 2 /\ v' = v + 1) \/ UNCHANGED vars
====
"#;
    let main = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE L WITH v <- x
Init == x = 0
Next == (x < 2 /\ x' = x + 1) \/ (x' = x /\ UNCHANGED I!vars)
NextPre == x' = x /\ UNCHANGED I!vars
NextBadOrder == UNCHANGED I!vars /\ x' = x
Helper == UNCHANGED I!vars
NextSplitBad == (x' = x /\ Helper) \/ Helper
Spec == Init /\ [][Next]_x
PropRef == I!Init /\ [][I!Next]_(I!vars)
PropOrUnch == [][I!Next \/ UNCHANGED I!vars]_x
ActCon == I!Next \/ UNCHANGED I!vars
====
"#;

    // complete-state contexts (PROPERTY refinement, action property, ACTION_CONSTRAINT) and
    // pre-assigned conjunction prefixes compile cleanly on JIT and rustc and match TLC
    assert_verdict(
        "PROPERTY I!Init /\\ [][I!Next]_(I!vars) compiles on all backends",
        main,
        "SPECIFICATION Spec\nPROPERTY PropRef\n",
        &[("L", leaf)],
        Verdict::Ok(3, 6),
    );
    assert_verdict(
        "PROPERTY [][I!Next \\/ UNCHANGED I!vars]_x compiles on all backends",
        main,
        "SPECIFICATION Spec\nPROPERTY PropOrUnch\n",
        &[("L", leaf)],
        Verdict::Ok(3, 6),
    );
    assert_verdict(
        "ACTION_CONSTRAINT I!Next \\/ UNCHANGED I!vars compiles on all backends",
        main,
        "SPECIFICATION Spec\nACTION_CONSTRAINT ActCon\n",
        &[("L", leaf)],
        Verdict::Ok(3, 6),
    );
    assert_verdict(
        "Next == x' = x /\\ UNCHANGED I!vars compiles on all backends",
        main,
        "INIT Init\nNEXT NextPre\n",
        &[("L", leaf)],
        Verdict::Ok(1, 2),
    );

    // unassigned conjunction prefix and mixed disjunct helper match TLC exit 75 on all backends
    assert_verdict(
        "Next == UNCHANGED I!vars /\\ x' = x exits 75 on all backends",
        main,
        "INIT Init\nNEXT NextBadOrder\n",
        &[("L", leaf)],
        Verdict::Error(75),
    );
    assert_verdict(
        "Next == (x' = x /\\ Helper) \\/ Helper exits 75 on all backends",
        main,
        "INIT Init\nNEXT NextSplitBad\n",
        &[("L", leaf)],
        Verdict::Error(75),
    );

    // parameterized helper and disjunction pre-assignments compile and pass on ALL backends
    let preassigned = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE L WITH v <- x
Init == x = 0
Step(n) == x' = n
NextStepPre == Step(0) /\ UNCHANGED I!vars
NextDisjPre == (x' = 0 \/ x' = 1) /\ UNCHANGED I!vars
====
"#;
    assert_verdict(
        "Step(0) /\\ UNCHANGED I!vars compiles and passes on all backends",
        preassigned,
        "INIT Init\nNEXT NextStepPre\n",
        &[("L", leaf)],
        Verdict::Ok(1, 2),
    );
    assert_verdict(
        "(x' = 0 \\/ x' = 1) /\\ UNCHANGED I!vars compiles and passes on all backends",
        preassigned,
        "INIT Init\nNEXT NextDisjPre\n",
        &[("L", leaf)],
        Verdict::Ok(1, 2),
    );

    // multi-var UNCHANGED I!vars with x' assigned to a different value and y' unassigned must
    // still evaluate all of then before comparing and exit 75 (not prune) on ALL backends
    let leaf2 = r#"---- MODULE L2 ----
VARIABLES v, w
vars == <<v, w>>
====
"#;
    let multi_var = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE L2 WITH v <- x, w <- y
Init == x = 0 /\ y = 0
Next == x' = 1 /\ UNCHANGED I!vars
====
"#;
    assert_verdict(
        "x' = 1 /\\ UNCHANGED I!vars with y' unassigned exits 75 on all backends",
        multi_var,
        "INIT Init\nNEXT Next\n",
        &[("L2", leaf2)],
        Verdict::Error(75),
    );

    // ENABLED reaching UNCHANGED across LET, operator argument, LAMBDA, and label indirection
    let indirect = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE L WITH v <- x
Init == x = 0
Next == (x < 2 /\ x' = x + 1) \/ (x = 2 /\ UNCHANGED x)
K(A) == ENABLED A
KOp(Op(_)) == ENABLED Op(1)
Bad(n) == UNCHANGED I!vars
InvLetB == x < 2 \/ LET B == UNCHANGED I!vars IN ENABLED B
InvLetT == LET t == I!vars IN ENABLED (UNCHANGED t)
InvK == K(UNCHANGED I!vars)
InvKOp == KOp(Bad)
InvKLam == KOp(LAMBDA n : UNCHANGED I!vars)
InvLetParam == LET B(k) == UNCHANGED I!vars IN ENABLED B(1)
InvLetLab == LET L == Lab :: <<x>> IN ENABLED (UNCHANGED L)
NextLetB == (LET B == UNCHANGED I!vars IN ENABLED B) /\ x' = x
====
"#;
    // InvLetB fails on successor x = 2 (TLC exit 76); the rest fail on initial state (exit 75)
    assert_verdict(
        "Inv == x < 2 \\/ LET B == UNCHANGED I!vars IN ENABLED B exits 76 on all backends",
        indirect,
        "INIT Init\nNEXT Next\nINVARIANT InvLetB\n",
        &[("L", leaf)],
        Verdict::Error(76),
    );
    for (label, inv) in [
        ("LET t == I!vars IN ENABLED (UNCHANGED t)", "InvLetT"),
        ("K(UNCHANGED I!vars) with K(A) == ENABLED A", "InvK"),
        ("KOp(Bad) with KOp(Op(_)) == ENABLED Op(1)", "InvKOp"),
        ("KOp(LAMBDA n : UNCHANGED I!vars)", "InvKLam"),
        (
            "LET B(k) == UNCHANGED I!vars IN ENABLED B(1)",
            "InvLetParam",
        ),
        (
            "LET L == Lab :: <<x>> IN ENABLED (UNCHANGED L)",
            "InvLetLab",
        ),
    ] {
        assert_verdict(
            label,
            indirect,
            &format!("INIT Init\nNEXT Next\nINVARIANT {inv}\n"),
            &[("L", leaf)],
            Verdict::Error(75),
        );
    }
    assert_verdict_past(
        "Next == (LET B == UNCHANGED I!vars IN ENABLED B) /\\ x' = x",
        indirect,
        "INIT Init\nNEXT NextLetB\n",
        &[("L", leaf)],
        Verdict::Refused,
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
        assert_verdict(label, inst, cfg, &[("L", leaf)], Verdict::Error(75));
        for (at, (code, v)) in check_modes(inst, cfg, &[("L", leaf)], "interp") {
            assert_eq!(code, Some(75), "{label} on {at}: {v}");
        }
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
        assert_verdict(label, tla, cfg, &[("L", leaf)], Verdict::Ok(1, 2));
        for (at, (code, v)) in check_modes(tla, cfg, &[("L", leaf)], "interp") {
            assert_eq!(code, Some(0), "{label} on {at}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "{label} on {at}: {v}");
        }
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
    // both compile and pass on jit, rustc, auto, --compact, and --spill (never ThreadedAlias)
    assert_verdict(
        "constant-only P(3)!Quad beside UNCHANGED vars compiles on all backends",
        main,
        "INIT Init\nNEXT NextConst\nCHECK_DEADLOCK FALSE\n",
        &[("C", const_mod)],
        Verdict::Ok(13, 26),
    );
    assert_verdict(
        "constant-only P(y)!Quad under existential quantifier compiles on all backends",
        main,
        "INIT Init\nNEXT NextQuant\nCHECK_DEADLOCK FALSE\n",
        &[("C", const_mod)],
        Verdict::Ok(4, 8),
    );
}
