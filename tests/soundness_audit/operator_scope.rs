//! An operator argument names a definition in the caller's module: `Apply(F, x)` in a spec
//! that defines F passes the spec's F, though the module defining `Apply` has a LOCAL F of
//! its own, which its `Helper(x)` passes. Tier 0, which holds one namespace, renames the
//! LOCAL F apart in its module, so each call passes its own module's (TLC 2026.11.28)

use serde_json::json;

use crate::harness::{counts, json, run};
use crate::support::{
    Expect, Tlc, Verdict, arg, assert_every_run, assert_verdict, assert_verdict_past, write_spec,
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
