//! cfg overrides and the checks TLC makes at startup and building the tableau: an override
//! reaches only the definition TLC replaces, a cfg `<-` names what INIT and NEXT read, the
//! cfg's names are checked in TLC's order, a fairness subscript is no formula, a state-level
//! part of a temporal formula is one atom whose parts TLC never evaluates alone, and
//! `\subseteq` stops at the first element its right side lacks

use std::path::Path;

use serde_json::{Value, json};

use crate::evaluation_order::{self as audit, Decline as Stop};
use crate::gen_error_class::{Answer, Decline, EVERY_BACKEND, forced};
use crate::harness::{counts, json, run};
use crate::support::{
    BACKENDS, Verdict, arg, assert_verdict, assert_verdicts, check_modes, write_spec,
};

/// The exit code and report of checking module `M` with `tla` and `cfg` beside `helper`
fn check(tla: &str, cfg: &str, helper: Option<&str>, backend: &str) -> (Option<i32>, Value) {
    check_beside(
        tla,
        cfg,
        &helper
            .map(|h| ("Helper", h))
            .into_iter()
            .collect::<Vec<_>>(),
        backend,
    )
}

/// The exit code and report of checking module `M` with `tla` and `cfg` beside the modules
/// `others`, each a name and its text
fn check_beside(
    tla: &str,
    cfg: &str,
    others: &[(&str, &str)],
    backend: &str,
) -> (Option<i32>, Value) {
    let dir = tempfile::tempdir().expect("temp dir");
    for (name, text) in others {
        std::fs::write(dir.path().join(format!("{name}.tla")), text).expect("write a module");
    }
    check_in(dir.path(), tla, cfg, backend)
}

fn check_in(dir: &Path, tla: &str, cfg: &str, backend: &str) -> (Option<i32>, Value) {
    let (spec, conf) = write_spec(dir, "M", tla, cfg);
    let out = run(&[
        "check",
        arg(&spec),
        arg(&conf),
        "--cpu",
        "--cpu-backend",
        backend,
        "--json",
    ]);
    (out.status.code(), json(&out))
}

#[test]
fn discarded_init_branches_do_not_change_startup_registers() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let write = r"(IF x = 0 THEN TLCSet(1, 1) ELSE TRUE) /\ y = TLCGet(1)";
    let read = "y = IF x = 0 THEN TLCGet(1) ELSE 0";
    for (init, expected) in [(write, 1), (write, 0), (read, 0)] {
        let tla = format!(
            r"---- MODULE M ----
EXTENDS Integers, TLC
VARIABLES x, y
ASSUME TLCSet(1, 0)
Init == x \in 1..257 /\ {init}
Next == UNCHANGED <<x, y>>
Inv == y = {expected}
====
"
        );
        for b in EVERY_BACKEND {
            let (code, v) = check(&tla, cfg, None, b);
            let at = format!("{init}, y = {expected} on {b}: {v}");
            assert_eq!(v["prints"], json!([]), "{at}");
            if expected == 0 {
                assert_eq!(code, Some(0), "{at}");
                assert_eq!(v["result"], "ok", "{at}");
                assert_eq!(counts(&v), (257, 514, 1), "{at}");
                assert_eq!(v["stats"]["init"], 257, "{at}");
                assert_eq!(v["stats"]["init_generated"], 257, "{at}");
            } else if forced(b) {
                // Witness verification replays the live TLCGet in Init.
                assert_eq!(code, Some(1), "{at}");
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["kind"], "runner", "{at}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                for field in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
                    assert!(v[field].is_null(), "{field}: {at}");
                }
            } else {
                assert_eq!(code, Some(12), "{at}");
                assert_eq!(v["result"], "violation", "{at}");
                assert_eq!(v["violation"]["property"], "Inv", "{at}");
                assert_eq!(v["trace"].as_array().unwrap().len(), 1, "{at}");
                assert_eq!(v["trace"][0]["vars"], json!({"x": 1, "y": 0}), "{at}");
            }
        }
    }
}

/// A check TLC finishes with no error and these distinct and generated counts
fn assert_ok((code, v): (Option<i32>, Value), distinct: u64, generated: u64, what: &str) {
    assert_eq!(code, Some(0), "{what}: {v}");
    assert_eq!(v["result"], "ok", "{what}: {v}");
    let (d, g, _) = counts(&v);
    assert_eq!((d, g), (distinct, generated), "{what}: {v}");
}

/// The values of `x` along the report's trace
fn xs(v: &Value) -> Vec<Value> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["vars"]["x"].clone())
        .collect()
}

/// TLC: a cfg value for `Hidden` replaces the root's definition only, so the LOCAL `Hidden`
/// that Helper's `Test` reads stays TRUE and `Inv` fails on the first state (exit 12)
#[test]
fn a_value_leaves_a_local_definition_of_an_imported_module() {
    let helper = "---- MODULE Helper ----\nLOCAL Hidden(a) == TRUE\nTest(a) == Hidden(a)\n====\n";
    let tla = "---- MODULE M ----\nEXTENDS Helper\nVARIABLE x\nHidden(a) == TRUE\nInit == x = 0\nNext == x' = x\nInv == ~Hidden(x) /\\ ~Test(x)\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Hidden = FALSE\n";
    for b in BACKENDS {
        let (code, v) = check(tla, cfg, Some(helper), b);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        assert_eq!(xs(&v), [0], "{b}: {v}");
    }
}

/// TLC: `G <-[Helper] Right` and `F <- G` replace names in different tables, so `F <- G`
/// is no chain and `F` reads the root's `G` (exit 0, 1 distinct, 2 generated)
#[test]
fn scoped_and_unscoped_overrides_are_no_chain() {
    let helper = "---- MODULE Helper ----\nG == 4\n====\n";
    let tla = "---- MODULE M ----\nVARIABLE x\nI == INSTANCE Helper\nInit == x = 0\nNext == x' = x\nF == 1\nG == 2\nRight == 3\nInv == x = 0 /\\ F = 2 /\\ I!G = 3\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT G <-[Helper] Right F <- G\n";
    for b in BACKENDS {
        assert_ok(check(tla, cfg, Some(helper), b), 1, 2, b);
    }
}

/// TLC: `INIT Init` with `Init <- Init2` starts from `Init2`, so `Inv` fails at `x = 1`
/// (exit 12)
#[test]
fn init_reads_its_override() {
    let tla = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nInit2 == x = 1\nNext == x' = x\nInv == x = 0\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS Init <- Init2\n";
    for b in BACKENDS {
        let (code, v) = check(tla, cfg, None, b);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{b}: {v}");
        assert_eq!(xs(&v), [1], "{b}: {v}");
    }
}

/// TLC never evaluates a fairness subscript as a formula, and keeps a disjunction that reads
/// the state as one atom, never evaluating its `1 \div 0` alone (exit 0, 1 distinct, 2
/// generated)
#[test]
fn the_tableau_evaluates_only_what_tlc_does() {
    let props = [
        "WF_(1)(Next)",
        r"[]<>(\E i \in {0, 1} : i = x \/ (1 \div i = 1))",
        r"[]<>(\E i \in {0, 1} : i = x \/ (1 \div (1 - i) = 1))",
    ];
    for prop in props {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nProp == {prop}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
        for b in BACKENDS {
            assert_ok(check(&tla, cfg, None, b), 1, 2, &format!("{prop} on {b}"));
        }
    }
}

/// TLC tests `s \subseteq 1..2` element by element and stops at untyped `m`, which is no
/// member, before comparing the typed `a_1` with an integer: with `s` never `{a_1}` it
/// passes (exit 0, 2 distinct, 5 generated), and where `s` is `{a_1}` it fails evaluating
/// the invariant on that second state (exit 76)
#[test]
fn subseteq_stops_at_the_first_missing_element() {
    let spec = |next: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals\nCONSTANTS m, t\nVARIABLE s\nInit == s = {{m, t}}\nNext == s' \\in {next}\nInv == ~(s \\subseteq 1..2)\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS m = m t = a_1\n";
    let why = Stop::Runner("unsupported construct in compiled model");
    audit::assert_verdict_declined(
        "missing",
        &spec("{{m}, {m,t}}"),
        cfg,
        why,
        audit::Answer::passed((2, 5, 2)),
    );
    audit::assert_verdict_declined(
        "typed",
        &spec("{{m}, {t}, {m,t}}"),
        cfg,
        why,
        audit::Answer::invariant_error(
            76,
            "Inv",
            (3, 3, 2),
            &[
                serde_json::json!({"s":"{m, a_1}"}),
                serde_json::json!({"s":"{a_1}"}),
            ],
        ),
    );
}

/// TLC refuses a conjunct `<><<A>>_v` under no `[]`, whatever its subscript, as it
/// classifies the tableau (exit 255)
#[test]
fn an_angle_action_under_no_box_is_tlcs_error() {
    for sub in ["x", "(1)"] {
        let tla = format!(
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nProp == <> <<Next>>_{sub}\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
        for b in BACKENDS {
            let (code, v) = check(&tla, cfg, None, b);
            assert_eq!(code, Some(255), "{sub} on {b}: {v}");
        }
    }
}

/// TLC builds both branches of an IF whose guard reads the state, and stops on the constant
/// `1 \div 0` of the one no state reaches (exit 255)
#[test]
fn both_branches_of_a_state_guard_are_built() {
    let tla = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nProp == []<>(IF x = 0 THEN TRUE ELSE 1 \\div 0 = 0)\n====\n";
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    for b in BACKENDS {
        let (code, v) = check(tla, cfg, None, b);
        assert_eq!(code, Some(255), "{b}: {v}");
    }
}

/// TLC: `U \in {Any, U}` compares U with Any, which is unequal to any model value, then
/// finds U, so `Inv` fails at `x = 1` (exit 12), for an untyped, a typed and a state's U
#[test]
fn a_set_holding_any_still_finds_its_member() {
    let constant = "---- MODULE M ----\nEXTENDS TLC\nCONSTANT U\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nInv == x = 0 \\/ U \\notin {Any, U}\n====\n";
    let state = "---- MODULE M ----\nEXTENDS TLC\nCONSTANT U\nVARIABLES x, y\nInit == x = 0 /\\ y = U\nNext == x' = 1 /\\ y' = U\nInv == x = 0 \\/ y \\notin {Any, U}\n====\n";
    let cfg = |u: &str| format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT U = {u}\n");
    let x = [json!({"x":"0"}), json!({"x":"1"})];
    let xy = [json!({"x":"0","y":"u"}), json!({"x":"1","y":"u"})];
    for (tla, u, trace) in [
        (constant, "u", &x),
        (constant, "a_u", &x),
        (state, "u", &xy),
    ] {
        audit::assert_verdict_declined(
            u,
            tla,
            &cfg(u),
            Stop::Runner("unsupported builtin in compiled model"),
            audit::Answer::violated("Inv", (2, 2, 2), trace),
        );
    }
}

/// TLC: `Foo <-[Mid] Right` overrides the copy of Base's `Foo` that Mid's bare INSTANCE
/// made, which M reads as `I!Foo`, so `Inv` fails at `x = 1` (exit 12)
#[test]
fn a_scoped_override_reaches_a_named_instance_of_a_bare_copy() {
    let base = "---- MODULE Base ----\nFoo == 0\n====\n";
    let mid = "---- MODULE Mid ----\nINSTANCE Base\n====\n";
    let tla = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nI == INSTANCE Mid\nRight == 1\nInv == x = 0 \\/ I!Foo = 0\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Foo <-[Mid] Right\n";
    for b in BACKENDS {
        let (code, v) = check_beside(tla, cfg, &[("Base", base), ("Mid", mid)], b);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(xs(&v), [0, 1], "{b}: {v}");
    }
}

/// TLC: `+ <-[Naturals] Left` and `+ <-[Helper] Right` both replace Naturals' `+`, and
/// Helper, which extends Naturals, is applied last, so `0 + 1` is 1 and `Inv` fails at
/// `x = 1` (exit 12)
#[test]
fn the_later_module_scoped_override_of_a_standard_symbol_wins() {
    let helper = "---- MODULE Helper ----\nEXTENDS Naturals\n====\n";
    let tla = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nI == INSTANCE Helper\nLeft(a,b) == a\nRight(a,b) == b\nInv == x = 0 \\/ (0 + 1) = 0\n====\n";
    let cfg =
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT + <-[Naturals] Left\n+ <-[Helper] Right\n";
    for b in BACKENDS {
        let (code, v) = check(tla, cfg, Some(helper), b);
        assert_eq!(code, Some(12), "{b}: {v}");
        assert_eq!(xs(&v), [0, 1], "{b}: {v}");
    }
}

/// TLC: an override scoped to Helper replaces Helper's `Inv`, not the root's, so the root's
/// constant `Inv == FALSE` is still refused at startup (exit 151), by `<-` or by value
#[test]
fn a_scoped_override_of_another_modules_name_leaves_the_root_check() {
    let helper = "---- MODULE Helper ----\nInv == TRUE\n====\n";
    let tla = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nI == INSTANCE Helper\nInv == FALSE\nOther == TRUE\n====\n";
    for entry in ["Inv <-[Helper] Other", "Inv = [Helper] TRUE"] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT {entry}\n");
        for b in BACKENDS {
            let (code, v) = check(tla, &cfg, Some(helper), b);
            assert_eq!(code, Some(151), "{entry} on {b}: {v}");
        }
    }
}

/// TLC drops a constant PROPERTY it finds TRUE at startup, such as a `\A` over no values,
/// before it builds the tableau (exit 0, 1 distinct, 2 generated)
#[test]
fn a_constant_true_property_is_no_tautology() {
    let tla = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nProp == \\A i \\in {}: i = i\n====\n";
    let cfg = "INIT Init\nNEXT Next\nPROPERTY Prop\n";
    for b in BACKENDS {
        assert_ok(check(tla, cfg, None, b), 1, 2, b);
    }
}

/// TLC finds untyped `m` outside 1..2 without comparing the typed `a_1` with an integer, so
/// a constant `{t, m} \subseteq 1..2` is FALSE (exit 0, 1 distinct, 2 generated)
#[test]
fn constant_subseteq_stops_at_a_missing_element() {
    let tla = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nCONSTANTS m, t\nInv == ~({t, m} \\subseteq 1..2)\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS m = m t = a_1\n";
    for b in BACKENDS {
        assert_ok(check(tla, cfg, None, b), 1, 2, b);
    }
}

/// A diamond of 39 modules, each extending the two before it, is scoped and ordered once per
/// module, so the check finishes as TLC's does (exit 0, 1 distinct, 2 generated); tier 0 has no
/// compile to pay for, so a walk of the diamond's paths shows on it first
#[test]
fn a_diamond_of_extends_is_scoped_once_per_module() {
    let mut modules: Vec<(String, String)> = Vec::new();
    for n in 0..39 {
        let extends = match n {
            0 => String::new(),
            1 => "EXTENDS D0\n".to_string(),
            _ => format!("EXTENDS D{}, D{}\n", n - 1, n - 2),
        };
        modules.push((
            format!("D{n}"),
            format!("---- MODULE D{n} ----\n{extends}V{n} == {n}\n====\n"),
        ));
    }
    let others: Vec<(&str, &str)> = modules
        .iter()
        .map(|(n, t)| (n.as_str(), t.as_str()))
        .collect();
    let tla = "---- MODULE M ----\nEXTENDS D38\nVARIABLE x\nInit == x = 0\nNext == x' = x\n====\n";
    let cfg = "INIT Init\nNEXT Next\n";
    for b in BACKENDS {
        let start = std::time::Instant::now();
        let result = check_beside(tla, cfg, &others, b);
        // cold runner compilation depends on other builds on the machine
        let elapsed = if b == "rustc" {
            result.1["timings"]["generate_s"].as_f64().unwrap()
        } else {
            start.elapsed().as_secs_f64()
        };
        assert_ok(result, 1, 2, b);
        let limit = if b == "jit" { 60.0 } else { 10.0 };
        assert!(elapsed < limit, "{b}: {elapsed}s");
    }
}

/// Asserts each run of `check_modes` on every backend stops with exit `code` and no trace
fn assert_stops(tla: &str, cfg: &str, others: &[(&str, &str)], code: i32) {
    for b in BACKENDS {
        for (at, (got, v)) in check_modes(tla, cfg, others, b) {
            assert_eq!(got, Some(code), "{at}: {v}");
            assert_eq!(v["trace"], Value::Null, "{at}: {v}");
        }
    }
}

/// A module whose `Len` the cfg overrides beside the Sequences module's
const LEN_SPEC: &str = "---- MODULE M ----\nEXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = 0\nNext == x' = x\nR(a) == 5\nA(a) == 8\nK(a) == a\n";

/// TLC: an unscoped value for `Len` sits on the declaration itself, which TLC's lookup reads
/// before the body the scoped `Len <-[Sequences] R` replaces, so `Len(<<x>>) = 7` and `Inv`
/// fails on the first state (exit 12)
#[test]
fn a_cfg_value_shadows_a_scoped_override() {
    let tla = format!("{LEN_SPEC}Inv == Len(<<x>>) = 5\n====\n");
    let cfg =
        "INIT Init\nNEXT Next\nCONSTANT Len = 7\nCONSTANT Len <-[Sequences] R\nINVARIANT Inv\n";
    for b in BACKENDS {
        for (at, (code, v)) in check_modes(&tla, cfg, &[], b) {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(xs(&v), [0], "{at}: {v}");
        }
    }
}

/// TLC applies module-scoped overrides module by module, each after the modules it reads,
/// so `K <-[M] B` wins over `K <-[Helper] A` in either cfg order (exit 0, 1 distinct, 2
/// generated)
#[test]
fn the_scoped_override_of_the_reading_module_wins() {
    let helper = "---- MODULE Helper ----\nK == 0\n====\n";
    let tla = "---- MODULE M ----\nEXTENDS Naturals, Helper\nVARIABLE x\nInit == x = 0\nNext == x' = x\nA == 1\nB == 2\nInv == x = 0 /\\ K = 2\n====\n";
    for subs in [
        "CONSTANT K <-[Helper] A\nCONSTANT K <-[M] B\n",
        "CONSTANT K <-[M] B\nCONSTANT K <-[Helper] A\n",
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{subs}");
        for b in BACKENDS {
            for (at, r) in check_modes(tla, &cfg, &[("Helper", helper)], b) {
                assert_ok(r, 1, 2, &format!("{subs} on {at}"));
            }
        }
    }
}

/// The replacement keeps the Sequences method despite either override of Len. Sharing
/// the startup value of a nullary definition with a scoped replacement instead reaches
/// a Java cast failure, so only that case stops without an answer
#[test]
fn a_substitution_of_an_overridden_definition_is_refused() {
    let len = |cfg: &str| {
        (
            format!("{LEN_SPEC}Inv == K(<<x>>) = 8\n====\n"),
            format!("INIT Init\nNEXT Next\nCONSTANT K <- Len\n{cfg}INVARIANT Inv\n"),
        )
    };
    let (over, over_cfg) = len("CONSTANT Len <-[Sequences] A\n");
    let (valued, valued_cfg) = len("CONSTANT Len = 8\n");
    for (tla, cfg) in [(over, over_cfg), (valued, valued_cfg)] {
        crate::startup_checks::assert_tlc_or_stop(
            "replacement by Len",
            &tla,
            &cfg,
            &[],
            crate::startup_checks::Answer::Violated {
                exit: 12,
                property: "Inv",
                trace: &["0"],
            },
        );
    }
    let helper = "---- MODULE Helper ----\nK == 0\n====\n";
    let tla = "---- MODULE M ----\nEXTENDS Naturals, Helper\nVARIABLE x\nInit == x = 0\nNext == x' = x\nK0 == 3\nF == 98\nInv == x = 0 /\\ F = 3\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT K <-[Helper] K0\nCONSTANT F <- K\n";
    crate::startup_checks::assert_refused_everywhere(
        "shared body",
        tla,
        cfg,
        &[("Helper", helper)],
    );
}

/// TLC checks a cfg-named invariant or postcondition by its own written body, past a
/// module-scoped override of it: `Inv <-[M] Other` keeps `Inv`'s written body and fails on
/// the initial state (exit 12), `K <-[Helper] Step` keeps `K == 0` and stops evaluating
/// invariant `K` on the initial state (exit 75), and `PC <-[M] R` still checks
/// the false postcondition (exit 10)
#[test]
fn cfg_names_keep_their_written_bodies_past_scoped_overrides() {
    let tla = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nOther == TRUE\nInv == x = 1\nPC == TLCGet(\"distinct\") = 2\nR == TRUE\n====\n";
    let cfg_inv = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Inv <-[M] Other\n";
    for b in BACKENDS {
        for (at, (code, v)) in check_modes(tla, cfg_inv, &[], b) {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(xs(&v), [0], "{at}: {v}");
        }
    }
    let cfg_pc = "INIT Init\nNEXT Next\nPOSTCONDITION PC\nCONSTANT PC <-[M] R\n";
    for b in EVERY_BACKEND {
        for (at, (code, v)) in check_modes(tla, cfg_pc, &[], b) {
            assert_eq!(code, Some(10), "{at}: {v}");
            assert_eq!(v["result"], "violation", "{at}: {v}");
            assert_eq!(v["violation"]["kind"], "postcondition", "{at}: {v}");
            assert_eq!(v["violation"]["property"], "PC", "{at}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "{at}: {v}");
            assert!(v["trace"].is_null(), "{at}: {v}");
        }
    }
    let helper = "---- MODULE Helper ----\nK == 0\n====\n";
    let tla = "---- MODULE M ----\nEXTENDS Naturals, Helper\nVARIABLE x\nInit == x = 0\nNext == x' = x\nStep == x' = x\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT K\nCONSTANT K <-[Helper] Step\n";
    check_non_boolean_invariant(tla, cfg, &[("Helper", helper)], "K");
}

// the packed invariant bit cannot represent the non-boolean replay error
fn check_non_boolean_invariant(tla: &str, cfg: &str, others: &[(&str, &str)], name: &str) {
    for b in EVERY_BACKEND {
        for (at, (code, v)) in check_modes(tla, cfg, others, b) {
            if forced(b) {
                audit::assert_declined(
                    &at,
                    code,
                    &v,
                    Stop::Generation(
                        "unsupported feature: an invariant that evaluates to a non-boolean value",
                    ),
                );
            } else {
                audit::assert_answer(
                    &at,
                    code,
                    &v,
                    &audit::Answer::invariant_error(
                        75,
                        name,
                        (1, 1, 1),
                        &[serde_json::json!({"x":"0"})],
                    ),
                );
            }
        }
    }
}

/// TLC refuses each of these as it reads the cfg (exit 151): an INVARIANT substituted by a
/// constant whose value is FALSE, a constant INVARIANT or PROPERTY whose value is no
/// Boolean, and an INIT or NEXT that is a value or takes arguments
#[test]
fn startup_names_are_checked_as_tlc_does() {
    let base = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nCONSTANT C\nInit == x = 0\nNext == x' = x\nInitP(a) == x = 0\nNextP(a) == x' = x\nInv == x = 0\nTwo == 1 + 1\nProp == <>(x = 0) => TRUE\n====\n";
    for cfg in [
        "INIT Init\nNEXT Next\nCONSTANT C = FALSE\nCONSTANT Inv <- C\nINVARIANT Inv\n",
        "INIT Init\nNEXT Next\nCONSTANT C = 1\nINVARIANT Two\n",
        "INIT Init\nNEXT Next\nCONSTANT C = 1\nPROPERTY Two\n",
        "INIT Init\nNEXT Next\nCONSTANT C = 1\nCONSTANT Init = FALSE\nINVARIANT Inv\n",
        "INIT Init\nNEXT Next\nCONSTANT C = 1\nCONSTANT Next = TRUE\n",
        "INIT InitP\nNEXT Next\nCONSTANT C = 1\n",
        "INIT Init\nNEXT NextP\nCONSTANT C = 1\nPROPERTY Prop\n",
    ] {
        for b in BACKENDS {
            for (at, (code, v)) in check_modes(base, cfg, &[], b) {
                assert_eq!(code, Some(151), "{cfg} on {at}: {v}");
                assert_eq!(v["error"]["kind"], "config", "{cfg} on {at}: {v}");
            }
        }
    }
}

/// TLC sorts the left side of `\subseteq` before it tests any element, and fails on two it
/// cannot compare, a Boolean beside an integer or two differently typed model values, so
/// each NEXT fails on the first state (exit 75). The compiled searches decline such a set
#[test]
fn subseteq_sorts_its_left_side_first() {
    for (set, of) in [
        ("{<<TRUE>>, <<2>>}", "{<<1>>}"),
        ("{<<2>>, <<TRUE>>}", "{<<1>>}"),
        ("{<<x = 0>>, <<2>>}", "{<<1>>}"),
        ("{A, B}", "{C}"),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nCONSTANTS A, B, C\nInit == x = 0\nNext == ~({set} \\subseteq {of}) /\\ x' = x\n====\n"
        );
        let cfg = "INIT Init\nNEXT Next\nCONSTANT A = a_1\nCONSTANT B = b_1\nCONSTANT C = b_2\n";
        for b in EVERY_BACKEND {
            for (at, (code, v)) in check_modes(&tla, cfg, &[], b) {
                let at = format!("{set} on {at}");
                if forced(b) {
                    Decline::MixedSet.assert(&at, code, &v);
                    continue;
                }
                let answer = Answer::new(75, (1, 1, 1)).trace(&["x = 0"]);
                answer.assert(&at, code, &v);
            }
        }
    }
}

/// TLC sorts the left side of `\subseteq` with no comparison when it holds one element, so
/// it never normalizes `{TRUE, 1}` there: against `{}` or an untyped model value no member
/// compares it, and the subset is FALSE (exit 0, 2 distinct, 3 generated), while against
/// `{0}`'s set TLC compares the two sets and stops, on the first state checked (exit 75)
/// or on the step to `x = 1` (exit 76). No order sorts `{TRUE, 1}`, so the compiled searches
/// decline each
#[test]
fn subseteq_compares_a_lone_left_element_only_where_the_right_side_does() {
    let spec = |guard: &str, of: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers\nVARIABLE x\nCONSTANT m\nInit == x = 0\nNext == x' = (x + 1) % 2\nInv == ({guard}) \\/ ~({{{{TRUE, 1}}}} \\subseteq {of})\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT m = m\nINVARIANT Inv\n";
    let passes = audit::Answer::passed((2, 3, 2));
    let trace = [serde_json::json!({"x":"0"}), serde_json::json!({"x":"1"})];
    let at_first = audit::Answer::invariant_error(75, "Inv", (1, 1, 1), &trace[..1]);
    let at_step = audit::Answer::invariant_error(76, "Inv", (2, 2, 2), &trace);
    for (guard, of, answer) in [
        ("x = 0", "{}", passes),
        ("x = 1", "{}", passes),
        ("x = 0", "{m}", passes),
        ("x = 1", "{m}", passes),
        ("x = 0", "{{0}}", at_step),
        ("x = 1", "{{0}}", at_first),
        ("x = 0", "{{0, 2, 3}}", at_step),
    ] {
        let what = format!("{guard} / {of}");
        audit::assert_verdict_declined(&what, &spec(guard, of), cfg, Stop::SetOrder, answer);
    }
}

/// TLC computes the behavior from INIT's and NEXT's written bodies, past a module-scoped
/// override that every use of the name reads: `Init <-[M] Init2` still starts from `x = 0`,
/// so `Inv` fails there (exit 12), and `Init <-[M] Wide` finds the one initial state (exit
/// 0, 1 distinct, 2 generated)
#[test]
fn init_keeps_its_written_body_past_a_scoped_override() {
    let tla = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nInit2 == x = 1\nWide == x \\in {0, 1}\nNext == x' = x\nInv == x = 1\n====\n";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Init <-[M] Init2\n";
    for b in BACKENDS {
        for (at, (code, v)) in check_modes(tla, cfg, &[], b) {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(xs(&v), [0], "{at}: {v}");
        }
        let cfg = "INIT Init\nNEXT Next\nCONSTANT Init <-[M] Wide\n";
        for (at, r) in check_modes(tla, cfg, &[], b) {
            assert_ok(r, 1, 2, &at);
        }
    }
}

/// The written body each override reaches, keyed by the definition it replaces: two
/// definitions scoped-overridden in one module each take their own replacement, by `<-[M]`
/// or `= [M]` (`x` is 7, exit 12); a scoped override of a standard operator reaches the
/// named instance's copy too (`I!Len` is 4, exit 12); an unscoped value or `<-` sets the
/// root's declaration only, so a named instance's copy keeps its body (`I!A` is 1, exit 12)
/// and `I!+` keeps adding (exit 0, 1 distinct, 2 generated); two scoped standard symbols
/// each replace their own operator (exit 0, 1 distinct, 2 generated)
#[test]
fn an_override_reaches_the_definition_it_names() {
    let pair = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nA == 1\nB == 2\nR == 3\nS == 4\nInit == x = A + B\nNext == x' = x\nInv == x # 7\n====\n";
    for subs in [
        "CONSTANT A <-[M] R\nCONSTANT B <-[M] S\n",
        "CONSTANT A = [M]3\nCONSTANT B = [M]4\n",
        "CONSTANT A = [M]3\nCONSTANT B <-[M] S\n",
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{subs}");
        for b in BACKENDS {
            for (at, (code, v)) in check_modes(pair, &cfg, &[], b) {
                assert_eq!(code, Some(12), "{subs} on {at}: {v}");
                assert_eq!(xs(&v), [7], "{subs} on {at}: {v}");
            }
        }
    }
    // each spec, its cfg, the modules beside it, and x on the state that violates Inv
    type Case<'a> = (&'a str, &'a str, &'a [(&'a str, &'a str)], Value);
    let cases: [Case; 3] = [
        (
            "---- MODULE M ----\nEXTENDS Naturals\nI == INSTANCE Sequences\nVARIABLE x\nInit == x = I!Len(<<0>>)\nNext == x' = x\nR(a) == 4\nInv == x # 4\n====\n",
            "INIT Init\nNEXT Next\nCONSTANT Len <-[Sequences] R\nINVARIANT Inv\n",
            &[],
            serde_json::json!(4),
        ),
        (
            "---- MODULE M ----\nEXTENDS Sequences\nI == INSTANCE Sequences\nVARIABLE x\nInit == x = <<Len(<<0>>), I!Len(<<0>>)>>\nNext == x' = x\nR(a) == 4\nInv == x = <<0, 0>>\n====\n",
            "INIT Init\nNEXT Next\nCONSTANT Len <-[Sequences] R\nINVARIANT Inv\n",
            &[],
            serde_json::json!([4, 4]),
        ),
        (
            "---- MODULE M ----\nEXTENDS Helper\nI == INSTANCE Helper\nVARIABLE x\nInit == x = <<A, I!A>>\nNext == x' = x\nInv == x # <<3, 1>>\n====\n",
            "INIT Init\nNEXT Next\nCONSTANT A = 3\nINVARIANT Inv\n",
            &[("Helper", "---- MODULE Helper ----\nA == 1\n====\n")],
            serde_json::json!([3, 1]),
        ),
    ];
    for (tla, cfg, others, x) in cases {
        for b in BACKENDS {
            for (at, (code, v)) in check_modes(tla, cfg, others, b) {
                assert_eq!(code, Some(12), "{cfg} on {at}: {v}");
                assert_eq!(xs(&v), std::slice::from_ref(&x), "{cfg} on {at}: {v}");
            }
        }
    }
    let passing = [
        (
            "---- MODULE M ----\nEXTENDS Naturals\nI == INSTANCE Naturals\nVARIABLE x\nInit == x = <<1 + 2, I!+(1, 2)>>\nNext == x' = x\nR(a, b) == a\nInv == x # <<1, 1>>\n====\n",
            "INIT Init\nNEXT Next\nCONSTANT + <- R\nINVARIANT Inv\n",
        ),
        (
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\nLeft(a, b) == a\nRight(a, b) == b\nInv == (x + 1 = x) /\\ (x * 1 = 1)\n====\n",
            "INIT Init\nNEXT Next\nCONSTANT + <-[Naturals] Left\nCONSTANT * <-[Naturals] Right\nINVARIANT Inv\n",
        ),
    ];
    for (tla, cfg) in passing {
        for b in BACKENDS {
            for (at, r) in check_modes(tla, cfg, &[], b) {
                assert_ok(r, 1, 2, &format!("{cfg} on {at}"));
            }
        }
    }
}

/// TLC checks each CONSTRAINT after its PROPERTYs and refuses one taking arguments, one
/// whose cfg value is not TRUE, and a standard operator, which is a Java method to it,
/// whatever value the cfg gives (exit 151); of two values for one name it keeps the last, so
/// `A = TRUE` then `A = FALSE` is FALSE to an INVARIANT or PROPERTY too (exit 151)
#[test]
fn constraints_and_repeated_values_are_checked_as_tlc_does() {
    let tla = "---- MODULE M ----\nEXTENDS Sequences\nVARIABLE x\nInit == x = 0\nNext == x' = x\nC(p) == TRUE\nD == x = 0\nA == x = 0\n====\n";
    for cfg in [
        "INIT Init\nNEXT Next\nCONSTANT Len = FALSE\nCONSTRAINT Len\n",
        "INIT Init\nNEXT Next\nCONSTRAINT C\n",
        "INIT Init\nNEXT Next\nCONSTANT D = FALSE\nCONSTRAINT D\n",
        "INIT Init\nNEXT Next\nCONSTANT D = FALSE\nACTION_CONSTRAINT D\n",
        "INIT Init\nNEXT Next\nCONSTANT A = TRUE\nCONSTANT A = FALSE\nINVARIANT A\n",
        "INIT Init\nNEXT Next\nCONSTANT A = TRUE\nCONSTANT A = FALSE\nPROPERTY A\n",
    ] {
        for b in BACKENDS {
            for (at, (code, v)) in check_modes(tla, cfg, &[], b) {
                assert_eq!(code, Some(151), "{cfg} on {at}: {v}");
                assert_eq!(v["error"]["kind"], "config", "{cfg} on {at}: {v}");
            }
        }
    }
}

/// TLC fails testing a value of the wrong kind for membership in a set of functions or
/// records, also through `\subseteq` and inside a listed set's members: on the first state
/// (exit 75), in an ASSUME (exit 10), and for a variable's `{FALSE}` only once it is reached
/// (exit 76 on the second state)
#[test]
fn membership_errors_survive_every_fast_path() {
    let state = |inv: &str, init: &str, next: &str| {
        format!(
            "---- MODULE M ----\nVARIABLE x, s\nInit == x = 0 /\\ s = {init}\nNext == {next}\nInv == {inv}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let keep = "UNCHANGED <<x, s>>";
    for (tla, code, states) in [
        (state("~({x} \\subseteq [{1} -> {}])", "{}", keep), 75, 1),
        (state("~({x} \\subseteq [a: {}])", "{}", keep), 75, 1),
        (state("~({1} \\subseteq s)", "{FALSE}", keep), 75, 1),
        (
            state("<<x, 1>> \\notin {<<FALSE, 2>>, <<TRUE, 3>>}", "{}", keep),
            75,
            1,
        ),
        (state("x \\notin [a: {1}]", "{}", keep), 75, 1),
        (
            state("~({1} \\subseteq s)", "{}", "x' = 1 /\\ s' = {FALSE}"),
            76,
            2,
        ),
    ] {
        for b in BACKENDS {
            for (at, (got, v)) in check_modes(&tla, cfg, &[], b) {
                assert_eq!(got, Some(code), "{tla} on {at}: {v}");
                if code == 76 {
                    assert_eq!(xs(&v).len(), states, "{tla} on {at}: {v}");
                }
            }
        }
    }
    let tla = "---- MODULE M ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nASSUME ~({0} \\subseteq [{1} -> {}])\n====\n";
    assert_stops(tla, "INIT Init\nNEXT Next\n", &[], 10);
}

/// TLC's Init has no next state, so it fails where its evaluation reaches `x'` or
/// `UNCHANGED x` (exit 75), and never where a conjunct before it is false or an implication
/// skips it (exit 0, 1 distinct, 2 generated)
#[test]
fn a_prime_in_init_fails_where_tlc_reaches_it() {
    let spec = |part: &str| {
        format!(
            "---- MODULE M ----\nVARIABLE x\nInit == x = 0 /\\ ({part})\nNext == x' = x\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\n";
    for (part, why) in [
        ("~(x' = 1)", "a primed variable outside an action"),
        (
            "IF x' = 1 THEN TRUE ELSE TRUE",
            "a primed variable outside an action",
        ),
        ("UNCHANGED x", "a primed expression outside an action"),
    ] {
        audit::assert_verdict_declined(
            part,
            &spec(part),
            cfg,
            Stop::Generation(why),
            audit::Answer::error(75, "init_evaluation", (0, 0, 0), &[]),
        );
    }
    for part in ["x = 1 => x' = 1", "x = 1 => UNCHANGED x"] {
        for b in BACKENDS {
            for (at, r) in check_modes(&spec(part), cfg, &[], b) {
                assert_ok(r, 1, 2, &format!("{part} on {at}"));
            }
        }
    }
}

/// Init control survives prime, UNCHANGED and the right of a composition.
/// ENABLED and the left action read the state's level instead
#[test]
fn init_control_distinguishes_level_zero_from_the_initial_state() {
    use InitResult::{Pass, ViolatesAt};

    let prime = "unsupported feature: a primed expression outside an action";
    let compose = EFFECTFUL_COMPOSITION;
    let enabled = "unsupported feature: an ENABLED outside a predicate over a stored state";
    for (init, want, decline) in [
        (
            r#"x = 0 \/ (x = 1 /\ (TLCGet("level") = 0)')"#,
            ViolatesAt("1", 2),
            prime,
        ),
        (
            r#"x = 0 \/ (x = 1 /\ (TLCGet("level") = 1)')"#,
            Pass(&[]),
            prime,
        ),
        (r#"(TLCGet("level") = 0)' /\ x = 0"#, Pass(&[]), prime),
        (
            r#"x = 0 /\ UNCHANGED (IF TLCGet("level") = 0 THEN 0 ELSE 1)"#,
            Pass(&[]),
            prime,
        ),
        (
            r#"x = 0 \/ (x = 1 /\ ((TLCGet("level") = 1 /\ x' = 2) \cdot (TLCGet("level") = 0 /\ x = 2)))"#,
            ViolatesAt("1", 2),
            compose,
        ),
        // the intermediate state has level 2 even though the right operand reads zero
        (
            r#"x = 0 \/ (x = 1 /\ ((TLCGet("level") = 1 /\ x' = 2) \cdot (TLCGet("level") = 0 /\ ENABLED (TLCGet("level") = 2 /\ x' = x))))"#,
            ViolatesAt("1", 2),
            compose,
        ),
        (
            r#"x = 0 \/ (x = 1 /\ ENABLED (TLCGet("level") = 0 /\ x' = x))"#,
            Pass(&[]),
            enabled,
        ),
        (
            r#"x = 0 \/ (x = 1 /\ (ENABLED (TLCGet("level") = 1 /\ x' = 2))')"#,
            ViolatesAt("1", 2),
            prime,
        ),
        // splitting the initial choice across workers must preserve level 1
        (
            r#"x \in 0..2 /\ ENABLED (TLCGet("level") = 1 /\ x' = x)"#,
            ViolatesAt("1", 3),
            enabled,
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == {init}\nNext == UNCHANGED x\nInv == x = 0\n====\n"
        );
        check_init_control(&tla, want, decline);
    }
}

#[test]
fn enabled_in_init_reads_the_state_level_through_a_definition() {
    let tla = r#"---- MODULE M ----
EXTENDS TLC, Naturals
VARIABLE x
L == TLCGet("level")
Init == x \in 1..3 /\ ENABLED (x' = x /\ L = 1)
Next == UNCHANGED x
Inv == x < 2
===="#;
    check_init_control(
        tla,
        InitResult::ViolatesAt("2", 3),
        "unsupported feature: an ENABLED outside a predicate over a stored state",
    );
}

const EFFECTFUL_ARGUMENT: &str =
    "unsupported effect: an argument with effects, which TLC evaluates at each use";
const EFFECTFUL_COMPOSITION: &str = "unsupported effect: effects during action composition";
const INTERPRETED_WALK: &str =
    "this walk requires the interpreter for TLC runtime operations, properties or seeded draws";

#[test]
fn init_arguments_share_cached_values_with_callbacks_and_composition() {
    use InitResult::{Pass, ViolatesAt, WorkerRegister};

    let argument = EFFECTFUL_ARGUMENT;
    let level = r#"x = 0 \/ (x = 1 /\ P(TLCGet("level")))"#;
    let effect = r"P(l) == l /\ SelectSeq(<<1>>, LAMBDA e: l) = <<1>>";
    for (defs, init, inv, want, decline) in [
        (
            r"P(l) == l = 0 /\ SelectSeq(<<1>>, LAMBDA e: l = 0) = <<1>>",
            level,
            "x = 0",
            ViolatesAt("1", 2),
            argument,
        ),
        (
            r"ASSUME TLCSet(1, 0)
P(l) == l /\ SelectSeq(<<1>>, LAMBDA e: l) = <<1>>",
            r"x = 1 /\ P(TLCSet(1, TLCGet(1) + 1))",
            "TLCGet(1) = 1",
            WorkerRegister,
            argument,
        ),
        (
            effect,
            r#"x = 0 /\ P(PrintT("hit"))"#,
            "x = 0",
            Pass(&[r#""hit""#]),
            argument,
        ),
        // the assignment extends the state under which the argument was cached
        (
            r"P(l) == x = l /\ SelectSeq(<<1>>, LAMBDA e: l = 0) = <<1>>",
            r#"P(TLCGet("level")) \/ x = 1"#,
            "x = 1",
            ViolatesAt("0", 2),
            argument,
        ),
        (
            r"P(l) == l = 0 /\ ((l = 0 /\ x' = 2) \cdot (x = 2))",
            level,
            "x = 0",
            ViolatesAt("1", 2),
            EFFECTFUL_COMPOSITION,
        ),
        (
            r"P(l) == l = 0 /\ ((l = 1 /\ x' = 2) \cdot (x = 2))",
            level,
            "x = 0",
            Pass(&[]),
            EFFECTFUL_COMPOSITION,
        ),
        // an ENABLED witness cannot reuse the argument, and a fresh callback
        // read has no cached argument. Both see the initial state's level
        (
            r"P(l) == l = 0 /\ ENABLED (l = 1 /\ x' = x)",
            level,
            "x = 0",
            ViolatesAt("1", 2),
            argument,
        ),
        (
            "",
            r#"x = 0 \/ (x = 1 /\ SelectSeq(<<1>>, LAMBDA e: TLCGet("level") = 1) = <<1>>)"#,
            "x = 0",
            ViolatesAt("1", 2),
            r#"unsupported effect: the named TLC register "level""#,
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC, Integers, Sequences\nVARIABLE x\n{defs}\nInit == {init}\nNext == UNCHANGED x\nInv == {inv}\n====\n"
        );
        check_init_control(&tla, want, decline);
    }
}

/// Walking an argument as a predicate can reuse a value but does not save
/// one. ENABLED walks the body even when an earlier expression saved a value
#[test]
fn init_predicates_reuse_values_but_enabled_walks_the_body() {
    use InitResult::{Pass, ViolatesAt};

    let hit = r#"P(PrintT("hit"))"#;
    let once = &[r#""hit""#];
    let twice = &[r#""hit""#, r#""hit""#];
    for (defs, init, want, decline) in [
        (
            r"P(l) == SelectSeq(<<1>>, LAMBDA e: ~l) = <<1>> /\ l /\ x = 1",
            r#"x = 0 \/ P(TLCGet("level") = 0)"#,
            Pass(&[]),
            EFFECTFUL_ARGUMENT,
        ),
        (
            r"P(l) == l /\ ((l /\ x' = 2) \cdot (x = 2))",
            r#"x = 0 \/ (x = 1 /\ P(TLCGet("level") = 0))"#,
            ViolatesAt("1", 2),
            EFFECTFUL_COMPOSITION,
        ),
        (
            r"P(l) == ~l /\ ((l /\ x' = 2) \cdot (x = 2))",
            r#"x = 0 \/ (x = 1 /\ P(TLCGet("level") = 1))"#,
            Pass(&[]),
            EFFECTFUL_COMPOSITION,
        ),
        (
            r"P(l) == l /\ ((l /\ x' = 0) \cdot (x = 0))",
            r#"x = 0 /\ P(PrintT("hit"))"#,
            Pass(once),
            EFFECTFUL_COMPOSITION,
        ),
        (
            r"P(l) == LET g == l IN g = TRUE /\ g /\ x = 0",
            hit,
            Pass(once),
            EFFECTFUL_ARGUMENT,
        ),
        (
            r"P(l) == l /\ l /\ x = 0",
            hit,
            Pass(twice),
            EFFECTFUL_ARGUMENT,
        ),
        (
            "",
            r#"LET g == PrintT("hit") IN g = TRUE /\ g /\ x = 0"#,
            Pass(twice),
            "unsupported effect: the LET definition g has effects",
        ),
        (
            r"Q(l) == l /\ x = 0
P(l) == l = TRUE /\ Q(l)",
            hit,
            Pass(once),
            EFFECTFUL_ARGUMENT,
        ),
        (
            r"P(l) == ~l \/ (l /\ x = 0)",
            hit,
            Pass(once),
            EFFECTFUL_ARGUMENT,
        ),
        (
            r"P(l) == IF l THEN l /\ x = 0 ELSE FALSE",
            hit,
            Pass(once),
            EFFECTFUL_ARGUMENT,
        ),
        (
            r"P(l) == l = TRUE /\ l /\ x' = x",
            r#"x = 0 /\ ENABLED P(PrintT("hit"))"#,
            Pass(twice),
            "unsupported feature: an ENABLED outside a predicate over a stored state",
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals, Sequences, TLC\nVARIABLE x\n{defs}\nInit == {init}\nNext == UNCHANGED x\nInv == x = 0\n====\n"
        );
        check_init_control(&tla, want, decline);
    }
}

#[test]
fn next_predicates_reuse_register_writes_and_level_reads() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let simulation = [
        "--simulate",
        "--num-traces",
        "1",
        "--depth",
        "7",
        "--seed",
        "1",
    ];
    for (body, trace, totals, dfid, decline) in [
        (
            r"P(l) == l = TRUE /\ l
Init == x = 0 /\ TLCSet(1,0)
Next == P(TLCSet(1, TLCGet(1)+1)) /\ x' = TLCGet(1)
Inv == x < 5",
            &[0, 1, 2, 3, 4, 5][..],
            (6, 6, 6),
            None,
            "unsupported effect: the compilation is granted no effects",
        ),
        (
            r#"P(l) == l = TRUE /\ ((x' = x) \cdot (l /\ x' = 1))
Init == x = 0
Next == x = 0 /\ P(TLCGet("level") = 1)
Inv == x < 1"#,
            &[0, 1][..],
            (2, 3, 2),
            Some((2, 2, 2)),
            EFFECTFUL_COMPOSITION,
        ),
    ] {
        let tla = format!("---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\n{body}\n====\n");
        let (spec, conf) = write_spec(dir.path(), "M", &tla, cfg);
        let states = trace
            .iter()
            .map(|x| json!({"x": x.to_string()}))
            .collect::<Vec<_>>();
        for args in [&[][..], &["--threads", "4"], &["--dfid", "3"], &simulation] {
            let extra = args.iter().map(|s| s.to_string()).collect::<Vec<_>>();
            for b in EVERY_BACKEND.into_iter().chain(["auto"]) {
                let (code, v) = crate::support::check(&spec, &conf, b, &extra);
                let at = format!("{body} {b} {args:?}");
                if forced(b) {
                    let why = if args == simulation {
                        INTERPRETED_WALK
                    } else {
                        decline
                    };
                    audit::assert_declined(&at, code, &v, Stop::Generation(why));
                } else if args == simulation {
                    assert_eq!(code, Some(12), "{at}: {v}");
                    assert_eq!(v["result"], "violation", "{at}: {v}");
                    assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                    assert_eq!(
                        v["simulation"]["states_generated"],
                        trace.len(),
                        "{at}: {v}"
                    );
                    assert_eq!(xs(&v), trace, "{at}: {v}");
                    assert_eq!(v["prints"], json!([]), "{at}: {v}");
                } else {
                    let want = if args == ["--dfid", "3"] {
                        // TLCSet reaches a null worker during DFID Init. The
                        // composition instead counts only its final successor
                        let Some(counts) = dfid else {
                            let reason = "DFID Init replay: TLC cannot access worker registers before the DFID worker starts";
                            let why = if b == "interp" {
                                Stop::Runner(reason)
                            } else {
                                Stop::Generation(reason)
                            };
                            audit::assert_declined(&at, code, &v, why);
                            continue;
                        };
                        counts
                    } else {
                        totals
                    };
                    audit::assert_answer(
                        &at,
                        code,
                        &v,
                        &audit::Answer::violated("Inv", want, &states),
                    );
                }
            }
        }
    }
}

/// The value read in d = TRUE short-circuits at x = 0. The action must
/// still visit the second disjunct, even when it gives the same state
#[test]
fn action_let_walks_every_disjunct_after_a_value_read() {
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    let initial = [json!({"x": "0"})];
    let assertion = audit::Answer::error(14, "assert", (2, 2, 2), &initial);
    for (body, want) in [
        (
            r#"VARIABLE x
Init == x = 0
Next == x = 0 /\ LET d == (x = 0 \/ Assert(FALSE, "boom")) IN (d = TRUE) /\ d /\ x' = 1"#,
            assertion,
        ),
        (
            r#"VARIABLE x
Init == x = 0
Next == LET d == (x = 0 \/ Assert(FALSE, "boom")) IN (d = TRUE) /\ d /\ x' = 1"#,
            assertion,
        ),
        (
            r"VARIABLE x
Init == x = 0
Next == x = 0 /\ LET d == (x = 0 \/ x) IN (d = TRUE) /\ d /\ x' = 1",
            audit::Answer::error(75, "next_evaluation", (2, 2, 2), &initial),
        ),
        (
            r"VARIABLES x, y
Init == x = 0 /\ LET d == (x = 0 \/ x) IN (d = TRUE) /\ d /\ y = 1
Next == UNCHANGED <<x,y>>",
            audit::Answer::error(75, "init_evaluation", (1, 1, 1), &[]),
        ),
        (
            r"VARIABLE x
Init == x = 0
Next == LET d == (x = 0 \/ x = 0) IN (d = TRUE) /\ d /\ x' = 1",
            audit::Answer::passed((2, 3, 2)),
        ),
        (
            r"VARIABLES x, y
Init == x = 0 /\ LET d == (x = 0 \/ x = 0) IN (d = TRUE) /\ d /\ y = 1
Next == UNCHANGED <<x,y>>",
            audit::Answer::passed((1, 3, 1)),
        ),
    ] {
        let tla = format!("---- MODULE M ----\nEXTENDS TLC, Naturals\n{body}\n====\n");
        for b in EVERY_BACKEND.into_iter().chain(["auto"]) {
            let (code, v) = check(&tla, cfg, None, b);
            audit::assert_answer(&format!("{body} {b}"), code, &v, &want);
        }
    }
}

/// A cached function is not a cache miss. Even if formatting its second
/// entry fails, TLC rejects the predicate, not the division in that entry
#[test]
fn cached_init_guards_must_be_boolean() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\n";
    for (body, kind) in [
        (
            r"P(l) == (l = 42) /\ l /\ x = 0
Init == P(42)",
            "integer 42",
        ),
        (
            r"P(f) == f[1] = 0 /\ f /\ x = 0
Init == P([i \in 1..2 |-> IF i = 1 THEN 0 ELSE 1 \div 0])",
            "function",
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\n{body}\nNext == UNCHANGED x\n====\n"
        );
        let (spec, conf) = write_spec(dir.path(), "M", &tla, cfg);
        for b in EVERY_BACKEND.into_iter().chain(["auto"]) {
            let (code, v) = crate::support::check(&spec, &conf, b, &[]);
            let at = format!("{body} {b}");
            audit::assert_answer(
                &at,
                code,
                &v,
                &audit::Answer::error(75, "init_evaluation", (0, 0, 0), &[]),
            );
            assert_eq!(
                v["error"]["message"],
                format!("A non-boolean expression ({kind}) was used as a formula"),
                "{at}: {v}"
            );
        }
    }
}

/// Init evaluates an action operator as one Boolean guard, even with
/// variables left to assign. Only the surrounding walk generates states
#[test]
fn init_evaluates_action_operators_as_guards() {
    use InitResult::{Empty, Error, Pass};

    let square = "unsupported feature: UNCHANGED outside Next";
    let action = "unsupported feature: an unsupported action entry";
    let undefined = Error("In evaluation, the identifier y is either undefined");
    let non_boolean = Error("A non-boolean expression (integer 1)");
    let cfg = "INIT Init\nNEXT Next\n";
    for (vars, init, want, decline) in [
        ("x, y", r"x = 0 /\ [y = 1]_<<>> /\ y = 1", undefined, square),
        ("x, y", r"x = 0 /\ [x = 0]_y /\ y = 1", Pass(&[]), square),
        ("x", r"[TRUE]_<<>> /\ x = 0", Pass(&[]), square),
        ("x, y", r"x = 0 /\ [y = 1]_<<>>", undefined, square),
        ("x", r"[1]_<<>> /\ x = 0", non_boolean, square),
        (
            "x, y",
            r"<<FALSE>>_y /\ x = 0",
            Empty,
            "unsupported feature: no state the search generates gives variable x a value",
        ),
        (
            "x",
            r"x = 0 /\ <<TRUE>>_<<>>",
            Empty,
            "unsupported feature: a primed expression outside an action",
        ),
        (
            "x, y",
            r"x = 0 /\ <<y = 1>>_<<>> /\ y = 1",
            undefined,
            action,
        ),
        ("x", r"<<1>>_<<>> /\ x = 0", non_boolean, action),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC, Integers\nVARIABLES {vars}\nInit == {init}\nNext == UNCHANGED <<{vars}>>\n====\n"
        );
        check_init_modes(&tla, cfg, want, decline, decline);
    }
    let compose = r"---- MODULE M ----
EXTENDS TLC, Integers
VARIABLE x
Init == ((x' = 1) \cdot (x = 1)) /\ x = 0
Next == UNCHANGED x
====";
    let decline = "unsupported feature: no state the search generates gives variable x a value";
    check_init_modes(compose, cfg, Pass(&[]), decline, decline);
}

/// A value read under ENABLED keeps Enabled when primed. The witness
/// walker uses Primed alone and reports a missing action subscript instead
#[test]
fn enabled_distinguishes_an_unchanged_guard_from_a_witness_step() {
    let cfg = "INIT Init\nNEXT Next\n";
    for (action, message) in [
        (
            "IF UNCHANGED x THEN x' = x ELSE FALSE",
            "In evaluation, the identifier x is either undefined",
        ),
        (
            "UNCHANGED (x + 0)",
            "The action formula A appearing in a WF_v(A) or SF_v(A) operator does not specify the primed value of the variable x",
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC, Integers\nVARIABLE x\nInit == x = 0 /\\ ENABLED ({action})\nNext == UNCHANGED x\n====\n"
        );
        let simulated = "Init fails before the first state";
        check_init_modes(&tla, cfg, InitResult::Error(message), None, simulated);
    }
}

/// Comparing tuple elements one at a time would print a a b b and stop
/// before the assertion when the register reads differ
#[test]
fn init_unchanged_evaluates_the_whole_tuple_in_each_state() {
    let cfg = "INIT Init\nNEXT Next\n";
    let decline = "unsupported feature: UNCHANGED outside Next";
    for (body, want) in [
        (
            r#"Init == UNCHANGED <<PrintT("a"), PrintT("b")>> /\ x = 0"#,
            InitResult::Pass(&[r#""a""#, r#""b""#, r#""a""#, r#""b""#]),
        ),
        (
            r#"ASSUME TLCSet(1, 0)
Init == UNCHANGED <<TLCSet(1, TLCGet(1) + 1) /\ TLCGet(1) = 1, Assert(FALSE, "boom")>> /\ x = 0"#,
            InitResult::WorkerError(
                "The first argument of Assert evaluated to FALSE; the second argument was:\n\"boom\"",
            ),
        ),
    ] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS TLC, Integers\nVARIABLE x\n{body}\nNext == UNCHANGED x\n====\n"
        );
        check_init_modes(&tla, cfg, want, decline, INTERPRETED_WALK);
    }
}

#[derive(Clone, Copy)]
enum InitResult {
    Pass(&'static [&'static str]),
    ViolatesAt(&'static str, u64),
    Empty,
    Error(&'static str),
    /// Inv checks that the argument incremented register 1 exactly once
    WorkerRegister,
    /// The same register assumption precedes an assertion in Init
    WorkerError(&'static str),
}

fn check_init_control(tla: &str, want: InitResult, decline: &'static str) {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    check_init_modes(tla, cfg, want, decline, INTERPRETED_WALK);
}

/// Checks `want` on every engine and search. A compiled engine stops with `decline`, or with
/// `simulation_decline` under `--simulate`, where it is given, and otherwise answers too
fn check_init_modes(
    tla: &str,
    cfg: &str,
    want: InitResult,
    decline: impl Into<Option<&'static str>>,
    simulation_decline: impl Into<Option<&'static str>>,
) {
    use InitResult::{Empty, Error, Pass, ViolatesAt, WorkerError, WorkerRegister};

    let (decline, simulation_decline) = (decline.into(), simulation_decline.into());
    let dir = tempfile::tempdir().unwrap();
    let simulation = [
        "--simulate",
        "--num-traces",
        "1",
        "--depth",
        "3",
        "--seed",
        "1",
    ];
    let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
    for args in [&[][..], &["--threads", "4"], &["--dfid", "3"], &simulation] {
        let extra = args.iter().map(|s| s.to_string()).collect::<Vec<_>>();
        for b in EVERY_BACKEND.into_iter().chain(["auto"]) {
            let (code, v) = crate::support::check(&spec, &conf, b, &extra);
            let at = format!("{tla} {b} {args:?}");
            if matches!(want, WorkerRegister | WorkerError(_)) && args == ["--dfid", "3"] {
                // TLC evaluates the assumption before starting its DFID worker
                assert_eq!(code, Some(10), "{at}: {v}");
                assert_eq!(v["result"], "error", "{at}: {v}");
                assert_eq!(v["error"]["kind"], "assumption", "{at}: {v}");
                assert_eq!(v["prints"], json!([]), "{at}: {v}");
                for field in ["stats", "stopped_bfs", "compiled_bfs", "trace", "violation"] {
                    assert!(v[field].is_null(), "{at}: {v}");
                }
                continue;
            }
            let why = if args == simulation {
                simulation_decline
            } else {
                decline
            };
            if let Some(why) = why
                && forced(b)
            {
                audit::assert_declined(&at, code, &v, Stop::Generation(why));
                assert_eq!(v["error"]["message"], why, "{at}: {v}");
                continue;
            }
            let prints: &[&str] = match want {
                Pass(lines) => lines,
                WorkerRegister => &[],
                Empty => {
                    if args == simulation {
                        // TLC exits 255 with no behavior. WarpSpec stops
                        // without giving a simulation verdict
                        let why = "no initial state satisfies Init and the CONSTRAINT, so --simulate has no behavior to walk";
                        let stop = if b == "interp" {
                            Stop::Runner(why)
                        } else {
                            Stop::Generation(why)
                        };
                        audit::assert_declined(&at, code, &v, stop);
                    } else {
                        audit::assert_answer(&at, code, &v, &audit::Answer::passed((0, 0, 0)));
                    }
                    continue;
                }
                Error(message) | WorkerError(message) => {
                    assert!(
                        v["error"]["message"]
                            .as_str()
                            .is_some_and(|m| m.starts_with(message)),
                        "{at}: {v}"
                    );
                    if args == simulation {
                        assert_eq!(code, Some(255), "{at}: {v}");
                        assert_eq!(v["result"], "error", "{at}: {v}");
                        assert_eq!(v["error"]["kind"], "init_evaluation", "{at}: {v}");
                        assert_eq!(v["simulation"]["states_generated"], 0, "{at}: {v}");
                        assert_eq!(v["prints"], json!([]), "{at}: {v}");
                        assert!(
                            v["trace"].is_null() && v["violation"].is_null(),
                            "{at}: {v}"
                        );
                    } else {
                        audit::assert_answer(
                            &at,
                            code,
                            &v,
                            &audit::Answer::error(75, "init_evaluation", (0, 0, 0), &[]),
                        );
                    }
                    continue;
                }
                ViolatesAt(x, initial) => {
                    let trace = [json!({"x": x})];
                    audit::assert_answer(
                        &at,
                        code,
                        &v,
                        &audit::Answer::violated_initially("Inv", &trace),
                    );
                    if args == simulation {
                        assert_eq!(v["simulation"]["states_generated"], initial, "{at}: {v}");
                    }
                    continue;
                }
            };
            if args == simulation {
                assert_eq!(code, Some(0), "{at}: {v}");
                assert_eq!(v["result"], "ok", "{at}: {v}");
                assert_eq!(v["prints"], json!(prints), "{at}: {v}");
                assert_eq!(v["simulation"]["states_generated"], 4, "{at}: {v}");
                assert_eq!(v["simulation"]["traces_completed"], 1, "{at}: {v}");
                assert!(
                    v["trace"].is_null() && v["violation"].is_null(),
                    "{at}: {v}"
                );
            } else {
                audit::assert_answer(
                    &at,
                    code,
                    &v,
                    &audit::Answer::passed((1, 2, 1)).printing(prints),
                );
            }
        }
    }
}

/// TLC answers `TLCGet("action")` before its checker exists with its record for an unknown
/// action, so a cfg `<-` to a definition reading it is no error (exit 0, 1 distinct, 2
/// generated) and an ASSUME sees that record
#[test]
fn tlcget_action_at_startup_is_the_unnamed_action() {
    let tla = "---- MODULE M ----\nEXTENDS TLC\nVARIABLE x\nCONSTANT C\nR == TLCGet(\"action\")\nASSUME TLCGet(\"action\") = [name |-> \"UnnamedAction\", location |-> [beginLine |-> 0, beginColumn |-> 0, endLine |-> 0, endColumn |-> 0, module |-> \"--TLA+ BUILTINS--\"]]\nInit == x = 0\nNext == x' = x\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCONSTANT C <- R\n";
    let printed = r#"---- MODULE M ----
EXTENDS TLC
VARIABLE x
Prior == <<"location", "beginColumn", "endColumn">>
ASSUME PrintT(ToString(TLCGet("action"))) /\ PrintT(TLCGet("action"))
Init == x = 1
Next == x' = x
===="#;
    for b in BACKENDS {
        for (at, r) in check_modes(tla, cfg, &[], b) {
            assert_ok(r, 1, 2, &at);
        }
        let (code, v) = check(printed, "INIT Init\nNEXT Next\n", None, b);
        assert_eq!(code, Some(0), "{b}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{b}: {v}");
        assert_eq!(
            v["prints"],
            serde_json::json!([
                r#""[name |-> \"UnnamedAction\", location |-> [beginLine |-> 0, beginColumn |-> 0, endLine |-> 0, endColumn |-> 0, module |-> \"--TLA+ BUILTINS--\"]]""#,
                "[ location |->",
                "      [ beginColumn |-> 0,",
                "        endColumn |-> 0,",
                "        beginLine |-> 0,",
                "        endLine |-> 0,",
                "        module |-> \"--TLA+ BUILTINS--\" ],",
                "  name |-> \"UnnamedAction\" ]",
            ]),
            "{b}: {v}"
        );
    }
}

/// TLC reads the SPECIFICATION after its INVARIANTs and before its PROPERTYs and tableau:
/// one that is a value, written or through `Spec <- B`, and one with no initial predicate
/// stop the check before a tautological PROPERTY would (exit 151); building the tableau, it
/// turns the SPECIFICATION's temporal conjuncts into its formula before the PROPERTYs, and
/// stops on an error in either, such as an `Assert` a disjunction keeps (exit 255)
#[test]
fn the_specification_is_read_in_tlc_order() {
    let head = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nCONSTANT B\nInit == x = 0\nNext == x' = x\nP == TRUE \\/ <>(x = 1)\n";
    for (defs, cfg) in [
        (
            "Spec == TRUE\n",
            "SPECIFICATION Spec\nPROPERTY P\nCONSTANT B = 1\n",
        ),
        (
            "Spec == Init /\\ [][Next]_x\n",
            "SPECIFICATION Spec\nCONSTANT Spec <- B\nCONSTANT B = TRUE\n",
        ),
        (
            "Spec == []<>(x = 0)\n",
            "SPECIFICATION Spec\nPROPERTY P\nCONSTANT B = 1\n",
        ),
    ] {
        let tla = format!("{head}{defs}====\n");
        for b in BACKENDS {
            let (code, v) = check(&tla, cfg, None, b);
            assert_eq!(code, Some(151), "{defs} on {b}: {v}");
            assert_eq!(v["error"]["kind"], "config", "{defs} on {b}: {v}");
        }
    }
    for (defs, cfg) in [
        (
            "Spec == Init /\\ [][Next]_x /\\ <>(1 \\div 0 = 0)\n",
            "SPECIFICATION Spec\nPROPERTY P\nCONSTANT B = 1\n",
        ),
        (
            "Q == TRUE \\/ <>(Assert(FALSE, \"boom\"))\n",
            "INIT Init\nNEXT Next\nPROPERTY Q\nCONSTANT B = 1\n",
        ),
    ] {
        let tla = format!("{head}{defs}====\n");
        for b in BACKENDS {
            let (code, v) = check(&tla, cfg, None, b);
            assert_eq!(code, Some(255), "{defs} on {b}: {v}");
        }
    }
}

/// A module whose named instance of Helper reads Helper's `K` through a body of its own
const NAMED_K: &str = "---- MODULE M ----\nEXTENDS Helper, Naturals\nI == INSTANCE Helper\nVARIABLE x\nTwo == 2\nThree == 3\nInit == x = 0\nNext == x' = I!K\nInv == x # 3\n====\n";

/// TLC: an unscoped override sits on the root's declaration of `K`, while a scoped one
/// replaces the body Helper wrote, which `I!K` reads, so `x` becomes 3 and `Inv` fails on
/// the second state (exit 12), whichever form each override takes
#[test]
fn an_unscoped_override_leaves_a_named_instance_its_scoped_body() {
    let helper = "---- MODULE Helper ----\nK == 1\n====\n";
    for subs in [
        "CONSTANT K <- Two\nCONSTANT K <-[Helper] Three\n",
        "CONSTANT K = 2\nCONSTANT K <-[Helper] Three\n",
        "CONSTANT K = 2\nCONSTANT K = [Helper] 3\n",
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{subs}");
        for b in BACKENDS {
            for (at, (code, v)) in check_modes(NAMED_K, &cfg, &[("Helper", helper)], b) {
                assert_eq!(code, Some(12), "{subs} on {at}: {v}");
                assert_eq!(v["violation"]["property"], "Inv", "{subs} on {at}: {v}");
                assert_eq!(xs(&v), [0, 3], "{subs} on {at}: {v}");
            }
        }
    }
}

/// TLC: Mid's bare `INSTANCE Base` shares Base's body of `K`, and TLC applies scoped
/// overrides module by module, Base before Mid, which reads it, so `K <-[Mid] B` wins over
/// `K <-[Base] A` in either cfg order; `x` becomes 2 and `Inv` fails on the second state
/// (exit 12)
#[test]
fn scoped_overrides_of_one_body_follow_module_order() {
    let base = "---- MODULE Base ----\nK == 0\n====\n";
    let mid = "---- MODULE Mid ----\nINSTANCE Base\n====\n";
    let tla = "---- MODULE M ----\nEXTENDS Base, Naturals\nI == INSTANCE Mid\nVARIABLE x\nA == 1\nB == 2\nInit == x = 0\nNext == x' = I!K\nInv == x # 2\n====\n";
    for subs in [
        "CONSTANT K <-[Base] A\nCONSTANT K <-[Mid] B\n",
        "CONSTANT K <-[Mid] B\nCONSTANT K <-[Base] A\n",
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{subs}");
        for b in BACKENDS {
            for (at, (code, v)) in check_modes(tla, &cfg, &[("Base", base), ("Mid", mid)], b) {
                assert_eq!(code, Some(12), "{subs} on {at}: {v}");
                assert_eq!(v["violation"]["property"], "Inv", "{subs} on {at}: {v}");
                assert_eq!(xs(&v), [0, 2], "{subs} on {at}: {v}");
            }
        }
    }
}

/// TLC keeps the cfg's overrides in tables keyed by module and name, so a repeated scoped
/// entry replaces the one before it before any is checked: `Next <-[M] Missing` is gone and
/// the check passes (exit 0, 1 distinct, 2 generated)
#[test]
fn a_repeated_scoped_entry_keeps_the_last() {
    let tla = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nA == x' = 1\nInv == x = 0\n====\n";
    let cfg =
        "INIT Init\nNEXT Next\nCONSTANT Next <-[M] Missing\nCONSTANT Next <-[M] A\nINVARIANT Inv\n";
    for b in BACKENDS {
        for (at, r) in check_modes(tla, cfg, &[], b) {
            assert_ok(r, 1, 2, &at);
        }
    }
}

/// TLC reads the PROPERTYs before it looks for a next-state relation, so a SPECIFICATION
/// with none stops on the PROPERTY's `\A` over no values first (exit 77)
#[test]
fn an_empty_property_domain_comes_before_a_missing_next() {
    let tla = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nSpec == Init /\\ TRUE\nP == \\A i \\in {} : <>(x = i)\n====\n";
    for b in BACKENDS {
        let (code, v) = check(tla, "SPECIFICATION Spec\nPROPERTY P\n", None, b);
        assert_eq!(code, Some(77), "{b}: {v}");
        assert_eq!(v["trace"], Value::Null, "{b}: {v}");
    }
}

/// TLC compares two records' fields in the order it interned their names, here `zFirst`
/// before `aSecond`: where `zFirst` differs first it never compares `TRUE` with `0` and the
/// check passes (exit 0, 1 distinct, 2 generated); where `zFirst` holds `TRUE` it stops
/// there, in an ASSUME (exit 10) and in an invariant (exit 75)
#[test]
fn record_membership_compares_fields_in_tlc_order() {
    let head = "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\n";
    let set = "{[zFirst |-> 0, aSecond |-> 0]}";
    let differs = "[zFirst |-> 1, aSecond |-> TRUE]";
    let stops = "[zFirst |-> TRUE, aSecond |-> 1]";
    let assume = |r: &str| {
        format!("{head}Init == x = 0\nNext == UNCHANGED x\nASSUME {r} \\notin {set}\n====\n")
    };
    let inv = |r: &str| {
        format!("{head}Init == x = {r}\nNext == UNCHANGED x\nInv == x \\notin {set}\n====\n")
    };
    let plain = "INIT Init\nNEXT Next\n";
    let checked = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    audit::assert_verdict_declined(
        "record comparison",
        &inv(differs),
        checked,
        Stop::Receiver("check equality of"),
        audit::Answer::passed((1, 2, 1)),
    );
    for b in EVERY_BACKEND {
        for (at, r) in check_modes(&assume(differs), plain, &[], b) {
            assert_ok(r, 1, 2, &format!("ASSUME {at}"));
        }
        for (at, (code, v)) in check_modes(&assume(stops), plain, &[], b) {
            assert_eq!(code, Some(10), "ASSUME {at}: {v}");
            assert_eq!(v["trace"], Value::Null, "ASSUME {at}: {v}");
        }
        for (at, (code, v)) in check_modes(&inv(stops), checked, &[], b) {
            assert_eq!(code, Some(75), "invariant {at}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "invariant {at}: {v}");
            assert_eq!(
                v["trace"].as_array().map(Vec::len),
                Some(1),
                "invariant {at}: {v}"
            );
        }
    }
}

/// TLC holds a set enumeration it cannot sort as the spec wrote it and tests membership by
/// comparing with each member in that order: `<<0, 0>>` is found before `<<TRUE, 0>>` stops
/// it (exit 0, 1 distinct, 2 generated) but not after (exit 75); a liveness `\A` binding
/// `S` to `{1, "a"}` finds `1` first (exit 0, 2 distinct, 3 generated) while `{"a", 1}`
/// stops it building the tableau (exit 255)
#[test]
fn membership_in_an_unsorted_enumeration_follows_its_order() {
    let inv = |set: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == <<x, 0>> \\in {set}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let live = |set: &str| {
        format!(
            "---- MODULE M ----\nVARIABLE x\nSpec == x = FALSE /\\ [][x' = ~x]_x\nLive == \\A S \\in {{{set}}} : <>(1 \\in S)\n====\n"
        )
    };
    let live_cfg = "SPECIFICATION Spec\nPROPERTY Live\n";
    for b in BACKENDS {
        for (at, r) in check_modes(&inv("{<<0, 0>>, <<TRUE, 0>>}"), cfg, &[], b) {
            assert_ok(r, 1, 2, &at);
        }
        for (at, (code, v)) in check_modes(&inv("{<<TRUE, 0>>, <<0, 0>>}"), cfg, &[], b) {
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
            assert_eq!(xs(&v), [0], "{at}: {v}");
        }
        assert_ok(check(&live("{1, \"a\"}"), live_cfg, None, b), 2, 3, b);
        let (code, v) = check(&live("{\"a\", 1}"), live_cfg, None, b);
        assert_eq!(code, Some(255), "{b}: {v}");
    }
}

/// TLC: `Val = [Mid]1` gives the value to the body Mid reads through EXTENDS, the one Base
/// wrote and the root shares, so `x` starts at 1 and `Inv` fails on the first state (exit 12)
#[test]
fn a_scoped_value_reaches_the_body_its_module_extends() {
    let base = "---- MODULE Base ----\nVal == 0\n====\n";
    let mid = "---- MODULE Mid ----\nEXTENDS Base\n====\n";
    let tla = "---- MODULE M ----\nEXTENDS Mid\nVARIABLE x\nInit == x = Val\nNext == UNCHANGED x\nInv == x = 0\n====\n";
    let cfg = "CONSTANT Val = [Mid]1\nINIT Init\nNEXT Next\nINVARIANT Inv\n";
    for b in BACKENDS {
        for (at, (code, v)) in check_modes(tla, cfg, &[("Base", base), ("Mid", mid)], b) {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(xs(&v), [1], "{at}: {v}");
        }
    }
}

/// TLC: a bare `INSTANCE Sequences` in `B` shares both declaration and body with the root's
/// `EXTENDS Sequences`: `Len <-[B] R` alone overrides both the root's `Len` and `I!Foo`,
/// while adding unscoped `Len <- T` makes both `Len` and `I!Foo` read `T` and only `I!Len`
/// read `R`; with `LOCAL INSTANCE Sequences`, `B`'s declaration is separate so `I!Foo` reads `R`
#[test]
fn scoped_standard_override_through_bare_instance_matches_tlc() {
    let bare_b = "---- MODULE B ----\nINSTANCE Sequences\nFoo(a) == Len(<<a>>)\n====\n";
    let local_b = "---- MODULE B ----\nLOCAL INSTANCE Sequences\nFoo(a) == Len(<<a>>)\n====\n";
    let head = "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nI == INSTANCE B\nR(s) == 7\nT(s) == 8\n";
    let single_fail = format!("{head}Inv == Len(<<x>>) = 1 /\\ I!Foo(x) = 7\n====\n");
    let single_pass = format!("{head}Inv == Len(<<x>>) = 7 /\\ I!Foo(x) = 7\n====\n");
    let dual_fail =
        format!("{head}Inv == Len(<<x>>) = 8 /\\ I!Foo(x) = 7 /\\ I!Len(<<x>>) = 7\n====\n");
    let dual_pass =
        format!("{head}Inv == Len(<<x>>) = 8 /\\ I!Foo(x) = 8 /\\ I!Len(<<x>>) = 7\n====\n");
    let local_dual_pass = format!("{head}Inv == Len(<<x>>) = 8 /\\ I!Foo(x) = 7\n====\n");
    let single_cfg =
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT Len <-[B] R\nINVARIANT Inv\n";
    let dual_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT Len <-[B] R\nCONSTANT Len <- T\nINVARIANT Inv\n";
    for b in BACKENDS {
        for (at, (code, v)) in check_modes(&single_fail, single_cfg, &[("B", bare_b)], b) {
            assert_eq!(code, Some(12), "single_fail {at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "single_fail {at}: {v}");
            assert_eq!(xs(&v), [0], "single_fail {at}: {v}");
        }
        for (at, r) in check_modes(&single_pass, single_cfg, &[("B", bare_b)], b) {
            assert_ok(r, 1, 2, &format!("single_pass {at}"));
        }
        for (at, (code, v)) in check_modes(&dual_fail, dual_cfg, &[("B", bare_b)], b) {
            assert_eq!(code, Some(12), "dual_fail {at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "dual_fail {at}: {v}");
            assert_eq!(xs(&v), [0], "dual_fail {at}: {v}");
        }
        for (at, r) in check_modes(&dual_pass, dual_cfg, &[("B", bare_b)], b) {
            assert_ok(r, 1, 2, &format!("dual_pass {at}"));
        }
        for (at, r) in check_modes(&local_dual_pass, dual_cfg, &[("B", local_b)], b) {
            assert_ok(r, 1, 2, &format!("local_dual_pass {at}"));
        }
    }
}

/// TLC evaluates `a \in {e1, e2}` left to right once per operand, and evaluates quantifier
/// domains once: `TLCSet` increments register 0 once (so `= 2` fails ASSUME with exit 10 and
/// `= 1` passes with 1 distinct / 2 generated), and prints appear once in TLC's order
#[test]
fn membership_in_unsorted_set_evaluates_effects_once_in_order() {
    let head = "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x = 0\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n";
    let reg_false = format!(
        "{head}ASSUME TLCSet(0, 0) /\\ (1 \\in {{1, TLCSet(0, TLCGet(0) + 1)}}) /\\ TLCGet(0) = 2\n====\n"
    );
    let reg_true = format!(
        "{head}ASSUME TLCSet(0, 0) /\\ (1 \\in {{1, TLCSet(0, TLCGet(0) + 1)}}) /\\ TLCGet(0) = 1\n====\n"
    );
    let print_order =
        format!("{head}ASSUME Print(\"LEFT\", 1) \\in {{1, PrintT(\"RIGHT\")}}\n====\n");
    let quant_print =
        format!("{head}ASSUME \\A s \\in {{{{1, PrintT(\"INNER\")}}}} : 1 \\in s\n====\n");
    assert_stops(&reg_false, cfg, &[], 10);
    for b in BACKENDS {
        for (at, r) in check_modes(&reg_true, cfg, &[], b) {
            assert_ok(r, 1, 2, &format!("reg_true {at}"));
        }
        for (at, (code, v)) in check_modes(&print_order, cfg, &[], b) {
            assert_eq!(code, Some(0), "print_order {at}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "print_order {at}: {v}");
            assert_eq!(
                v["prints"],
                serde_json::json!(["\"LEFT\"  1", "\"RIGHT\""]),
                "print_order {at}: {v}"
            );
        }
        for (at, (code, v)) in check_modes(&quant_print, cfg, &[], b) {
            assert_eq!(code, Some(0), "quant_print {at}: {v}");
            assert_eq!(counts(&v), (1, 2, 1), "quant_print {at}: {v}");
            assert_eq!(
                v["prints"],
                serde_json::json!(["\"INNER\""]),
                "quant_print {at}: {v}"
            );
        }
    }
}

/// TLC checks `p \subseteq q` only for elements `p` actually holds: when `p = {}, q = {TRUE}`
/// transitions to `p = {1}, q = {}`, `1` is never compared with `TRUE` (exit 0, 2 distinct /
/// 4 generated), whereas reaching `p = {1}, q = {TRUE}` stops with exit 75
#[test]
fn runtime_subset_guards_membership_errors_on_absent_elements() {
    let ok_tla = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES p, q\nInit == p = {} /\\ q = {TRUE}\nNext == (p = {} /\\ p' = {1} /\\ q' = {}) \\/ UNCHANGED <<p, q>>\nInv == (p \\subseteq q) = (p = {})\n====\n";
    let err_tla = "---- MODULE M ----\nEXTENDS Naturals\nVARIABLES p, q\nInit == p = {} /\\ q = {TRUE}\nNext == (p = {} /\\ p' = {1} /\\ q' = {TRUE}) \\/ UNCHANGED <<p, q>>\nInv == (p \\subseteq q) = (p = {})\n====\n";
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n";
    for b in BACKENDS {
        for (at, r) in check_modes(ok_tla, cfg, &[], b) {
            assert_ok(r, 2, 4, &format!("ok {at}"));
        }
        for (at, (code, v)) in check_modes(err_tla, cfg, &[], b) {
            assert_eq!(code, Some(76), "err {at}: {v}");
            assert_eq!(v["error"]["invariant"], "Inv", "err {at}: {v}");
            assert_eq!(
                v["trace"].as_array().map(Vec::len),
                Some(2),
                "err {at}: {v}"
            );
        }
    }
}

/// TLC stores `Other <- K` as `K`'s definition in `defns` (unless `K` holds a cfg value or is
/// a built-in), so `INVARIANT Other` evaluates on initial states (exit 75 with 1/1 for `1 + 0`,
/// exit 12 for `FALSE` or `1 = 2`), while direct `INVARIANT K`, `Other <- FALSE`, and
/// `K = 1` + `Other <- K` fail at startup (exit 151)
#[test]
fn substituted_invariant_definition_evaluates_on_states() {
    let head = "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nOther == x = 0\n";
    let num_tla = format!("{head}K == 1 + 0\n====\n");
    let false_tla = format!("{head}K == FALSE\n====\n");
    let comp_false_tla = format!("{head}K == 1 = 2\n====\n");
    let subst_cfg =
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT Other <- K\nINVARIANT Other\n";
    let direct_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT K\n";
    let builtin_cfg =
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT Other <- FALSE\nINVARIANT Other\n";
    let valued_cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT K = 1\nCONSTANT Other <- K\nINVARIANT Other\n";
    check_non_boolean_invariant(&num_tla, subst_cfg, &[], "Other");
    for b in EVERY_BACKEND {
        for (label, tla) in [
            ("false_subst", &false_tla),
            ("comp_false_subst", &comp_false_tla),
        ] {
            for (at, (code, v)) in check_modes(tla, subst_cfg, &[], b) {
                assert_eq!(code, Some(12), "{label} {at}: {v}");
                assert_eq!(v["violation"]["property"], "Other", "{label} {at}: {v}");
                assert_eq!(xs(&v), [0], "{label} {at}: {v}");
            }
        }
    }
    assert_stops(&num_tla, direct_cfg, &[], 151);
    assert_stops(&num_tla, builtin_cfg, &[], 151);
    assert_stops(&num_tla, valued_cfg, &[], 151);
}

/// TLC builds its liveness tableau, and so evaluates the SPECIFICATION's temporal conjuncts,
/// only where some PROPERTY has a conjunct it checks there (`Spec.livenessIsTrue`): with no
/// PROPERTY, an INVARIANT, a `[][A]_v` PROPERTY, a state predicate or `[]P` of one, the
/// failing `<>(1 \div 0 = 0)` is never evaluated and the safety check passes (exit 0, 2
/// distinct, 3 generated), while a temporal PROPERTY makes TLC stop on it building the
/// tableau (exit 255). Each confirmed with TLC 2026.11.28. Under `--skip-liveness` (compact
/// and spill) only safety is checked (exit 0, 2 distinct, 3 generated)
#[test]
fn a_specification_temporal_conjunct_is_evaluated_only_with_a_tableau() {
    let tla = "---- MODULE M ----\nEXTENDS Naturals, Sequences, FiniteSets, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1\nSpec == Init /\\ [][Next]_x /\\ <> (1 \\div 0 = 0)\nInv == x \\in {0, 1}\nP1 == <> (x = 1)\nP2 == [][x' >= x]_x\nP3 == x = 0\nP4 == [](x \\in {0, 1})\n====\n";
    let head = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n";
    for (what, extra) in [
        ("spec_only", ""),
        ("invariant", "INVARIANT Inv\n"),
        ("action_property", "PROPERTY P2\n"),
        ("state_property", "PROPERTY P3\n"),
        ("boxed_state_property", "PROPERTY P4\n"),
    ] {
        assert_verdict(what, tla, &format!("{head}{extra}"), &[], Verdict::Ok(2, 3));
    }
    assert_verdicts(
        "temporal_property",
        tla,
        &format!("{head}PROPERTY P1\n"),
        &[],
        Verdict::Error(255),
        Verdict::Ok(2, 3),
    );
}

/// TLC computes a definition without parameters once at startup unless it reads the checker's
/// state, as `TLCGet` does: then at each use. A declared constant named `Trace`, without
/// TLCExt, is the cfg's value and no such operator. TLC 2026.11.28 prints once for the
/// constant and once per distinct state for `TLCGet`. The constant prints once at startup, so
/// every storage mode checks it, while the compiled searches fix no order for the level's reads
/// and decline the `TLCGet` model
#[test]
fn a_constant_named_like_a_state_reading_operator_stays_constant() {
    let head = "---- MODULE M ----\nEXTENDS Integers, TLC\nVARIABLES x\n";
    let tail = "Init == x \\in 0..2\nNext == UNCHANGED x\nInv == D\n====\n";
    let constant = format!("{head}CONSTANT Trace\nD == PrintT(<<\"D\", Trace>>)\n{tail}");
    let level = format!("{head}D == PrintT(<<\"D\", TLCGet(\"level\")>>)\n{tail}");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for b in EVERY_BACKEND {
        for (at, (code, v)) in check_modes(&constant, &format!("CONSTANT Trace = 5\n{cfg}"), &[], b)
        {
            assert_eq!(code, Some(0), "constant {at}: {v}");
            assert_eq!(counts(&v), (3, 6, 1), "constant {at}: {v}");
            assert_eq!(
                v["prints"],
                serde_json::json!(["<<\"D\", 5>>"]),
                "constant {at}: {v}"
            );
        }
        for (at, (code, v)) in check_modes(&level, cfg, &[], b) {
            let at = format!("level {at}");
            if forced(b) {
                audit::assert_declined(
                    &at,
                    code,
                    &v,
                    Stop::Generation(r#"unsupported effect: the named TLC register "level""#),
                );
                continue;
            }
            Answer::new(0, (3, 6, 1))
                .prints(&["<<\"D\", 1>>", "<<\"D\", 1>>", "<<\"D\", 1>>"])
                .assert(&at, code, &v);
        }
    }
}
