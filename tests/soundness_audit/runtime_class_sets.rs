//! A filter over a set whose built or lazy TLC form only the run decides, such as the one a
//! state variable holds: `Tool.java`'s `OPCODE_sso` builds `{x \in s : P}` where `s` is
//! `Reducible` and keeps a lazy `SetPredValue` where it is not, and `OPCODE_cup` merges a
//! union where an operand is `Reducible` and keeps an unbuilt `SetCupValue`, operand order and
//! repeats included, where neither is. Both forms hold the same value, so assigning such a
//! union, or the one an `IF` on a cfg constant picks, gives TLC's answer. A predicate that fails
//! or prints, or a walk of the new set later in the same step, sees which form TLC holds, so
//! the compiled check refuses it, while the default check's tier 0 walks the value TLC holds
//! and gives TLC's answer where it can

use serde_json::json;

use std::process::Command;

use crate::harness::{AUTO_COLD, cache_dir, counts, gen_cmd, json, run, stdout};
use crate::support::{
    BACKENDS, Tlc, Verdict, arg, assert_report, assert_verdict, assert_verdict_past,
    assert_verdict_printing, assert_verdicts, check, modes, write_spec,
};

/// Module `M` with constant `Prune`, the variables `vars` and the definitions `defs`
fn module(extends: &str, vars: &str, defs: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS {extends}\nCONSTANT Prune\nVARIABLES {vars}\n{defs}\n====\n"
    )
}

/// The cfg giving `Prune` the value `prune`, checking `TypeOK`, with no deadlock check
fn cfg(prune: bool, extra: &str) -> String {
    format!(
        "INIT Init\nNEXT Next\nCONSTANT Prune = {}\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n{extra}",
        if prune { "TRUE" } else { "FALSE" }
    )
}

/// `seen` and `now`, the definitions `more`, and three steps of `now`, each storing `rhs` in
/// `seen`
fn stepping(rhs: &str, more: &str) -> String {
    module(
        "Naturals, TLC",
        "seen, now",
        &format!(
            "{more}Init == seen = {{}} /\\ now = 0\n\
             Next == /\\ now < 3\n        /\\ now' = now + 1\n        /\\ seen' = {rhs}\n\
             TypeOK == seen \\subseteq 0..10 /\\ now \\in 0..10"
        ),
    )
}

/// As [`stepping`], with a third variable `z` that the conjunct `z_next` sets after `seen'`
fn stepping_z(rhs: &str, z_next: &str) -> String {
    module(
        "Naturals",
        "seen, now, z",
        &format!(
            "Init == seen = {{}} /\\ now = 0 /\\ z = 0\n\
             Next == /\\ now < 3\n        /\\ now' = now + 1\n        /\\ seen' = {rhs}\n        /\\ {z_next}\n\
             TypeOK == seen \\subseteq 0..10 /\\ now \\in 0..10 /\\ z \\in 0..10"
        ),
    )
}

/// `tla` and `cfg` checked on the interpreter, which must give `want`
fn assert_interp(what: &str, tla: &str, cfg: &str, want: Verdict) {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(dir.path(), "M", tla, cfg);
    let (code, v) = check(&tla, &cfg, "interp", &[]);
    let at = format!("{what} on interp: {v}");
    match want {
        Verdict::Ok(distinct, generated) => {
            assert_eq!(code, Some(0), "{at}");
            let (d, g, _) = counts(&v);
            assert_eq!((d, g), (distinct, generated), "{at}");
        }
        Verdict::ErrorTrace(want_code, var, states) => {
            assert_eq!(code, Some(want_code), "{at}");
            let got: Vec<&str> = v["trace"]
                .as_array()
                .expect("trace array")
                .iter()
                .map(|s| s["tla"][var].as_str().expect("tla var"))
                .collect();
            assert_eq!(got, states, "{at}");
        }
        Verdict::Refused => assert_eq!(code, Some(1), "{at}"),
        other => panic!("{at}: no such interpreter verdict here: {other:?}"),
    }
}

/// The issue's spec and its variants, each TLC 2026.11.28's distinct and generated counts,
/// across the JIT, the rustc runner, the cold default check, the interpreter and every
/// storage mode
#[test]
fn a_filter_over_a_state_variable_joins_a_union_as_tlc_does() {
    let issue = stepping(
        "(IF Prune THEN {x \\in seen : x > now} ELSE seen) \\cup {now}",
        "",
    );
    let cases: Vec<(&str, String, String, (u64, u64))> = vec![
        // the cfg constant picks the filter, or the variable itself
        ("PruneOn", issue.clone(), cfg(true, ""), (4, 4)),
        ("PruneOff", issue, cfg(false, ""), (4, 4)),
        (
            "Unbranched",
            stepping("{x \\in seen : x > now} \\cup {now}", ""),
            cfg(true, ""),
            (4, 4),
        ),
        // the state picks the arm, so each successor takes one at run time
        (
            "StateChosen",
            stepping(
                "(IF now > 0 THEN {x \\in seen : x > now} ELSE seen) \\cup {now}",
                "",
            ),
            cfg(true, ""),
            (4, 4),
        ),
        // a definition without parameters names the constant's negation
        (
            "NamedConstant",
            stepping(
                "(IF Keep THEN {x \\in seen : x > now} ELSE seen) \\cup {now}",
                "Keep == ~Prune\n",
            ),
            cfg(true, ""),
            (4, 4),
        ),
        // an intersection and a difference with such a union
        (
            "CapDiff",
            module(
                "Naturals",
                "seen, now, a, b",
                "Init == seen = {} /\\ now = 0 /\\ a = {} /\\ b = {}\n\
                 Next == /\\ now < 3\n        /\\ now' = now + 1\n\
                 /\\ seen' = ({x \\in seen : x > now} \\cup {now}) \\cup {now + 1}\n\
                 /\\ a' = ({x \\in seen : x >= now} \\cup {now}) \\cap (0..2)\n\
                 /\\ b' = ({x \\in seen : x >= now} \\cup {now, 7}) \\ seen\n\
                 TypeOK == seen \\subseteq 0..10 /\\ now \\in 0..10 /\\ a \\subseteq 0..10 /\\ b \\subseteq 0..10",
            ),
            cfg(true, ""),
            (4, 4),
        ),
        // a quantifier over the new set, which enumerates only its value
        (
            "ExistsLater",
            stepping_z(
                "{x \\in seen : x > now} \\cup {now, now + 5}",
                "\\E y \\in seen' : z' = y",
            ),
            cfg(true, ""),
            (10, 21),
        ),
        // a VIEW that leaves the variable unfingerprinted, and one that fingerprints it
        (
            "ViewOmits",
            stepping("{x \\in seen : x > now} \\cup {now}", "V == now\n"),
            cfg(true, "VIEW V\n"),
            (4, 4),
        ),
        (
            "ViewHolds",
            stepping(
                "{x \\in seen : x > now} \\cup {now}",
                "V == <<seen, now>>\n",
            ),
            cfg(true, "VIEW V\n"),
            (4, 4),
        ),
        // more steps, two members added at once and a second variable's fork
        (
            "Wider",
            module(
                "Naturals",
                "seen, now, z",
                "Init == seen = {} /\\ now = 0 /\\ z = 0\n\
                 Next == /\\ now < 6\n        /\\ now' = now + 1\n\
                 /\\ seen' = (IF Prune THEN {x \\in seen : x > now - 3} ELSE seen) \\cup {now, now + 2}\n\
                 /\\ z' \\in 0..2\n\
                 TypeOK == seen \\subseteq 0..10 /\\ now \\in 0..10 /\\ z \\in 0..10",
            ),
            cfg(true, ""),
            (19, 49),
        ),
        // each successor forks on the step and on the arm the state picks
        (
            "Forked",
            module(
                "Naturals",
                "seen, now",
                "Init == seen = {} /\\ now = 0\n\
                 Next == /\\ now < 6\n        /\\ \\E d \\in {1, 2} : now' = now + d\n\
                 /\\ seen' = (IF now > 1 THEN {x \\in seen : x > now - 2} ELSE seen) \\cup {now}\n\
                 TypeOK == seen \\subseteq 0..10 /\\ now \\in 0..10",
            ),
            cfg(true, ""),
            (21, 31),
        ),
    ];
    for (name, tla, cfg, (distinct, generated)) in cases {
        let want = Verdict::Ok(distinct, generated);
        if cfg.contains("VIEW") {
            // `--compact` and `--spill` refuse a VIEW whatever the spec
            assert_verdicts(name, &tla, &cfg, &[], want, Verdict::Refused);
        } else {
            assert_verdict(name, &tla, &cfg, &[], want);
        }
        assert_interp(name, &tla, &cfg, want);
    }
}

/// TLC 2026.11.28's counterexample through such a union, the same on every backend and
/// storage mode
#[test]
fn a_union_with_a_filter_over_a_state_variable_keeps_tlcs_trace() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = module(
        "Naturals, FiniteSets",
        "seen, now",
        "Init == seen = {} /\\ now = 0\n\
         Next == /\\ now < 6\n        /\\ \\E d \\in {1, 2} : now' = now + d\n\
         /\\ seen' = (IF Prune THEN {x \\in seen : x > now - 3} ELSE seen) \\cup {now}\n\
         TypeOK == seen \\subseteq 0..10 /\\ now \\in 0..10\n\
         Inv == Cardinality(seen) < 3 \\/ 0 \\in seen",
    );
    let (tla, cfg) = write_spec(
        dir.path(),
        "M",
        &tla,
        "INIT Init\nNEXT Next\nCONSTANT Prune = TRUE\nINVARIANT TypeOK\nINVARIANT Inv\n",
    );
    let trace = [
        json!({"now": 0, "seen": []}),
        json!({"now": 1, "seen": [0]}),
        json!({"now": 2, "seen": [0, 1]}),
        json!({"now": 3, "seen": [0, 1, 2]}),
        json!({"now": 4, "seen": [1, 2, 3]}),
    ];
    let want = Tlc::Violated("Inv", &trace);
    let (code, v) = check(&tla, &cfg, "interp", &[]);
    assert_report("TraceCup on interp", code, v, &want);
    for backend in BACKENDS {
        for (i, mode) in modes(dir.path(), "M").iter().enumerate() {
            let (code, v) = check(&tla, &cfg, backend, mode);
            assert_report(&format!("TraceCup mode {i} {backend}"), code, v, &want);
        }
    }
}

/// Where TLC's answer depends on which form it holds the set in, the compiled check refuses
/// with exit 1, and the default check's tier 0 gives TLC 2026.11.28's counts where it walks
/// the value TLC holds
#[test]
fn a_filter_whose_form_decides_the_answer_is_refused() {
    let lazy_base = |pred: &str| {
        module(
            "Naturals, TLC",
            "seen, t, n",
            &format!(
                "Init == seen = {{<<0, 0>>}} \\cup ({{1}} \\X {{2}}) /\\ t = {{}} /\\ n = 0\n\
                 Next == /\\ n < 2\n        /\\ n' = n + 1\n        /\\ seen' = seen\n\
                 /\\ t' = SUBSET {{x \\in seen : {pred}}}\n        /\\ n > 5\n\
                 TypeOK == n \\in 0..10"
            ),
        )
    };
    // a step that prints before it assigns `t'`, so the filter's prints add to one already made
    let printed_first = |rhs: &str| {
        module(
            "Naturals, TLC",
            "seen, t, n",
            &format!(
                "Init == seen = {{<<0, 0>>}} \\cup ({{1}} \\X {{2}}) /\\ t = {{}} /\\ n = 0\n\
                 Next == /\\ PrintT(99)\n        /\\ t' = {rhs}\n        /\\ n > 5\n\
                 /\\ seen' = seen /\\ n' = n\n\
                 TypeOK == n \\in 0..10"
            ),
        )
    };
    // (name, module, cfg, tier 0's verdict, the interpreter's)
    let cases: Vec<(&str, String, String, Verdict, Verdict)> = vec![
        // TLC enumerates the new set built where it merged the union and unbuilt where it
        // did not, which the compiled check cannot tell apart
        (
            "MemberLater",
            stepping_z(
                "{x \\in seen : x > now} \\cup {now, now + 5}",
                "z' \\in seen'",
            ),
            cfg(true, ""),
            Verdict::Ok(10, 21),
            Verdict::Ok(10, 21),
        ),
        // the same in the next step, under a VIEW that leaves the variable unfingerprinted
        (
            "ViewEnumerates",
            stepping_z(
                "{x \\in seen : x > now} \\cup {now, now + 5}",
                "z' \\in seen \\cup {9}",
            )
            .replace("TypeOK ==", "V == <<now, z>>\nTypeOK =="),
            cfg(true, "VIEW V\n"),
            Verdict::Ok(9, 17),
            Verdict::Ok(9, 17),
        ),
        // TLC prints each member a built set's filter tests as it builds it, and a lazy
        // one's only as it lists it
        (
            "Prints",
            stepping("{x \\in seen : PrintT(x) /\\ x > now} \\cup {now}", ""),
            cfg(true, ""),
            Verdict::Ok(4, 4),
            Verdict::Ok(4, 4),
        ),
        // TLC fails on `1` as it builds the filter (exit 255, 3 distinct/3 generated), which
        // tier 0 and the interpreter reproduce while compiled backends refuse
        (
            "Fails",
            stepping("{x \\in seen : 6 \\div (x - 1) > 0} \\cup {now}", ""),
            cfg(true, ""),
            Verdict::ErrorTrace(255, "seen", &["{}", "{0}", "{1}"]),
            Verdict::ErrorTrace(255, "seen", &["{}", "{0}", "{1}"]),
        ),
        // the filter over an unbuilt union stays lazy, so TLC 2026.11.28 never tests its
        // predicate before `n > 5` disables the step: 1 distinct, 1 generated, no print and
        // no error; tier 0 and the interpreter match TLC on the lazy-error case while refusing
        // the PrintT case, and compiled backends refuse both
        (
            "PrintsUnbuilt",
            lazy_base("PrintT(x)"),
            "INIT Init\nNEXT Next\nCONSTANT Prune = TRUE\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n"
                .to_string(),
            Verdict::Refused,
            Verdict::Refused,
        ),
        (
            "FailsUnbuilt",
            lazy_base("6 \\div (x[1] - 1) > 0"),
            "INIT Init\nNEXT Next\nCONSTANT Prune = TRUE\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n"
                .to_string(),
            Verdict::Ok(1, 1),
            Verdict::Ok(1, 1),
        ),
        // TLC 2026.11.28 prints only `99`, 1 distinct and 1 generated: the filter's own
        // `PrintT`, a second use of an operator the step already ran, still refuses
        (
            "PrintedBefore",
            printed_first("{x \\in seen : PrintT(x)} \\cup {<<9, 9>>}"),
            "INIT Init\nNEXT Next\nCONSTANT Prune = TRUE\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n"
                .to_string(),
            Verdict::Refused,
            Verdict::Refused,
        ),
        (
            "PrintedBeforeSubset",
            printed_first("SUBSET {x \\in seen : PrintT(x)}"),
            "INIT Init\nNEXT Next\nCONSTANT Prune = TRUE\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n"
                .to_string(),
            Verdict::Refused,
            Verdict::Refused,
        ),
    ];
    for (name, tla, cfg, tier0, interp) in cases {
        assert_verdict_past(name, &tla, &cfg, &[], Verdict::Refused, tier0);
        assert_interp(name, &tla, &cfg, interp);
    }
}

/// The issue's spec lowers to MSL for Metal, CUDA C++ for NVRTC and the IR the JIT and the
/// direct PTX backend take, with nothing keeping it off the GPU
#[test]
fn a_union_with_a_filter_over_a_state_variable_lowers_for_the_gpu() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let specs = [
        (
            "PruneOn",
            "(IF Prune THEN {x \\in seen : x > now} ELSE seen) \\cup {now}",
            true,
        ),
        (
            "PruneOff",
            "(IF Prune THEN {x \\in seen : x > now} ELSE seen) \\cup {now}",
            false,
        ),
        ("Unbranched", "{x \\in seen : x > now} \\cup {now}", true),
        (
            "StateChosen",
            "(IF now > 0 THEN {x \\in seen : x > now} ELSE seen) \\cup {now}",
            true,
        ),
    ];
    for (name, rhs, prune) in specs {
        let (tla, cfg) = write_spec(dir.path(), "M", &stepping(rhs, ""), &cfg(prune, ""));
        for (flag, ext) in [
            ("--emit-msl", "metal"),
            ("--emit-cuda", "cu"),
            ("--emit-lir", "lir"),
        ] {
            let out_dir = dir.path().join(format!("{name}-{ext}"));
            std::fs::create_dir_all(&out_dir).expect("an output dir");
            let lowered = out_dir.join(format!("model.{ext}"));
            let out = gen_cmd()
                .arg(&tla)
                .arg(&cfg)
                .arg(out_dir.join("model.rs"))
                .arg(flag)
                .arg(&lowered)
                .output()
                .expect("run the generator");
            let at = format!("{name} {flag}");
            assert!(
                out.status.success(),
                "{at}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            assert!(
                std::fs::metadata(&lowered).is_ok_and(|m| m.len() > 0),
                "{at}: no lowered model"
            );
        }
        let v = json(&run(&[
            "check",
            arg(&tla),
            arg(&cfg),
            "--gpu-report",
            "--json",
        ]));
        assert_eq!(v["eligible"], true, "{name}: {v}");
        assert_eq!(v["blockers"], json!([]), "{name}: {v}");
    }
    // the cold default check gives TLC's answer on the same spec, so the lowering above
    // checks the model it does
    let (tla, cfg) = write_spec(
        dir.path(),
        "M",
        &stepping("{x \\in seen : x > now} \\cup {now}", ""),
        &cfg(true, ""),
    );
    let (code, v) = check(&tla, &cfg, AUTO_COLD, &[]);
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(counts(&v).0, 4, "{v}");
}

/// A named constant that folds an `IF` keeps the order TLC stores the arm it picks in: TLC
/// 2026.11.28 intersects the literal `{<<2, 1>>, <<1, 1>>}` with a lazy filter in that order,
/// printing `<<2, 1>>` before `<<1, 1>>`, with 2 distinct and 2 generated. `--spill` refuses
/// the model, as Next prints
#[test]
fn a_folded_condition_keeps_the_order_of_the_arm_it_picks() {
    let tla = module(
        "Naturals, TLC",
        "t, n",
        "Flag == ~Prune\n\
         Init == t = {} /\\ n = 0\n\
         Next == /\\ n < 1\n        /\\ n' = n + 1\n\
         /\\ t' = (IF Flag THEN {<<2, 1>>, <<1, 1>>} ELSE ((1..2) \\X {1})) \\cap {x \\in (1..2) \\X {1} : PrintT(x)}\n\
         TypeOK == n \\in 0..2 /\\ \\A q \\in t : q[1] \\in 0..3 /\\ q[2] \\in 0..3",
    );
    let cfg = cfg(false, "");
    assert_verdict_printing("FoldedArm", &tla, &cfg, &[], Verdict::Ok(2, 2));
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(dir.path(), "M", &tla, &cfg);
    for backend in BACKENDS {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(
            v["prints"],
            json!(["<<2, 1>>", "<<1, 1>>"]),
            "{backend}: {v}"
        );
    }
}

/// TLC 2026.11.28 under `-maxSetSize 10` stops with exit 75 building the 11 members of
/// `seen \cup {11}` before a later conjunct disables the step, whether or not `seen` is
/// filtered first, and those of `1..11 \cup {}` where the interval is built at run time.
/// A cold automatic check and one after the JIT has cached the model must agree.
#[test]
fn a_union_past_max_set_size_is_never_passed() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for (name, rhs) in [
        ("Filtered", "{x \\in seen : TRUE} \\cup {11}"),
        ("Plain", "seen \\cup {11}"),
        // an interval built at run time, which TLC lists even beside an empty set
        ("Interval", "(1..Cardinality(seen) + 1) \\cup {}"),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, FiniteSets\nVARIABLES seen, t\n\
             Init == seen = 1..10 /\\ t = {{}}\n\
             Next == /\\ t' = {rhs}\n        /\\ FALSE\n        /\\ seen' = seen\n\
             TypeOK == (\\A x \\in seen : x \\in Nat /\\ x <= 20) /\\ \\A x \\in t : x \\in Nat /\\ x <= 20\n====\n"
        );
        let (spec, _) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
        );
        check_set_limit(&spec, &dir.path().join(name), [75, 75], (1, 1));
    }
}

#[test]
fn raw_set_entries_survive_value_boundaries() {
    let dir = tempfile::tempdir().unwrap();
    let copies = "{1,1,1,1,1,1,1,1,1,1,1}";
    let cases = [
        (
            "Named", 1, 75,
            format!(r"VARIABLE t
Init == t = {{}}
Next == LET S == {copies} IN t' = (S \cup {{}}) /\ FALSE"),
        ),
        (
            "Applied", 1, 75,
            r"VARIABLE t
Op(y) == {y,y,y,y,y,y,y,y,y,y,y}
Init == t = {}
Next == t' = (Op(1) \cup {}) /\ FALSE".into(),
        ),
        (
            "Conditional", 2, 75,
            format!(r"VARIABLES x,t
Init == x \in {{0,1}} /\ t = {{}}
Next == (t' = ((IF x = 0 THEN {copies} ELSE {{}}) \cup {{}}) /\ FALSE /\ x' = x) \/ UNCHANGED <<x,t>>"),
        ),
        (
            "Dynamic", 2, 75,
            r"VARIABLES x,t
Init == x \in {1,2} /\ t = {}
Next == (t' = ({x,x,x,x,x,x} \cup {3,4,5,6,7}) /\ FALSE /\ x' = x) \/ (x' = 3-x /\ t' = t)".into(),
        ),
        (
            "Mapped", 2, 75,
            r"VARIABLES x,t
Init == x \in {8,12} /\ t = {}
Next == (x = 8 /\ t' = ({1 : i \in 1..x} \cup {2,3,4}) /\ FALSE /\ x' = x) \/ UNCHANGED <<x,t>>".into(),
        ),
        (
            "Mixed", 2, 1,
            r"VARIABLES r,t
Init == r \in {{}, SUBSET {1}} /\ t = {}
Next == (r = {} /\ t' = ({{1},{1},{1},{1},{1},{1},{1},{1},{1},{1},{1}} \cup r) /\ FALSE /\ r' = r) \/ UNCHANGED <<r,t>>".into(),
        ),
    ];
    for (name, count, forced, body) in cases {
        let tla = format!("---- MODULE {name} ----\nEXTENDS Naturals\n{body}\n====\n");
        let (spec, _) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        check_set_limit(&spec, &dir.path().join(name), [75, forced], (count, count));
    }
}

#[test]
fn action_let_rebuilds_entries_while_expression_let_shares_the_value() {
    let dir = tempfile::tempdir().unwrap();
    for (name, next, exit) in [
        (
            "ActionLet",
            r"LET S == Copies(t) IN t' = (IF Cardinality(S) = 1 THEN S \cup {} ELSE {})",
            75,
        ),
        (
            "ExpressionLet",
            r"t' = (LET S == Copies(t) IN IF Cardinality(S) = 1 THEN S \cup {} ELSE {})",
            0,
        ),
    ] {
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS Naturals, FiniteSets
VARIABLE t
Copies(y) == {{1,1,1,1,1,1,1,1,1,1,1}}
Init == t = {{}}
Next == {next} /\ FALSE
====
"
        );
        let (spec, _) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        check_set_limit(&spec, &dir.path().join(name), [exit, 1], (1, 1));
    }
}

#[test]
fn pointwise_choice_observes_the_function_count_before_the_range() {
    let dir = tempfile::tempdir().unwrap();
    for (name, constants, exit, counts) in [
        ("EmptyKeys", "Nodes = {} R = 3", 0, (3, 2)),
        ("ManyFunctions", "Nodes = {1,2} R = {1,2,3,4}", 75, (1, 1)),
    ] {
        let tla = format!(
            r"---- MODULE {name} ----
EXTENDS Naturals, FiniteSets
CONSTANTS Nodes, R
VARIABLE x
Choice == CHOOSE f \in [Nodes -> SUBSET R] : \A k \in Nodes : Cardinality(f[k]) = 2
Init == x = 0
Next == Choice = <<>> /\ x' = 1
====
"
        );
        let cfg = format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTANT {constants}\n");
        let (spec, _) = write_spec(dir.path(), name, &tla, &cfg);
        check_set_limit(&spec, &dir.path().join(name), [exit, exit], counts);
    }
}

fn check_set_limit(
    spec: &std::path::Path,
    cache: &std::path::Path,
    [reference, forced]: [i32; 2],
    (generated, distinct): (u64, u64),
) {
    for backend in ["interp", "auto", "jit", "auto", "rustc"] {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["tlc", "-workers", "1", "-maxSetSize", "10"])
            .arg(spec)
            .env(
                "WARPSPEC_CACHE_DIR",
                if backend == "rustc" {
                    cache_dir()
                } else {
                    cache.to_path_buf()
                },
            )
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_CPU_BACKEND", backend)
            .output()
            .expect("run warpspec tlc");
        let text = format!("{}{}", stdout(&out), String::from_utf8_lossy(&out.stderr));
        let at = format!("{} on {backend}: {text}", spec.display());
        let exit = if matches!(backend, "interp" | "auto") {
            reference
        } else {
            forced
        };
        assert_eq!(out.status.code(), Some(exit), "{at}");
        if exit == 75 {
            assert_union_exit(&at, &text, exit);
        }
        if exit != 1 {
            assert!(
                text.contains(&format!(
                    "{generated} states generated, {distinct} distinct states found"
                )),
                "{at}"
            );
        }
    }
}

/// A union of a set of ten records listed at run time with a record too varied to list,
/// whose sequence field the records' universe cannot hold, is a set of guarded members, which
/// the bound on a runtime union did not count. TLC 2026.11.28 under `-maxSetSize 10` stops
/// with exit 75 building its 11 members, where `S` holds a built set, before the later `FALSE`
/// disables the step; the compiled checks passed and now refuse it. Where `S` holds the
/// unbuilt `[a : 1..10]`, TLC keeps the union lazy and passes, and so does every run
#[test]
fn a_guarded_union_past_max_set_size_is_never_passed() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for (name, init, exits) in [
        (
            "Built",
            "{[a |-> k] : k \\in 1..10}",
            [("interp", 75), ("auto", 75), ("jit", 1), ("rustc", 1)],
        ),
        (
            "Unbuilt",
            "[a : 1..10]",
            [("interp", 0), ("auto", 0), ("jit", 0), ("rustc", 0)],
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Sequences\nVARIABLES q, S, t\n\
             TypeOK == q \\in Seq(1..3) /\\ Len(q) <= 2 /\\ S \\subseteq [a : 1..10] /\\ t \\in 0..1\n\
             Init == q = <<1>> /\\ S = {init} /\\ t = 0\n\
             Next == /\\ t' = IF [b |-> q] \\in S \\cup {{[b |-> q]}} THEN 1 ELSE 0\n        \
             /\\ q' = q\n        /\\ S' = S\n        /\\ FALSE\n====\n"
        );
        let (spec, _) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
        );
        for (backend, exit) in exits {
            let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
                .args(["tlc", "-workers", "1", "-maxSetSize", "10"])
                .arg(&spec)
                .env("WARPSPEC_CACHE_DIR", cache_dir())
                .env("WARPSPEC_NO_GPU", "1")
                .env("WARPSPEC_CPU_BACKEND", backend)
                .output()
                .expect("run warpspec tlc");
            let text = format!("{}{}", stdout(&out), String::from_utf8_lossy(&out.stderr));
            let at = format!("{name} on {backend}: {text}");
            assert_eq!(out.status.code(), Some(exit), "{at}");
            assert_union_exit(&at, &text, exit);
        }
    }
}

/// What `warpspec tlc` printed, `text`, for a union past `-maxSetSize 10` that exits `exit`:
/// TLC's error, the generator's refusal, or a pass
fn assert_union_exit(at: &str, text: &str, exit: i32) {
    match exit {
        75 => assert!(
            text.contains("Attempted to construct a set with too many elements (>10)."),
            "{at}"
        ),
        1 => assert!(
            text.contains("may hold 11 members, past -maxSetSize 10"),
            "{at}"
        ),
        _ => assert!(
            text.contains("1 states generated, 1 distinct states found"),
            "{at}"
        ),
    }
}

/// A union of a set of records held interned, as one with a field past 2^29 is, with a built
/// set of ten more: TLC 2026.11.28 under `-maxSetSize 10` lists its 11 members to count them
/// and stops (exit 75). The interned union skipped the bound and the compiled checks passed;
/// they now count its members as the model runs and stop there, where the generator cannot
/// tell whether TLC lists it, and the interpreter and default check give TLC's error
#[test]
fn an_interned_union_past_max_set_size_is_never_passed() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = "---- MODULE Interned ----\nEXTENDS Naturals, FiniteSets\nVARIABLES S, n\n\
               Init == S = {[a |-> 1, b |-> 0, c |-> 0]} /\\ n = 0\n\
               Grow == n < 2 /\\ n' = n + 1\n        \
               /\\ S' = S \\cup {[a |-> n + 2, b |-> 2^30 + n, c |-> 2^29 - n]}\n\
               B == {[a |-> k, b |-> 0, c |-> 0] : k \\in 10..19}\n\
               Listed == Cardinality(S \\cup B) > 0 /\\ UNCHANGED <<S, n>>\n\
               Next == Grow \\/ Listed\n====\n";
    let (spec, _) = write_spec(dir.path(), "Interned", tla, "INIT Init\nNEXT Next\n");
    for (backend, exit) in [("interp", 75), ("auto", 75), ("jit", 1), ("rustc", 1)] {
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec"))
            .args(["tlc", "-workers", "1", "-maxSetSize", "10"])
            .arg(&spec)
            .env("WARPSPEC_CACHE_DIR", cache_dir())
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_CPU_BACKEND", backend)
            .output()
            .expect("run warpspec tlc");
        let text = format!("{}{}", stdout(&out), String::from_utf8_lossy(&out.stderr));
        let at = format!("Interned on {backend}: {text}");
        assert_eq!(out.status.code(), Some(exit), "{at}");
        if exit == 1 {
            assert!(text.contains("Encoding overflow"), "{at}");
        } else {
            assert!(
                text.contains("Attempted to construct a set with too many elements (>10)."),
                "{at}"
            );
        }
    }
}
