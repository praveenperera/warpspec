//! When a lazy set raises its error: TLC leaves `a \cap b` and `a \ b` unbuilt in a successor
//! (`SetCapValue`, `SetDiffValue`) and evaluates them only when it fingerprints that successor,
//! which `ModelChecker` does after the CONSTRAINTs and ACTION_CONSTRAINTs keep it. A set that
//! raises an error when evaluated once stopped the run as Next built the successor, so a
//! successor TLC prunes, and never evaluates, failed a check TLC passes. Under a VIEW, TLC
//! fingerprints only the view, so such a set is one warpspec cannot pack. A walk over a
//! universal quantifier of tens of thousands of instances once recursed once per instance,
//! overflowing the generator's stack and growing its memory a thousandfold

use crate::harness::counts;
use crate::support::{
    BACKENDS, Tlc, assert_report, check, left_to_interpreter, modes, stopped_counts, write_spec,
};
use serde_json::Value;

/// A spec over `x` and `y` with the definitions `defs`
fn spec(name: &str, defs: &str) -> String {
    format!("---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLES x, y\n{defs}\n====\n")
}

/// A set TLC leaves lazy and that raises an error when evaluated: `{}` is no tuple
const CAP: &str = "((SUBSET {0}) \\cap ({0} \\X {0}))";
const DIFF: &str = "((SUBSET {0}) \\ ({0} \\X {0}))";

/// Whether a run needs a compiled search, which no compiler answers on a lazy set whose
/// evaluation raises: it either declines at generation or stops on a runtime encoding trap,
/// carrying no part of an answer. The default check answers with the interpreter
fn declines(at: &str, backend: &str, mode: &[String], code: Option<i32>, v: &Value) -> bool {
    let flags: Vec<&str> = mode.iter().map(String::as_str).collect();
    let compiled = ["jit", "rustc"].contains(&backend)
        || flags
            .iter()
            .any(|flag| ["--compact", "--spill"].contains(flag));
    if compiled && v["error"]["kind"] == "capacity" {
        assert_eq!(code, Some(1), "{at}");
        assert_eq!(v["result"], "stopped", "{at}");
        for answer in ["stats", "violation", "trace", "lasso_trace", "simulation"] {
            assert!(v[answer].is_null(), "{answer} is part of an answer: {at}");
        }
        return true;
    }
    left_to_interpreter(at, (backend, &flags), true, code, v)
}

/// What TLC 2026.11.28 answers for a case
enum Want {
    /// It passes with these (distinct, generated) counts
    Passes(u64, u64),
    /// It stops with an evaluation error (exit 75) warpspec reports as this kind
    Raises(&'static str),
    /// It stops on a successor whose `y` cannot be printed (exit 75 for an error, 12 for a
    /// violation), then raises again as it recovers that state from its fingerprint. The
    /// interpreter follows no recovery that raises, so it stops with no answer
    Unrecovered,
}

/// TLC's verdict and counts on both CPU backends under exact, `--compact` and `--spill`
#[test]
fn a_lazy_set_raises_only_in_a_successor_the_constraints_keep() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let next =
        |set: &str| format!("Init == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = 1 /\\ y' = {set}");
    let cases = [
        // the CONSTRAINT prunes the successor before TLC fingerprints it
        (
            "PrunedNextCap",
            next(CAP),
            "CONSTRAINT Keep",
            "Keep == x = 0",
            Want::Passes(1, 2),
        ),
        (
            "PrunedNextDiff",
            next(DIFF),
            "CONSTRAINT Keep",
            "Keep == x = 0",
            Want::Passes(1, 2),
        ),
        (
            "PrunedActionCap",
            next(CAP),
            "ACTION_CONSTRAINT Keep",
            "Keep == x' = 0",
            Want::Passes(1, 2),
        ),
        // TLC checks the invariant on a pruned successor, which reads no lazy set here
        (
            "PrunedInvariant",
            next(CAP),
            "CONSTRAINT Keep\nINVARIANT Inv",
            "Keep == x = 0\nInv == x \\in 0..1",
            Want::Passes(1, 2),
        ),
        // TLC generates the initial state, prunes it and reports 0 distinct
        (
            "PrunedInitCap",
            format!("Init == x = 1 /\\ y = {CAP}\nNext == UNCHANGED <<x, y>>"),
            "CONSTRAINT Keep",
            "Keep == x = 0",
            Want::Passes(0, 1),
        ),
        // a kept successor is fingerprinted, which raises
        (
            "KeptNextCap",
            next(CAP),
            "",
            "",
            Want::Raises("next_evaluation"),
        ),
        (
            "KeptActionDiff",
            next(DIFF),
            "ACTION_CONSTRAINT Keep",
            "Keep == x' = 1",
            Want::Raises("next_evaluation"),
        ),
        // a CONSTRAINT that reads the set raises before anything prunes
        (
            "ConstraintReadsCap",
            next(CAP),
            "CONSTRAINT Keep",
            "Keep == y = {} /\\ x = 0",
            Want::Unrecovered,
        ),
        (
            "KeptInitCap",
            format!("Init == x = 0 /\\ y = {CAP}\nNext == UNCHANGED <<x, y>>"),
            "CONSTRAINT Keep",
            "Keep == x = 0",
            Want::Raises("init_evaluation"),
        ),
        // the invariant fails on the pruned successor, whose `y` TLC cannot print either
        (
            "PrunedViolation",
            next(CAP),
            "CONSTRAINT Keep\nINVARIANT Inv",
            "Keep == x = 0\nInv == x = 0",
            Want::Unrecovered,
        ),
    ];
    for (name, defs, cfg, extra, want) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(name, &format!("{defs}\n{extra}")),
            &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n"),
        );
        for backend in BACKENDS {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                let what = format!("{name} mode {i} {backend}: {v}");
                if declines(&what, backend, mode, code, &v) {
                    continue;
                }
                match want {
                    Want::Passes(distinct, generated) => {
                        assert_eq!(code, Some(0), "{what}");
                        let (d, g, _) = counts(&v);
                        assert_eq!((d, g), (distinct, generated), "{what}");
                    }
                    Want::Raises(kind) => {
                        assert_eq!(code, Some(75), "{what}");
                        assert_eq!(v["error"]["kind"], kind, "{what}");
                    }
                    Want::Unrecovered => {
                        assert_report(&what, code, v, &Tlc::Unsupported);
                    }
                }
            }
        }
    }
}

/// A CONSTRAINT bound such as `x < 1` prunes the successor before TLC fingerprints the lazy
/// set assigned beside it, however Next guards it. The generator once packed every variable
/// before the bound's check, building the set and stopping with an evaluation error (exit 75)
/// where TLC 2026.11.28 passes. An invariant that reads the set raises TLC's error on the
/// pruned successor (exit 75), and TLC raises again as it recovers that state from its
/// fingerprint, which the interpreter does not follow, so it stops with no answer
#[test]
fn a_constraint_bound_prunes_before_the_lazy_set_is_built() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let next = |guard: &str| format!("Init == x = 0 /\\ y = {{}}\nNext == {guard}y' = {CAP}");
    let cases = [
        ("PrunedCap", next("x' = x + 1 /\\ "), "", Some((1, 2))),
        (
            "PrunedConst",
            next("x = 0 /\\ x' = 1 /\\ "),
            "",
            Some((1, 2)),
        ),
        (
            "PrunedGuarded",
            next("x = 0 /\\ x' = x + 1 /\\ "),
            "",
            Some((1, 2)),
        ),
        (
            "PrunedTyped",
            next("x' = x + 1 /\\ "),
            "INVARIANT TypeOK",
            None,
        ),
    ];
    for (name, defs, cfg, passes) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(
                name,
                &format!("{defs}\nKeep == x < 1\nTypeOK == x \\in 0..2 /\\ y \\subseteq {{0}}"),
            ),
            &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\n{cfg}\n"),
        );
        let mut runs = modes(dir.path(), name).to_vec();
        runs.push(vec!["--no-trace".to_string()]);
        for backend in BACKENDS {
            for (i, mode) in runs.iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                let what = format!("{name} mode {i} {backend}: {v}");
                if declines(&what, backend, mode, code, &v) {
                    continue;
                }
                match passes {
                    Some(want) => {
                        assert_eq!(code, Some(0), "{what}");
                        let (d, g, _) = counts(&v);
                        assert_eq!((d, g), want, "{what}");
                    }
                    None => {
                        assert_report(&what, code, v, &Tlc::Unsupported);
                    }
                }
            }
        }
    }
}

/// Under the VIEW `x`, TLC 2026.11.28 never evaluates `y'` and passes with 2 distinct states
#[test]
fn a_lazy_set_under_a_view_is_never_evaluated() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let name = "ViewLazyCap";
    let (tla, cfg) = write_spec(
        dir.path(),
        name,
        &spec(
            name,
            &format!(
                "Init == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = 1 /\\ y' = {CAP}\nVis == x"
            ),
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW Vis\n",
    );
    for backend in BACKENDS {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        let what = format!("{name} {backend}: {v}");
        if !declines(&what, backend, &[], code, &v) {
            assert_eq!(code, Some(0), "{what}");
            assert_eq!(counts(&v), (2, 2, 2), "{what}");
        }
    }
}

/// `\A i \in 1..60000` walks its instances in constant stack: TLC 2026.11.28 run with
/// `-Xss512m` (its default stack overflows) generates 2 states, 1 distinct
#[test]
fn a_wide_universal_quantifier_walks_in_constant_stack() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let name = "ForallWide";
    let (tla, cfg) = write_spec(
        dir.path(),
        name,
        "---- MODULE ForallWide ----\nEXTENDS Integers\nVARIABLE x\nInit == x = 0\nNext == \\A i \\in 1..60000 : IF i = 1 THEN x' = 0 ELSE x' # i\n====\n",
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        if declines(backend, backend, &[], code, &v) {
            continue;
        }
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (1, 2, 1), "{backend}: {v}");
    }
}

/// A pruned initial state holding a deferred lazy set must still assign every state variable
/// before `CONSTRAINT` runs. Leaving `z` unassigned (`IncompleteInit`) is an error (exit 255),
/// while assigning `z` allows the pruned lazy branch to pass as in TLC
#[test]
fn incomplete_init_with_lazy_set_does_not_bypass_unassigned_check() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (inc_tla, inc_cfg) = write_spec(
        dir.path(),
        "IncompleteInit",
        &format!(
            "---- MODULE IncompleteInit ----\nEXTENDS Integers\nVARIABLES x, y, z\nInit ==\n  \\/ x = 1 /\\ y = {CAP}\n  \\/ x = 0 /\\ y = {{}} /\\ z = 0\nNext == UNCHANGED <<x, y, z>>\nKeep == x = 0\n====\n"
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\n",
    );
    let (ok_tla, ok_cfg) = write_spec(
        dir.path(),
        "CompletePrunedInit",
        &format!(
            "---- MODULE CompletePrunedInit ----\nEXTENDS Integers\nVARIABLES x, y, z\nInit ==\n  \\/ x = 1 /\\ y = {CAP} /\\ z = 0\n  \\/ x = 0 /\\ y = {{}} /\\ z = 0\nNext == UNCHANGED <<x, y, z>>\nKeep == x = 0\n====\n"
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\n",
    );
    for backend in BACKENDS {
        for (i, mode) in modes(dir.path(), "IncompleteInit").iter().enumerate() {
            let (code, v) = check(&inc_tla, &inc_cfg, backend, mode);
            let what = format!("IncompleteInit mode {i} {backend}: {v}");
            if declines(&what, backend, mode, code, &v) {
                continue;
            }
            assert_eq!(code, Some(255), "{what}");
            assert_eq!(v["error"]["kind"], "init_evaluation", "{what}");
        }
        for (i, mode) in modes(dir.path(), "CompletePrunedInit").iter().enumerate() {
            let (code, v) = check(&ok_tla, &ok_cfg, backend, mode);
            let what = format!("CompletePrunedInit mode {i} {backend}: {v}");
            if declines(&what, backend, mode, code, &v) {
                continue;
            }
            assert_eq!(code, Some(0), "{what}");
            assert_eq!(counts(&v), (1, 3, 1), "{what}");
        }
    }
}

/// Fingerprinting an outer lazy `\cap` or `\` must follow TLC's enumerator and membership
/// short-circuits without eagerly materializing unvisited right-hand operands
#[test]
fn nested_lazy_cap_and_diff_never_force_unvisited_operands() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        ("NestedCap", format!("({{}} \\X {{0}}) \\cap {CAP}")),
        ("NestedDiff", format!("({{}} \\X {{0}}) \\ {CAP}")),
        ("ShortCircuitMem", format!("{{{{1}}}} \\cap {CAP}")),
        ("BuiltEmptyRight", format!("{CAP} \\cap {{}}")),
        ("EmptyFactorProduct", format!("{{}} \\X {CAP}")),
        ("EmptyDomainFuncSet", format!("[{{}} -> {CAP}]")),
        ("NestedUnenumerable", "(Int \\ {0}) \\cap (0..2)".into()),
    ];
    for (name, expr) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(
                name,
                &format!("Init == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = 1 /\\ y' = {expr}"),
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in BACKENDS {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                let what = format!("{name} mode {i} {backend}: {v}");
                if declines(&what, backend, mode, code, &v) {
                    continue;
                }
                assert_eq!(code, Some(0), "{what}");
                assert_eq!(counts(&v), (2, 2, 2), "{what}");
            }
        }
    }
    // DelayedNested reaches x = 80 past the 64-slot spill table capacity and matches TLC's
    // 129 generated, 129 distinct states across exact, compact (256 buckets), and 64-slot spill
    let (dn_tla, dn_cfg) = write_spec(
        dir.path(),
        "DelayedNested",
        &format!(
            "---- MODULE DelayedNested ----\nEXTENDS Naturals\nVARIABLES x, y\nInit == x = 0 /\\ y = {{}}\nNext == x < 128 /\\ x' = x + 1 /\\ y' = IF x = 80 THEN ({{}} \\X {{0}}) \\cap {CAP} ELSE {{}}\nTypeOK == x \\in 0..128\n====\n"
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT TypeOK\n",
    );
    for backend in BACKENDS {
        let spill_dir = dir.path().join(format!("spill-delayed-{backend}"));
        let spill_str = spill_dir.to_string_lossy().into_owned();
        let dn_modes: [Vec<String>; 3] = [
            vec![],
            vec!["--compact".into(), "256".into(), "--skip-liveness".into()],
            vec![
                "--compact".into(),
                "16".into(),
                "--slots".into(),
                "64".into(),
                "--spill".into(),
                spill_str,
                "--spill-ram".into(),
                "0".into(),
                "--skip-liveness".into(),
            ],
        ];
        for (i, mode) in dn_modes.iter().enumerate() {
            let (code, v) = check(&dn_tla, &dn_cfg, backend, mode);
            let what = format!("DelayedNested mode {i} {backend}: {v}");
            if declines(&what, backend, mode, code, &v) {
                continue;
            }
            assert_eq!(code, Some(0), "{what}");
            assert_eq!(counts(&v), (129, 129, 129), "{what}");
        }
    }
}

/// A runtime `CONSTRAINT` (reading a TLC register) must run on the successor before deferred
/// lazy-set fingerprint checks fire, and one that prunes the successor before it reads the lazy
/// variable raises nothing
#[test]
fn runtime_constraint_runs_before_lazy_fingerprint_checks() {
    let dir = tempfile::tempdir().expect("a temp dir");
    // Pruned by runtime CONSTRAINT: TLC exits 0 with 2 generated, 1 distinct, depth 1
    let (pruned_tla, pruned_cfg) = write_spec(
        dir.path(),
        "RuntimeConstraint",
        &spec(
            "RuntimeConstraint",
            &format!(
                "ASSUME TLCSet(1, 0)\nInit == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = 1 /\\ y' = {CAP}\nKeep == x = TLCGet(1)"
            ),
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\n",
    );
    // Kept by runtime CONSTRAINT: Keep allows both Init (x = 0) and Next (x' = 1), so TLC
    // fingerprints the successor and exits 75 (next_evaluation)
    let (kept_tla, kept_cfg) = write_spec(
        dir.path(),
        "RuntimeConstraintKept",
        &spec(
            "RuntimeConstraintKept",
            &format!(
                "ASSUME TLCSet(1, 1)\nInit == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = 1 /\\ y' = {CAP}\nKeep == x <= TLCGet(1)"
            ),
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\n",
    );
    // Runtime CONSTRAINT names y after a conjunct that prunes the successor: TLC exits 0
    let (reads_tla, reads_cfg) = write_spec(
        dir.path(),
        "RuntimeConstraintReadsLazy",
        &spec(
            "RuntimeConstraintReadsLazy",
            &format!(
                "ASSUME TLCSet(1, 0)\nInit == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = 1 /\\ y' = {CAP}\nKeep == x = TLCGet(1) /\\ y = {{}}"
            ),
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\n",
    );
    for backend in BACKENDS {
        for (i, mode) in modes(dir.path(), "RuntimeConstraint").iter().enumerate() {
            let (code, v) = check(&pruned_tla, &pruned_cfg, backend, mode);
            let what = format!("RuntimeConstraint mode {i} {backend}: {v}");
            if declines(&what, backend, mode, code, &v) {
                continue;
            }
            assert_eq!(code, Some(0), "{what}");
            assert_eq!(counts(&v), (1, 2, 1), "{what}");
        }
        for (i, mode) in modes(dir.path(), "RuntimeConstraintKept")
            .iter()
            .enumerate()
        {
            let (code, v) = check(&kept_tla, &kept_cfg, backend, mode);
            let what = format!("RuntimeConstraintKept mode {i} {backend}: {v}");
            if declines(&what, backend, mode, code, &v) {
                continue;
            }
            assert_eq!(code, Some(75), "{what}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{what}");
        }
        let (code, v) = check(&reads_tla, &reads_cfg, backend, &[]);
        let what = format!("RuntimeConstraintReadsLazy {backend}: {v}");
        if !declines(&what, backend, &[], code, &v) {
            assert_eq!(code, Some(0), "{what}");
            assert_eq!(counts(&v), (1, 2, 1), "{what}");
        }
    }
    // Under a VIEW, TLC fingerprints `x` alone: pruned and kept both pass
    let (vp_tla, vp_cfg) = write_spec(
        dir.path(),
        "RuntimeConstraintViewPruned",
        &spec(
            "RuntimeConstraintViewPruned",
            &format!(
                "ASSUME TLCSet(1, 0)\nInit == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = 1 /\\ y' = {CAP}\nKeep == x = TLCGet(1)\nVis == x"
            ),
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nVIEW Vis\n",
    );
    let (vk_tla, vk_cfg) = write_spec(
        dir.path(),
        "RuntimeConstraintViewKept",
        &spec(
            "RuntimeConstraintViewKept",
            &format!(
                "ASSUME TLCSet(1, 1)\nInit == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = 1 /\\ y' = {CAP}\nKeep == x <= TLCGet(1)\nVis == x"
            ),
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nCONSTRAINT Keep\nVIEW Vis\n",
    );
    for backend in BACKENDS {
        for (tla, cfg, want) in [(&vp_tla, &vp_cfg, (1, 2, 1)), (&vk_tla, &vk_cfg, (2, 2, 2))] {
            let (code, v) = check(tla, cfg, backend, &[]);
            let what = format!("{} {backend}: {v}", tla.display());
            if !declines(&what, backend, &[], code, &v) {
                assert_eq!(code, Some(0), "{what}");
                assert_eq!(counts(&v), want, "{what}");
            }
        }
    }
}

const UNION_PRUNED: &str = "INIT Init\nNEXT Next\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE\n";
const UNION_KEPT: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

fn cup() -> (&'static str, String) {
    ("Cup", format!("{CAP} \\cup {{}}"))
}

fn built_cup() -> (&'static str, String) {
    ("BuiltCup", format!("{{}} \\cup {CAP}"))
}

crate::support::case_tests! {
    /// TLC builds `a \cup b` as a `SetCupValue` that lists neither operand, so a lazy `\cap` or
    /// `\` under a union, in either operand order and nested in a union, intersection, product,
    /// function set or tuple, raises its error only when TLC fingerprints the successor or reads
    /// the union. Building the union once forced the operand as Next built the successor, so a
    /// successor the CONSTRAINT prunes failed with exit 75 where TLC 2026.11.28 passes
    a_union_keeps_a_lazy_operand_until_its_fingerprint, check_union;
    cup => super::cup(),
    built_cup => super::built_cup(),
    nested_cup => ("NestedCup", format!("({{1}} \\cup {CAP}) \\cup {{}}")),
    diff_cup => ("DiffCup", format!("{{}} \\cup {DIFF}")),
    cup_in_product => ("CupInProduct", format!("{{0}} \\X ({CAP} \\cup {{}})")),
    cup_in_cap => (
        "CupInCap",
        format!("({CAP} \\cup {{}}) \\cap (SUBSET {{0}})"),
    ),
    cup_func_set => ("CupFuncSet", format!("[{{0}} -> ({CAP} \\cup {{}})]")),
    cup_tuple => ("CupTuple", format!("<<{CAP} \\cup {{}}, 0>>")),
}

fn check_union((set, expr): (&str, String)) {
    let dir = tempfile::tempdir().expect("a temp dir");
    let defs = format!(
        "Init == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = 1 /\\ y' = {expr}\nKeep == x = 0"
    );
    // pruned: TLC passes with 2 generated, 1 distinct, depth 1
    let name = format!("Pruned{set}");
    let (tla, cfg) = write_spec(dir.path(), &name, &spec(&name, &defs), UNION_PRUNED);
    // kept: TLC fingerprints the successor, so the operand raises its error (exit 75)
    // after the initial state x = 0, y = {}
    let kname = format!("Kept{set}");
    let (ktla, kcfg) = write_spec(dir.path(), &kname, &spec(&kname, &defs), UNION_KEPT);
    for backend in BACKENDS {
        for (i, mode) in modes(dir.path(), &name).iter().enumerate() {
            let (code, v) = check(&tla, &cfg, backend, mode);
            let what = format!("{name} mode {i} {backend}: {v}");
            if declines(&what, backend, mode, code, &v) {
                continue;
            }
            assert_eq!(code, Some(0), "{what}");
            assert_eq!(counts(&v), (1, 2, 1), "{what}");
        }
        for (i, mode) in modes(dir.path(), &kname).iter().enumerate() {
            let (code, v) = check(&ktla, &kcfg, backend, mode);
            let what = format!("{kname} mode {i} {backend}: {v}");
            if declines(&what, backend, mode, code, &v) {
                continue;
            }
            assert_eq!(code, Some(75), "{what}");
            assert_eq!(v["error"]["kind"], "next_evaluation", "{what}");
            let trace = v["trace"].as_array().expect("a trace");
            assert_eq!(trace.len(), 1, "{what}");
            assert_eq!(
                trace[0]["tla"],
                serde_json::json!({"x": "0", "y": "{}"}),
                "{what}"
            );
        }
    }
}

#[test]
fn a_union_keeps_a_lazy_operand_until_its_fingerprint_in_init() {
    let dir = tempfile::tempdir().expect("a temp dir");
    // in Init, TLC checks the CONSTRAINT on an initial state before it fingerprints it: pruned
    // it passes with 1 generated and 0 distinct, and kept it raises the error (exit 75)
    for (set, expr) in [cup(), built_cup()] {
        let defs =
            format!("Init == x = 1 /\\ y = {expr}\nNext == UNCHANGED <<x, y>>\nKeep == x = 0");
        let name = format!("InitPruned{set}");
        let (tla, cfg) = write_spec(dir.path(), &name, &spec(&name, &defs), UNION_PRUNED);
        let kname = format!("InitKept{set}");
        let (ktla, kcfg) = write_spec(dir.path(), &kname, &spec(&kname, &defs), UNION_KEPT);
        for backend in BACKENDS {
            for (i, mode) in modes(dir.path(), &name).iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                let what = format!("{name} mode {i} {backend}: {v}");
                if declines(&what, backend, mode, code, &v) {
                    continue;
                }
                assert_eq!(code, Some(0), "{what}");
                // TLC reports depth 1 with no distinct state, and warpspec 0 on master too
                let (distinct, generated, _) = counts(&v);
                assert_eq!((distinct, generated), (0, 1), "{what}");
            }
            for (i, mode) in modes(dir.path(), &kname).iter().enumerate() {
                let (code, v) = check(&ktla, &kcfg, backend, mode);
                let what = format!("{kname} mode {i} {backend}: {v}");
                if declines(&what, backend, mode, code, &v) {
                    continue;
                }
                assert_eq!(code, Some(75), "{what}");
                assert_eq!(v["error"]["kind"], "init_evaluation", "{what}");
            }
        }
    }
}

#[test]
fn a_union_keeps_a_lazy_operand_until_its_fingerprint_in_membership() {
    let dir = tempfile::tempdir().expect("a temp dir");
    // membership in the union tests its left operand first, and the lazy right one only on a
    // miss: a hit passes (2 generated, 2 distinct, depth 2), a miss raises the error (exit 75)
    for (name, left, want) in [
        ("CupMemberHit", "{{}}", Some((2, 2, 2))),
        ("CupMemberMiss", "{{1}}", None),
    ] {
        let defs = format!(
            "Init == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = (IF {{}} \\in ({left} \\cup {CAP}) THEN 1 ELSE 2) /\\ y' = {{}}"
        );
        let (tla, cfg) = write_spec(dir.path(), name, &spec(name, &defs), UNION_KEPT);
        for backend in BACKENDS {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                let what = format!("{name} mode {i} {backend}: {v}");
                if declines(&what, backend, mode, code, &v) {
                    continue;
                }
                match want {
                    Some(c) => {
                        assert_eq!(code, Some(0), "{what}");
                        assert_eq!(counts(&v), c, "{what}");
                    }
                    None => {
                        assert_eq!(code, Some(75), "{what}");
                        assert_eq!(v["error"]["kind"], "next_evaluation", "{what}");
                    }
                }
            }
        }
    }
}

/// TLC's worker counts a successor generated before it checks its CONSTRAINT and
/// ACTION_CONSTRAINTs and fingerprints it, and handles each successor so before Next builds
/// the next. A fingerprint error once took the successor back out of the count, as an error
/// building one does (`FingerprintCount`: 1 generated where TLC 2026.11.28 has 2), as did an
/// error in the CONSTRAINT (`ConstraintError`) or an ACTION_CONSTRAINT (`ActionError`), while
/// an error building the successor (`BuildError`) is never counted. `FingerprintFirst`'s
/// action A fails to fingerprint its successor before B overflows TLC's integers: the error
/// explanation once looked at every action's build first, reporting B's overflow as A's (exit
/// 255) where TLC exits 75. Each runs on both CPU backends under exact, `--compact`,
/// `--spill` and `--no-trace`
#[test]
fn an_error_past_building_a_successor_counts_it_and_comes_in_tlcs_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let built = "Init == x = 0 /\\ y = 0\nNext == x' = x + 1 /\\ y' = 0";
    // (name, spec body, cfg lines, extra flags, TLC's (distinct, generated, depth), its trace's
    // x: after an error in a constraint TLC also prints the successor that raised it)
    let cases = [
        (
            "FingerprintCount",
            format!("Init == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = 1 /\\ y' = {CAP}"),
            "",
            &[][..],
            (1, 2, 1),
            Some(&["0"][..]),
        ),
        (
            "FingerprintFirst",
            format!(
                "Init == x = 0 /\\ y = {{}}\nA == x' = 1 /\\ y' = {CAP}\nB == x' = 2147483647 + (x + 1) /\\ y' = {{}}\nNext == A \\/ B"
            ),
            "",
            &["--tlc-ints"][..],
            (1, 2, 1),
            Some(&["0"][..]),
        ),
        (
            "ConstraintError",
            format!("{built}\nKeep == x = 0 \\/ <<1>>[x] = 1"),
            "CONSTRAINT Keep",
            &[][..],
            (2, 3, 2),
            Some(&["0", "1", "2"][..]),
        ),
        (
            "ActionError",
            format!("{built}\nKeep == <<1>>[x'] = 1"),
            "ACTION_CONSTRAINT Keep",
            &[][..],
            (2, 3, 2),
            Some(&["0", "1", "2"][..]),
        ),
        (
            "BuildError",
            "Init == x = 0 /\\ y = 0\nNext == x' = <<1>>[x + 1] /\\ y' = 0".to_string(),
            "",
            &[][..],
            (2, 2, 2),
            Some(&["0", "1"][..]),
        ),
    ];
    for (name, defs, cfg, extra, want, xs) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(name, &defs),
            &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n"),
        );
        let mut runs = modes(dir.path(), name).to_vec();
        runs.push(vec!["--no-trace".to_string()]);
        for backend in BACKENDS {
            for mode in &runs {
                let mode: Vec<String> = mode
                    .iter()
                    .cloned()
                    .chain(extra.iter().map(|a| a.to_string()))
                    .collect();
                let (code, v) = check(&tla, &cfg, backend, &mode);
                let what = format!("{name} {backend} {mode:?}: {v}");
                if matches!(name, "FingerprintCount" | "FingerprintFirst")
                    && declines(&what, backend, &mode, code, &v)
                {
                    continue;
                }
                assert_eq!(code, Some(75), "{what}");
                assert_eq!(v["error"]["kind"], "next_evaluation", "{what}");
                assert_eq!(stopped_counts(&v), want, "{what}");
                if name == "FingerprintFirst" {
                    assert_eq!(v["error"]["action"], "A", "{what}");
                }
                let Some(xs) = xs.filter(|_| !mode.iter().any(|a| a == "--no-trace")) else {
                    continue;
                };
                let trace = v["trace"]
                    .as_array()
                    .unwrap_or_else(|| panic!("a trace: {what}"));
                let got: Vec<_> = trace.iter().map(|s| s["tla"]["x"].clone()).collect();
                assert_eq!(got, xs, "{what}");
            }
        }
    }
}

/// A kept lazy `\cap` or `\` whose later comparison fails still yields its valid prefix in
/// `Init` and `Next` assignments (and lazy filters over it), and stops at the first witness in
/// emptiness (`isEmpty`), `\subseteq`, and nested `\cap`/`\` checks, matching TLC 2026.11.28
#[test]
fn a_lazy_cap_or_diff_walks_prefix_and_stops_early() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cap = "((SUBSET {0}) \\cap (SUBSET {\"a\"}))";
    let diff = "((SUBSET {0}) \\ {{\"a\"}})";
    let nested_cap = format!("({cap} \\cap (SUBSET {{1}}))");
    let nested_diff_cap = format!("({diff} \\cap (SUBSET {{1}}))");
    let nested_cap_diff = format!("({cap} \\ {{{{1}}}})");

    enum Expect {
        Pass(u64, u64, u64),
        /// Violation during `Next` (`Some(counts)`) where re-running `Next` to label the
        /// transition hits the later error just as TLC's `printErrorTrace` does, or during
        /// `Init` (`None`) where the initial state itself is reported with `x = {}`
        Violate(Option<(u64, u64, u64)>),
        Eval(&'static str, (u64, u64, u64)),
    }

    let cases = [
        (
            "NextCapInv",
            format!(
                "Init == x = {{1}} /\\ y = {{}}\nNext == x' \\in {cap} /\\ y' = {{}}\nInv == x # {{}}"
            ),
            "INVARIANT Inv",
            Expect::Violate(Some((2, 2, 2))),
        ),
        (
            "NextCapNoInv",
            format!("Init == x = {{1}} /\\ y = {{}}\nNext == x' \\in {cap} /\\ y' = {{}}"),
            "",
            Expect::Eval("next_evaluation", (2, 2, 2)),
        ),
        (
            "InitCapInv",
            format!(
                "Init == x \\in {cap} /\\ y = {{}}\nNext == UNCHANGED <<x, y>>\nInv == x # {{}}"
            ),
            "INVARIANT Inv",
            Expect::Violate(None),
        ),
        (
            "InitCapNoInv",
            format!("Init == x \\in {cap} /\\ y = {{}}\nNext == UNCHANGED <<x, y>>"),
            "",
            Expect::Eval("init_evaluation", (1, 1, 0)),
        ),
        (
            "NextDiffInv",
            format!(
                "Init == x = {{1}} /\\ y = {{}}\nNext == x' \\in {diff} /\\ y' = {{}}\nInv == x # {{}}"
            ),
            "INVARIANT Inv",
            Expect::Violate(Some((2, 2, 2))),
        ),
        (
            "NextDiffNoInv",
            format!("Init == x = {{1}} /\\ y = {{}}\nNext == x' \\in {diff} /\\ y' = {{}}"),
            "",
            Expect::Eval("next_evaluation", (2, 2, 2)),
        ),
        (
            "InitDiffInv",
            format!(
                "Init == x \\in {diff} /\\ y = {{}}\nNext == UNCHANGED <<x, y>>\nInv == x # {{}}"
            ),
            "INVARIANT Inv",
            Expect::Violate(None),
        ),
        (
            "InitDiffNoInv",
            format!("Init == x \\in {diff} /\\ y = {{}}\nNext == UNCHANGED <<x, y>>"),
            "",
            Expect::Eval("init_evaluation", (1, 1, 0)),
        ),
        (
            "FilterCapInv",
            format!(
                "Init == x = {{1}} /\\ y = {{}}\nNext == x' \\in {{z \\in {cap} : TRUE}} /\\ y' = {{}}\nInv == x # {{}}"
            ),
            "INVARIANT Inv",
            Expect::Violate(Some((2, 2, 2))),
        ),
        (
            "FilterDiffInv",
            format!(
                "Init == x = {{1}} /\\ y = {{}}\nNext == x' \\in {{z \\in {diff} : TRUE}} /\\ y' = {{}}\nInv == x # {{}}"
            ),
            "INVARIANT Inv",
            Expect::Violate(Some((2, 2, 2))),
        ),
        (
            "EmptyProdCap",
            format!(
                "Init == x = (\\E p \\in {cap} \\X {{}} : TRUE) /\\ y = {{}}\nNext == UNCHANGED <<x, y>>\nInv == x = FALSE"
            ),
            "INVARIANT Inv",
            Expect::Pass(1, 2, 1),
        ),
        (
            "EmptyProdDiff",
            format!(
                "Init == x = (\\E p \\in {diff} \\X {{}} : TRUE) /\\ y = {{}}\nNext == UNCHANGED <<x, y>>\nInv == x = FALSE"
            ),
            "INVARIANT Inv",
            Expect::Pass(1, 2, 1),
        ),
        (
            "SubseteqCap",
            format!(
                "Init == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = (IF {cap} \\subseteq {{{{1}}}} THEN 1 ELSE 2) /\\ y' = {{}}\nInv == x \\in {{0, 2}}"
            ),
            "INVARIANT Inv",
            Expect::Pass(2, 2, 2),
        ),
        (
            "SubseteqDiff",
            format!(
                "Init == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = (IF {diff} \\subseteq {{{{1}}}} THEN 1 ELSE 2) /\\ y' = {{}}\nInv == x \\in {{0, 2}}"
            ),
            "INVARIANT Inv",
            Expect::Pass(2, 2, 2),
        ),
        (
            "SubseteqFilterCap",
            format!(
                "Init == x = 0 /\\ y = {{}}\nNext == x = 0 /\\ x' = (IF ({{z \\in {cap} : TRUE}}) \\subseteq {{{{1}}}} THEN 1 ELSE 2) /\\ y' = {{}}\nInv == x \\in {{0, 2}}"
            ),
            "INVARIANT Inv",
            Expect::Pass(2, 2, 2),
        ),
        (
            "NestedCapProd",
            format!(
                "Init == x = (\\E p \\in {nested_cap} \\X {{}} : TRUE) /\\ y = {{}}\nNext == UNCHANGED <<x, y>>\nInv == x = FALSE"
            ),
            "INVARIANT Inv",
            Expect::Pass(1, 2, 1),
        ),
        (
            "NestedDiffCapProd",
            format!(
                "Init == x = (\\E p \\in {nested_diff_cap} \\X {{}} : TRUE) /\\ y = {{}}\nNext == UNCHANGED <<x, y>>\nInv == x = FALSE"
            ),
            "INVARIANT Inv",
            Expect::Pass(1, 2, 1),
        ),
        (
            "NestedCapDiffProd",
            format!(
                "Init == x = (\\E p \\in {nested_cap_diff} \\X {{}} : TRUE) /\\ y = {{}}\nNext == UNCHANGED <<x, y>>\nInv == x = FALSE"
            ),
            "INVARIANT Inv",
            Expect::Pass(1, 2, 1),
        ),
    ];

    for (name, defs, extra_cfg, expect) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(name, &defs),
            &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{extra_cfg}\n"),
        );
        for backend in BACKENDS {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                let what = format!("{name} mode {i} {backend}: {v}");
                if declines(&what, backend, mode, code, &v) {
                    continue;
                }
                match expect {
                    Expect::Pass(d, g, depth) => {
                        assert_eq!(code, Some(0), "{what}");
                        assert_eq!(counts(&v), (d, g, depth), "{what}");
                    }
                    Expect::Violate(want_counts) => {
                        assert_eq!(code, Some(12), "{what}");
                        assert_eq!(v["violation"]["property"], "Inv", "{what}");
                        let trace = v["trace"]
                            .as_array()
                            .unwrap_or_else(|| panic!("a trace: {what}"));
                        if let Some(c) = want_counts {
                            assert_eq!(counts(&v), c, "{what}");
                            assert_eq!(trace[0]["tla"]["x"], "{1}", "{what}");
                        } else {
                            assert_eq!(trace[0]["tla"]["x"], "{}", "{what}");
                        }
                    }
                    Expect::Eval(kind, (d, g, depth)) => {
                        assert_eq!(code, Some(75), "{what}");
                        assert_eq!(v["error"]["kind"], kind, "{what}");
                        if kind == "init_evaluation" {
                            let (got_d, got_g, _) = stopped_counts(&v);
                            assert_eq!((got_d, got_g), (d, g), "{what}");
                        } else {
                            assert_eq!(stopped_counts(&v), (d, g, depth), "{what}");
                        }
                    }
                }
            }
        }
    }
}
