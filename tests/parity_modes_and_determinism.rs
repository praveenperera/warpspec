//! End-to-end parity tests for:
//! - Tier-0 fallback across `--coverage`, `--dump-dot`, `--dump-states`, `--simulate`,
//!   `--continue`, and `warpspec conform` when compiled codegen refuses a spec
//! - Compiled multi-worker determinism across `-w 1`, `-w 4`, and `-w 8` (exact, `--compact`,
//!   `--spill`, `SYMMETRY`, `VIEW`, `--continue`, and multi-violation first-error/trace selection)
//! - Non-liveness TLC parity fixes (lazy `RandomSubset` over products/intervals/function sets,
//!   call-by-value random arguments, `AssertError` function-domain & overflow formatting,
//!   undefined `ALIAS` handling, `_POSSIBLE` with `TLCSet`/`TLCGet`, and `SF` conjunctions past TLC's 32-bit DNF limit)

#[path = "support/harness.rs"]
mod harness;

use std::fs;
use std::path::{Path, PathBuf};

use serde_json::{Value, json};

use harness::{counts, json, tier0, warpspec};

fn write_files(dir: &Path, name: &str, tla: &str, cfg: &str) -> (PathBuf, PathBuf) {
    let spec = dir.join(format!("{name}.tla"));
    let cfg_path = dir.join(format!("{name}.cfg"));
    fs::write(&spec, tla).expect("write tla");
    fs::write(&cfg_path, cfg).expect("write cfg");
    (spec, cfg_path)
}

fn arg(p: &Path) -> &str {
    p.to_str().expect("utf8 path")
}

/// A spec that writes a TLC register in an action, which every compiled mode leaves to the
/// interpreter
const REGISTER_TLA: &str = r"---- MODULE FallbackModes ----
EXTENDS Integers, TLC

VARIABLE x

Init == x = 0
Inc == x < 3 /\ x' = x + 1 /\ TLCSet(1, x)
Reset == x = 3 /\ x' = 0
Next == Inc \/ Reset

InvSmall == x # 3
InvNotTwo == x # 2
====
";

#[test]
fn tier0_fallback_supports_coverage_dumps_simulate_continue_and_conform() {
    let dir = tempfile::tempdir().expect("tempdir");
    let (spec, cfg) = write_files(
        dir.path(),
        "FallbackModes",
        REGISTER_TLA,
        "INIT Init\nNEXT Next\n",
    );
    let dot_path = dir.path().join("graph.dot");
    let states_path = dir.path().join("states.dump");

    // 1. --coverage + --dump-dot fallback
    let out = tier0(&[
        "check",
        arg(&spec),
        arg(&cfg),
        "--cpu",
        "--no-cache",
        "--coverage",
        "--dump-dot",
        arg(&dot_path),
        "--json",
    ])
    .output()
    .expect("run coverage+dot");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["tier0"]["outcome"], "fallback", "{v}");
    assert_eq!(v["tier0"]["fallback_kind"], "declined", "{v}");
    assert_eq!(counts(&v), (4, 5, 4), "{v}");
    let cov = v["coverage"].as_array().expect("coverage array");
    assert_eq!(cov[0]["action"], "Init");
    assert_eq!(cov[0]["distinct"], 1);
    assert_eq!(cov[0]["generated"], 1);
    let dot_text = fs::read_to_string(&dot_path).expect("dot file written");
    assert!(dot_text.contains("strict digraph DiskGraph"), "{dot_text}");
    assert!(dot_text.contains("Inc"), "{dot_text}");

    // 2. --dump-states fallback
    let out = tier0(&[
        "check",
        arg(&spec),
        arg(&cfg),
        "--cpu",
        "--no-cache",
        "--dump-states",
        arg(&states_path),
        "--json",
    ])
    .output()
    .expect("run dump-states");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["tier0"]["outcome"], "fallback", "{v}");
    assert_eq!(v["tier0"]["fallback_kind"], "declined", "{v}");
    let dump_text = fs::read_to_string(&states_path).expect("states dump written");
    assert!(dump_text.contains("State 1:\nx = 0"), "{dump_text}");
    assert!(dump_text.contains("State 4:\nx = 3"), "{dump_text}");

    // 3. --simulate fallback
    let out = tier0(&[
        "check",
        arg(&spec),
        arg(&cfg),
        "--cpu",
        "--no-cache",
        "--simulate",
        "--num-traces",
        "8",
        "--depth",
        "5",
        "--seed",
        "77",
        "--json",
    ])
    .output()
    .expect("run simulate");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["tier0"]["outcome"], "fallback", "{v}");
    assert_eq!(v["tier0"]["fallback_kind"], "declined", "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(v["simulation"]["traces_completed"], 8, "{v}");

    // 4. --continue fallback reporting multiple violated invariants
    let cfg_inv = dir.path().join("FallbackModesInv.cfg");
    fs::write(
        &cfg_inv,
        "INIT Init\nNEXT Next\nINVARIANT InvSmall\nINVARIANT InvNotTwo\n",
    )
    .expect("write inv cfg");
    let out = tier0(&[
        "check",
        arg(&spec),
        arg(&cfg_inv),
        "--cpu",
        "--no-cache",
        "--continue",
        "--json",
    ])
    .output()
    .expect("run continue");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(12), "{v}");
    assert_eq!(v["tier0"]["outcome"], "fallback", "{v}");
    let violations = v["violations"].as_array().expect("violations array");
    assert_eq!(violations.len(), 2, "{v}");
    let names: Vec<&str> = violations
        .iter()
        .filter_map(|x| x["name"].as_str())
        .collect();
    assert!(names.contains(&"InvSmall"), "{v}");
    assert!(names.contains(&"InvNotTwo"), "{v}");

    // 5. warpspec conform fallback with JSON array + envelope metadata + --behavior
    let log_path = dir.path().join("trace.json");
    fs::write(
        &log_path,
        r#"[
            {"state": {"x": 0}, "timestamp": 100},
            {"state": {"x": 1}, "action": "Inc", "trace_id": "t1"},
            {"state": {"x": 2}, "action": "Inc"},
            {"state": {"x": 3}, "action": "Inc"},
            {"state": {"x": 0}, "action": "Reset"}
        ]"#,
    )
    .expect("write conform log");
    let out = tier0(&[
        "conform",
        arg(&spec),
        arg(&cfg),
        arg(&log_path),
        "--no-cache",
        "--behavior",
        "--json",
    ])
    .output()
    .expect("run conform fallback");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(v["verdict"], "conforms", "{v}");
    assert_eq!(v["cpu_backend"], "interp", "{v}");
    assert_eq!(v["behavior"].as_array().map(Vec::len), Some(5), "{v}");

    // 6. warpspec conform transition mismatch on tier 0
    let bad_log = dir.path().join("bad.jsonl");
    fs::write(&bad_log, "{\"x\": 0}\n{\"x\": 3}\n").expect("write bad log");
    let out = tier0(&[
        "conform",
        arg(&spec),
        arg(&cfg),
        arg(&bad_log),
        "--cpu-backend",
        "interp",
        "--json",
    ])
    .output()
    .expect("run conform mismatch");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(21), "{v}");
    assert_eq!(v["verdict"], "transition_mismatch", "{v}");
    assert_eq!(v["mismatch"]["line"], 2, "{v}");
}

/// Under a `VIEW` that maps two states with different successor counts to the same view,
/// compiled multi-worker BFS (`-w 1`, `-w 4`, `-w 8`) must keep the exact same frontier
/// representative, counts, and verdict across worker counts (for both normal and `--continue`).
#[test]
fn compiled_view_is_deterministic_across_workers() {
    let dir = tempfile::tempdir().expect("tempdir");
    let tla = r#"---- MODULE ViewDet ----
EXTENDS Integers
VARIABLES a, b

Init == a \in 1..60 /\ b = 0

Step ==
    \/ /\ b = 0 /\ a <= 30 /\ b' = 1 /\ a' = a
    \/ /\ b = 0 /\ a > 30 /\ b' = 1 /\ a' = a + 100
    \/ /\ b = 1 /\ b' = 2 /\ a' = a

Next == Step
View == IF b = 0 THEN <<0, a>> ELSE <<b, a % 5>>
Inv == ~(b = 2 /\ a = 3)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nVIEW View\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let (spec, cfg_path) = write_files(dir.path(), "ViewDet", tla, cfg);

    let run_w = |w: &str, extra: &[&str]| -> (Option<i32>, Value) {
        let mut args = vec![
            "check",
            arg(&spec),
            arg(&cfg_path),
            "--cpu",
            "--cpu-backend",
            "jit",
            "--threads",
            w,
            "--json",
        ];
        args.extend_from_slice(extra);
        let out = warpspec(&args).output().expect("run view det");
        let code = out.status.code();
        (code, json(&out))
    };

    let (c1, v1) = run_w("1", &[]);
    assert_eq!(c1, Some(12), "w=1 should find Inv violation: {v1}");
    assert!(v1["trace"].is_array(), "w=1 should include trace: {v1}");
    for w in ["4", "8"] {
        let (cw, vw) = run_w(w, &[]);
        assert_eq!(cw, c1, "exit mismatch w={w}: {vw} vs {v1}");
        assert_eq!(vw["trace"], v1["trace"], "trace mismatch w={w}");
    }

    // Passing VIEW run also matches exact distinct & generated counts across workers.
    let pass_cfg = dir.path().join("ViewDetPass.cfg");
    fs::write(
        &pass_cfg,
        "INIT Init\nNEXT Next\nVIEW View\nCHECK_DEADLOCK FALSE\n",
    )
    .expect("write pass cfg");
    let run_pass = |w: &str| -> (Option<i32>, Value) {
        let out = warpspec(&[
            "check",
            arg(&spec),
            arg(&pass_cfg),
            "--cpu",
            "--cpu-backend",
            "jit",
            "--threads",
            w,
            "--json",
        ])
        .output()
        .expect("run view pass");
        (out.status.code(), json(&out))
    };
    let (p1, pv1) = run_pass("1");
    assert_eq!(p1, Some(0), "passing VIEW w=1: {pv1}");
    for w in ["4", "8"] {
        let (pw, pvw) = run_pass(w);
        assert_eq!(pw, p1, "passing VIEW exit w={w}: {pvw}");
        assert_eq!(
            pvw["stats"]["distinct"], pv1["stats"]["distinct"],
            "passing VIEW distinct w={w}: {pvw}"
        );
        assert_eq!(
            pvw["stats"]["generated"], pv1["stats"]["generated"],
            "passing VIEW generated w={w}: {pvw}"
        );
    }

    // TLC's `-continue` generates 125 states, keeps 70 and reports Inv once. It exits 0 there, as
    // `warpspec tlc` does, where `check --continue` exits 12
    let step = |action: &str, b: &str| (json!(action), json!({"a": "3", "b": b}));
    let path = [
        step("Initial predicate", "0"),
        step("Step", "1"),
        step("Step", "2"),
    ];
    let walk = |trace: &Value| -> Vec<(Value, Value)> {
        (trace.as_array().expect("a trace").iter())
            .map(|state| (state["action"].clone(), state["tla"].clone()))
            .collect()
    };
    for backend in crate::harness::active_backends(&["jit", "rustc", "interp"]) {
        for w in ["1", "4", "8"] {
            let out = warpspec(&[
                "check",
                arg(&spec),
                arg(&cfg_path),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                w,
                "--json",
                "--continue",
            ])
            .output()
            .expect("run view continue");
            let v = json(&out);
            let at = format!("--continue on {backend} w={w}: {v}");
            assert_eq!(out.status.code(), Some(12), "{at}");
            assert_eq!(v["result"], "violation", "{at}");
            assert_eq!(v["cpu_backend"], backend, "{at}");
            assert_eq!(counts(&v), (70, 125, 3), "{at}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}");
            assert_eq!(walk(&v["trace"]), path, "{at}");
            let violations = v["violations"].as_array().expect("the violations");
            assert_eq!(violations.len(), 1, "{at}");
            assert_eq!(violations[0]["name"], "Inv", "{at}");
            assert_eq!(violations[0]["states"], 1, "{at}");
            assert_eq!(walk(&violations[0]["trace"]), path, "{at}");
        }
        let out = warpspec(&[
            "tlc",
            "-continue",
            "--cpu-backend",
            backend,
            "-config",
            arg(&cfg_path),
            arg(&spec),
        ])
        .output()
        .expect("run tlc view continue");
        let text = harness::stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {text}");
        assert_eq!(
            text.matches("Error: Invariant Inv is violated.").count(),
            1,
            "{backend}: {text}"
        );
        assert!(
            text.contains("125 states generated, 70 distinct states found, 0 states left on queue"),
            "{backend}: {text}"
        );
    }
}

/// Multi-worker compiled BFS across `-w 1`, `-w 4`, `-w 8` under exact, `--compact`, and
/// `--spill` must agree on first-error verdict, counts, and shortest trace when multiple
/// states on the same BFS level violate different invariants.
#[test]
fn compiled_multi_violation_is_deterministic_across_workers_and_storage() {
    let dir = tempfile::tempdir().expect("tempdir");
    let tla = r#"---- MODULE MultiViolDet ----
EXTENDS Integers
VARIABLES x, y

Init == x \in 0..31 /\ y = 0
Next == y = 0 /\ y' = 1 /\ x' = x

InvLow == ~(y = 1 /\ x = 5)
InvHigh == ~(y = 1 /\ x = 25)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT InvLow\nINVARIANT InvHigh\nCHECK_DEADLOCK FALSE\n";
    let (spec, cfg_path) = write_files(dir.path(), "MultiViolDet", tla, cfg);
    let spill_dir = dir.path().join("spill");
    fs::create_dir_all(&spill_dir).expect("spill dir");

    let run_case = |w: &str, mode: &[&str]| -> (Option<i32>, Value) {
        let mut args = vec![
            "check",
            arg(&spec),
            arg(&cfg_path),
            "--cpu",
            "--cpu-backend",
            "jit",
            "--threads",
            w,
            "--json",
        ];
        args.extend_from_slice(mode);
        let out = warpspec(&args).output().expect("run multi viol");
        (out.status.code(), json(&out))
    };

    let (base_code, base_v) = run_case("1", &[]);
    assert_eq!(base_code, Some(12), "{base_v}");
    for mode in [
        &[][..],
        &["--compact", "1024"][..],
        &["--compact", "1024", "--spill", arg(&spill_dir)][..],
    ] {
        for w in ["1", "4", "8"] {
            let (code, v) = run_case(w, mode);
            assert_eq!(code, base_code, "mode={mode:?} w={w}: {v}");
            assert_eq!(
                v["violation"]["name"], base_v["violation"]["name"],
                "mode={mode:?} w={w}: {v}"
            );
            assert_eq!(v["trace"], base_v["trace"], "mode={mode:?} w={w}: {v}");
        }
    }
}

/// Undefined `ALIAS` in a cfg must not reject the check at config load time: a passing run
/// exits 0, and a failing run exits with the violation code and emits `_ALIASEvalError` on
/// each counterexample state (matching TLC).
#[test]
fn undefined_alias_matches_tlc_when_passing_and_violating() {
    let dir = tempfile::tempdir().expect("tempdir");
    let tla = r#"---- MODULE MissingAliasSpec ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
InvOk == x <= 2
InvBad == x < 2
====
"#;
    let (spec, ok_cfg) = write_files(
        dir.path(),
        "MissingAliasSpec",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT InvOk\nCHECK_DEADLOCK FALSE\nALIAS DoesNotExist\n",
    );
    let bad_cfg = dir.path().join("MissingAliasBad.cfg");
    fs::write(
        &bad_cfg,
        "INIT Init\nNEXT Next\nINVARIANT InvBad\nCHECK_DEADLOCK FALSE\nALIAS DoesNotExist\n",
    )
    .expect("write bad cfg");

    for backend in ["auto", "jit", "interp"] {
        let out_ok = tier0(&[
            "check",
            arg(&spec),
            arg(&ok_cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--no-cache",
            "--json",
        ])
        .output()
        .expect("run ok");
        let v_ok = json(&out_ok);
        assert_eq!(out_ok.status.code(), Some(0), "{backend} ok: {v_ok}");
        assert_eq!(counts(&v_ok), (3, 3, 3), "{backend} ok: {v_ok}");

        let out_bad = tier0(&[
            "check",
            arg(&spec),
            arg(&bad_cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--no-cache",
            "--json",
        ])
        .output()
        .expect("run bad");
        let v_bad = json(&out_bad);
        assert_eq!(out_bad.status.code(), Some(12), "{backend} bad: {v_bad}");
        let err_field = v_bad["trace"][0]["tla"]["_ALIASEvalError"]
            .as_str()
            .unwrap_or_default();
        assert!(
            err_field.contains("The alias DoesNotExist specified in the configuration file"),
            "{backend} bad: {v_bad}"
        );
    }
}

/// Lazy `RandomSubset` over large intervals, Cartesian products, and function sets must not
/// enumerate the base set, and passing a random draw to a user operator must be call-by-need
/// like TLC (cached on first reference within one call, never evaluated if unused).
#[test]
fn lazy_random_subset_and_call_by_need_match_tlc() {
    let dir = tempfile::tempdir().expect("tempdir");
    let tla = r#"---- MODULE LazyRand ----
EXTENDS Integers, FiniteSets, Randomization, TLC

Product == (1..200) \X (1..200) \X (1..200)
SingletonOf(T, S) == T \subseteq S /\ T # {} /\ \A x, y \in T : x = y
Same(v) == v = v
Ignore(v) == TRUE
Guard(c, v) == IF c THEN v ELSE 0

ASSUME SingletonOf(RandomSubset(1, 1..3), 1..3)
ASSUME SingletonOf(RandomSubset(1, 1..2147483647), 1..2147483647)
ASSUME Cardinality(RandomSubset(100, Product)) = 100
ASSUME RandomSubset(100, Product) \subseteq Product
ASSUME RandomSubset(100, Product) \subseteq [1..3 -> 1..200]
ASSUME Same(RandomElement(1..1000000))
ASSUME Same(RandomSubset(1, 1..1000000))
ASSUME Ignore(RandomElement({}))
ASSUME Guard(FALSE, RandomElement({})) = 0

VARIABLE x
Init == x \in RandomSubset(10, [1..9 -> 1..10])
Next == UNCHANGED x
====
"#;
    let (spec, cfg) = write_files(dir.path(), "LazyRand", tla, "INIT Init\nNEXT Next\n");

    // Call-by-need ASSUMEs must pass on compiled jit, auto, and interp alike.
    let (cbn_spec, cbn_cfg) = write_files(
        dir.path(),
        "CallByNeed",
        r#"---- MODULE CallByNeed ----
EXTENDS Integers, FiniteSets, Randomization, TLC

Same(v) == v = v
Ignore(v) == TRUE
Guard(c, v) == IF c THEN v ELSE 0

ASSUME Same(RandomElement(1..1000000))
ASSUME Same(RandomSubset(1, 1..1000000))
ASSUME Ignore(RandomElement({}))
ASSUME Guard(FALSE, RandomElement({})) = 0

VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
"#,
        "INIT Init\nNEXT Next\n",
    );
    for backend in ["jit", "auto", "interp"] {
        let out = tier0(&[
            "check",
            arg(&cbn_spec),
            arg(&cbn_cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--no-cache",
            "--json",
        ])
        .output()
        .expect("run call-by-need");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "CallByNeed {backend}: {v}");
    }

    for backend in ["auto", "interp"] {
        let out = tier0(&[
            "check",
            arg(&spec),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--no-cache",
            "--json",
        ])
        .output()
        .expect("run lazy rand");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(v["stats"]["distinct"], 10, "{backend}: {v}");
    }

    // --continue on a successor state stops at the first failing invariant (matching TLC)
    // and emits the full `violations` list with traces in JSON across both jit and interp.
    let (cont_spec, cont_cfg) = write_files(
        dir.path(),
        "ContFirstInv",
        r#"---- MODULE ContFirstInv ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
InvA == x # 2
InvB == x # 2
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT InvA\nINVARIANT InvB\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in ["jit", "interp"] {
        let out = tier0(&[
            "check",
            arg(&cont_spec),
            arg(&cont_cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--continue",
            "--json",
        ])
        .output()
        .expect("run cont first inv");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "{backend}: {v}");
        let viols = v["violations"]
            .as_array()
            .unwrap_or_else(|| panic!("{backend}: expected violations array: {v}"));
        assert_eq!(
            viols.len(),
            1,
            "{backend}: successor must stop at first failing invariant: {v}"
        );
        assert_eq!(viols[0]["name"], "InvA", "{backend}: {v}");
        assert!(
            viols[0]["trace"].is_array(),
            "{backend}: violation entry must include trace: {v}"
        );
    }
}

/// `_POSSIBLE` predicates combined with `TLCSet`/`TLCGet` must run in-order on the CPU
/// labeled search, matching TLC's counts and postconditions (`DieHardTLA` pattern).
#[test]
fn possible_predicates_with_tlc_registers_match_tlc() {
    let dir = tempfile::tempdir().expect("tempdir");
    let tla = r#"---- MODULE PossibleRegs ----
EXTENDS Integers, TLC, _Possible
VARIABLE x
Init == x = 0 /\ TLCSet(42, 0)
Next == x < 3 /\ x' = x + 1 /\ TLCSet(42, TLCGet(42) + 1)
Spec == Init /\ [][Next]_x
ReachedTwo == x = 2
Stepped == x' = x + 1
CheckPossible == _Counts["ReachedTwo"] = 1 /\ _Counts["Stepped"] = 3
====
"#;
    let cfg = "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n_POSSIBLE ReachedTwo Stepped\nPOSTCONDITION CheckPossible\n";
    let (spec, cfg_path) = write_files(dir.path(), "PossibleRegs", tla, cfg);

    let out = tier0(&[
        "check",
        arg(&spec),
        arg(&cfg_path),
        "--cpu",
        "--no-cache",
        "--json",
    ])
    .output()
    .expect("run possible regs");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(counts(&v), (4, 4, 4), "{v}");
}

/// 31+ `SF` fairness conjuncts overflow TLC's 32-bit DNF count, an artificial limit where TLC
/// exits 255. The 36 copies are one SF_x(Next), so the property holds
#[test]
fn strong_fairness_past_tlcs_dnf_limit_gives_the_sound_answer() {
    let dir = tempfile::tempdir().expect("tempdir");
    let tla = r#"---- MODULE SfLimit ----
EXTENDS Integers
VARIABLE x
Init == x = FALSE
Next == x' \in BOOLEAN
Spec == Init /\ [][Next]_x /\ \A i \in 1..6 : \A j \in 1..6 : SF_x(Next)
Prop == <>[](x \in BOOLEAN)
====
"#;
    let (spec, cfg) = write_files(
        dir.path(),
        "SfLimit",
        tla,
        "SPECIFICATION Spec\nPROPERTY Prop\n",
    );

    for backend in ["auto", "jit", "interp"] {
        let out = tier0(&[
            "check",
            arg(&spec),
            arg(&cfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--no-cache",
            "--json",
        ])
        .output()
        .expect("run sf limit");
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (2, 5, 2), "{backend}: {v}");
    }
}

/// Regression tests for tier-0 simulation (`mode="simulate"`, empty Init stop, `--replay`,
/// `-simulate file=` format) and tier-0 conform object key bijection.
#[test]
fn tier0_simulation_mode_empty_init_replay_and_conform_bijection() {
    let dir = tempfile::tempdir().expect("tempdir");

    // 1. Empty Init under --simulate stops with an error instead of claiming traces completed.
    let (empty_spec, empty_cfg) = write_files(
        dir.path(),
        "EmptySim",
        "---- MODULE EmptySim ----\nVARIABLE x\nInit == x \\in {}\nNext == UNCHANGED x\n====\n",
        "INIT Init\nNEXT Next\n",
    );
    let out = tier0(&[
        "check",
        arg(&empty_spec),
        arg(&empty_cfg),
        "--cpu-backend",
        "interp",
        "--simulate",
        "--num-traces",
        "3",
        "--depth",
        "2",
        "--seed",
        "1",
        "--json",
    ])
    .output()
    .expect("run empty sim");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "empty Init must stop: {v}");

    // 2. TLCGet("config").mode == "simulate" and --replay 2 work on tier-0 --simulate.
    let (mode_spec, mode_cfg) = write_files(
        dir.path(),
        "SimMode",
        r#"---- MODULE SimMode ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == TLCGet("config").mode = "simulate"
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let out = tier0(&[
        "check",
        arg(&mode_spec),
        arg(&mode_cfg),
        "--cpu-backend",
        "interp",
        "--simulate",
        "--replay",
        "2",
        "--depth",
        "3",
        "--seed",
        "7",
        "--json",
    ])
    .output()
    .expect("run sim mode replay");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "sim mode replay: {v}");
    assert_eq!(v["simulation"]["traces_completed"], 1, "{v}");

    // 3. Conform object matching requires a bijection: (m :> 0 @@ "m" :> 0) must NOT match
    //    {"m": 0, "unused": 0}.
    let (bij_spec, bij_cfg) = write_files(
        dir.path(),
        "FunBij",
        "---- MODULE FunBij ----\nEXTENDS TLC\nCONSTANT m\nVARIABLE f\nInit == f = (m :> 0 @@ \"m\" :> 0)\nNext == UNCHANGED f\n====\n",
        "CONSTANT m = m\nINIT Init\nNEXT Next\n",
    );
    let log = dir.path().join("bij.jsonl");
    fs::write(&log, "{\"f\": {\"m\": 0, \"unused\": 0}}\n").expect("write log");
    let out = tier0(&[
        "conform",
        arg(&bij_spec),
        arg(&bij_cfg),
        arg(&log),
        "--cpu-backend",
        "interp",
        "--json",
    ])
    .output()
    .expect("run conform bijection");
    let v = json(&out);
    assert_eq!(
        out.status.code(),
        Some(20),
        "must reject non-bijective key match: {v}"
    );

    // 4. Tier-0 --simulate restores TLCGet("level") between sibling disjuncts.
    let (lvl_spec, lvl_cfg) = write_files(
        dir.path(),
        "SimLevelRestore",
        r#"---- MODULE SimLevelRestore ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == (x' = 1) \/ (TLCGet("level") = 1 /\ x' = 2)
Inv == x # 2
====
"#,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    let out = tier0(&[
        "check",
        arg(&lvl_spec),
        arg(&lvl_cfg),
        "--cpu-backend",
        "interp",
        "--simulate",
        "--num-traces",
        "1",
        "--depth",
        "2",
        "--seed",
        "1",
        "--json",
    ])
    .output()
    .expect("run sim level restore");
    let v = json(&out);
    assert_eq!(
        out.status.code(),
        Some(12),
        "level restore must catch Inv violation: {v}"
    );

    // 5. Tier-0 --simulate refuses out-of-range --replay and writes block-assigned behavior files.
    let out = tier0(&[
        "check",
        arg(&mode_spec),
        arg(&mode_cfg),
        "--cpu-backend",
        "interp",
        "--simulate",
        "--num-traces",
        "3",
        "--replay",
        "5",
        "--depth",
        "2",
        "--seed",
        "1",
        "--json",
    ])
    .output()
    .expect("run sim out-of-range replay");
    assert_eq!(
        out.status.code(),
        Some(1),
        "out-of-range --replay must stop: {}",
        String::from_utf8_lossy(&out.stdout)
    );

    let sim_prefix = dir.path().join("beh");
    let sim_arg = format!("num=5,file={}", sim_prefix.display());
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "tlc",
            "-simulate",
            &sim_arg,
            "-workers",
            "2",
            "-depth",
            "2",
            "-seed",
            "3",
            "-config",
            arg(&mode_cfg),
            arg(&mode_spec),
        ])
        .env("WARPSPEC_CPU_BACKEND", "interp")
        .output()
        .expect("run sim dump files");
    assert_eq!(
        out.status.code(),
        Some(0),
        "sim dump files: stdout={} stderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    for suffix in ["_0_0", "_0_1", "_1_0", "_1_1", "_1_2"] {
        let p = dir.path().join(format!("beh{suffix}"));
        let body = fs::read_to_string(&p)
            .unwrap_or_else(|e| panic!("missing expected sim dump {}: {e}", p.display()));
        assert!(
            body.contains("STATE_1 =="),
            "expected valid TLA+ STATE_1 in {}: {body}",
            p.display()
        );
    }

    // 6. Lazy function constructor application with effectful key does not eagerly evaluate
    //    unvisited domain entries.
    let (lazy_spec, lazy_cfg) = write_files(
        dir.path(),
        "LazyAppKey",
        r#"---- MODULE LazyAppKey ----
EXTENDS Integers, TLC
F(n) == [x \in 0..1 |-> IF x = 0 THEN n ELSE 1 \div 0]
ASSUME F(42)[Print("key_eval", 0)] = 42
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
"#,
        "INIT Init\nNEXT Next\n",
    );
    let out = tier0(&[
        "check",
        arg(&lazy_spec),
        arg(&lazy_cfg),
        "--cpu-backend",
        "interp",
        "--json",
    ])
    .output()
    .expect("run lazy app key");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "lazy effectful key: {v}");
}
