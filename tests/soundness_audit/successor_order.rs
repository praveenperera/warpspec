//! The order a loop over a runtime domain tries its cases in, which picks the state a VIEW
//! keeps, the trace TLC reports and the first error a search meets. An `\E` whose body forks
//! once walked the whole domain for each branch in turn, where TLC tries every branch at a
//! member before the next member; a multi-bound `\E` varied the first bound slowest, where TLC
//! varies it fastest; and an `ENABLED` over `SUBSET` searched the subsets in numeric order,
//! where TLC searches the smallest first. A body that forks now unrolls, multi-bound
//! enumeration varies the first bound fastest, and a witness search over a powerset unrolls in
//! TLC's order. An action-level `\A` over a runtime domain walked its members in value order,
//! where TLC takes the first, then the rest last first; it now forks on the first member
//! wherever two members may each fork, an instance can raise an error, or the body stages a
//! runtime effect or register read. A packed loop over `SUBSET` counted its submasks up, where
//! TLC walks the smallest subsets first; it now steps in TLC's order (`subset_next`). A set of
//! strings was taken in text order, where TLC takes them by when it interned each; it is now
//! taken in TLC's order, and refused where that is not known. Init, and a set of records,
//! functions, tuples or subsets over strings, took them in text order too; every set an
//! `x \in S` enumerates, in Init and in Next, now comes in TLC's order. An action-level `\A` over a set
//! of interned values with an effect walks its runtime loop first-then-reverse, as TLC does

use serde_json::{Value, json};

use crate::gen_error_class::{Answer, Decline, EVERY_BACKEND, forced};
use crate::harness::{counts, json, repo, run};
use crate::support::{BACKENDS, arg};

/// The exit code and report of checking specs/regress/`spec` with `cfg` on `backend`, with
/// `extra` arguments
fn check_with(spec: &str, cfg: &str, backend: &str, extra: &[&str]) -> (Option<i32>, Value) {
    let tla = repo().join(format!("specs/regress/{spec}.tla"));
    let conf = repo().join(format!("specs/regress/{cfg}.cfg"));
    let mut args = vec![
        "check",
        arg(&tla),
        arg(&conf),
        "--cpu",
        "--threads",
        "1",
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    (out.status.code(), json(&out))
}

/// The exit code and report of checking specs/regress/`spec` with `cfg` on `backend`
fn check(spec: &str, cfg: &str, backend: &str) -> (Option<i32>, Value) {
    check_with(spec, cfg, backend, &[])
}

/// TLC reports Unmoved on y = 1, B's successor at member 1, before A's at member 2
/// (results/tlc/regress/member_order_trace-w1.log)
#[test]
fn branches_of_one_member_come_before_the_next_member() {
    for backend in BACKENDS {
        let (code, v) = check("MemberOrder", "MemberOrderTrace", backend);
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(v["violation"]["property"], "Unmoved", "{backend}: {v}");
        let ys: Vec<Value> = v["trace"]
            .as_array()
            .unwrap_or_else(|| panic!("a trace: {v}"))
            .iter()
            .map(|s| s["vars"]["y"].clone())
            .collect();
        assert_eq!(ys, [json!(0), json!(1)], "{backend}: {v}");
    }
    // under the VIEW, y = 1 is the view's state, so Inv holds: TLC's 5 states generated, 2
    // distinct, depth 2 (results/tlc/regress/member_order-w1.log); only rustc checks a VIEW
    let (code, v) = check("MemberOrder", "MemberOrder", "rustc");
    assert_eq!(code, Some(0), "{v}");
    assert_eq!(counts(&v), (2, 5, 2), "{v}");
}

/// A branching conjunct after an `\E` over a 257-member runtime set must still try its
/// branches per member before advancing to the next member: TLC exits 12 on `(0, 0) -> (1, 1)`
/// without VIEW, and exits 0 with 3 generated, 2 distinct, depth 2 under VIEW
#[test]
fn branching_conjunct_after_member_loop_preserves_tlc_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    let spill = spill.to_str().expect("a UTF-8 path");
    let modes: &[&[&str]] = &[
        &[],
        &["--compact", "16"],
        &["--compact", "16", "--spill", spill, "--spill-ram", "1024"],
    ];
    for backend in BACKENDS {
        for &mode in modes {
            let at = format!("MemberSuffix {backend} {mode:?}");
            let (code, v) = check_with("MemberSuffix", "MemberSuffix", backend, mode);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            let xy: Vec<(Value, Value)> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("a trace: {v}"))
                .iter()
                .map(|s| (s["vars"]["x"].clone(), s["vars"]["y"].clone()))
                .collect();
            assert_eq!(
                xy,
                [(json!(0), json!(0)), (json!(1), json!(1))],
                "{at}: {v}"
            );
        }
    }
    // under VIEW V, (1, 1) arrives before (2, 2), so view 1 keeps y = 1 and Inv holds on
    // both CPU backends; compact and safety spill refuse VIEW
    for backend in BACKENDS {
        for &mode in modes {
            let at = format!("MemberSuffixView {backend} {mode:?}");
            let (code, v) = check_with("MemberSuffixView", "MemberSuffixView", backend, mode);
            if mode.is_empty() {
                assert_eq!(code, Some(0), "{at}: {v}");
                assert_eq!(counts(&v), (2, 3, 2), "{at}: {v}");
            } else {
                assert_eq!(code, Some(1), "{at}: {v}");
                assert!(
                    v["error"]["message"]
                        .as_str()
                        .is_some_and(|m| m.contains("VIEW")),
                    "{at}: {v}"
                );
            }
        }
    }
}

/// TLC finds the witness {3} before it tests {1, 2}: 3 states generated, 2 distinct, depth 2
/// (results/tlc/regress/witness_powerset_order-w1.log)
#[test]
fn a_powerset_witness_search_tries_smaller_subsets_first() {
    for backend in BACKENDS {
        let (code, v) = check("WitnessPowersetOrder", "WitnessPowersetOrder", backend);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(counts(&v), (2, 3, 2), "{backend}: {v}");
    }
}

/// The `(x, y)` of each state of the safety trace in `v`
fn xy_trace(v: &Value) -> Vec<(Value, Value)> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| (s["vars"]["x"].clone(), s["vars"]["y"].clone()))
        .collect()
}

/// TLC walks `\A i \in 1..n` over a runtime `n` as member 1, then the rest last first (3, 2),
/// so member 3's `y'` forks outside member 2's `x'` and `(x, y) = (1, 0)` comes before
/// `(0, 1)`. BadSum fails at `(1, 0)` (results/tlc/regress/view_forall_order_trace-w1.log);
/// under the VIEW, `(1, 0)` stands for the view `<<1, 1>>`, so its stutter violates P: 8
/// states generated, 4 distinct, depth 2 (results/tlc/regress/view_forall_order-w1.log).
/// TLC gives both under `-fp 0` and `-fp 34`. Value order kept `(0, 1)` there and passed P
#[test]
fn a_runtime_forall_forks_in_tlcs_member_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    let spill = spill.to_str().expect("a UTF-8 path");
    let modes: &[&[&str]] = &[
        &[],
        &["--compact", "16"],
        &["--compact", "16", "--spill", spill, "--spill-ram", "256"],
    ];
    for backend in BACKENDS {
        for &mode in modes {
            let at = format!("ViewForallOrderTrace {backend} {mode:?}");
            let (code, v) = check_with("ViewForallOrder", "ViewForallOrderTrace", backend, mode);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "BadSum", "{at}: {v}");
            assert_eq!(
                xy_trace(&v),
                [(json!(0), json!(0)), (json!(1), json!(0))],
                "{at}: {v}"
            );
        }
    }
    // VIEW liveness runs on every CPU backend, and liveness spills its graph rather than the search
    let modes: &[&[&str]] = &[&[], &["--spill", spill, "--spill-ram", "256"]];
    for backend in BACKENDS {
        for &mode in modes {
            let at = format!("ViewForallOrder {backend} {mode:?}");
            let (code, v) = check_with("ViewForallOrder", "ViewForallOrder", backend, mode);
            assert_eq!(code, Some(13), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "P", "{at}: {v}");
            assert_eq!(counts(&v), (4, 8, 2), "{at}: {v}");
            let lasso = &v["lasso_trace"];
            let states: Vec<(Value, Value, Value)> = ["stem", "cycle"]
                .iter()
                .flat_map(|k| {
                    lasso[k]
                        .as_array()
                        .unwrap_or_else(|| panic!("a lasso trace: {v}"))
                        .clone()
                })
                .map(|s| {
                    (
                        s["action"].clone(),
                        s["vars"]["x"].clone(),
                        s["vars"]["y"].clone(),
                    )
                })
                .collect();
            assert_eq!(
                states,
                [
                    (json!("Initial predicate"), json!(0), json!(0)),
                    (json!("Step"), json!(1), json!(0)),
                ],
                "{at}: {v}"
            );
            assert_eq!(lasso["back_to"]["action"], "Stuttering", "{at}: {v}");
        }
    }
}

/// An action-level `\A` stopped at the first false member in value order, so a check passed
/// where TLC meets an error at a member it takes before. TLC takes the first context and then
/// the last back to the second, so which of the false member and the failing one decides
/// depends on both places. Each row names the domain, the failing context, the false one, and
/// whether TLC meets the error first
#[test]
fn a_runtime_forall_meets_the_error_tlc_meets() {
    let three = |f: fn(u32) -> String| [1, 2, 3].map(f);
    let pairs = |n: &str| three(|i| i.to_string()).map(|i| format!("m = {i} /\\ {n} = {i}"));
    let domains = [
        ("1..3", "m \\in S", three(|i| format!("m = {i}"))),
        (
            "1..3",
            "m \\in 1..Cardinality(S)",
            three(|i| format!("m = {i}")),
        ),
        (
            "{i * 70 : i \\in 1..3}",
            "m \\in S",
            three(|i| format!("m = {}", i * 70)),
        ),
        (
            "{<<i, {i}>> : i \\in 1..3}",
            "m \\in S",
            three(|i| format!("m[1] = {i}")),
        ),
        ("1..3", "m \\in S, n \\in S", pairs("n")),
    ];
    let order = [(1, 2, false), (2, 1, true), (0, 2, true), (2, 0, false)];
    let dir = tempfile::tempdir().expect("a temp dir");
    for (at, (full, bind, members)) in domains.iter().enumerate() {
        for (fails, lies, error) in order {
            let module = format!("ForallMeets{at}{fails}{lies}");
            let body = format!(
                "---- MODULE {module} ----\nEXTENDS Integers, Sequences, FiniteSets\n\
                 VARIABLES x, S\nFull == {full}\n\
                 Init == x = 0 /\\ S \\in {{Full, {{CHOOSE q \\in Full : TRUE}}}}\n\
                 Next == /\\ Cardinality(S) > 1 /\\ x = 0\n        \
                 /\\ \\A {bind} : IF {} THEN <<TRUE>>[x + 2] ELSE ~({})\n        \
                 /\\ x' = 1 /\\ S' = S\n====\n",
                members[fails], members[lies]
            );
            let spec = dir.path().join(format!("{module}.tla"));
            let conf = spec.with_extension("cfg");
            std::fs::write(&spec, body).expect("the spec");
            std::fs::write(&conf, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").expect("the cfg");
            for backend in BACKENDS {
                let args = ["check", arg(&spec), arg(&conf), "--cpu", "--threads", "1"];
                let out = run(&[&args[..], &["--cpu-backend", backend, "--json"]].concat());
                let (code, v) = (out.status.code(), json(&out));
                let at = format!("{module} over {bind} on {backend}");
                assert_eq!(code, Some(if error { 75 } else { 0 }), "{at}: {v}");
                assert_eq!(counts(&v), (2, 2, 1), "{at}: {v}");
            }
        }
    }
}

/// TLC varies the first bound fastest in a multi-bound action `\E i \in 0..1, j \in 0..1`,
/// so `(x, y) = (1, 0)` is generated before `(0, 1)`. Without VIEW, BadSum fails on `(1, 0)`
/// (results/tlc/regress/view_bounds_trace-w1.log); under VIEW V, `(1, 0)` stands for view
/// `<<1, 1>>`, so its stutter violates P: 8 states generated, 4 distinct, depth 2
/// (results/tlc/regress/view_bounds_order-w1.log)
#[test]
fn multi_bound_action_exists_preserves_tlc_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    let spill = spill.to_str().expect("a UTF-8 path");
    let dot = dir.path().join("bounds.dot");
    let dot = dot.to_str().expect("a UTF-8 path");
    let modes: &[&[&str]] = &[
        &[],
        &["--compact", "16"],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill",
            spill,
            "--spill-ram",
            "0",
        ],
    ];
    for backend in BACKENDS {
        for &mode in modes {
            let at = format!("ViewBoundsTrace {backend} {mode:?}");
            let (code, v) = check_with("ViewBoundsOrder", "ViewBoundsTrace", backend, mode);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "BadSum", "{at}: {v}");
            assert_eq!(
                xy_trace(&v),
                [(json!(0), json!(0)), (json!(1), json!(0))],
                "{at}: {v}"
            );
        }
    }
    let view_modes: &[&[&str]] = &[
        &[],
        &["--spill", spill, "--spill-ram", "0"],
        &["--coverage", "--dump-dot", dot],
    ];
    for backend in BACKENDS {
        for &mode in view_modes {
            let at = format!("ViewBoundsOrder {backend} {mode:?}");
            let (code, v) = check_with("ViewBoundsOrder", "ViewBoundsOrder", backend, mode);
            assert_eq!(code, Some(13), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "P", "{at}: {v}");
            assert_eq!(counts(&v), (4, 8, 2), "{at}: {v}");
            let lasso = &v["lasso_trace"];
            let states: Vec<(Value, Value, Value)> = ["stem", "cycle"]
                .iter()
                .flat_map(|k| {
                    lasso[k]
                        .as_array()
                        .unwrap_or_else(|| panic!("a lasso trace: {at}: {v}"))
                        .clone()
                })
                .map(|s| {
                    (
                        s["action"].clone(),
                        s["vars"]["x"].clone(),
                        s["vars"]["y"].clone(),
                    )
                })
                .collect();
            assert_eq!(
                states,
                [
                    (json!("Initial predicate"), json!(0), json!(0)),
                    (json!("Step"), json!(1), json!(0)),
                ],
                "{at}: {v}"
            );
            assert_eq!(lasso["back_to"]["action"], "Stuttering", "{at}: {v}");
        }
    }
}

/// TLC walks `\A i \in 1..n` over a runtime `n` as member 1, then the rest last first (3, 2),
/// so `TLCSet(1, i)` leaves 2 in register 1 rather than 3, and `Inv` fails at `x = 1, n = 3`
/// whether the prime is inside the `\A` (results/tlc/regress/forall_register-w1.log) or after
/// a primeless `\A` (results/tlc/regress/forall_register_before-w1.log, which also prints
/// `1, 3, 2`). Compact and spill refuse `TLCSet`
#[test]
fn a_runtime_forall_with_effects_follows_tlcs_member_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill = dir.path().join("spill");
    let spill = spill.to_str().expect("a UTF-8 path");
    let refused_modes: &[&[&str]] = &[
        &["--compact", "16"],
        &[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill",
            spill,
            "--spill-ram",
            "0",
        ],
    ];
    for cfg in ["ForallRegister", "ForallRegisterBefore"] {
        for backend in EVERY_BACKEND {
            let at = format!("{cfg} {backend} exact");
            let (code, v) = check("ForallRegister", cfg, backend);
            if forced(backend) {
                Decline::Effects.assert(&at, code, &v);
            } else {
                // StepBefore prints its members in the search and in each of the two walks that
                // rebuild the trace
                let prints = match cfg {
                    "ForallRegisterBefore" => ["1", "3", "2"].repeat(3),
                    _ => Vec::new(),
                };
                let answer = Answer::new(12, (2, 2, 2))
                    .prints(&prints)
                    .trace(&["n = 3, x = 0", "n = 3, x = 1"]);
                answer.assert(&at, code, &v);
                assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            }
            if backend == "interp" {
                continue;
            }
            for &mode in refused_modes {
                let at = format!("{cfg} {backend} {mode:?}");
                let (code, v) = check_with("ForallRegister", cfg, backend, mode);
                Decline::Effects.assert(&at, code, &v);
            }
        }
    }
}

/// The modes a safety check runs in on both CPU backends: exact, compact, and compact with
/// a spilled table, under `dir`
fn safety_modes(dir: &std::path::Path) -> Vec<Vec<String>> {
    let spill = dir
        .join("spill")
        .to_str()
        .expect("a UTF-8 path")
        .to_string();
    let s = |xs: &[&str]| xs.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    vec![
        s(&[]),
        s(&["--compact", "64"]),
        s(&[
            "--compact",
            "16",
            "--slots",
            "64",
            "--spill",
            &spill,
            "--spill-ram",
            "0",
        ]),
    ]
}

/// The modes a VIEW liveness check runs in on the rustc runner: exact, a spilled liveness
/// graph, the labeled search, `--no-trace` and `--tlc-ints`, under `dir`
fn view_modes(dir: &std::path::Path) -> Vec<Vec<String>> {
    let spill = dir
        .join("spill")
        .to_str()
        .expect("a UTF-8 path")
        .to_string();
    let dot = dir
        .join("graph.dot")
        .to_str()
        .expect("a UTF-8 path")
        .to_string();
    let s = |xs: &[&str]| xs.iter().map(|x| x.to_string()).collect::<Vec<_>>();
    vec![
        s(&[]),
        s(&["--spill", &spill, "--spill-ram", "256"]),
        s(&["--coverage", "--dump-dot", &dot]),
        s(&["--no-trace"]),
        s(&["--tlc-ints"]),
    ]
}

/// Each state's `var` along a lasso's stem and cycle, and the action the cycle goes back by
fn lasso_of(v: &Value, var: &str) -> (Vec<Value>, Value) {
    let lasso = &v["lasso_trace"];
    let states = ["stem", "cycle"]
        .iter()
        .flat_map(|k| lasso[k].as_array().cloned().unwrap_or_default())
        .map(|s| s["vars"][var].clone())
        .collect();
    (states, lasso["back_to"]["action"].clone())
}

/// Each state's `var` along the safety trace in `v`
fn trace_of(v: &Value, var: &str) -> Vec<Value> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| s["vars"][var].clone())
        .collect()
}

/// TLC walks `SUBSET s` by size, then member by member (`SubsetValue.elementsNormalized`),
/// so `{3}` comes before `{1, 2}`; the packed loop once counted submasks up, taking `{1, 2}`
/// first. Without the VIEW, BothGood first fails on `x = 1` (results/tlc/regress/
/// view_powerset_trace-w1.log); under VIEW V the two subsets share a view, TLC keeps `x = 1`
/// and P fails on `x = 0 -> x = 1` then stuttering, with 35 states generated, 3 distinct,
/// depth 2 (results/tlc/regress/view_powerset_order-w1.log), where the check passed
#[test]
fn a_powerset_successor_walk_follows_tlcs_subset_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for backend in BACKENDS {
        for mode in safety_modes(dir.path()) {
            let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
            let at = format!("ViewPowersetTrace {backend} {mode:?}");
            let (code, v) = check_with("ViewPowersetOrder", "ViewPowersetTrace", backend, &mode);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "BothGood", "{at}: {v}");
            assert_eq!(trace_of(&v, "x"), [json!(0), json!(1)], "{at}: {v}");
        }
    }
    for mode in view_modes(dir.path()) {
        let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
        let at = format!("ViewPowersetOrder rustc {mode:?}");
        let (code, v) = check_with("ViewPowersetOrder", "ViewPowersetOrder", "rustc", &mode);
        assert_eq!(code, Some(13), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "P", "{at}: {v}");
        assert_eq!(counts(&v), (3, 35, 2), "{at}: {v}");
        if !mode.contains(&"--no-trace") {
            assert_eq!(
                lasso_of(&v, "x"),
                (vec![json!(0), json!(1)], json!("Stuttering")),
                "{at}: {v}"
            );
        }
    }
}

/// `SUBSET` of `{1, 3, 4, 6, 7, 8}` in TLC's order: by size, then member by member
fn tlc_subsets(xs: &[i64]) -> Vec<String> {
    fn pick(xs: &[i64], k: usize, from: usize, cur: &mut Vec<i64>, out: &mut Vec<String>) {
        if cur.len() == k {
            let items: Vec<String> = cur.iter().map(i64::to_string).collect();
            out.push(format!("{{{}}}", items.join(", ")));
            return;
        }
        for i in from..xs.len() {
            cur.push(xs[i]);
            pick(xs, k, i + 1, cur, out);
            cur.pop();
        }
    }
    let mut out = Vec::new();
    for k in 0..=xs.len() {
        pick(xs, k, 0, &mut Vec::new(), &mut out);
    }
    out
}

/// An action's `\E a \in SUBSET s` over a runtime set whose members sit apart in their
/// universe prints its 64 subsets in TLC's order, smallest first and then member by member
/// (results/tlc/regress/powerset_walk_order-w1.log), on both backends
#[test]
fn a_powerset_loop_over_scattered_members_walks_tlcs_order() {
    let want = tlc_subsets(&[1, 3, 4, 6, 7, 8]);
    assert_eq!(want.len(), 64);
    assert_eq!(want[7], "{1, 3}");
    let want: Vec<&str> = want.iter().map(String::as_str).collect();
    for backend in EVERY_BACKEND {
        let (code, v) = check("PowersetWalkOrder", "PowersetWalkOrder", backend);
        if forced(backend) {
            crate::evaluation_order::assert_declined(
                backend,
                code,
                &v,
                crate::evaluation_order::Decline::SetOrder,
            );
        } else {
            let answer = Answer::new(0, (3, 66, 3)).prints(&want);
            answer.assert(backend, code, &v);
        }
    }
}

/// TLC orders strings by when it interned each (`UniqueString.compareTo`), not by their text:
/// `"zq"` before `"qz"`. Without the VIEW, Inv first fails on `x = "zq"` (results/tlc/regress/
/// string_order_trace-w1.log); under VIEW V the two successors share a view, TLC keeps `"zq"`
/// and P fails, with 4 states generated, 2 distinct, depth 2 (results/tlc/regress/
/// view_string_order-w1.log), where the check passed on `"qz"`. TLC interns the identifier
/// `a` of the TLC module it loads with `_TLCTrace` before the spec's strings, so it takes
/// `"a"` before `"z"` (results/tlc/regress/string_token_order-w1.log)
#[test]
fn strings_follow_tlcs_intern_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for backend in BACKENDS {
        for mode in safety_modes(dir.path()) {
            let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
            let at = format!("StringOrderTrace {backend} {mode:?}");
            let (code, v) = check_with("ViewStringOrder", "StringOrderTrace", backend, &mode);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(trace_of(&v, "x"), [json!("init"), json!("zq")], "{at}: {v}");
        }
        let (code, v) = check("StringTokenOrder", "StringTokenOrder", backend);
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(
            trace_of(&v, "x"),
            [json!("init"), json!("a")],
            "{backend}: {v}"
        );
        // a loop over a universe that lists strings by their text walks them in TLC's order
        // (results/tlc/regress/string_loop_trace-w1.log)
        let (code, v) = check("StringLoopTrace", "StringLoopTrace", backend);
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(
            trace_of(&v, "x"),
            [json!("init"), json!("go"), json!("s299")],
            "{backend}: {v}"
        );
        // and so does a loop over the subsets of such a set: TLC's first pair is
        // {"sf", "se"} (results/tlc/regress/string_pset_trace-w1.log)
        let (code, v) = check("StringPsetTrace", "StringPsetTrace", backend);
        assert_eq!(code, Some(12), "{backend}: {v}");
        let last = trace_of(&v, "x")
            .pop()
            .unwrap_or_else(|| panic!("a trace: {v}"));
        let mut pair: Vec<&str> = last
            .as_array()
            .unwrap_or_else(|| panic!("a set: {backend}: {v}"))
            .iter()
            .filter_map(Value::as_str)
            .collect();
        pair.sort_unstable();
        assert_eq!(pair, ["se", "sf"], "{backend}: {v}");
    }
    for mode in view_modes(dir.path()) {
        let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
        let at = format!("ViewStringOrder rustc {mode:?}");
        let (code, v) = check_with("ViewStringOrder", "ViewStringOrder", "rustc", &mode);
        assert_eq!(code, Some(13), "{at}: {v}");
        assert_eq!(counts(&v), (2, 4, 2), "{at}: {v}");
        if !mode.contains(&"--no-trace") {
            assert_eq!(
                lasso_of(&v, "x"),
                (vec![json!("init"), json!("zq")], json!("Stuttering")),
                "{at}: {v}"
            );
        }
    }
}

/// Init takes its sets in TLC's order too, and so does a set of records, functions or tuples
/// over strings: TLC interns `"zz_value_pr130"` before `"aa_value_pr130"`, so Inv first fails
/// on it (results/tlc/regress/init_unique_strings_trace-w1.log), and under VIEW V, where both
/// initial states share a view, TLC keeps it and P fails, with 3 states generated, 1 distinct,
/// depth 1, under `-fp 0` and `-fp 3` (results/tlc/regress/view_init_unique_strings-w1.log,
/// view_init_unique_strings_fp3-w1.log), where the check took the initial states by their text,
/// kept `"aa_value_pr130"` and passed. A record set in Init and a function set in Next follow
/// TLC's order too (results/tlc/regress/string_set_order_init-w1.log,
/// string_set_order_next-w1.log)
#[test]
fn initial_states_and_built_sets_follow_tlcs_string_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for backend in BACKENDS {
        for mode in safety_modes(dir.path()) {
            let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
            let at = format!("InitUniqueStringsTrace {backend} {mode:?}");
            let (code, v) = check_with(
                "ViewInitUniqueStrings",
                "InitUniqueStringsTrace",
                backend,
                &mode,
            );
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(trace_of(&v, "x"), [json!("zz_value_pr130")], "{at}: {v}");
        }
        let (code, v) = check("StringSetOrder", "StringSetOrderInit", backend);
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(trace_of(&v, "x"), [json!({"f": "zz_q"})], "{backend}: {v}");
        let (code, v) = check("StringSetOrder", "StringSetOrderNext", backend);
        assert_eq!(code, Some(12), "{backend}: {v}");
        assert_eq!(
            trace_of(&v, "x"),
            [json!({"f": "zz_q"}), json!({"f": "zz_q"})],
            "{backend}: {v}"
        );
        assert_eq!(
            trace_of(&v, "y"),
            [json!([]), json!(["zz_n", "zz_n"])],
            "{backend}: {v}"
        );
    }
    for mode in view_modes(dir.path()) {
        let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
        let at = format!("ViewInitUniqueStrings rustc {mode:?}");
        let (code, v) = check_with(
            "ViewInitUniqueStrings",
            "ViewInitUniqueStrings",
            "rustc",
            &mode,
        );
        assert_eq!(code, Some(13), "{at}: {v}");
        assert_eq!(counts(&v), (1, 3, 1), "{at}: {v}");
        if !mode.contains(&"--no-trace") {
            assert_eq!(
                lasso_of(&v, "x"),
                (vec![json!("zz_value_pr130")], json!("Stuttering")),
                "{at}: {v}"
            );
        }
    }
}

/// An action-level `\A` over a set of interned values, before every variable is assigned,
/// walks member 1, then the rest last first (3, 2), so `TLCSet(1, i + 0)` leaves 2 in
/// register 1 and Inv fails once `x = 1` (results/tlc/regress/intern_forall_walk-w1.log);
/// generation once refused the effect in the runtime loop
#[test]
fn an_interned_forall_with_effects_follows_tlcs_member_order() {
    let walk = [
        "q = <<>>, x = 0",
        "q = <<<<0>>>>, x = 0",
        "q = <<<<0>>, <<0>>>>, x = 0",
        "q = <<<<0>>, <<0>>, <<0>>>>, x = 0",
        "q = <<<<0>>, <<0>>, <<0>>>>, x = 1",
    ];
    // all iterations belong to the final action unless Hold also prints.
    // A partial boundary cannot identify a mixed iteration by its hash
    for later in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let next = if later {
            r"Grow \/ Step \/ Hold"
        } else {
            r"Grow \/ Step"
        };
        let tla = format!(
            r#"---- MODULE ReplayLoop ----
EXTENDS Naturals, Sequences, TLC
VARIABLES q, x
Init == q = << >> /\ x = 0
Grow == x = 0 /\ Len(q) < 3 /\ q' = Append(q, <<0>>) /\ UNCHANGED x
Step == x = 0 /\ Len(q) = 3 /\ (\A i \in DOMAIN q : PrintT(i + 0)) /\ x' = 1 /\ UNCHANGED q
Hold == x = 0 /\ PrintT("hold") /\ UNCHANGED <<q, x>>
Next == {next}
TypeOK == q \in Seq(Seq(Nat))
Inv == x = 0
====
"#
        );
        let (p, f) = crate::support::write_spec(
            dir.path(),
            "ReplayLoop",
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n",
        );
        for backend in EVERY_BACKEND {
            let (code, v) = crate::support::check(&p, &f, backend, &[]);
            if forced(backend) {
                Decline::Effects.assert(&format!("{next} on {backend}"), code, &v);
                continue;
            }
            let mut prints = if later { vec!["\"hold\""; 3] } else { vec![] };
            prints.extend(["1", "3", "2"].repeat(3));
            let answer = Answer::new(12, (5, if later { 8 } else { 5 }, 5))
                .prints(&prints)
                .trace(&walk);
            answer.assert(&format!("{next} on {backend}"), code, &v);
            let totals = crate::support::stop_totals(&v);
            assert_eq!(totals["generated"], if later { 8 } else { 5 }, "{v}");
            assert_eq!(totals["distinct"], 5, "{v}");
            assert_eq!(totals["queue"], 0, "{v}");
            assert_eq!(
                trace_of(&v, "x"),
                [json!(0), json!(0), json!(0), json!(0), json!(1)],
                "{v}"
            );
        }
    }
    for backend in EVERY_BACKEND {
        let (code, v) = check("InternForallWalk", "InternForallWalk", backend);
        if forced(backend) {
            Decline::Effects.assert(backend, code, &v);
            continue;
        }
        let answer = Answer::new(12, (5, 5, 5)).trace(&walk);
        answer.assert(backend, code, &v);
        assert_eq!(v["violation"]["property"], "Inv", "{backend}: {v}");
        let totals = crate::support::stop_totals(&v);
        assert_eq!(totals["generated"], 5, "{backend}: {v}");
        assert_eq!(totals["distinct"], 5, "{backend}: {v}");
        assert_eq!(totals["queue"], 0, "{backend}: {v}");
        assert_eq!(totals["depth"], 5, "{backend}: {v}");
        assert_eq!(
            trace_of(&v, "x"),
            [json!(0), json!(0), json!(0), json!(0), json!(1)],
            "{backend}: {v}"
        );
    }
}

/// Ranging over a runtime sparse set whose members hold strings TLC interns out of text
/// order (`"zz"` before `"aa"`) must enumerate in TLC's interning order, not packed-key
/// order. On SparseMemberOrder (safety with VIEW), TLC exits 12 on `x = <<"zz", 0>>`;
/// without VIEW (SparseMemberOrderNoView), both CPU backends and all safety storage modes
/// exit 12 with `x = <<"zz", 0>>` first. On SparseViewHold (VIEW liveness), TLC keeps
/// `x = <<"zz", 0>>` for `phase = 1` and exits 13 (4 generated, 2 distinct, depth 2) across
/// exact, spilled, labeled, `--no-trace` and automatic CPU runs
#[test]
fn sparse_member_enumeration_follows_tlcs_string_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for backend in BACKENDS {
        for mode in safety_modes(dir.path()) {
            let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
            let at = format!("SparseMemberOrderNoView {backend} {mode:?}");
            let (code, v) = check_with(
                "SparseMemberOrder",
                "SparseMemberOrderNoView",
                backend,
                &mode,
            );
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "PhaseZero", "{at}: {v}");
            assert_eq!(
                trace_of(&v, "x"),
                [json!(["zz", 0]), json!(["zz", 0])],
                "{at}: {v}"
            );
        }
    }
    // with VIEW V on safety: both CPU backends exit 12 on Good with x = <<"zz", 0>>
    for backend in BACKENDS {
        let (code, v) = check("SparseMemberOrder", "SparseMemberOrder", backend);
        assert_eq!(code, Some(12), "SparseMemberOrder {backend}: {v}");
        assert_eq!(v["violation"]["property"], "Good", "{backend}: {v}");
        assert_eq!(
            trace_of(&v, "x"),
            [json!(["zz", 0]), json!(["zz", 0])],
            "{backend}: {v}"
        );
    }
    // VIEW liveness: exact, spill, labeled, --no-trace, and automatic CPU selection
    for backend in BACKENDS {
        for mode in view_modes(dir.path()) {
            let mode: Vec<&str> = mode.iter().map(String::as_str).collect();
            let at = format!("SparseViewHold {backend} {mode:?}");
            let (code, v) = check_with("SparseViewHold", "SparseViewHold", backend, &mode);
            assert_eq!(code, Some(13), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Good", "{at}: {v}");
            assert_eq!(counts(&v), (2, 4, 2), "{at}: {v}");
            if !mode.contains(&"--no-trace") {
                assert_eq!(
                    lasso_of(&v, "x"),
                    (
                        vec![json!(["zz", 0]), json!(["zz", 0])],
                        json!("Stuttering")
                    ),
                    "{at}: {v}"
                );
            }
        }
    }
    let tla = repo().join("specs/regress/SparseViewHold.tla");
    let conf = repo().join("specs/regress/SparseViewHold.cfg");
    let out = run(&[
        "check",
        arg(&tla),
        arg(&conf),
        "--cpu",
        "--threads",
        "1",
        "--json",
    ]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(13), "SparseViewHold auto: {v}");
    assert_eq!(v["violation"]["property"], "Good", "{v}");
    assert_eq!(counts(&v), (2, 4, 2), "{v}");
    assert_eq!(
        lasso_of(&v, "x"),
        (
            vec![json!(["zz", 0]), json!(["zz", 0])],
            json!("Stuttering")
        ),
        "{v}"
    );
}

/// A runtime `SUBSET` family loop whose body forks into multiple disjuncts folds them into an
/// inner arm odometer level, visiting `(member_0, arm_0), (member_0, arm_1), (member_1, arm_0),
/// ...` in TLC's per-member order. Here `{1}` precedes `{2}` in TLC's `elementsNormalized`
/// order, so `arm 1` (`a = {1} /\ x' = 2`) runs before `arm 0` (`a = {2} /\ x' = 1`): under
/// `VIEW <<phase, x # 0>>`, TLC keeps `x = 2` and fails `Inv == x # 2` (exit 12); without the
/// VIEW, `BothFail == x = 0` first fails on `x = 2`
#[test]
fn folded_family_arms_preserve_tlc_per_member_order() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = "\
---- MODULE FoldedFamilyOrder ----
EXTENDS Naturals
VARIABLES s, x, phase
vars == <<s, x, phase>>
Init == s = 1..6 /\\ x = 0 /\\ phase = 0
Step == /\\ phase = 0
        /\\ phase' = 1
        /\\ UNCHANGED s
        /\\ \\E a \\in SUBSET s :
             \\/ (a = {2} /\\ x' = 1)
             \\/ (a = {1} /\\ x' = 2)
Hold == phase = 1 /\\ UNCHANGED vars
Next == Step \\/ Hold
TypeOK == s \\subseteq 1..6 /\\ x \\in 0..2 /\\ phase \\in 0..1
V == <<phase, x # 0>>
Inv == x # 2
BothFail == x = 0
====
";
    let view_cfg =
        "INIT Init\nNEXT Next\nVIEW V\nINVARIANT TypeOK\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let trace_cfg =
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT BothFail\nCHECK_DEADLOCK FALSE\n";
    let spec = dir.path().join("FoldedFamilyOrder.tla");
    let vcfg = dir.path().join("View.cfg");
    let tcfg = dir.path().join("Trace.cfg");
    std::fs::write(&spec, tla).unwrap();
    std::fs::write(&vcfg, view_cfg).unwrap();
    std::fs::write(&tcfg, trace_cfg).unwrap();

    for backend in BACKENDS {
        let out = run(&[
            "check",
            arg(&spec),
            arg(&vcfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "view {backend}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "view {backend}: {v}");
        assert_eq!(
            trace_of(&v, "x"),
            [json!(0), json!(2)],
            "view {backend}: {v}"
        );

        let out = run(&[
            "check",
            arg(&spec),
            arg(&tcfg),
            "--cpu",
            "--cpu-backend",
            backend,
            "--threads",
            "1",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(12), "trace {backend}: {v}");
        assert_eq!(
            v["violation"]["property"], "BothFail",
            "trace {backend}: {v}"
        );
        assert_eq!(
            trace_of(&v, "x"),
            [json!(0), json!(2)],
            "trace {backend}: {v}"
        );
    }
}

/// A packed runtime-range family loop (`\E i \in 0..n`) where an earlier member produces a
/// successor that violates an invariant and a later member hits a division-by-zero error in a
/// guard before a second guard: keeping the early error inline on the family slot reports TLC's
/// invariant violation (exit 12) instead of scanning the range and hitting exit 75 first, on
/// every CPU backend and storage mode (exact, compact, spill), including when nested with an
/// empty inner range on the failing member
#[test]
fn packed_family_early_probe_reports_violation_before_later_member_error() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("PackedEarlyProbe.tla");
    let cfg_single = dir.path().join("Single.cfg");
    let cfg_nested = dir.path().join("Nested.cfg");
    let cfg_rt_single = dir.path().join("RtSingle.cfg");
    let cfg_rt_nested = dir.path().join("RtNested.cfg");
    let tla = r"---- MODULE PackedEarlyProbe ----
EXTENDS Integers
VARIABLES n, x
Init == n = 20 /\ x = 0
InitRuntime == n \in 19..20 /\ x = 0
Single == \E i \in 0..n :
            /\ 1 \div (i - 10) /= 0
            /\ i = 0
            /\ x' = 1
            /\ UNCHANGED n
Nested == \E i \in 0..n :
            /\ 1 \div (i - 10) /= 0
            /\ \E j \in 1..(IF i = 0 THEN 1 ELSE 0) :
                 /\ x' = j
                 /\ UNCHANGED n
Inv == x = 0
====
";
    std::fs::write(&spec, tla).unwrap();
    std::fs::write(
        &cfg_single,
        "INIT Init\nNEXT Single\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    std::fs::write(
        &cfg_nested,
        "INIT Init\nNEXT Nested\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    std::fs::write(
        &cfg_rt_single,
        "INIT InitRuntime\nNEXT Single\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();
    std::fs::write(
        &cfg_rt_nested,
        "INIT InitRuntime\nNEXT Nested\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .unwrap();

    for (name, cfg) in [
        ("single", &cfg_single),
        ("nested", &cfg_nested),
        ("runtime-single", &cfg_rt_single),
        ("runtime-nested", &cfg_rt_nested),
    ] {
        for backend in BACKENDS {
            let out = run(&[
                "check",
                arg(&spec),
                arg(cfg),
                "--cpu",
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--json",
            ]);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{name} {backend}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{name} {backend}: {v}");
        }
        // compact and spill storage modes on JIT agree with TLC too
        let spill = tempfile::tempdir().unwrap();
        for (mode, extra) in [
            ("compact", vec!["--compact", "4096"]),
            (
                "spill",
                vec![
                    "--compact",
                    "4096",
                    "--spill",
                    spill.path().to_str().unwrap(),
                    "--spill-ram",
                    "16M",
                ],
            ),
        ] {
            let mut args = vec![
                "check",
                arg(&spec),
                arg(cfg),
                "--cpu",
                "--cpu-backend",
                "jit",
                "--threads",
                "1",
                "--json",
            ];
            args.extend_from_slice(&extra);
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(12), "{name} {mode}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{name} {mode}: {v}");
        }
    }
}

/// An unrelated packed range loop whose body forks (`IF ... THEN y' = ... ELSE y' = ...`)
/// still folds its arms inside a model that also holds an interned set variable
#[test]
fn packed_family_folds_beside_interned_action() {
    let dir = tempfile::tempdir().unwrap();
    let spec = dir.path().join("FoldBesideIntern.tla");
    let cfg = dir.path().join("FoldBesideIntern.cfg");
    let tla = r"---- MODULE FoldBesideIntern ----
EXTENDS Naturals, Sequences
VARIABLES msgs, cnt, x, y
Init == /\ msgs = {<<1, TRUE>>, <<2, FALSE, 0>>}
        /\ cnt = [n \in 1..2 |-> 0]
        /\ x = 1
        /\ y = 0
Recv == /\ \E m \in msgs :
             /\ cnt' = [cnt EXCEPT ![m[1]] = IF m[2] THEN (@ + 1) % 3 ELSE @]
             /\ msgs' = (msgs \ {m}) \cup
                   (IF Len(m) < 5 THEN {Append(m, cnt[1] + cnt[2])} ELSE {})
        /\ UNCHANGED <<x, y>>
Step == /\ \E i \in 0..(x * 20) :
             /\ IF i % 2 = 0 THEN y' = i % 3 ELSE y' = (i + 1) % 3
             /\ x' = x
        /\ UNCHANGED <<msgs, cnt>>
Next == Recv \/ Step
====
";
    std::fs::write(&spec, tla).unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();
    // TLC 2026.11.28: 147 distinct states, 6468 generated, depth 9 (Verify against auto + jit)
    let out_auto = run(&[
        "check",
        arg(&spec),
        arg(&cfg),
        "--cpu",
        "--cpu-backend",
        "auto",
        "--json",
    ]);
    let v_auto = json(&out_auto);
    assert_eq!(out_auto.status.code(), Some(0), "auto: {v_auto}");
    let out_jit = run(&[
        "check",
        arg(&spec),
        arg(&cfg),
        "--cpu",
        "--cpu-backend",
        "jit",
        "--json",
    ]);
    let v_jit = json(&out_jit);
    assert_eq!(out_jit.status.code(), Some(0), "jit: {v_jit}");
    assert_eq!(v_jit["cpu_backend"], "jit", "{v_jit}");
    assert_eq!(counts(&v_jit), counts(&v_auto), "jit vs auto: {v_jit}");
}

/// A LET that reads the successor belongs to its branch. Reusing the first
/// branch's record in the second would hide TLC's counterexample at x = 2
#[test]
fn sibling_actions_read_their_own_primed_record() {
    let tla = r#"---- MODULE M ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == LET Read == [key |-> <<x'>>]
        IN \/ /\ x' = 1
              /\ Read = [key |-> <<1>>]
           \/ /\ x' = 2
              /\ Read = [key |-> <<2>>]
Inv == x # 2
===="#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    for backend in BACKENDS {
        for (at, (code, v)) in crate::support::check_modes(tla, cfg, &[], backend) {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(crate::support::stopped_counts(&v), (3, 3, 2), "{at}: {v}");
            assert_eq!(trace_of(&v, "x"), [json!(0), json!(2)], "{at}: {v}");
        }
    }
}
