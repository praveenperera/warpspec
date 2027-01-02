//! Simultaneous `VIEW` + `SYMMETRY` and TLC-exact `SYMMETRY` value comparison across every
//! CPU backend and storage mode (`interp`, `AUTO_COLD`, promoted `auto` fallback, `jit`,
//! `rustc`, `--compact`, `--spill`). Every expected verdict, count, and trace is confirmed
//! against bundled `tla2tools.jar`.

#[path = "../support/pipeline.rs"]
mod pipeline;

use std::path::Path;

use serde_json::Value;

use crate::harness::{AUTO_COLD, counts, json, run, tier0};
use crate::support::{Ends, Tlc, arg, assert_report, ends_as, write_spec};

/// Runs `warpspec check` on `spec`/`cfg` with `args` and optional extra `env`
fn check_with(
    spec: &Path,
    conf: &Path,
    args: &[&str],
    env: &[(&str, &str)],
) -> (Option<i32>, Value) {
    let mut all = vec!["check", arg(spec), arg(conf), "--cpu", "--json"];
    all.extend_from_slice(args);
    if env.is_empty() {
        let out = run(&all);
        (out.status.code(), json(&out))
    } else {
        let out = tier0(&all)
            .envs(env.iter().copied())
            .output()
            .expect("run warpspec");
        (out.status.code(), json(&out))
    }
}

/// A compiled search that stops, giving no part of an answer, where it must order two values
/// TLC cannot compare
const UNSETTLED: Tlc = Tlc::Stopped("runner");

/// Asserts a compiled run reports `want`, where [`UNSETTLED`] is the value core's own stop
fn assert_compiled(at: &str, code: Option<i32>, v: Value, want: &Tlc) {
    if matches!(want, Tlc::Stopped("runner")) {
        assert_eq!(v["result"], "stopped", "{at}: {v}");
        assert_eq!(v["error"]["reason"], "unsettled", "{at}: {v}");
        let message = v["error"]["message"].as_str().unwrap_or_default();
        assert!(
            message.starts_with("the value core declined an operation: "),
            "{at}: {v}"
        );
        for part in ["stats", "violation", "trace", "lasso_trace"] {
            assert!(v[part].is_null(), "{at}: {part}: {v}");
        }
    }
    assert_report(at, code, v, want);
}

/// Checks a spec on tier-0 (`interp`, `AUTO_COLD`, and promoted `auto` fallback) where it
/// must match `tier0_want`, and on compiled backends (`jit`, `rustc`, `--compact`, `--spill`)
/// where it must match `compiled_want` and `compact_want`.
fn check_matrix(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    tier0_want: &Tlc,
    compiled_want: &Tlc,
    compact_want: &Tlc,
) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);

    // 1. --cpu-backend interp
    let (code, v) = check_with(&spec, &conf, &["--cpu-backend", "interp"], &[]);
    assert_report(&format!("{name} interp"), code, v, tier0_want);

    let promoted_want = if matches!(
        compiled_want,
        Tlc::Refused | Tlc::Unsupported | Tlc::Stopped(_)
    ) {
        tier0_want
    } else {
        compiled_want
    };
    check_auto_and_compiled(
        dir,
        name,
        (&spec, &conf),
        tier0_want,
        promoted_want,
        compiled_want,
        compact_want,
    );
}

fn check_auto_and_compiled(
    dir: &Path,
    name: &str,
    (spec, conf): (&Path, &Path),
    cold: &Tlc,
    promoted_want: &Tlc,
    compiled_want: &Tlc,
    compact_want: &Tlc,
) {
    let spill = dir.join(format!("spill_{name}"));
    // 2. AUTO_COLD (default backend, cold check with tier 0 enabled)
    let (code, v) = check_with(spec, conf, &["--cpu-backend", AUTO_COLD], &[]);
    assert_report(&format!("{name} auto-cold"), code, v, cold);

    // 3. Promoted auto (cold tier 0 capped at 0 states, exercising compiled -> tier-0 fallback)
    let (code, v) = check_with(
        spec,
        conf,
        &["--cpu-backend", AUTO_COLD],
        &[("WARPSPEC_TIER0_MAX_STATES", "0")],
    );
    assert_report(&format!("{name} auto-promoted"), code, v, promoted_want);

    // 4. Compiled exact: jit and rustc
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, v) = check_with(spec, conf, &["--cpu-backend", backend], &[]);
        assert_compiled(&format!("{name} {backend}"), code, v, compiled_want);
    }

    // 5. Compiled compact and spill: jit and rustc
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, v) = check_with(
            spec,
            conf,
            &["--cpu-backend", backend, "--compact", "1024"],
            &[],
        );
        assert_compiled(&format!("{name} {backend} compact"), code, v, compact_want);

        let _ = std::fs::remove_dir_all(&spill);
        let (code, v) = check_with(
            spec,
            conf,
            &[
                "--cpu-backend",
                backend,
                "--compact",
                "1024",
                "--spill",
                arg(&spill),
                "--spill-ram",
                "0",
            ],
            &[],
        );
        assert_compiled(&format!("{name} {backend} spill"), code, v, compact_want);
    }
}

/// Incomparable scalar and equal-sized function domains under `SYMMETRY` (with and without
/// `VIEW`) stop with TLC's exit 75 on `interp` / `auto`, and are cleanly refused (never
/// exiting 0) on `jit`, `rustc`, `--compact`, and `--spill`.
#[test]
fn symmetry_incomparable_types_never_exit_zero() {
    let dir = tempfile::tempdir().expect("temp dir");

    // 1. Incomparable scalar cycle (u, FALSE, b_1): TLC exits 75 (1 generated, 0 distinct)
    let scalar_tla = r#"---- MODULE SymScalarCycle ----
EXTENDS TLC
CONSTANTS b_1, u, p1, p2, p3
VARIABLE x
Sym == Permutations({p1, p2, p3})
Init ==
    \/ x = (p1 :> u) @@ (p2 :> FALSE) @@ (p3 :> b_1)
    \/ x = (p1 :> b_1) @@ (p2 :> u) @@ (p3 :> FALSE)
    \/ x = (p1 :> FALSE) @@ (p2 :> b_1) @@ (p3 :> u)
Next == UNCHANGED x
====
"#;
    let scalar_cfg = "CONSTANTS b_1 = b_1\n          u = u\n          p1 = p1\n          p2 = p2\n          p3 = p3\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    check_matrix(
        dir.path(),
        "SymScalarCycle",
        scalar_tla,
        scalar_cfg,
        &Tlc::InitEvaluation,
        &UNSETTLED,
        &UNSETTLED,
    );

    // the same cycle with its values' type stated in an invariant
    let typed = |tla: &str, name: &str, typed: &str| {
        let (_, body) = tla.split_once('\n').expect("a module header");
        format!(
            "---- MODULE {name} ----\n{}",
            body.replace("Init ==\n", &format!("TypeOK == {typed}\nInit ==\n"))
        )
    };
    check_matrix(
        dir.path(),
        "SymScalarTyped",
        &typed(
            scalar_tla,
            "SymScalarTyped",
            r"x \in [{p1, p2, p3} -> {u, FALSE, b_1}]",
        ),
        &format!("{scalar_cfg}INVARIANT TypeOK\n"),
        &Tlc::InitEvaluation,
        &Tlc::Refused,
        &Tlc::Refused,
    );

    // 2. Equal-sized incomparable function domains (FALSE :> 1) vs (0 :> 1): TLC exits 75
    let eq_fun_tla = r#"---- MODULE SymEqLenFun ----
EXTENDS Integers, TLC
CONSTANTS p1, p2
VARIABLE x
Sym == Permutations({p1, p2})
Init ==
    \/ x = (p1 :> (FALSE :> 1)) @@ (p2 :> (0 :> 1))
    \/ x = (p1 :> (0 :> 1)) @@ (p2 :> (FALSE :> 1))
Next == UNCHANGED x
====
"#;
    let eq_fun_cfg = "CONSTANTS p1 = p1\n          p2 = p2\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    check_matrix(
        dir.path(),
        "SymEqLenFun",
        eq_fun_tla,
        eq_fun_cfg,
        &Tlc::InitEvaluation,
        &UNSETTLED,
        &UNSETTLED,
    );

    // 3. Equal-sized incomparable function domains under VIEW + SYMMETRY: TLC exits 75
    let view_eq_fun_tla = r#"---- MODULE ViewSymEqLenFun ----
EXTENDS Integers, TLC
CONSTANTS p1, p2
VARIABLES x, y
Sym == Permutations({p1, p2})
V == y
Init ==
    \/ (x = (p1 :> (FALSE :> 1)) @@ (p2 :> (0 :> 1)) /\ y = 0)
    \/ (x = (p1 :> (0 :> 1)) @@ (p2 :> (FALSE :> 1)) /\ y = 0)
Next == UNCHANGED <<x, y>>
====
"#;
    let view_eq_fun_cfg = "CONSTANTS p1 = p1\n          p2 = p2\nSYMMETRY Sym\nVIEW V\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    check_matrix(
        dir.path(),
        "ViewSymEqLenFun",
        view_eq_fun_tla,
        view_eq_fun_cfg,
        &Tlc::InitEvaluation,
        &Tlc::Refused,
        &Tlc::Refused,
    );

    // 4. Interned (`Ty::Dyn`) sequence whose TypeOK singleton `{F}` is incomparable with its
    // symmetric image `swap(F)`: TLC exits 75 on `Grow` successor
    let dyn_incomp_tla = r#"---- MODULE SymDynIncompImg ----
EXTENDS Naturals, Sequences, TLC
CONSTANTS p1, p2
VARIABLE q
F == (p1 :> 0) @@ (p2 :> FALSE)
Sym == Permutations({p1, p2})
Init == q = << >>
Grow == Len(q) < 2 /\ q' = Append(q, <<F>>)
Prune == q # << >> /\ q' = SelectSeq(Tail(q), LAMBDA s : Len(s) > 0)
Next == Grow \/ Prune
TypeOK == q \in Seq(Seq({F}))
====
"#;
    let dyn_incomp_cfg = "CONSTANTS p1 = p1\n          p2 = p2\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";
    let want = Tlc::Successor(75, "next_evaluation", &[serde_json::json!({"q":[]})]);
    // a singleton string or record range takes no bits but its image still matters
    for (name, value) in MIXED_RANGES {
        let tla = dyn_incomp_tla
            .replace("SymDynIncompImg", name)
            .replace(":> FALSE", &format!(":> {value}"));
        check_matrix(
            dir.path(),
            name,
            &tla,
            dyn_incomp_cfg,
            &want,
            &UNSETTLED,
            &UNSETTLED,
        );
    }
}

const MIXED_RANGES: [(&str, &str); 4] = [
    ("SymDynIncompImg", "FALSE"),
    ("SymBadStr", "\"text\""),
    ("SymBadRec", "[n |-> 1]"),
    ("SymBadFun", "(p1 :> 2)"),
];

/// TLC compares the same ranges during Init when the function is stored directly
/// TLC raises the error comparing two images of an initial state through each value around the
/// parts that do not compare. Its second pass goes past the error, and counts Init's other
/// states, only where that pass gave one of those values a source: a literal's has one, and a
/// value startup, a module's Java or an `EXCEPT` made has none. The interpreter stopped on each
/// of these, though TLC and v0.4.0 exit 75. TLC 2026.11.28 gives the generated counts
#[test]
fn symmetry_counts_past_an_incomparable_image_only_through_a_sourced_value() {
    let constant = "T0 == <<0>>\nTF == <<FALSE>>\nS0 == {0}\nSF == {FALSE}\n\
         NF == {SF}\nN0 == {S0}\nR0 == [a |-> 0]\nRF == [a |-> FALSE]\n";
    // p1's and p2's values in the first state, which the second swaps, with the states Init gave
    let cases = [
        ("<<FALSE>>", "<<0>>", 2),
        // the constant is the image compared first, whichever side holds it
        ("<<FALSE>>", "T0", 1),
        ("TF", "<<0>>", 2),
        ("TF", "T0", 1),
        ("1 :> <<FALSE>>", "1 :> <<0>>", 2),
        ("1 :> TF", "1 :> T0", 1),
        (r#""a" :> <<FALSE>>"#, r#""a" :> 1"#, 1),
        ("<<1, <<FALSE>>>>", "<<1, <<0>>>>", 2),
        ("<<{p1, p2}, FALSE>>", "<<{p1, p2}, 0>>", 1),
        ("1", "<<FALSE>>", 2),
        ("[a |-> FALSE]", "[a |-> 0]", 2),
        ("RF", "R0", 1),
        ("Append(<<>>, FALSE)", "Append(<<>>, 0)", 1),
        ("[<<1>> EXCEPT ![1] = FALSE]", "[<<1>> EXCEPT ![1] = 0]", 1),
        // TLC returns the other operand itself
        (r"<<FALSE>> \o <<>>", r"<<>> \o <<0>>", 2),
        (r"TF \o <<>>", r"<<>> \o T0", 1),
        (r"<<FALSE>> \o <<1>>", r"<<0>> \o <<1>>", 1),
        ("TLCEval(<<FALSE>>)", "TLCEval(<<0>>)", 1),
        ("{FALSE}", "{0}", 2),
        ("{<<FALSE>>}", "{<<0>>}", 2),
        ("SF", "S0", 1),
        (r"SF \cup {}", r"S0 \cup {}", 2),
        // the union's source is then the constant's own
        (r"IF ({} \cup S0) = S0 THEN SF ELSE SF", "S0", 2),
        ("UNION NF", "UNION N0", 2),
        ("TLCEval({FALSE})", "TLCEval({0})", 1),
    ];
    let cfg = "CONSTANTS p1 = p1 p2 = p2\nSYMMETRY Sym\nINIT Init\nNEXT Next\n";
    let dir = tempfile::tempdir().expect("temp dir");
    for (a, b, generated) in cases {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nCONSTANTS p1, p2\nVARIABLE x\n\
             {constant}Sym == Permutations({{p1, p2}})\n\
             Init == \\/ x = (p1 :> ({a})) @@ (p2 :> ({b}))\n        \
             \\/ x = (p1 :> ({b})) @@ (p2 :> ({a}))\nNext == UNCHANGED x\n====\n"
        );
        let (spec, conf) = write_spec(dir.path(), "M", &tla, cfg);
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check_with(&spec, &conf, &["--cpu-backend", backend], &[]);
            let want = Ends::Fails {
                code: 75,
                kind: "init_evaluation",
                counts: (0, generated, 1),
            };
            ends_as(&format!("{a} / {b} on {backend}"), code, &v, want);
            assert_eq!(v["prints"], serde_json::json!([]), "{a} / {b}: {v}");
        }
        // the compiled search orders no such images
        let (code, v) = check_with(&spec, &conf, &["--cpu-backend", "jit"], &[]);
        ends_as(&format!("{a} / {b} on jit"), code, &v, Ends::Stops);
    }
}

/// Which of three images TLC compares first follows the order of a Java hash set, so the check
/// stops where the sources of the values compared differ, and answers where they agree
#[test]
fn symmetry_stops_where_the_first_incomparable_image_is_unknown() {
    let cfg = "CONSTANTS p1 = p1 p2 = p2 p3 = p3\nSYMMETRY Sym\nINIT Init\nNEXT Next\n";
    let error = |generated| Ends::Fails {
        code: 75,
        kind: "init_evaluation",
        counts: (0, generated, 1),
    };
    let dir = tempfile::tempdir().expect("temp dir");
    for (zero, want) in [("T0", Ends::Stops), ("<<0>>", error(2))] {
        let tla = format!(
            "---- MODULE M ----\nEXTENDS Integers, TLC\nCONSTANTS p1, p2, p3\nVARIABLE x\n\
             T0 == <<0>>\nSym == Permutations({{p1, p2, p3}})\n\
             Init == \\/ x = (p1 :> <<FALSE>>) @@ (p2 :> {zero}) @@ (p3 :> {zero})\n        \
             \\/ x = (p1 :> {zero}) @@ (p2 :> {zero}) @@ (p3 :> <<FALSE>>)\n\
             Next == UNCHANGED x\n====\n"
        );
        let (spec, conf) = write_spec(dir.path(), "M", &tla, cfg);
        for backend in ["interp", AUTO_COLD] {
            let (code, v) = check_with(&spec, &conf, &["--cpu-backend", backend], &[]);
            ends_as(&format!("{zero} on {backend}"), code, &v, want);
        }
    }
}

#[test]
fn symmetry_checks_direct_function_ranges() {
    let dir = tempfile::tempdir().unwrap();
    for (name, value) in MIXED_RANGES {
        let direct = format!("Direct{name}");
        let tla = format!(
            "---- MODULE {direct} ----
EXTENDS Naturals, TLC
CONSTANTS p1, p2
VARIABLE q
Sym == Permutations({{p1, p2}})
Init == q = (p1 :> 0) @@ (p2 :> {value})
Next == UNCHANGED q
====
"
        );
        check_matrix(
            dir.path(),
            &direct,
            &tla,
            "CONSTANTS p1 = p1 p2 = p2\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            &Tlc::InitEvaluation,
            &UNSETTLED,
            &UNSETTLED,
        );
    }
}

#[test]
fn symmetry_checks_only_reached_queue_images() {
    let dir = tempfile::tempdir().unwrap();
    let grow = include_str!("../../specs/regress/SymQueueGrow.tla");
    let cfg = include_str!("../../specs/regress/SymQueueGrow.cfg");
    for (name, tla, cfg, counts) in [
        (
            "SymQueue",
            include_str!("../../specs/regress/SymQueue.tla"),
            include_str!("../../specs/regress/SymQueue.cfg"),
            (101, 101, 101),
        ),
        ("SymQueueGrow", grow, cfg, (4, 8, 3)),
        (
            "SymMapBag",
            include_str!("../../specs/regress/SymMapBag.tla"),
            include_str!("../../specs/regress/SymMapBag.cfg"),
            (9, 38, 6),
        ),
    ] {
        let want = Tlc::Passed(counts);
        check_matrix(dir.path(), name, tla, cfg, &want, &want, &want);
    }
    // TLC checks First on the first concrete successor, not the least image
    let reverse = grow
        .replace("SymQueueGrow", "SymReverse")
        .replace(r"Grow(p1) \/ Grow(p2)", r"Grow(p2) \/ Grow(p1)");
    let want = Tlc::Violated(
        "First",
        &[
            serde_json::json!({"q":[]}),
            serde_json::json!({"q":[[[{"who":["p2"],"payload":{"p2":[0,false]}}]]]}),
        ],
    );
    check_matrix(dir.path(), "SymReverse", &reverse, cfg, &want, &want, &want);
}

/// TLC's `FcnRcdValue.compareTo` compares function cardinality before domains, so functions
/// of different sizes with incomparable domains collapse cleanly on `interp` and `auto`
/// (TLC: exit 0, 1 distinct, 4 generated, depth 1; compiled `Lay::Map` conservatively refuses
/// mixed domain keys so `auto` falls back to tier-0), while different-length tuples typed as
/// an enum pass across every compiled backend and storage mode too.
#[test]
fn symmetry_diff_len_functions_and_tuples_match_tlc() {
    let dir = tempfile::tempdir().expect("temp dir");
    let tla = r#"---- MODULE SymFunCycleDiffLen ----
EXTENDS Integers, TLC
CONSTANTS p1, p2, p3
VARIABLE x
F1 == (FALSE :> 1)
F2 == (0 :> 1 @@ 1 :> 1)
F3 == (-1 :> 1 @@ 2 :> 1)
Sym == Permutations({p1, p2, p3})
Init ==
    \/ x = (p1 :> F1) @@ (p2 :> F2) @@ (p3 :> F3)
    \/ x = (p1 :> F2) @@ (p2 :> F3) @@ (p3 :> F1)
    \/ x = (p1 :> F3) @@ (p2 :> F1) @@ (p3 :> F2)
Next == UNCHANGED x
====
"#;
    let cfg = "CONSTANTS p1 = p1\n          p2 = p2\n          p3 = p3\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    check_matrix(
        dir.path(),
        "SymFunCycleDiffLen",
        tla,
        cfg,
        &Tlc::Passed((1, 4, 1)),
        &Tlc::Passed((1, 4, 1)),
        &Tlc::Passed((1, 4, 1)),
    );

    let tup_tla = r#"---- MODULE SymTupCycleDiffLen ----
EXTENDS Integers, TLC
CONSTANTS p1, p2, p3
VARIABLE x
T1 == <<FALSE>>
T2 == <<0, 1>>
T3 == <<-1, 2>>
Sym == Permutations({p1, p2, p3})
TypeOK == x \in [{p1, p2, p3} -> {T1, T2, T3}]
Init ==
    \/ x = (p1 :> T1) @@ (p2 :> T2) @@ (p3 :> T3)
    \/ x = (p1 :> T2) @@ (p2 :> T3) @@ (p3 :> T1)
    \/ x = (p1 :> T3) @@ (p2 :> T1) @@ (p3 :> T2)
Next == UNCHANGED x
====
"#;
    let tup_cfg = format!("{cfg}INVARIANT TypeOK\n");
    check_matrix(
        dir.path(),
        "SymTupCycleDiffLen",
        tup_tla,
        &tup_cfg,
        &Tlc::Passed((1, 4, 1)),
        &Tlc::Passed((1, 4, 1)),
        &Tlc::Passed((1, 4, 1)),
    );
}

const PROJECTION: &str = r#"---- MODULE Project ----
EXTENDS Naturals, TLC
CONSTANTS a1, a2, b1, b2
VARIABLES x, y, c
A == {a1, a2}
B == {b1, b2}
Sym == Permutations(A)
Pair == <<x, y>>
X == x
Test(z) == X = z
V == <<x, y>>
Init == x = a2 /\ y = a2 /\ c = 0
Next == c < 2 /\ x' \in A /\ y' \in A /\ c' = c + 1
Inv == x = y
====
"#;
const PROJECTION_CFG: &str = "CONSTANTS a1 = a1 a2 = a2 b1 = b1 b2 = b2\nINIT Init\nNEXT Next\nVIEW V\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";

/// Checks a projection on the interpreter and on every compiled backend and storage mode,
/// where `compiled` is None if no backend may answer
fn check_projection(name: &str, tla: &str, cfg: &str, tier0: &Tlc, compiled: Option<&Tlc>) {
    let dir = tempfile::tempdir().unwrap();
    let tla = tla.replace("MODULE Project", &format!("MODULE {name}"));
    let (spec, conf) = write_spec(dir.path(), name, &tla, cfg);
    let spill = dir.path().join("spill");
    let compact = ["--compact", "1024"];
    let spilled = [
        "--compact",
        "1024",
        "--spill",
        arg(&spill),
        "--spill-ram",
        "0",
    ];
    for (backend, ran, storage) in crate::harness::active_rows(
        [
            ("interp", "interp", &[][..]),
            (AUTO_COLD, "auto-cold", &[]),
            ("auto", "jit", &[]),
            ("jit", "jit", &[]),
            ("jit", "jit", &compact),
            ("jit", "jit", &spilled),
            ("rustc", "rustc", &[]),
            ("rustc", "rustc", &compact),
            ("rustc", "rustc", &spilled),
        ],
        |row| row.0,
    ) {
        let _ = std::fs::remove_dir_all(&spill);
        let mut args = vec!["--cpu-backend", backend];
        args.extend_from_slice(storage);
        // --compact (and --spill) refuses VIEW before the search
        let expected = match backend {
            "interp" => tier0,
            _ if !storage.is_empty() => &Tlc::Unsupported,
            _ => compiled.unwrap_or(&Tlc::Unsupported),
        };
        let (code, v) = check_with(&spec, &conf, &args, &[]);
        let at = format!("{name} {backend} {storage:?}");
        let report = assert_report(&at, code, v, expected);
        if matches!(expected, Tlc::Unsupported) {
            for field in ["compiled_bfs", "stopped_bfs"] {
                assert!(report[field].is_null(), "{at}: {report}");
            }
            assert_eq!(report["prints"], serde_json::json!([]), "{at}");
        } else {
            // tier 0 races the compiled search on a cold check, and either may answer first
            let expected_ran = match (ran, report["tier0"]["outcome"].as_str()) {
                ("auto-cold", Some("checked")) if !matches!(tier0, Tlc::Unsupported) => "interp",
                ("auto-cold", Some("promoted" | "refused" | "declined")) => "jit",
                ("auto-cold", how) => panic!("{at}: {how:?}: {report}"),
                (ran, _) => ran,
            };
            assert_eq!(report["cpu_backend"], expected_ran, "{at}");
            match expected {
                Tlc::Violated(..) => assert_eq!(counts(&report), (2, 3, 2), "{at}"),
                Tlc::InitEvaluation => assert_eq!(counts(&report), (0, 1, 1), "{at}"),
                _ => {}
            }
        }
    }
}

#[test]
fn view_symmetry_keeps_all_moving_coordinates() {
    let nested = PROJECTION
        .replace("x, y, c", "x, y, c, d")
        .replace("V == <<x, y>>", "V == [a |-> x, b |-> <<y, c + 1>>]")
        .replace("c = 0", r"c = 0 /\ d = 0")
        .replace("c' = c + 1", r"c' = c + 1 /\ d' = d + 1");
    let product = PROJECTION
        .replace("Permutations(A)", r"Permutations(A) \cup Permutations(B)")
        .replace("y = a2", "y = b2")
        .replace(r"y' \in A", r"y' \in B");
    for (name, tla, totals) in [
        ("Project", PROJECTION.to_owned(), (2, 9, 2)),
        (
            "Reverse",
            PROJECTION.replace("x, y, c", "y, x, c"),
            (2, 9, 2),
        ),
        (
            "Helper",
            PROJECTION.replace("V == <<x, y>>", "V == lab :: Pair"),
            (2, 9, 2),
        ),
        (
            "Fixed",
            PROJECTION.replace("V == <<x, y>>", "V == c"),
            (3, 9, 3),
        ),
        ("Nested", nested, (5, 13, 3)),
        ("Product", product, (1, 5, 1)),
    ] {
        let want = Tlc::Passed(totals);
        check_projection(name, &tla, PROJECTION_CFG, &want, Some(&want));
    }
}

#[test]
fn view_symmetry_checks_the_first_concrete_successor() {
    let cfg = format!("{PROJECTION_CFG}INVARIANT Inv\n");
    let trace = [
        serde_json::json!({"x":"a2","y":"a2","c":0}),
        serde_json::json!({"x":"a1","y":"a2","c":1}),
    ];
    let want = Tlc::Violated("Inv", &trace);
    check_projection("Failure", PROJECTION, &cfg, &want, Some(&want));
}

#[test]
fn view_symmetry_reports_a_constant_coordinate_error() {
    let tla = PROJECTION.replace("V == <<x, y>>", r"V == <<x, y, 1 \div 0>>");
    let want = Tlc::InitEvaluation;
    check_projection("ErrView", &tla, PROJECTION_CFG, &want, Some(&want));
}

/// Whether TLC lists `d` depends on SANY's variable order. The interpreter refuses such a state,
/// while a compiled search answers once nothing the check evaluates can tell, and declines the
/// invariant that can
#[test]
fn view_symmetry_refuses_a_lazy_filter_beside_a_complete_projection() {
    let tla = PROJECTION
        .replace("x, y, c", "x, y, c, d")
        .replace(
            "c = 0",
            r"c = 0 /\ d = {t \in ((1..2) \X (1..2)) : t[1] = 2}",
        )
        .replace(
            r"Next == c < 2 /\ x' \in A /\ y' \in A /\ c' = c + 1",
            "Next == UNCHANGED <<x, y, c, d>>",
        );
    check_projection(
        "FilterPair",
        &tla,
        PROJECTION_CFG,
        &Tlc::Unsupported,
        Some(&Tlc::Passed((1, 2, 1))),
    );
    let observed = tla.replace("Inv == x = y", r#"Inv == ~(<<1, "a">> \in d)"#);
    check_projection(
        "FilterRead",
        &observed,
        &format!("{PROJECTION_CFG}INVARIANT Inv\n"),
        &Tlc::Unsupported,
        None,
    );
}

/// A SYMMETRY that resolves to no permutation leaves the VIEW's omitted `d` a lazy filter, so
/// TLC fails comparing 1 with "a" (exit 75, 1 state). No engine may pass it: each refuses the
/// membership test, whose answer depends on whether TLC has listed the filter
#[test]
fn view_with_a_symmetry_of_identities_never_passes_a_lazy_filter() {
    let trivial = r#"---- MODULE TrivialSymViewFilter ----
EXTENDS Integers, Sequences, TLC
CONSTANTS m
VARIABLES x, d
Sym == {[v \in {m} |-> v]}
V == x
Init == x = 0 /\ d = {p \in {m, "a"} \X {1} : p[1] = m}
Next == x' = x /\ d' = d
Inv == ~(<<"a", 1>> \in d) /\ ~(<<1, "a">> \in d)
Low == x = 0
====
"#;
    let two = trivial
        .replace("TrivialSymViewFilter", "TwoIdSymViewFilter")
        .replace("CONSTANTS m", "CONSTANTS a, b, m")
        .replace(
            r"Sym == {[v \in {m} |-> v]}",
            "S == {[v \\in {a} |-> v], [v \\in {b} |-> v]}\nSym == S",
        );
    let rest = "INIT Init\nNEXT Next\nVIEW V\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n";
    for (name, tla, constants) in [
        ("TrivialSymViewFilter", trivial, "m = m"),
        ("TwoIdSymViewFilter", &two, "a = a b = b m = m"),
    ] {
        let cfg = format!("CONSTANTS {constants}\n{rest}");
        check_projection(
            name,
            tla,
            &format!("{cfg}INVARIANT Inv\n"),
            &Tlc::Unsupported,
            None,
        );
        // an invariant that leaves the filter alone passes everywhere
        let want = Tlc::Passed((1, 2, 1));
        check_projection(
            name,
            tla,
            &format!("{cfg}INVARIANT Low\n"),
            &want,
            Some(&want),
        );
    }
}

#[test]
fn view_symmetry_refuses_partial_derived_and_context_reads() {
    for (name, view) in [
        ("Drop", "x"),
        ("Mixed", "<<x, y, x = a1>>"),
        ("Shared", "<<X, y, X = a1>>"),
        ("Param", "<<x, y, Test(a1)>>"),
        ("LetRead", "<<x, y, LET Z == X IN Z>>"),
        ("SetRead", "<<x, {y}>>"),
        ("Conditional", "IF x = y THEN <<x,y>> ELSE <<y,x>>"),
        ("Effect", "<<x, y, Print(c, c)>>"),
        ("Context", r#"<<x, y, TLCGet("level")>>"#),
    ] {
        let tla = PROJECTION.replace("V == <<x, y>>", &format!("V == {view}"));
        check_projection(name, &tla, PROJECTION_CFG, &Tlc::Unsupported, None);
    }
    let trace = PROJECTION
        .replace(
            "EXTENDS Naturals, TLC",
            "EXTENDS Naturals, TLC, Sequences, TLCExt",
        )
        .replace("V == <<x, y>>", "V == <<x, y, Len(Trace)>>")
        .replace(
            r"Next == c < 2 /\ x' \in A /\ y' \in A /\ c' = c + 1",
            "Next == UNCHANGED <<x, y, c>>",
        );
    check_projection(
        "InitialTrace",
        &trace,
        PROJECTION_CFG,
        &Tlc::Unsupported,
        None,
    );
}

/// Simultaneous `VIEW` + `SYMMETRY` matches TLC's `VIEW(min_orbit(s))` semantics across
/// symmetric fixed-variable views and asymmetric views of one moved variable, on every backend
/// and storage mode. A view that may tell which image TLC picks among several moved variables
/// is refused.
#[test]
fn view_with_symmetry_symmetric_and_asymmetric() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cfg = "CONSTANTS s1 = s1\n          s2 = s2\nSYMMETRY Sym\nVIEW V\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    // 1. Symmetric fixed-variable VIEW + SYMMETRY: TLC exits 0, (3 distinct, 6 generated, depth 3)
    let fixed_tla = r#"---- MODULE ViewSymFixed ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES x, y
Sym == Permutations({s1, s2})
V == y
Init == x \in {s1, s2} /\ y = 0
Next == y < 2 /\ x' \in {s1, s2} /\ y' = y + 1
====
"#;
    check_matrix(
        dir.path(),
        "ViewSymFixed",
        fixed_tla,
        cfg,
        &Tlc::Passed((3, 6, 3)),
        &Tlc::Passed((3, 6, 3)),
        &Tlc::Unsupported,
    );

    // 2. Asymmetric VIEW on a single orbit: TLC evaluates VIEW(min_orbit(s)) -> (1, 3, 1)
    let asym1_tla = r#"---- MODULE ViewSymAsym1 ----
EXTENDS TLC
CONSTANTS s1, s2
VARIABLE x
Sym == Permutations({s1, s2})
V == IF x = s1 THEN 1 ELSE 2
Init == x \in {s1, s2}
Next == UNCHANGED x
====
"#;
    check_matrix(
        dir.path(),
        "ViewSymAsym1",
        asym1_tla,
        cfg,
        &Tlc::Passed((1, 3, 1)),
        &Tlc::Passed((1, 3, 1)),
        &Tlc::Unsupported,
    );

    // 3. Discriminating VIEW(min_orbit(s)) vs min_orbit(VIEW(s)) in one variable: TLC gives (2, 4, 1)
    let asym2_tla = r#"---- MODULE ViewSymAsym2 ----
EXTENDS TLC
CONSTANTS s1, s2
VARIABLE st
Sym == Permutations({s1, s2})
V == st[2]
Init == st = <<s1, s2>> \/ st = <<s2, s2>>
Next == UNCHANGED st
====
"#;
    check_matrix(
        dir.path(),
        "ViewSymAsym2",
        asym2_tla,
        cfg,
        &Tlc::Passed((2, 4, 1)),
        &Tlc::Passed((2, 4, 1)),
        &Tlc::Unsupported,
    );

    // dropping b can make the view depend on SANY's variable order
    let multi_var_tla = r#"---- MODULE ViewSymMultiVar ----
EXTENDS TLC
CONSTANTS s1, s2
VARIABLES b, a
Sym == Permutations({s1, s2})
V == a
Init == (b = s1 /\ a = s2) \/ (b = s2 /\ a = s2)
Next == UNCHANGED <<b, a>>
====
"#;
    check_matrix(
        dir.path(),
        "ViewSymMultiVar",
        multi_var_tla,
        cfg,
        &Tlc::Refused,
        &Tlc::Refused,
        &Tlc::Refused,
    );

    // 5. Unfingerprintable successor omitted from VIEW under VIEW + SYMMETRY:
    // TLC deep-normalizes all state variables and exits 75; compiled must never exit 0
    let norm_tla = r#"---- MODULE ViewSymOmittedNorm ----
EXTENDS TLC
CONSTANTS s1, s2
VARIABLES x, s
Sym == Permutations({s1, s2})
V == x
Init == x = 0 /\ s = {}
Next == x' = 1 /\ s' = {1, TRUE}
====
"#;
    let (spec, conf) = write_spec(dir.path(), "ViewSymOmittedNorm", norm_tla, cfg);
    for (tag, args, env) in [
        ("interp", &["--cpu-backend", "interp"][..], &[][..]),
        ("auto-cold", &["--cpu-backend", AUTO_COLD][..], &[][..]),
        (
            "auto-promoted",
            &["--cpu-backend", AUTO_COLD][..],
            &[("WARPSPEC_TIER0_MAX_STATES", "0")][..],
        ),
    ] {
        let (code, v) = check_with(&spec, &conf, args, env);
        assert!(
            matches!(code, Some(1) | Some(75)) && v["result"] != "ok",
            "{tag} must refuse or fail with TLC exit 75, never pass: {v}"
        );
    }
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        let (code, v) = check_with(&spec, &conf, &["--cpu-backend", backend], &[]);
        assert!(
            matches!(code, Some(1) | Some(75)) && v["result"] != "ok",
            "{backend} must never exit 0: {v}"
        );
    }

    // 6. Lazy filter beside a permuted variable under VIEW + SYMMETRY -> refused rather than
    // eagerly marking the filter listed and passing an invariant TLC fails on
    let filter_tla = r#"---- MODULE ViewSymFilter ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES a, b
Sym == Permutations({s1, s2})
V == a
Init == a = s1 /\ b = {t \in ((1..2) \X (1..2)) : t[1] = 2}
Next == UNCHANGED <<a, b>>
Inv == ~(<<1, "a">> \in b)
====
"#;
    let filter_cfg = format!("{cfg}INVARIANT Inv\n");
    check_matrix(
        dir.path(),
        "ViewSymFilter",
        filter_tla,
        &filter_cfg,
        &Tlc::Refused,
        &Tlc::Refused,
        &Tlc::Refused,
    );
}

/// Simultaneous `VIEW` + `SYMMETRY` with asymmetric invariants (both pass when the violating
/// copy shares an already-seen view, and violation with TLC's exact trace when unseen), plus
/// `CONSTRAINT`, `ACTION_CONSTRAINT`, `TLCGet("level")`, and liveness `PROPERTIES`.
#[test]
fn view_with_symmetry_invariants_constraints_level_and_liveness() {
    let dir = tempfile::tempdir().expect("temp dir");

    // 1. Asymmetric invariant pass (violating copy aliases already-seen view y = 0): TLC (2, 5, 2)
    let inv_pass_tla = r#"---- MODULE ViewSymAsymInvPass ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES x, y
Sym == Permutations({s1, s2})
V == y
Inv == x /= s2
Init == x = s1 /\ y = 0
Next == (x' = s2 /\ y' = 0) \/ (x' = s1 /\ y' = 1)
====
"#;
    let inv_cfg = "CONSTANTS s1 = s1\n          s2 = s2\nSYMMETRY Sym\nVIEW V\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    check_matrix(
        dir.path(),
        "ViewSymAsymInvPass",
        inv_pass_tla,
        inv_cfg,
        &Tlc::Passed((2, 5, 2)),
        &Tlc::Passed((2, 5, 2)),
        &Tlc::Unsupported,
    );

    // 2. Asymmetric invariant violation on unseen view y = 1: TLC exits 12 with 2-state trace
    let inv_fail_tla = r#"---- MODULE ViewSymAsymInvFail ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES x, y
Sym == Permutations({s1, s2})
V == y
Inv == x /= s2
Init == x = s1 /\ y = 0
Next == x' = s2 /\ y' = 1
====
"#;
    let inv_trace = [
        serde_json::json!({"x": "s1", "y": 0}),
        serde_json::json!({"x": "s2", "y": 1}),
    ];
    check_matrix(
        dir.path(),
        "ViewSymAsymInvFail",
        inv_fail_tla,
        inv_cfg,
        &Tlc::Violated("Inv", &inv_trace),
        &Tlc::Violated("Inv", &inv_trace),
        &Tlc::Unsupported,
    );

    // 3. CONSTRAINT + ACTION_CONSTRAINT under VIEW + SYMMETRY: TLC (3, 8, 3)
    let con_tla = r#"---- MODULE ViewSymConstraint ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES x, y
Sym == Permutations({s1, s2})
V == y
C == x = s1
AC == x /= x' \/ y < 2
Init == x \in {s1, s2} /\ y = 0
Next == y < 3 /\ x' \in {s1, s2} /\ y' = y + 1
====
"#;
    let con_cfg = "CONSTANTS s1 = s1\n          s2 = s2\nSYMMETRY Sym\nVIEW V\nCONSTRAINT C\nACTION_CONSTRAINT AC\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    check_matrix(
        dir.path(),
        "ViewSymConstraint",
        con_tla,
        con_cfg,
        &Tlc::Passed((3, 8, 3)),
        &Tlc::Passed((3, 8, 3)),
        &Tlc::Unsupported,
    );

    // 4. TLCGet("level") inside VIEW with SYMMETRY: TLC (2, 4, 2)
    let lvl_tla = r#"---- MODULE ViewSymLevelBoth ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES x, step
Sym == Permutations({s1, s2})
V == <<x, TLCGet("level")>>
Init == step = 0 /\ x = s1
Next ==
    \/ (step = 0 /\ step' = 1 /\ x' = s2)
    \/ (step = 0 /\ step' = 1 /\ x' = s1)
    \/ (step = 1 /\ step' = 2 /\ x' = s2)
====
"#;
    let lvl_cfg = "CONSTANTS s1 = s1\n          s2 = s2\nSYMMETRY Sym\nVIEW V\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
    check_matrix(
        dir.path(),
        "ViewSymLevelBoth",
        lvl_tla,
        lvl_cfg,
        &Tlc::Passed((2, 4, 2)),
        &Tlc::Refused,
        &Tlc::Refused,
    );

    // 4b. TLCExt!Trace inside VIEW with SYMMETRY: TLC gives (1, 2, 1) because the fresh
    // level-1 representative has a singleton Trace
    let trace_tla = r#"---- MODULE ViewSymTrace ----
EXTENDS Sequences, TLC, TLCExt
CONSTANTS s1, s2
VARIABLE x
Sym == Permutations({s1, s2})
V == Len(Trace)
Init == x = s1
Next == x = s1 /\ x' = s2
====
"#;
    check_matrix(
        dir.path(),
        "ViewSymTrace",
        trace_tla,
        lvl_cfg,
        &Tlc::Passed((1, 2, 1)),
        &Tlc::Refused,
        &Tlc::Refused,
    );

    // 5. Liveness PROPERTIES under VIEW + SYMMETRY:
    let live_pass_tla = r#"---- MODULE ViewSymLivePass ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES x, step
Sym == Permutations({s1, s2})
V == <<x, step>>
Init == x = s1 /\ step = 0
Next == (step = 0 /\ x' = s2 /\ step' = 1)
     \/ (step = 1 /\ x' = s2 /\ step' = 2)
     \/ (step = 2 /\ x' = s1 /\ step' = 1)
Spec == Init /\ [][Next]_<<x, step>> /\ WF_<<x, step>>(Next)
PropPass == <>[](step \in {1, 2})
====
"#;
    let live_pass_cfg = "CONSTANTS s1 = s1\n          s2 = s2\nSYMMETRY Sym\nVIEW V\nSPECIFICATION Spec\nPROPERTIES PropPass\n";
    check_matrix(
        dir.path(),
        "ViewSymLivePass",
        live_pass_tla,
        live_pass_cfg,
        &Tlc::Refused,
        &Tlc::Refused,
        &Tlc::Refused,
    );
    let (spec, conf) = write_spec(dir.path(), "ViewSymLivePass", live_pass_tla, live_pass_cfg);
    let (code, v) = check_with(
        &spec,
        &conf,
        &["--cpu-backend", "interp", "--skip-liveness"],
        &[],
    );
    assert_report("safety only", code, v, &Tlc::Passed((3, 4, 3)));
    let live_fail_tla = r#"---- MODULE ViewSymLiveFail ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES x, step
Sym == Permutations({s1, s2})
V == <<x, step>>
Init == x = s1 /\ step = 0
Next == (step = 0 /\ x' = s2 /\ step' = 1)
     \/ (step = 1 /\ x' = s2 /\ step' = 2)
     \/ (step = 2 /\ x' = s1 /\ step' = 1)
Spec == Init /\ [][Next]_<<x, step>> /\ WF_<<x, step>>(Next)
PropFail == <>(step = 3)
====
"#;
    let live_fail_cfg = "CONSTANTS s1 = s1\n          s2 = s2\nSYMMETRY Sym\nVIEW V\nSPECIFICATION Spec\nPROPERTIES PropFail\n";
    let (spec, conf) = write_spec(dir.path(), "ViewSymLiveFail", live_fail_tla, live_fail_cfg);
    for backend in crate::harness::active_backends(&["interp", "jit", "rustc", AUTO_COLD]) {
        let (code, v) = check_with(&spec, &conf, &["--cpu-backend", backend], &[]);
        assert_report(backend, code, v.clone(), &Tlc::Refused);
        assert_eq!(v["error"]["reason"], "unsupported", "{v}");
        assert!(v["stats"].is_null() && v["lasso_trace"].is_null(), "{v}");
    }

    // 5b. Asymmetric Next where TLC's VIEW+SYMMETRY graph aliases (s2, 0) to (s1, 0) and passes
    let alias_live_tla = r#"---- MODULE ViewSymLiveAlias ----
EXTENDS Naturals, TLC
CONSTANTS s1, s2
VARIABLES x, phase
Sym == Permutations({s1, s2})
V == <<x, phase>>
Init == x = s1 /\ phase = 0
Next == (x = s1 /\ phase = 0 /\ x' = s2 /\ phase' = 0)
     \/ (x = s2 /\ phase = 0 /\ x' = s2 /\ phase' = 1)
     \/ (phase = 1 /\ UNCHANGED <<x, phase>>)
Spec == Init /\ [][Next]_<<x, phase>> /\ WF_<<x, phase>>(Next)
Prop == <>[](phase = 0)
====
"#;
    let alias_live_cfg = "CONSTANTS s1 = s1\n          s2 = s2\nSYMMETRY Sym\nVIEW V\nSPECIFICATION Spec\nPROPERTIES Prop\n";
    check_matrix(
        dir.path(),
        "ViewSymLiveAlias",
        alias_live_tla,
        alias_live_cfg,
        &Tlc::Refused,
        &Tlc::Refused,
        &Tlc::Refused,
    );
}

/// Reverse the arena's allocation order without changing TLC's model value order
#[test]
fn symmetry_lir_uses_values_not_handle_order() {
    use std::sync::Arc;
    use warpspec_cranelift::Arena;
    use warpspec_gen::pipeline::{CompileRequest, CompileTarget, EffectGrant};
    use warpspec_intern::DynVal::{Bool, Func, Int, Model, Seq};
    use warpspec_lir::interp::{Error, Interp, Sink, Value};
    use warpspec_lir::ir::{ArenaFn, Int as Width};

    struct Queue {
        arena: Arc<Arena>,
        next: Vec<Value>,
    }
    impl Sink for Queue {
        fn generated(&mut self) {}
        fn overflow(&mut self) {
            panic!("queue overflow")
        }
        fn pruned(&mut self, _: u32) {
            panic!("unexpected pruning")
        }
        fn emit(&mut self, s: Value) {
            self.next.push(s);
        }
        fn arena(&mut self, f: ArenaFn, args: &[Value]) -> Result<Value, Error> {
            self.arena.eval(f, args).map_err(Error::Malformed)
        }
    }
    let spec = "specs/regress/SymQueueGrow.tla";
    let cfg = "specs/regress/SymQueueGrow.cfg";
    let root = crate::harness::repo();
    let fixture = pipeline::Fixture::load(
        "SymQueueGrow",
        &std::fs::read_to_string(root.join(spec)).unwrap(),
        &std::fs::read_to_string(root.join(cfg)).unwrap(),
    )
    .unwrap();
    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    let package = fixture.compile(request, Default::default()).unwrap();
    let module = package.lir().expect("verdict module");
    let report = json(&run(&["check", spec, cfg, "--gpu-report", "--json"]));
    assert_eq!(report["eligible"], false);
    assert_eq!(report["blockers"][0]["kind"], "interned_handle");
    for dialect in [warpspec_lir::Dialect::Msl, warpspec_lir::Dialect::Cuda] {
        let blocker = warpspec_lir::lower_module(module.clone(), "queue", dialect)
            .expect_err("CPU-only arena");
        assert_eq!(
            blocker.kind,
            warpspec_lir::gpu::Kind::InternedHandle,
            "{blocker:?}"
        );
    }
    let it = Interp::new(module).unwrap();
    let words = |ws: &[u64]| {
        Value::Array(
            ws.iter()
                .map(|&w| Value::int(Width::U64, i128::from(w)))
                .collect(),
        )
    };
    let packed = |h: u64, who: u64| {
        let w0 = 1u64 | (1u64 << 2) | (1u64 << 3) | (h << 4) | (who << 36);
        words(&[w0, 0])
    };
    for order in [["p1", "p2"], ["p2", "p1"]] {
        let mut queue = Queue {
            arena: Arena::new(module.intern.as_ref().unwrap()),
            next: vec![],
        };
        let payload = |n: &str, tag: i32| {
            let p = Model(n.into());
            Func(vec![(p, Seq(vec![Int(tag), Bool(false)]))])
        };
        let intern_fresh = |n| u64::from(queue.arena.get().intern(&payload(n, 1)).unwrap().raw());
        let first = intern_fresh(order[0]);
        // ids count entries within each shard, not across the whole arena
        for i in 0..4096 {
            queue.arena.get().intern_int(i).unwrap();
        }
        assert!(first < intern_fresh(order[1]));
        // tied `who = {p1, p2}` forces `canon` through `gm::sym_less` on the reversed handles
        let least_fresh = packed(intern_fresh("p1"), 0b11);
        let other_fresh = packed(intern_fresh("p2"), 0b11);
        assert_eq!(
            it.call("canon", &mut [other_fresh], Some(&mut queue))
                .unwrap(),
            least_fresh
        );
        assert_eq!(
            it.call("canon", &mut [least_fresh.clone()], Some(&mut queue))
                .unwrap(),
            least_fresh
        );
        let seeded_p1 = u64::from(queue.arena.get().intern(&payload("p1", 0)).unwrap().raw());
        let least = packed(seeded_p1, 0b01);
        let mut frontier = vec![words(&module.meta.init)];
        let mut seen = Vec::new();
        let mut generated = 0;
        while let Some(s) = frontier.pop() {
            generated += 1;
            let key = it
                .call("canon", &mut [s.clone()], Some(&mut queue))
                .unwrap();
            if seen.contains(&key) {
                continue;
            }
            seen.push(key);
            it.call("successors", &mut [s], Some(&mut queue)).unwrap();
            frontier.append(&mut queue.next);
        }
        assert_eq!((seen.len(), generated), (4, 8));
        assert_eq!(seen[1], least);
    }
}

/// TLC's simulator never compares the mixed function with its image during a walk
#[test]
fn symmetry_simulation_walks_concrete_queues() {
    let spec = Path::new("specs/regress/SymWalk.tla");
    let cfg = spec.with_extension("cfg");
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let (code, v) = check_with(
            spec,
            &cfg,
            &[
                "--cpu-backend",
                backend,
                "--threads",
                "1",
                "--simulate",
                "--num-traces",
                "20",
                "--depth",
                "5",
                "--seed",
                "1",
            ],
            &[],
        );
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["simulation"]["traces_completed"], 20, "{backend}: {v}");
        assert_eq!(v["simulation"]["states_generated"], 101, "{backend}: {v}");
    }
}

/// LiveCheck fingerprints the trace, so TLC exits 255 instead of completing the walk
#[test]
fn symmetry_simulation_refuses_temporal_traces() {
    let dir = tempfile::tempdir().unwrap();
    let tla = include_str!("../../specs/regress/SymWalk.tla")
        .replace("MODULE SymWalk ", "MODULE SymWalkLive ")
        .replace(
            "====",
            "Spec == Init /\\ [][Next]_q\nLive == []<>(Len(q) >= 0)\n====",
        );
    let (spec, cfg) = write_spec(
        dir.path(),
        "SymWalkLive",
        &tla,
        "CONSTANTS p1 = p1 p2 = p2\nSYMMETRY Sym\nSPECIFICATION Spec\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in crate::harness::active_backends(&["interp", AUTO_COLD, "jit", "rustc"]) {
        let (code, v) = check_with(
            &spec,
            &cfg,
            &[
                "--cpu-backend",
                backend,
                "--simulate",
                "--num-traces",
                "20",
                "--depth",
                "5",
                "--seed",
                "1",
            ],
            &[],
        );
        assert_report(backend, code, v, &Tlc::Unsupported);
    }
}

/// TLC exits 75 sorting the swapped set. The arena sorts eagerly, so it must
/// stop without guessing whether TLC would reach the sort, not widen the layout
#[test]
fn symmetry_set_sort_is_not_overflow() {
    let dir = tempfile::tempdir().unwrap();
    let (spec, cfg) = write_spec(
        dir.path(),
        "SetImg",
        r#"---- MODULE SetImg ----
EXTENDS Naturals, Sequences, TLC
CONSTANTS p1, p2
VARIABLE q
F == (p1 :> 0) @@ (p2 :> FALSE)
G == (p1 :> 1) @@ (p2 :> "s")
Sym == Permutations({p1, p2})
Init == q = << >>
Next == Len(q) < 1 /\ q' = Append(q, {F, G})
====
"#,
        "CONSTANTS p1 = p1 p2 = p2\nSYMMETRY Sym\nINIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in crate::harness::active_backends(&[AUTO_COLD, "jit", "rustc"]) {
        let spill = dir.path().join(backend);
        for storage in [
            &[][..],
            &["--compact", "1024"],
            &[
                "--compact",
                "1024",
                "--spill",
                arg(&spill),
                "--spill-ram",
                "0",
            ],
        ] {
            let mut args = vec!["--cpu-backend", backend];
            args.extend_from_slice(storage);
            let (code, v) = check_with(&spec, &cfg, &args, &[]);
            assert!(v["auto_widen"].is_null(), "{backend}: {v}");
            assert_ne!(
                v["error"]["reason"], "unsupported",
                "{backend} ({storage:?}) stopped as unsupported instead of set-sort refusal: {v}"
            );
            assert_report(backend, code, v, &Tlc::Stopped("runner"));
        }
    }
}

/// TLC exits 75 in Init or Next. With two variables the compiled comparison
/// cannot establish which value TLC visits first, so it must stop without a verdict
#[test]
fn symmetry_interned_initial_and_ambiguous_successor() {
    let dir = tempfile::tempdir().unwrap();
    let walk = include_str!("../../specs/regress/SymWalk.tla");
    let cfg = include_str!("../../specs/regress/SymWalk.cfg");
    let init = walk
        .replace("SymWalk", "SymInit")
        .replace("Init == q = << >>", "Init == q = << <<F>> >>");
    check_matrix(
        dir.path(),
        "SymInit",
        &init,
        cfg,
        &Tlc::InitEvaluation,
        &UNSETTLED,
        &UNSETTLED,
    );
    let multi = walk
        .replace("SymWalk", "SymMulti")
        .replace("VARIABLE q", "VARIABLES q, x")
        .replace("Init == q = << >>", r"Init == q = << >> /\ x = 0")
        .replace(
            r"Next == Grow \/ Prune",
            r"Next == (Grow \/ Prune) /\ UNCHANGED x",
        );
    let fault = Tlc::Successor(75, "next_evaluation", &[serde_json::json!({"q":[],"x":0})]);
    let (spec, conf) = write_spec(dir.path(), "SymMulti", &multi, cfg);
    let (code, v) = check_with(&spec, &conf, &["--cpu-backend", "interp"], &[]);
    assert_report("SymMulti interp", code, v, &fault);
    check_auto_and_compiled(
        dir.path(),
        "SymMulti",
        (&spec, &conf),
        &fault,
        &fault,
        &UNSETTLED,
        &UNSETTLED,
    );
}
