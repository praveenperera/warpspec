//! Reduced safety counts and full-state temporal verdicts under SYMMETRY

use serde_json::{Value, json};

use crate::evaluation_order::{Answer, assert_answer};
use crate::harness::{AUTO_COLD, counts, json, repo, run};
use crate::support::{self, BACKENDS, arg, modes, write_spec};

/// How a check ends: exit 0 with its counts, or exit 13 for the named PROPERTY with its counts
#[derive(Clone, Copy, Debug, PartialEq)]
enum End {
    Holds((u64, u64, u64)),
    Violated(&'static str, (u64, u64, u64)),
}

impl End {
    /// The violated PROPERTY, if any, and the counts
    fn parts(self) -> (Option<String>, (u64, u64, u64)) {
        match self {
            End::Holds(c) => (None, c),
            End::Violated(p, c) => (Some(p.to_string()), c),
        }
    }
}

/// A verdict and its concrete counterexample
struct Run {
    end: Option<(Option<String>, (u64, u64, u64))>,
    lasso: Vec<(Value, Value)>,
    back_to: Value,
}

fn check_with(spec: &str, cfg: &str, backend: &str, threads: &str, extra: &[&str]) -> (Run, Value) {
    let tla = repo().join(format!("specs/regress/{spec}.tla"));
    let conf = repo().join(format!("specs/regress/{cfg}.cfg"));
    let mut args = vec![
        "check",
        arg(&tla),
        arg(&conf),
        "--cpu",
        "--threads",
        threads,
        "--cpu-backend",
        backend,
        "--json",
    ];
    args.extend_from_slice(extra);
    let out = run(&args);
    let v = json(&out);
    let end = match (out.status.code(), v["result"].as_str()) {
        (Some(0), Some("ok")) => Some((None, counts(&v))),
        (Some(13), Some("violation")) => {
            let p = v["violation"]["property"].as_str().expect("a property");
            Some((Some(p.to_string()), counts(&v)))
        }
        _ => None,
    };
    let lasso = ["stem", "cycle"]
        .iter()
        .flat_map(|k| v["lasso_trace"][k].as_array().cloned().unwrap_or_default())
        .map(|s| (s["vars"].clone(), s["action"].clone()))
        .collect();
    let r = Run {
        end,
        lasso,
        back_to: v["lasso_trace"]["back_to"]["action"].clone(),
    };
    (r, v)
}

fn check(spec: &str, cfg: &str, backend: &str) -> (Run, Value) {
    check_with(spec, cfg, backend, "1", &[])
}

/// Verdict without symmetry, counts from the reduced safety search
const CASES: [(&str, &str, End); 12] = [
    ("SymLive", "SymLiveLive", End::Holds((9, 17, 6))),
    (
        "SymLive",
        "SymLiveFail",
        End::Violated("NeverAllDone", (9, 17, 6)),
    ),
    ("SymMutex", "SymMutexWFSome", End::Holds((21, 55, 11))),
    ("SymMutex", "SymMutexWFFreed", End::Holds((21, 55, 11))),
    (
        "SymMutex",
        "SymMutexWFStarve",
        End::Violated("Starve", (21, 55, 11)),
    ),
    ("SymMutex", "SymMutexSFStarve", End::Holds((21, 55, 11))),
    (
        "SymMutex",
        "SymMutexSFServed",
        End::Violated("ServedCycles", (21, 55, 11)),
    ),
    // TLC's check over the orbits misses the violation
    ("SymEdges", "SymEdges", End::Violated("Prop", (2, 5, 2))),
    // TLC's check over the orbits reports a violation no behavior has
    ("SymFairExit", "SymFairExit", End::Holds((4, 8, 3))),
    ("SymReplay", "SymReplay", End::Violated("Prop", (3, 7, 3))),
    ("SymTwist", "SymTwist", End::Violated("Prop", (3, 5, 3))),
    ("SymTableau", "SymTableau", End::Violated("Prop", (2, 5, 2))),
];

/// Every CPU backend gives the full-state temporal verdict and witness with reduced safety counts
#[test]
fn tier0_checks_every_state_as_the_compiled_pipeline_does() {
    for (spec, cfg, want) in CASES {
        let (reference, v) = check(spec, cfg, "interp");
        assert_eq!(reference.end, Some(want.parts()), "{cfg}: {v}");
        assert_eq!(
            reference.lasso.is_empty(),
            matches!(want, End::Holds(_)),
            "{cfg}: {v}"
        );
        for backend in BACKENDS {
            let (r, v) = check(spec, cfg, backend);
            assert_eq!(r.end, Some(want.parts()), "{cfg} ({backend}): {v}");
            assert_eq!(r.lasso, reference.lasso, "{cfg} ({backend}): {v}");
            assert_eq!(r.back_to, reference.back_to, "{cfg} ({backend}): {v}");
        }
    }
}

/// No backend can select the reduced graph for temporal verdicts
#[test]
fn tier0_leaves_the_check_over_orbits_to_the_compiled_pipeline() {
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let out = run(&[
            "check",
            "specs/regress/SymEdges.tla",
            "--cpu-backend",
            backend,
            "--unsafe-symmetry-liveness",
            "--json",
        ]);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(1), "{v}");
        assert_eq!(v["error"]["kind"], "usage", "{v}");
        assert!(v["stats"].is_null() && v["violation"].is_null(), "{v}");
    }
}

/// `Next` divides by zero from `x = {p2}`, a state only the search over every state keeps, as
/// `{p1}` stands for its orbit. TLC (2026.11.28, `-workers 1 -fp 0`) never meets the error:
/// with `WF_x(Next)` Full holds (3 distinct states, 4 generated, depth 3), and without it Full
/// is violated, stuttering at `{p1}`. The check over every state meets it, so no backend may
/// pass or report a violation there: each stops with an error
const SYM_ERR: &str = "---- MODULE SymErr ----
EXTENDS TLC, Integers
CONSTANT P
VARIABLE x
Init == x = {}
Next == \\E p \\in P \\ x : /\\ x' = x \\cup {p}
                         /\\ IF x = {CHOOSE q \\in P : q # p} /\\ p = CHOOSE q \\in P : TRUE THEN 1 \\div 0 = 0 ELSE TRUE
Fair == Init /\\ [][Next]_x /\\ WF_x(Next)
Unfair == Init /\\ [][Next]_x
Full == <>(x = P)
Sym == Permutations(P)
====
";

#[test]
fn an_error_on_a_state_only_the_search_over_every_state_keeps_stops_the_check() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for spec in ["Fair", "Unfair"] {
        let cfg = format!(
            "CONSTANT P = {{p1, p2}}\nSYMMETRY Sym\nSPECIFICATION {spec}\nPROPERTY Full\nCHECK_DEADLOCK FALSE\n"
        );
        let name = format!("SymErr{spec}");
        let text = SYM_ERR.replace("MODULE SymErr ", &format!("MODULE {name} "));
        let (tla, conf) = write_spec(dir.path(), &name, &text, &cfg);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let args = [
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
            let out = run(&args);
            let v = json(&out);
            let at = format!("{spec} {backend}");
            assert_eq!(out.status.code(), Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["lasso_trace"], Value::Null, "{at}: {v}");
            // without fairness no ENABLED meets the error first, so the interpreter's
            // second search does
            if backend == "interp" && spec == "Unfair" {
                let message = v["error"]["message"].as_str().unwrap_or_default();
                assert!(
                    message.contains("a state the search by orbits did not stand for"),
                    "{at}: {v}"
                );
            }
        }
    }
}

/// A safety part of a temporal PROPERTY, `~<>P` beside `<>[]Q` here, that names two of the
/// symmetric values. TLC asks it on the states it keeps for their classes, where `x = {b}` never
/// comes up and a step from `x = {a}` can be taken for one from `x = {b}`. TLC `-workers 1
/// -deadlock` passes `MissedPath` and exits 12 on `SpuriousPath` with a path through `x = {a}`,
/// 6 states generated, 3 distinct, depth 3 both times. Without the SYMMETRY it exits 12 on
/// `MissedPath`, 9 generated, 7 distinct, with the path below, and passes `SpuriousPath`, 10
/// generated, 7 distinct. Every engine gives the verdict of the concrete states and TLC's
/// reduced counts
#[test]
fn a_safety_part_under_symmetry_is_checked_on_every_state() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spec = |name: &str, never: &str| {
        let module = format!(
            r"---- MODULE {name} ----
EXTENDS Naturals, TLC
CONSTANTS S, a, b
VARIABLES x, y, n
vars == <<x, y, n>>
Init == x = S /\ y = {{}} /\ n = 0
Next == \/ n = 0 /\ n' = 1 /\ \E v \in S : x' = {{v}} /\ y' = {{}}
        \/ n = 1 /\ n' = 2 /\ y' = x /\ x' = {{}}
        \/ n = 2 /\ UNCHANGED vars
Spec == Init /\ [][Next]_vars
Perms == Permutations(S)
Prop == (~<>({never})) /\ <>[](n < 9)
====
"
        );
        let cfg = "CONSTANTS a = a b = b S = {a, b, c}\nSPECIFICATION Spec\nSYMMETRY Perms\n\
                   PROPERTY Prop\nCHECK_DEADLOCK FALSE\n";
        write_spec(dir.path(), name, &module, cfg)
    };
    let missed = spec("MissedPath", r"x = {b} /\ <>(y = {b})");
    let spurious = spec("SpuriousPath", r"x = {b} /\ <>(y = {a})");
    let path = json!([
        {"x": ["a", "b", "c"], "y": [], "n": 0},
        {"x": ["b"], "y": [], "n": 1},
        {"x": [], "y": ["b"], "n": 2},
    ]);
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let spill = dir.path().join(format!("spill-{backend}"));
        let storages: &[&[&str]] = if backend == "interp" {
            &[&[]]
        } else {
            &[&[], &["--spill", arg(&spill)], &["--compact", "16"]]
        };
        for storage in storages {
            let at = format!("{backend} {storage:?}");
            let check = |(tla, cfg): &(std::path::PathBuf, std::path::PathBuf)| {
                let args = ["check", arg(tla), arg(cfg), "--cpu", "--threads", "1"];
                let engine = ["--cpu-backend", backend, "--json"];
                let out = run(&[&args[..], &engine, storage].concat());
                (out.status.code(), json(&out))
            };
            let (code, v) = check(&missed);
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["kind"], "safety_temporal", "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Prop", "{at}: {v}");
            assert_eq!(counts(&v), (3, 6, 3), "{at}: {v}");
            let states = v["trace"].as_array().expect("a trace");
            let shown: Value = states.iter().map(|s| s["vars"].clone()).collect();
            assert_eq!(shown, path, "{at}: {v}");
            let (code, v) = check(&spurious);
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(counts(&v), (3, 6, 3), "{at}: {v}");
        }
    }
}

/// Asymmetric initial, state and action safety checks run only on the reduced search, never on
/// non-representative concrete states visited during the full-state temporal pass
#[test]
fn asymmetric_safety_checks_do_not_run_on_the_unreduced_graph() {
    for (spec, want) in [
        ("SymMixed", End::Violated("Live", (1, 3, 1))),
        ("SymInitError", End::Violated("Live", (1, 3, 1))),
        ("SymActError", End::Violated("Live", (2, 4, 2))),
    ] {
        let (reference, v) = check(spec, spec, "interp");
        assert_eq!(reference.end, Some(want.parts()), "{spec}: {v}");
        for backend in BACKENDS {
            let (r, v) = check(spec, spec, backend);
            assert_eq!(r.end, Some(want.parts()), "{spec} ({backend}): {v}");
            assert_eq!(r.lasso, reference.lasso, "{spec} ({backend}): {v}");
            assert_eq!(r.back_to, reference.back_to, "{spec} ({backend}): {v}");
        }
    }
}

/// Requesting listed history (`--dump-states`, `--dump-dot`, `--coverage`) on a SYMMETRY
/// temporal check succeeds on plain `auto` via the interpreter and refuses cleanly as
/// unsupported on forced JIT or `auto --spill` (never failing with an invalid search claim)
#[test]
fn listed_history_flags_refuse_compiled_symmetry_liveness_cleanly() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = repo().join("specs/regress/SymEdges.tla");
    let cfg = repo().join("specs/regress/SymEdges.cfg");
    let (reference, _) = check("SymEdges", "SymEdges", "interp");
    let want = End::Violated("Prop", (2, 5, 2));

    let dump_states = dir.path().join("states.dump");
    let dump_dot = dir.path().join("graph.dot");
    let spill_dir = dir.path().join("spill");
    let flags: [(&str, Vec<&str>); 3] = [
        ("dump-states", vec!["--dump-states", arg(&dump_states)]),
        ("dump-dot", vec!["--dump-dot", arg(&dump_dot)]),
        ("coverage", vec!["--coverage"]),
    ];

    for (label, extra) in &flags {
        // plain auto answers through the interpreter with the full-state lasso and reduced counts
        let mut auto_args = vec![
            "check",
            arg(&tla),
            arg(&cfg),
            "--cpu",
            "--threads",
            "1",
            "--cpu-backend",
            "auto",
            "--json",
        ];
        auto_args.extend(extra.iter().copied());
        let out = run(&auto_args);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(13), "auto {label}: {v}");
        assert_eq!(v["result"], "violation", "auto {label}: {v}");
        assert_eq!(v["violation"]["property"], "Prop", "auto {label}: {v}");
        assert_eq!(counts(&v), want.parts().1, "auto {label}: {v}");
        let lasso: Vec<(Value, Value)> = ["stem", "cycle"]
            .iter()
            .flat_map(|k| v["lasso_trace"][k].as_array().cloned().unwrap_or_default())
            .map(|s| (s["vars"].clone(), s["action"].clone()))
            .collect();
        assert_eq!(lasso, reference.lasso, "auto {label}: {v}");
        assert_eq!(
            v["lasso_trace"]["back_to"]["action"], reference.back_to,
            "auto {label}: {v}"
        );

        // forced JIT and auto --spill refuse cleanly as unsupported
        for (mode, prefix) in [
            ("jit", vec!["--cpu-backend", "jit"]),
            (
                "auto-spill",
                vec![
                    "--cpu-backend",
                    "auto",
                    "--spill",
                    arg(&spill_dir),
                    "--spill-ram",
                    "1M",
                ],
            ),
        ] {
            let mut args = vec![
                "check",
                arg(&tla),
                arg(&cfg),
                "--cpu",
                "--threads",
                "1",
                "--json",
            ];
            args.extend(prefix);
            args.extend(extra.iter().copied());
            let out = run(&args);
            let v = json(&out);
            assert_eq!(out.status.code(), Some(1), "{mode} {label}: {v}");
            assert_eq!(v["result"], "stopped", "{mode} {label}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{mode} {label}: {v}");
            assert!(
                v["stats"].is_null() && v["lasso_trace"].is_null(),
                "{mode} {label}: {v}"
            );
            let msg = v["error"]["message"].as_str().unwrap_or_default();
            assert!(
                !msg.contains("invalid search claim"),
                "{mode} {label}: unexpected claim failure: {v}"
            );
        }
    }
}

/// Representative passing and violated SYMMETRY liveness cases reused across JIT storage and
/// parallelism modes
const JIT_MATRIX_CASES: [(&str, &str, End); 6] = [
    ("SymLive", "SymLiveLive", End::Holds((9, 17, 6))),
    (
        "SymLive",
        "SymLiveFail",
        End::Violated("NeverAllDone", (9, 17, 6)),
    ),
    ("SymMutex", "SymMutexWFSome", End::Holds((21, 55, 11))),
    (
        "SymMutex",
        "SymMutexWFStarve",
        End::Violated("Starve", (21, 55, 11)),
    ),
    ("SymEdges", "SymEdges", End::Violated("Prop", (2, 5, 2))),
    ("SymTwist", "SymTwist", End::Violated("Prop", (3, 5, 3))),
];

/// Compiled JIT SYMMETRY liveness matches the single-thread reference under multi-threading,
/// 128-bit fingerprints, and real disk spilling
#[test]
fn jit_symmetry_liveness_matches_reference_across_threads_fp128_and_spill() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let spill_dir = dir.path().join("spill");
    std::fs::create_dir_all(&spill_dir).expect("create spill dir");
    let spill_arg = arg(&spill_dir);

    for (spec, cfg, want) in JIT_MATRIX_CASES {
        let (reference, ref_v) = check(spec, cfg, "interp");
        assert_eq!(reference.end, Some(want.parts()), "{cfg} interp: {ref_v}");
        assert_eq!(
            reference.lasso.is_empty(),
            matches!(want, End::Holds(_)),
            "{cfg} interp: {ref_v}"
        );

        let configs: [(&str, &str, &[&str], &str); 4] = [
            ("threads=4", "4", &[], "narrow"),
            ("fp128", "1", &["--fp128"], "wide"),
            ("threads=4 fp128", "4", &["--fp128"], "wide"),
            (
                "threads=4 spill",
                "4",
                &["--spill", spill_arg, "--spill-ram", "0"],
                "spill",
            ),
        ];

        for (label, threads, extra, expected_index_kind) in configs {
            let (r, v) = check_with(spec, cfg, "jit", threads, extra);
            assert_eq!(r.end, Some(want.parts()), "{cfg} ({label}): {v}");
            assert_eq!(r.lasso, reference.lasso, "{cfg} ({label}): {v}");
            assert_eq!(r.back_to, reference.back_to, "{cfg} ({label}): {v}");
            assert_eq!(
                v["runner"]["index"]["kind"], expected_index_kind,
                "{cfg} ({label}): unexpected index kind in {v}"
            );
            if extra.contains(&"--spill") {
                assert_eq!(
                    std::fs::read_dir(&spill_dir)
                        .expect("read spill dir")
                        .count(),
                    0,
                    "{cfg} ({label}): spill files left behind in {}",
                    spill_dir.display()
                );
            }
        }
    }
}

/// Strings and model values that meet in one variable are ranked together, and a permutation
/// moves only the model values
#[test]
fn strings_beside_model_values_stay_where_a_permutation_moves_those() {
    let state =
        |owner: &str, seen: &str, msg: &str| json!({"owner": owner, "seen": seen, "msg": msg});
    let witness = [
        state("\"none\"", "{}", "[type |-> \"idle\"]"),
        state("p1", "{p1}", "[type |-> \"one\", to |-> p1]"),
        state(
            "p2",
            "{p1, p2}",
            "[type |-> \"two\", to |-> p2, from |-> p1]",
        ),
        state(
            "p3",
            "{p1, p2, p3}",
            "[type |-> \"two\", to |-> p3, from |-> p1]",
        ),
    ];
    let dir = tempfile::tempdir().expect("a temp dir");
    for (name, body, want) in [
        (
            "SymSymbols",
            r#"EXTENDS Naturals, FiniteSets, TLC
CONSTANTS p1, p2, p3
P == {p1, p2, p3}
Sym == Permutations(P)
VARIABLES owner, seen, held, msgs
Init == owner = "none" /\ seen = {"none"} /\ held = [q \in P \cup {"lock"} |-> "free"] /\ msgs = {}
Next == \/ \E p \in P : /\ owner = "none" /\ owner' = p /\ seen' = seen \cup {p}
                        /\ held' = [held EXCEPT !["lock"] = p] /\ msgs' = msgs \cup {[type |-> "req", from |-> p]}
        \/ \E p \in P : /\ owner = p /\ owner' = "none" /\ seen' = seen \ {"none"}
                        /\ held' = [held EXCEPT !["lock"] = "free", ![p] = "done"]
                        /\ msgs' = msgs \cup {[type |-> "ack"]}
Inv == /\ (owner = "none") = (held["lock"] = "free")
       /\ \A m \in msgs : m.type = "req" => m.from \in seen"#,
            Answer::passed((10, 19, 8)),
        ),
        (
            "SymViolated",
            r#"EXTENDS Naturals, FiniteSets, TLC
CONSTANTS p1, p2, p3
P == {p1, p2, p3}
Sym == Permutations(P)
VARIABLES owner, seen, msg
Init == owner = "none" /\ seen = {} /\ msg = [type |-> "idle"]
Next == \E p, q \in P : /\ owner # p /\ owner' = p /\ seen' = seen \cup {p}
                        /\ msg' = IF p = q THEN [type |-> "one", to |-> p] ELSE [type |-> "two", to |-> p, from |-> q]
Inv == ~(Cardinality(seen) = 3 /\ msg.type = "two" /\ msg.from = owner) /\ Cardinality(seen) < 3"#,
            Answer::violated("Inv", (7, 24, 4), &witness),
        ),
    ] {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!("---- MODULE {name} ----\n{body}\n====\n"),
            "CONSTANTS p1 = p1 p2 = p2 p3 = p3\nINIT Init\nNEXT Next\nSYMMETRY Sym\n\
             INVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in [AUTO_COLD, "interp", "jit", "rustc"] {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                if i > 0 && backend == "interp" {
                    continue;
                }
                let (code, v) = support::check(&tla, &cfg, backend, mode);
                assert_answer(&format!("{name} mode {i} {backend}"), code, &v, &want);
            }
        }
    }
}
