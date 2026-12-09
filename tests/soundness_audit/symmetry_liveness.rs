//! Liveness under a SYMMETRY: by default the search by orbits gives the counts and the safety
//! verdict and a second search over every state checks the temporal PROPERTIES, which TLC's
//! check over orbits can get wrong either way; `--unsafe-symmetry-liveness` checks them over
//! the orbits, as TLC does, where no PROPERTY needs a tableau. Tier 0 once declined every
//! temporal PROPERTY under a SYMMETRY; it now runs the second search itself, and must give
//! the compiled pipeline's verdict, counts and lasso, decline the check over orbits, and
//! stop where the second search meets an error on a state the search by orbits never kept

use serde_json::Value;

use crate::harness::{AUTO_COLD, counts, json, repo, run};
use crate::support::{BACKENDS, arg, write_spec};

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

/// A check's end, its lasso as the variables and action of each state with the closing
/// action, tier 0's outcome and the SYMMETRY liveness mode the report names
struct Run {
    end: Option<(Option<String>, (u64, u64, u64))>,
    lasso: Vec<(Value, Value)>,
    back_to: Value,
    tier0: Value,
    mode: Value,
}

fn check(spec: &str, cfg: &str, backend: &str, orbits: bool) -> (Run, Value) {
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
    if orbits {
        args.push("--unsafe-symmetry-liveness");
    }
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
        tier0: v["tier0"]["outcome"].clone(),
        mode: v["symmetry_liveness"]["mode"].clone(),
    };
    (r, v)
}

/// Each fixture's end over every state and over the orbits. The orbits' ends are TLC's, from
/// specs/regress/manifest.json, and so are the ends over every state where the manifest gives
/// a `soundResult`; where the orbits' end needs a tableau, the check runs over every state
/// under either flag
const CASES: [(&str, &str, End, End); 12] = [
    (
        "SymLive",
        "SymLiveLive",
        End::Holds((9, 17, 6)),
        End::Holds((9, 17, 6)),
    ),
    (
        "SymLive",
        "SymLiveFail",
        End::Violated("NeverAllDone", (9, 17, 6)),
        End::Violated("NeverAllDone", (9, 17, 6)),
    ),
    (
        "SymMutex",
        "SymMutexWFSome",
        End::Holds((21, 55, 11)),
        End::Holds((21, 55, 11)),
    ),
    (
        "SymMutex",
        "SymMutexWFFreed",
        End::Holds((21, 55, 11)),
        End::Holds((21, 55, 11)),
    ),
    (
        "SymMutex",
        "SymMutexWFStarve",
        End::Violated("Starve", (21, 55, 11)),
        End::Violated("Starve", (21, 55, 11)),
    ),
    // TLC's check over the orbits reports a violation no behavior has; Starve needs a
    // tableau, so the flag leaves the check over every state
    (
        "SymMutex",
        "SymMutexSFStarve",
        End::Holds((21, 55, 11)),
        End::Holds((21, 55, 11)),
    ),
    (
        "SymMutex",
        "SymMutexSFServed",
        End::Violated("ServedCycles", (21, 55, 11)),
        End::Violated("ServedCycles", (21, 55, 11)),
    ),
    // TLC's check over the orbits misses the violation
    (
        "SymEdges",
        "SymEdges",
        End::Violated("Prop", (2, 5, 2)),
        End::Holds((2, 5, 2)),
    ),
    // TLC's check over the orbits reports a violation no behavior has
    (
        "SymFairExit",
        "SymFairExit",
        End::Holds((4, 8, 3)),
        End::Violated("Prop", (4, 8, 3)),
    ),
    (
        "SymReplay",
        "SymReplay",
        End::Violated("Prop", (3, 7, 3)),
        End::Violated("Prop", (3, 7, 3)),
    ),
    (
        "SymTwist",
        "SymTwist",
        End::Violated("Prop", (3, 5, 3)),
        End::Violated("Prop", (3, 5, 3)),
    ),
    (
        "SymTableau",
        "SymTableau",
        End::Violated("Prop", (2, 5, 2)),
        End::Violated("Prop", (2, 5, 2)),
    ),
];

/// Over every state, tier 0 (forced, and cold on the default backend) gives the compiled
/// pipeline's verdict, counts and lasso, step for step
#[test]
fn tier0_checks_every_state_as_the_compiled_pipeline_does() {
    for (spec, cfg, want, _) in CASES {
        let (rustc, v) = check(spec, cfg, "rustc", false);
        assert_eq!(rustc.end, Some(want.parts()), "{cfg} rustc: {v}");
        assert_eq!(rustc.mode, "unreduced", "{cfg} rustc: {v}");
        assert_eq!(
            rustc.lasso.is_empty(),
            matches!(want, End::Holds(_)),
            "{cfg} rustc: {v}"
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (r, v) = check(spec, cfg, backend, false);
            let at = format!("{cfg} {backend}");
            assert_eq!(r.end, rustc.end, "{at}: {v}");
            assert_eq!(r.lasso, rustc.lasso, "{at}: {v}");
            assert_eq!(r.back_to, rustc.back_to, "{at}: {v}");
            assert_eq!(r.mode, "unreduced", "{at}: {v}");
            if backend == AUTO_COLD || backend == "interp" {
                assert_eq!(r.tier0, "checked", "{at}: {v}");
            }
        }
    }
}

/// Over the orbits, which TLC checks and which tier 0 does not, the forced interpreter
/// refuses and the default backend leaves the check to the JIT, which gives TLC's verdict;
/// where a PROPERTY needs a tableau, every backend checks every state instead, tier 0 too
#[test]
fn tier0_leaves_the_check_over_orbits_to_the_compiled_pipeline() {
    for (spec, cfg, every, orbits) in CASES {
        let (rustc, v) = check(spec, cfg, "rustc", true);
        assert_eq!(rustc.end, Some(orbits.parts()), "{cfg} rustc: {v}");
        let over_orbits = rustc.mode == "orbits";
        assert!(over_orbits || every == orbits, "{cfg} rustc: {v}");
        for backend in ["jit", AUTO_COLD] {
            let (r, v) = check(spec, cfg, backend, true);
            let at = format!("{cfg} {backend}");
            assert_eq!(r.end, rustc.end, "{at}: {v}");
            assert_eq!(r.lasso, rustc.lasso, "{at}: {v}");
            assert_eq!(r.back_to, rustc.back_to, "{at}: {v}");
            assert_eq!(r.mode, rustc.mode, "{at}: {v}");
            if backend == AUTO_COLD {
                let want = if over_orbits { "declined" } else { "checked" };
                assert_eq!(r.tier0, want, "{at}: {v}");
            }
        }
        let (r, v) = check(spec, cfg, "interp", true);
        if over_orbits {
            assert_eq!(r.end, None, "{cfg} interp: {v}");
            let message = v["error"]["message"].as_str().unwrap_or_default();
            assert!(
                message.contains("under a SYMMETRY checked over its orbits"),
                "{cfg} interp: {v}"
            );
        } else {
            assert_eq!(r.end, rustc.end, "{cfg} interp: {v}");
            assert_eq!(r.lasso, rustc.lasso, "{cfg} interp: {v}");
        }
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
            for flags in [&[][..], &["--unsafe-symmetry-liveness"]] {
                let args = [
                    &[
                        "check",
                        arg(&tla),
                        arg(&conf),
                        "--cpu",
                        "--threads",
                        "1",
                        "--cpu-backend",
                        backend,
                        "--json",
                    ][..],
                    flags,
                ]
                .concat();
                let out = run(&args);
                let v = json(&out);
                let at = format!("{spec} {backend} {flags:?}");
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
}
