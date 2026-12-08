//! Temporal PROPERTIES and fairness on the tier-0 interpreter: forced or cold, it gives TLC's
//! verdict, exit code and counts, and the compiled pipeline's lasso state for state and action
//! for action, in the JSON and the text; what it cannot match it declines
//!
//! The models in `tests/specs/tier0_liveness` carry TLC's verdicts and counts (2026.12.01,
//! rev faafd17). Where several lassos show a violation the compiled pipeline and TLC may pick
//! different ones; the interpreter's is the compiled pipeline's

#[path = "support/harness.rs"]
mod harness;

use std::process::Output;

use serde_json::Value;

use harness::{counts, json, tier0, warpspec};

const DIR: &str = "cli/tests/specs/tier0_liveness";

/// A model: its module and cfg, TLC's exit code and distinct, generated and depth, and for
/// a violation the PROPERTY and the lasso's stem and cycle lengths
struct Case {
    module: &'static str,
    cfg: &'static str,
    exit: i32,
    counts: (u64, u64, u64),
    violated: Option<(&'static str, (u64, u64))>,
}

const fn case(
    module: &'static str,
    cfg: &'static str,
    exit: i32,
    counts: (u64, u64, u64),
    violated: Option<(&'static str, (u64, u64))>,
) -> Case {
    Case {
        module,
        cfg,
        exit,
        counts,
        violated,
    }
}

const CASES: &[Case] = &[
    // weak fairness takes the counter to 2
    case("Counter", "CounterFair", 0, (3, 3, 3), None),
    // with no fairness it may stutter before 2
    case(
        "Counter",
        "CounterUnfair",
        13,
        (3, 3, 3),
        Some(("Done", (0, 1))),
    ),
    // the deadlock at 2 comes before the liveness verdict
    case("Counter", "CounterDeadlock", 11, (3, 3, 3), None),
    // P ~> Q under weak fairness, and without it
    case("Cycle", "CycleLeadsFair", 0, (3, 4, 3), None),
    case(
        "Cycle",
        "CycleLeadsUnfair",
        13,
        (3, 4, 3),
        Some(("OneLeadsToZero", (1, 1))),
    ),
    // []<> holds around the cycle, <>[] does not: the lasso goes back to state 1
    case("Cycle", "CycleOften", 0, (3, 4, 3), None),
    case(
        "Cycle",
        "CycleSettles",
        13,
        (3, 4, 3),
        Some(("Settles", (0, 3))),
    ),
    // the invariant fails before the liveness verdict
    case("Cycle", "CycleInvariant", 12, (3, 3, 3), None),
    // weak fairness on an action enabled only now and then is not enough, strong fairness is
    case(
        "Toggle",
        "ToggleWeak",
        13,
        (3, 4, 3),
        Some(("Finish", (0, 2))),
    ),
    case("Toggle", "ToggleStrong", 0, (3, 4, 3), None),
    // the graph the CONSTRAINT prunes: a weakly fair behavior cannot stop at 2, an unfair one can
    case("Grow", "GrowFive", 0, (3, 4, 3), None),
    case(
        "Grow",
        "GrowUnfair",
        13,
        (3, 4, 3),
        Some(("ReachesFive", (0, 1))),
    ),
    // ENABLED <<Step>>_x takes Step's successor with y unassigned, as TLC does
    case("Partial", "PartialFair", 0, (3, 3, 3), None),
    // a PROPERTY's []P with an ENABLED in P is the invariant TLC checks as it searches
    // (TLC 2026.12.07: "Invariant CanStep is violated")
    case("EnabledBox", "EnabledBoxViolated", 12, (3, 3, 3), None),
    case("EnabledBox", "EnabledBoxHolds", 0, (4, 5, 4), None),
];

fn paths(module: &str, cfg: &str) -> (String, String) {
    (format!("{DIR}/{module}.tla"), format!("{DIR}/{cfg}.cfg"))
}

/// A `--cpu --no-cache` check of `module` under `cfg` with tier 0 on and `extra` flags
fn check(module: &str, cfg: &str, extra: &[&str]) -> Output {
    let (s, c) = paths(module, cfg);
    let mut args = vec!["check", &s, &c, "--cpu", "--no-cache"];
    args.extend(extra);
    tier0(&args).output().expect("run warpspec")
}

/// The compiled pipeline's check, with tier 0 off
fn compiled(module: &str, cfg: &str, extra: &[&str]) -> Output {
    let (s, c) = paths(module, cfg);
    let mut args = vec![
        "check",
        &s,
        &c,
        "--cpu",
        "--no-cache",
        "--cpu-backend",
        "jit",
    ];
    args.extend(extra);
    warpspec(&args).output().expect("run warpspec")
}

fn outcome(v: &Value) -> &str {
    v["tier0"]["outcome"].as_str().unwrap_or("none")
}

/// `v` without what differs between two runs of one check: timings and the compiled lasso's
/// action slots, which the interpreter has no use for
fn comparable(v: &Value) -> Value {
    match v {
        Value::Object(m) => Value::Object(
            m.iter()
                .filter(|(k, _)| {
                    !matches!(
                        k.as_str(),
                        "slot" | "seconds" | "distinct_per_s" | "generated_per_s"
                    )
                })
                .map(|(k, x)| (k.clone(), comparable(x)))
                .collect(),
        ),
        Value::Array(xs) => Value::Array(xs.iter().map(comparable).collect()),
        x => x.clone(),
    }
}

/// The counterexample a text check prints, from TLC's first line about it to its last
fn lasso_text(o: &Output) -> Option<String> {
    let out = format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    let start = out.find("Error: Temporal property")?;
    let rest = &out[start..];
    let end = ["Back to state", "Stuttering"]
        .iter()
        .filter_map(|m| rest.find(m))
        .min()?;
    let line_end = rest[end..].find('\n').map_or(rest.len(), |i| end + i);
    Some(rest[..line_end].to_string())
}

#[test]
fn both_tier0_routes_give_tlcs_verdict_and_counts() {
    for c in CASES {
        for (flags, how) in [
            (&["--json", "--cpu-backend", "interp"][..], "forced"),
            (&["--json"][..], "cold"),
        ] {
            let out = check(c.module, c.cfg, flags);
            let v = json(&out);
            let at = format!("{} {how}: {v}", c.cfg);
            assert_eq!(out.status.code(), Some(c.exit), "{at}");
            assert_eq!(outcome(&v), "checked", "{at}");
            assert_eq!(v["cpu_backend"], "interp", "{at}");
            // a safety failure's report carries its trace, as long as TLC's depth, and no totals
            if matches!(c.exit, 11 | 12) {
                let trace = v["trace"].as_array().expect("a trace");
                assert_eq!(trace.len() as u64, c.counts.2, "{at}");
            } else {
                assert_eq!(counts(&v), c.counts, "{at}");
            }
            match c.violated {
                Some((property, (stem, cycle))) => {
                    assert_eq!(v["violation"]["kind"], "temporal", "{at}");
                    assert_eq!(v["violation"]["property"], property, "{at}");
                    assert_eq!(v["violation"]["lasso"]["stem"], stem, "{at}");
                    assert_eq!(v["violation"]["lasso"]["cycle"], cycle, "{at}");
                    let l = &v["lasso_trace"];
                    let shown = |k: &str| l[k].as_array().map_or(0, Vec::len) as u64;
                    assert_eq!((shown("stem"), shown("cycle")), (stem, cycle), "{at}");
                    let first = if stem > 0 {
                        &l["stem"][0]
                    } else {
                        &l["cycle"][0]
                    };
                    assert_eq!(first["action"], "Initial predicate", "{at}");
                }
                None => assert!(v["lasso_trace"].is_null(), "{at}"),
            }
        }
    }
}

#[test]
fn the_lasso_is_the_compiled_pipelines() {
    for c in CASES {
        let tier = check(c.module, c.cfg, &["--json", "--cpu-backend", "interp"]);
        let jit = compiled(c.module, c.cfg, &["--json"]);
        let (a, b) = (json(&tier), json(&jit));
        let at = format!("{}:\ninterp {a}\njit {b}", c.cfg);
        assert_eq!(tier.status.code(), jit.status.code(), "{at}");
        for k in [
            "result",
            "exit_code",
            "violation",
            "stats",
            "trace",
            "lasso_trace",
        ] {
            assert_eq!(comparable(&a[k]), comparable(&b[k]), "{k} of {at}");
        }

        // and the text, as TLC prints it
        let tier = check(c.module, c.cfg, &["--cpu-backend", "interp"]);
        let jit = compiled(c.module, c.cfg, &[]);
        let text = lasso_text(&tier);
        assert_eq!(text, lasso_text(&jit), "{}", c.cfg);
        assert_eq!(text.is_some(), c.violated.is_some(), "{}: {text:?}", c.cfg);
    }
}

#[test]
fn the_text_lasso_reads_as_tlcs() {
    let out = check("Cycle", "CycleSettles", &["--cpu-backend", "interp"]);
    assert_eq!(out.status.code(), Some(13));
    let text = lasso_text(&out).expect("a counterexample");
    assert_eq!(
        text,
        "Error: Temporal property Settles was violated.\n\n\
         Error: The following behavior constitutes a counter-example:\n\n\
         State 1: <Initial predicate>\nx = 0\n\n\
         State 2: <Next>\nx = 1\n\n\
         State 3: <Next>\nx = 2\n\n\
         Back to state 1: <Next>"
    );
    let out = check("Counter", "CounterUnfair", &["--cpu-backend", "interp"]);
    let text = lasso_text(&out).expect("a counterexample");
    assert!(
        text.ends_with("State 1: <Initial predicate>\nx = 0\n\nState 2: Stuttering"),
        "{text}"
    );
}

#[test]
fn skip_liveness_checks_safety_only() {
    for flags in [
        &["--json", "--skip-liveness", "--cpu-backend", "interp"][..],
        &["--json", "--skip-liveness"][..],
    ] {
        let out = check("Counter", "CounterUnfair", flags);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{v}");
        assert_eq!(outcome(&v), "checked", "{v}");
        assert_eq!(counts(&v), (3, 3, 3), "{v}");
        assert!(v["lasso_trace"].is_null(), "{v}");
        assert!(
            v["notes"]
                .to_string()
                .contains("PROPERTY Done not checked (--skip-liveness)"),
            "{v}"
        );
    }
}

/// Under a SYMMETRY, tier 0 checks the temporal PROPERTIES over every state, as the compiled
/// pipeline does by default, with the search by orbits' counts, and so it does under
/// `--unsafe-symmetry-liveness` for a PROPERTY that needs a tableau (Full). Asked to check one
/// that needs none (Recur) over the orbits, as TLC does, it declines it to the compiled
/// pipeline. TLC passes both cfgs with 3 distinct states, 4 generated, depth 3
#[test]
fn liveness_under_symmetry_is_checked_over_every_state() {
    for flags in [
        &["--json", "--cpu-backend", "interp"][..],
        &["--json"],
        &["--json", "--unsafe-symmetry-liveness"],
    ] {
        let out = check("SymLive", "SymLive", flags);
        let v = json(&out);
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {v}");
        assert_eq!(outcome(&v), "checked", "{flags:?}: {v}");
        assert_eq!(v["cpu_backend"], "interp", "{flags:?}: {v}");
        assert_eq!(counts(&v), (3, 4, 3), "{flags:?}: {v}");
        assert_eq!(
            v["symmetry_liveness"]["mode"], "unreduced",
            "{flags:?}: {v}"
        );
    }

    let orbits = ["--json", "--unsafe-symmetry-liveness"];
    let out = check(
        "SymLive",
        "SymLiveOrbits",
        &[&orbits[..], &["--cpu-backend", "interp"]].concat(),
    );
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    assert_eq!(v["error"]["kind"], "generation", "{v}");
    let msg = v["error"]["message"].as_str().expect("a message");
    assert!(
        msg.starts_with(
            "unsupported by the tier-0 interpreter: liveness: temporal PROPERTIES under a SYMMETRY checked over its orbits"
        ),
        "{msg}"
    );

    let out = check("SymLive", "SymLiveOrbits", &orbits);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(outcome(&v), "declined", "{v}");
    assert_eq!(v["cpu_backend"], "jit", "{v}");
    assert_eq!(counts(&v), (3, 4, 3), "{v}");
    assert_eq!(v["symmetry_liveness"]["mode"], "orbits", "{v}");
}

/// TLC stops with an error (exit 255, 2 states generated) where a fairness subscript reads a
/// variable the action leaves unassigned: forced, the interpreter refuses rather than word
/// it; cold, it leaves the check to the compiled pipeline, which stops as TLC does
#[test]
fn a_fairness_subscript_the_action_leaves_unassigned_is_declined() {
    let out = check(
        "Partial",
        "PartialSubscript",
        &["--json", "--cpu-backend", "interp"],
    );
    let v = json(&out);
    assert_eq!(out.status.code(), Some(1), "{v}");
    let msg = v["error"]["message"].as_str().expect("a message");
    assert!(msg.contains("leaves partly unassigned"), "{msg}");

    let out = check("Partial", "PartialSubscript", &["--json"]);
    let v = json(&out);
    assert_eq!(out.status.code(), Some(255), "{v}");
    assert_eq!(outcome(&v), "declined", "{v}");
    assert_eq!(v["error"]["kind"], "liveness_evaluation", "{v}");
}

/// The tableau of a wide disjunction of `<>[]` takes seconds to expand, which a cold check's
/// tier 0 gives up on at its deadline as it gives up on evaluation: it promotes the spec well
/// within a second, and the compiled pipeline gives TLC's pass (1 distinct of 2 generated,
/// depth 1). The post-promotion tier-0 race is turned off here so the assertion checks the
/// 25 ms deadline promotion rather than racing the compiler to finish the tableau.
#[test]
fn a_cold_check_stops_building_a_wide_tableau_at_its_deadline() {
    let (s, c) = paths("WideTableau", "WideTableau");
    let out = tier0(&["check", &s, &c, "--cpu", "--no-cache", "--json"])
        .env("WARPSPEC_TIER0_RACE", "off")
        .output()
        .expect("run warpspec");
    let v = json(&out);
    assert_eq!(out.status.code(), Some(0), "{v}");
    assert_eq!(outcome(&v), "promoted", "{v}");
    assert_eq!(v["tier0"]["reason"], "longer than 25 ms", "{v}");
    let spent = v["tier0"]["seconds"].as_f64().expect("tier 0's time");
    assert!(spent < 1.0, "tier 0 spent {spent} s: {v}");
    assert_eq!(counts(&v), (1, 2, 1), "{v}");
}
