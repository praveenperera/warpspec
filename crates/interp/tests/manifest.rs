//! The interpreter against TLC: every model of `specs/regress/manifest.json`, whose results
//! and counts TLC recorded, checked in process. A model the interpreter does not evaluate
//! must say so; any other must reach TLC's verdict, and a passing one TLC's counts

use std::path::{Path, PathBuf};

use serde_json::Value;
use warpspec_interp::{IntegerPolicy, Limits, Options, PropertyKind, Stop, Verdict, check};

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("crates/interp/ sits under the repository root")
        .to_path_buf()
}

/// What TLC found for one model
struct Want {
    spec: String,
    cfg: String,
    result: String,
    counts: Option<(u64, u64, u64)>,
}

fn models() -> Vec<Want> {
    let text = std::fs::read_to_string(repo().join("specs/regress/manifest.json"))
        .expect("the regression manifest");
    let v: Value = serde_json::from_str(&text).expect("the manifest is JSON");
    let mut out = Vec::new();
    for m in v["modules"].as_array().expect("modules") {
        for md in m["models"].as_array().expect("models") {
            let n = |k: &str| md[k].as_u64();
            // Models whose SYMMETRY liveness TLC checks over orbits unsafely record the sound
            // unreduced verdict as `soundResult`, which the interpreter matches by default.
            let result = md["soundResult"]
                .as_str()
                .unwrap_or_else(|| md["result"].as_str().expect("a result"))
                .to_string();
            out.push(Want {
                spec: m["path"].as_str().expect("a path").to_string(),
                cfg: md["path"].as_str().expect("a path").to_string(),
                result,
                counts: n("distinctStates")
                    .zip(n("totalStates"))
                    .zip(n("stateDepth"))
                    .map(|((d, t), s)| (d, t, s)),
            });
        }
    }
    out
}

/// Whether the interpreter's verdict is the one TLC's result names
fn agrees(v: &Verdict, result: &str) -> bool {
    match v {
        Verdict::Passed => result == "success",
        Verdict::Violated { invariant } => result == format!("safety failure: {invariant}"),
        Verdict::Deadlock => result == "deadlock failure",
        // TLC's result names an action property, and an initial-state one only sometimes
        Verdict::PropertyViolated { kind, property } => match kind {
            PropertyKind::Action => result == format!("action property failure: {property}"),
            PropertyKind::Initial => {
                result == format!("initial property failure: {property}")
                    || result == "initial property failure"
            }
            PropertyKind::SafetyTemporal => {
                result == format!("liveness failure: {property}") || result == "liveness failure"
            }
        },
        Verdict::InvariantError { invariant, .. } => {
            result == format!("evaluation error: {invariant}") || result == "evaluation error"
        }
        Verdict::ActionPropertyError { property, .. } => {
            result == format!("evaluation error: {property}") || result == "evaluation error"
        }
        Verdict::NoNextAction
        | Verdict::NextError { .. }
        | Verdict::InitError { .. }
        | Verdict::InitPropertyError { .. }
        | Verdict::InitTemporalError { .. }
        | Verdict::Assumption { .. }
        | Verdict::TemporalError { .. }
        | Verdict::SpecError { .. } => result == "evaluation error",
        // an atom is labelled with the PROPERTY it is of, which TLC's result names sometimes
        Verdict::LivenessError { atom, .. } => {
            result == "evaluation error"
                || atom
                    .split_once(": ")
                    .is_some_and(|(property, _)| result == format!("evaluation error: {property}"))
        }
        // TLC's result names the property only sometimes
        Verdict::LivenessViolated { properties, .. } => {
            result == "liveness failure"
                || properties
                    .names()
                    .any(|name| result == format!("liveness failure: {name}"))
        }
        Verdict::Continued(_) => false,
    }
}

#[test]
fn the_interpreter_agrees_with_tlc_on_the_regression_models() {
    let (mut checked, mut declined) = (0, 0);
    let mut wrong = Vec::new();
    // the manifest records TLC's results, which its 32-bit integers decide
    let options = Options {
        integers: IntegerPolicy::Tlc32,
        ..Options::default()
    };
    for w in models() {
        let (spec, cfg) = (repo().join(&w.spec), repo().join(&w.cfg));
        match check(&spec, &cfg, &options, Limits::default()) {
            Ok(r) => {
                checked += 1;
                if !agrees(&r.verdict, &w.result) {
                    wrong.push(format!("{}: {:?}, TLC: {}", w.cfg, r.verdict, w.result));
                    continue;
                }
                if let (Verdict::Passed, Some(c)) = (&r.verdict, w.counts) {
                    let got = (r.stats.distinct, r.stats.generated, r.stats.depth);
                    if got != c {
                        wrong.push(format!("{}: counts {got:?}, TLC: {c:?}", w.cfg));
                    }
                }
            }
            Err(Stop::Unsupported(_)) => declined += 1,
            Err(Stop::MaybeEval(_)) if w.result.starts_with("evaluation error") => declined += 1,
            // TLC's cfg errors stop it before any state, as they stop the interpreter
            Err(Stop::Config(_) | Stop::ConstantCheck { .. }) if w.result == "config error" => {
                checked += 1
            }
            Err(e) => wrong.push(format!("{}: {e:?}, TLC: {}", w.cfg, w.result)),
        }
    }
    assert!(
        wrong.is_empty(),
        "{} disagree:\n{}",
        wrong.len(),
        wrong.join("\n")
    );
    // the interpreter checks most of these models; the rest need the liveness pass
    assert!(checked > 300, "checked {checked}, declined {declined}");
}
