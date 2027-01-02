//! The interpreter against TLC: every model of `specs/regress/manifest.json`, whose results
//! and counts TLC recorded, checked in process. A model the interpreter does not evaluate
//! must say so; any other must reach TLC's verdict, and a passing one TLC's counts

use std::path::{Path, PathBuf};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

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

enum ModelOutcome {
    Checked,
    Declined,
    Wrong { checked: bool, message: String },
}

fn check_model(root: &Path, w: &Want, options: &Options) -> ModelOutcome {
    let (spec, cfg) = (root.join(&w.spec), root.join(&w.cfg));
    match check(&spec, &cfg, options, Limits::default()) {
        Ok(r) => {
            if !agrees(&r.verdict, &w.result) {
                return ModelOutcome::Wrong {
                    checked: true,
                    message: format!("{}: {:?}, TLC: {}", w.cfg, r.verdict, w.result),
                };
            }
            if let (Verdict::Passed, Some(c)) = (&r.verdict, w.counts) {
                let got = (r.stats.distinct, r.stats.generated, r.stats.depth);
                if got != c {
                    return ModelOutcome::Wrong {
                        checked: true,
                        message: format!("{}: counts {got:?}, TLC: {c:?}", w.cfg),
                    };
                }
            }
            ModelOutcome::Checked
        }
        Err(Stop::Unsupported(_)) => ModelOutcome::Declined,
        Err(Stop::MaybeEval(_)) if w.result.starts_with("evaluation error") => {
            ModelOutcome::Declined
        }
        // TLC's cfg errors stop it before any state, as they stop the interpreter
        Err(Stop::Config(_) | Stop::ConstantCheck { .. }) if w.result == "config error" => {
            ModelOutcome::Checked
        }
        Err(e) => ModelOutcome::Wrong {
            checked: false,
            message: format!("{}: {e:?}, TLC: {}", w.cfg, w.result),
        },
    }
}

fn worker_threads(count: usize) -> usize {
    let requested = std::env::var("RUST_TEST_THREADS")
        .ok()
        .and_then(|v| v.parse::<usize>().ok())
        .filter(|&n| n > 0)
        .unwrap_or_else(|| {
            std::thread::available_parallelism()
                .map(usize::from)
                .unwrap_or(1)
        });
    requested.min(8).min(count.max(1))
}

#[test]
fn the_interpreter_agrees_with_tlc_on_the_regression_models() {
    let root = repo();
    let list = models();
    // the manifest records TLC's results, which its 32-bit integers decide
    let options = Options {
        integers: IntegerPolicy::Tlc32,
        ..Options::default()
    };
    // Dispatch largest state spaces first so multi-hundred-thousand-state models start at t=0
    // instead of creating a straggler tail, while collecting outcomes in exact manifest order.
    let mut order: Vec<usize> = (0..list.len()).collect();
    order.sort_by(|&a, &b| {
        let da = list[a].counts.map_or(0, |(d, _, _)| d);
        let db = list[b].counts.map_or(0, |(d, _, _)| d);
        db.cmp(&da).then_with(|| a.cmp(&b))
    });
    let next = AtomicUsize::new(0);
    let outcomes: Vec<Mutex<Option<ModelOutcome>>> =
        (0..list.len()).map(|_| Mutex::new(None)).collect();
    let threads = worker_threads(list.len());
    std::thread::scope(|scope| {
        for _ in 0..threads {
            scope.spawn(|| {
                loop {
                    let pos = next.fetch_add(1, Ordering::Relaxed);
                    let Some(&idx) = order.get(pos) else {
                        break;
                    };
                    let outcome = check_model(&root, &list[idx], &options);
                    *outcomes[idx].lock().unwrap() = Some(outcome);
                }
            });
        }
    });
    let (mut checked, mut declined) = (0, 0);
    let mut wrong = Vec::new();
    for slot in outcomes {
        match slot.into_inner().unwrap().expect("every model was checked") {
            ModelOutcome::Checked => checked += 1,
            ModelOutcome::Declined => declined += 1,
            ModelOutcome::Wrong {
                checked: counted,
                message,
            } => {
                if counted {
                    checked += 1;
                }
                wrong.push(message);
            }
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
