//! `cargo xtask check-sweep`: checks every regression fixture with `warpspec check --json` and
//! holds each report to the fixture's expected result: TLC's verdict, or for a documented TLC
//! soundness bug the sound verdict, where TLC's known-wrong verdict always fails

use crate::{
    util::{self, Counts, Evaluation, ManifestModel, Waited},
    verify::{
        Oracle, Outcome, Source,
        expected::{Agrees, Basis, Expected, Failure, Judgment, Observed},
        sweep::{self, SweepAnswer},
    },
};
use color_eyre::eyre::{Result, ensure, eyre};
use serde_json::Value;
use std::{collections::BTreeMap, path::Path, process::Command, time::Duration};

/// One `warpspec check --json` run: its exit code and report, with TLC's recorded evaluation
/// error, which pins the exit an evaluation error must have
#[derive(Clone, Copy, Debug)]
struct Reported<'a> {
    evaluation: Option<Evaluation>,
    code: i32,
    report: &'a Value,
}

impl Agrees<Reported<'_>> for SweepAnswer {
    fn agrees(&self, r: &Reported<'_>) -> bool {
        agrees(&self.outcome, r.evaluation, r.code, r.report)
            && self
                .counts
                .is_none_or(|c| report_counts(r.report) == Some(c))
    }
}

/// The totals a report closes with, as TLC's: tier 0's at the failure that stopped the
/// search, else the search's own
fn report_counts(v: &Value) -> Option<Counts> {
    let s = if v["stopped_bfs"].is_object() {
        &v["stopped_bfs"]
    } else {
        &v["stats"]
    };
    Some(Counts {
        distinct: s["distinct"].as_u64()?,
        generated: s["generated"].as_u64()?,
        depth: s["depth"].as_u64()?,
    })
}

/// What a fixture's check must report: the sweep's expected result for its manifest entry,
/// where TLC rejecting the cfg is an answer too, since `warpspec check` reports that rejection
/// as TLC does while the generated sweep checker never sees it
fn expected(model: &ManifestModel, result: &str) -> Result<Expected<SweepAnswer>> {
    let tlc = Oracle {
        outcome: Outcome::from_result(result, model.counts),
        source: Source::Manifest,
    };
    Ok(match sweep::expected(&tlc, model)? {
        Expected::Unjudged => Expected::MatchTlc(SweepAnswer {
            outcome: tlc.outcome,
            counts: None,
        }),
        e => e,
    })
}

fn agrees(expected: &Outcome, evaluation: Option<Evaluation>, code: i32, v: &Value) -> bool {
    if let Some(recorded) = evaluation {
        let (kind, exit) = match recorded {
            Evaluation::NextEvaluation(exit) => ("next_evaluation", exit),
            Evaluation::InitEvaluation(exit) => ("init_evaluation", exit),
        };
        return matches!(expected, Outcome::EvaluationError(None))
            && v["result"] == "error"
            && v["error"]["kind"] == kind
            && code == exit as i32;
    }
    let violation = |exit, kind: Option<&str>, name: Option<&str>| {
        code == exit
            && v["result"] == "violation"
            && v["violation"].is_object()
            && v["violation"]["kind"] == kind.map_or(Value::Null, Value::from)
            && name.is_none_or(|n| v["violation"]["property"] == n)
    };
    match expected {
        Outcome::Success(Some(c)) => {
            code == 0
                && v["result"] == "ok"
                && v["stats"]["distinct"] == c.distinct
                && v["stats"]["generated"] == c.generated
                && v["stats"]["depth"] == c.depth
        }
        Outcome::Deadlock => code == 11 && v["result"] == "deadlock",
        Outcome::EvaluationError(name) => {
            let err = &v["error"];
            v["result"] == "error"
                && name
                    .as_ref()
                    .is_none_or(|n| err["kind"] == "evaluation" && err["invariant"] == *n)
                && match err["kind"].as_str() {
                    Some("evaluation") => code == 76,
                    Some("encoding_overflow")
                        if err["invariant"].as_str().is_some_and(|s| !s.is_empty()) =>
                    {
                        code == 76
                    }
                    Some("encoding_overflow" | "view_evaluation") => code == 75,
                    Some("liveness_evaluation") => code == 255,
                    _ => false,
                }
        }
        Outcome::SafetyFailure(name) => violation(12, None, name.as_deref()),
        Outcome::ActionPropertyFailure(name) => violation(13, Some("action"), name.as_deref()),
        Outcome::InitialPropertyFailure => violation(13, Some("initial"), None),
        Outcome::LivenessFailure(name) => violation(13, Some("temporal"), name.as_deref()),
        Outcome::Other(kind) => {
            kind == "config error"
                && code == 151
                && v["result"] == "stopped"
                && v["error"]["kind"] == "config"
        }
        Outcome::Success(None) => false,
    }
}

pub(crate) fn run(root: &Path, bin: &Path, flags: &[String]) -> Result<()> {
    let models = util::load_manifest(root, &util::regress_manifest(root))?;
    ensure!(!models.is_empty(), "empty regression manifest");
    let mut backends = BTreeMap::new();
    let mut cpus = BTreeMap::new();
    let mut blockers = BTreeMap::new();
    let (mut passed, mut gpu, mut gpu_passed) = (0, 0, 0);
    for model in &models {
        let result = model
            .result
            .as_deref()
            .ok_or_else(|| eyre!("missing verdict for {}", model.cfg_path))?;
        let expected = expected(model, result)?;
        let child = util::capture(
            Command::new(bin)
                .arg("check")
                .arg(&model.spec)
                .arg(&model.cfg)
                .args(["--json", "--lib"])
                .arg(root.join("crates/modules"))
                .args(flags),
            Some(Duration::from_secs(600)),
        )?;
        let Waited::Done(out) = child else {
            eprintln!("MISMATCH {} timeout", model.cfg_path);
            continue;
        };
        let Ok(report) = serde_json::from_str::<Value>(
            out.stdout
                .trim_end()
                .lines()
                .next_back()
                .unwrap_or_default(),
        ) else {
            eprintln!(
                "MISMATCH {} {}",
                model.cfg_path,
                util::last_chars(&out.both(), 500)
            );
            continue;
        };
        let backend = report["backend"].as_str();
        *backends.entry(backend.map(str::to_owned)).or_insert(0usize) += 1;
        *cpus
            .entry(report["cpu_backend"].as_str().map(str::to_owned))
            .or_insert(0usize) += 1;
        let off = &report["gpu_ineligible"];
        if let Some(items) = off["blockers"].as_array() {
            for item in items {
                *blockers
                    .entry((off["outcome"].to_string(), item["kind"].to_string()))
                    .or_insert(0usize) += 1;
            }
        } else if backend == Some("cpu") && off.is_null() {
            *blockers
                .entry(("cpu".into(), "no gpu_ineligible".into()))
                .or_insert(0) += 1;
        }
        let judged = out.status.code().map(|code| {
            expected.judge(&Observed::Answer(Reported {
                evaluation: model.evaluation,
                code,
                report: &report,
            }))
        });
        let ok = judged.is_some_and(Judgment::is_verified);
        if matches!(backend, Some("gpu" | "metal")) {
            gpu += 1;
            gpu_passed += usize::from(ok);
        }
        passed += usize::from(ok);
        match judged {
            Some(Judgment::Verified(Basis::TlcParity)) => {}
            Some(Judgment::Verified(Basis::SoundCorrection(bug))) => {
                println!("SOUND {} (TLC's verdict is wrong: {bug})", model.cfg_path);
            }
            other => {
                let why = match other {
                    Some(Judgment::Failed(Failure::KnownWrongTlc(bug))) => {
                        format!(" (TLC's known-wrong answer, {bug})")
                    }
                    _ => String::new(),
                };
                eprintln!(
                    "MISMATCH {} expected {}{why}, got {} {}",
                    model.cfg_path,
                    model.sound.as_deref().unwrap_or(result),
                    out.status,
                    util::first_chars(&report.to_string(), 300)
                );
            }
        }
    }
    println!(
        "backends: {backends:?}\nblockers: {blockers:?}\ncpu backends: {cpus:?}\ngpu ok: {gpu_passed} of {gpu}\ntotal ok: {passed} of {}",
        models.len()
    );
    ensure!(passed == models.len(), "regression mismatches");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    #[test]
    fn recorded_evaluation_requires_a_known_tlc_exit() {
        let parsed: Evaluation =
            serde_json::from_str(r#"{"kind":"next_evaluation","exit":255}"#).unwrap();
        assert!(matches!(
            parsed,
            Evaluation::NextEvaluation(util::EvaluationExit::General)
        ));
        assert!(
            serde_json::from_str::<Evaluation>(r#"{"kind":"next_evaluation","exit":1}"#).is_err()
        );
    }
    #[test]
    fn verdicts_require_matching_exits_properties_and_counts() {
        let action = Outcome::from_result("action property failure: Step", None);
        let v = json!({"result":"violation","violation":{"kind":"action","property":"Step"}});
        assert!(agrees(&action, None, 13, &v));
        assert!(!agrees(&action, None, 12, &v));
        assert!(!agrees(
            &Outcome::from_result("action property failure: Next", None),
            None,
            13,
            &v
        ));
        let success = Outcome::Success(Some(util::Counts {
            distinct: 1,
            generated: 2,
            depth: 1,
        }));
        let v = json!({"result":"ok","stats":{"distinct":1,"generated":2,"depth":1}});
        assert!(agrees(&success, None, 0, &v));
        assert!(!agrees(
            &success,
            None,
            0,
            &json!({"result":"ok","stats":{"distinct":1,"generated":2,"depth":2}})
        ));
        let next = Outcome::EvaluationError(None);
        let report = json!({"result":"error","error":{"kind":"next_evaluation"}});
        let recorded = Some(Evaluation::NextEvaluation(util::EvaluationExit::General));
        assert!(agrees(&next, recorded, 255, &report));
        assert!(!agrees(&next, recorded, 75, &report));
        assert!(!agrees(&next, None, 255, &report));
        assert!(!agrees(&next, None, 75, &report));
        let config = Outcome::from_result("config error", None);
        assert!(agrees(
            &config,
            None,
            151,
            &json!({"result":"stopped","error":{"kind":"config"}})
        ));
        assert!(!agrees(&config, None, 1, &Value::Null));
    }

    fn fixture(cfg: &str, sound: Option<&str>) -> ManifestModel {
        ManifestModel {
            cfg_path: cfg.into(),
            spec: cfg.replace(".cfg", ".tla").into(),
            cfg: cfg.into(),
            exhaustive: true,
            result: None,
            evaluation: None,
            untraced: None,
            counts: Some(Counts {
                distinct: 2,
                generated: 5,
                depth: 2,
            }),
            distinct_text: None,
            sound: sound.map(str::to_owned),
        }
    }

    fn judged(e: &Expected<SweepAnswer>, code: i32, report: &Value) -> Judgment {
        e.judge(&Observed::Answer(Reported {
            evaluation: None,
            code,
            report,
        }))
    }

    #[test]
    fn a_documented_tlc_bug_passes_only_its_sound_verdict() {
        // TLC passes SymEdges under SYMMETRY, where the spec violates Prop
        let m = fixture("specs/regress/SymEdges.cfg", Some("liveness failure: Prop"));
        let e = expected(&m, "success").unwrap();
        let stats = json!({"distinct": 2, "generated": 5, "depth": 2});
        let copied = json!({"result": "ok", "stats": stats});
        assert!(matches!(
            judged(&e, 0, &copied),
            Judgment::Failed(Failure::KnownWrongTlc(_))
        ));
        let sound = json!({"result": "violation", "violation": {"kind": "temporal", "property": "Prop"}, "stats": stats});
        assert!(matches!(
            judged(&e, 13, &sound),
            Judgment::Verified(Basis::SoundCorrection(_))
        ));
        // the sound verdict holds TLC's counts too
        let mut miscounted = sound.clone();
        miscounted["stats"]["generated"] = json!(6);
        assert!(!judged(&e, 13, &miscounted).is_verified());
        // a model with no documented bug cannot claim a sound verdict
        let undocumented = fixture("specs/regress/Other.cfg", Some("success"));
        assert!(expected(&undocumented, "liveness failure").is_err());
        // TLC rejecting the cfg is an answer `warpspec check` must give too
        let rejected = expected(&fixture("specs/regress/Bad.cfg", None), "config error").unwrap();
        let stop = json!({"result": "stopped", "error": {"kind": "config"}});
        assert!(judged(&rejected, 151, &stop).is_verified());
        assert!(!judged(&rejected, 1, &stop).is_verified());
    }

    #[test]
    fn the_manifests_documented_tlc_bugs_are_sound_corrections() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let models = util::load_manifest(root, &util::regress_manifest(root)).unwrap();
        let mut corrected = Vec::new();
        for m in &models {
            let Some(result) = m.result.as_deref() else {
                continue;
            };
            if let Expected::SoundCorrection(_) = expected(m, result).unwrap() {
                corrected.push(m.cfg_path.as_str());
            }
        }
        corrected.sort_unstable();
        assert_eq!(
            corrected,
            [
                "specs/regress/SymEdges.cfg",
                "specs/regress/SymFairExit.cfg",
                "specs/regress/SymMutexSFStarve.cfg",
            ]
        );
    }
}
