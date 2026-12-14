use crate::{
    util::{self, Waited},
    verify::Outcome,
};
use color_eyre::eyre::{Result, ensure, eyre};
use serde_json::Value;
use std::{collections::BTreeMap, path::Path, process::Command, time::Duration};

fn agrees(expected: &Outcome, code: i32, v: &Value) -> bool {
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
                    Some("liveness_evaluation" | "composed_evaluation" | "spec_evaluation") => {
                        code == 255
                    }
                    Some("next_evaluation" | "init_evaluation") => matches!(code, 75 | 255),
                    Some(
                        "incomplete_successor" | "property_evaluation" | "possible_evaluation",
                    ) => code == 75,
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
        let expected = Outcome::from_result(result, model.counts);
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
        let ok = out
            .status
            .code()
            .is_some_and(|code| agrees(&expected, code, &report));
        if matches!(backend, Some("gpu" | "metal")) {
            gpu += 1;
            gpu_passed += usize::from(ok);
        }
        passed += usize::from(ok);
        if !ok {
            eprintln!(
                "MISMATCH {} expected {result}, got {} {}",
                model.cfg_path,
                out.status,
                util::first_chars(&report.to_string(), 300)
            );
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
    fn verdicts_require_matching_exits_properties_and_counts() {
        let action = Outcome::from_result("action property failure: Step", None);
        let v = json!({"result":"violation","violation":{"kind":"action","property":"Step"}});
        assert!(agrees(&action, 13, &v));
        assert!(!agrees(&action, 12, &v));
        assert!(!agrees(
            &Outcome::from_result("action property failure: Next", None),
            13,
            &v
        ));
        let success = Outcome::Success(Some(util::Counts {
            distinct: 1,
            generated: 2,
            depth: 1,
        }));
        let v = json!({"result":"ok","stats":{"distinct":1,"generated":2,"depth":1}});
        assert!(agrees(&success, 0, &v));
        assert!(!agrees(
            &success,
            0,
            &json!({"result":"ok","stats":{"distinct":1,"generated":2,"depth":2}})
        ));
        let next = Outcome::EvaluationError(None);
        let report = json!({"result":"error","error":{"kind":"next_evaluation"}});
        assert!(agrees(&next, 255, &report));
        assert!(!agrees(&next, 76, &report));
        let config = Outcome::from_result("config error", None);
        assert!(agrees(
            &config,
            151,
            &json!({"result":"stopped","error":{"kind":"config"}})
        ));
        assert!(!agrees(&config, 1, &Value::Null));
    }
}
