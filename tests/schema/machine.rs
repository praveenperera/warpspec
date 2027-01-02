//! `warpspec doctor`, `cache status`, `cache clean` and `cache prune` against their schemas

use super::{compiled, published};
use serde_json::{Value, json};
use std::fs;

#[path = "../support/cache.rs"]
mod support;
use support::*;

/// `report` against the closed schema `name`, which a report without one of its keys, or with
/// one more, does not match
fn matches(name: &str, report: &Value) {
    let validator = compiled(published(name));
    let errors: Vec<_> = validator
        .iter_errors(report)
        .map(|e| format!("{}: {e}", e.instance_path()))
        .collect();
    assert!(errors.is_empty(), "{name}: {errors:#?}\n{report:#}");
    for key in report.as_object().unwrap().keys() {
        let mut without = report.clone();
        without.as_object_mut().unwrap().remove(key);
        assert_eq!(validator.is_valid(&without), key == "code_cap", "{key}");
    }
    let mut more = report.clone();
    more["unlisted"] = json!(1);
    assert!(!validator.is_valid(&more));
}

fn run(cache: &Cache, args: &[&str], env: &[(&str, &str)]) -> Value {
    let mut command = cache.command(args);
    report(command.arg("--json").envs(env.iter().copied())).1
}

#[test]
fn the_cache_reports_match_their_schemas() {
    let cache = Cache::new();
    let status = |env: &[(&str, &str)]| {
        matches(
            "cache-status-v1.json",
            &run(&cache, &["cache", "status"], env),
        );
    };
    let cleanup = |args: &[&str]| {
        let report = run(&cache, &[&["cache"], args].concat(), &[]);
        matches("cache-cleanup-v1.json", &report);
        report
    };
    status(&[]);
    cleanup(&["clean"]);
    cache.fill_layout();
    cache.fill_old();
    cache.put("v1/notes.txt", "mine");
    cache.put("v1/cache.lock", "");
    let limits = ["WARPSPEC_CACHE_MAX", "WARPSPEC_CODE_CACHE_MAX"];
    status(&[]);
    for value in ["unlimited", "1M", "5Q"] {
        status(&limits.map(|name| (name, value)));
    }
    cleanup(&["clean", "--all", "--dry-run"]);
    cleanup(&["prune", "--max-age", "3"]);
    let held = fs::File::open(cache.at("v1/cache.lock")).unwrap();
    held.lock_shared().unwrap();
    assert!(cleanup(&["clean", "--all"])["refused"].is_string());
    drop(held);
    let removed = cleanup(&["prune", "--old", "--max-bytes", "0"]);
    assert_ne!(removed["removed"], json!([]));
}

#[test]
fn the_doctors_report_matches_its_schema() {
    let cache = Cache::new();
    let doctor = |env: &[(&str, &str)]| {
        let report = run(&cache, &["doctor"], env);
        matches("doctor-v1.json", &report);
        report["ok"].as_bool().unwrap()
    };
    assert!(doctor(&[("WARPSPEC_NO_GPU", "1")]));
    // whatever GPU this machine has
    assert!(doctor(&[]));
    assert!(!doctor(&[("WARPSPEC_CACHE_MAX", "5Q")]));
    cache.fill_layout();
    assert!(!doctor(&[]), "the planted image is damaged");
    fs::remove_dir_all(cache.root()).unwrap();
    fs::write(cache.root(), "a file").unwrap();
    assert!(!doctor(&[]));
}
