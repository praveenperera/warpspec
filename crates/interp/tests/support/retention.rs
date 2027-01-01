//! Runs a small generated spec and checks its answer

use std::fs;
use std::sync::atomic::{AtomicUsize, Ordering};

use warpspec_interp::{Limits, Options, Report, Verdict, check};

/// Checks `body`, whose definitions end with `Init`, `Next` and `Inv`
pub fn run_spec(body: &str, cfg: &str, workers: u32, limits: Limits) -> Report {
    static CASE: AtomicUsize = AtomicUsize::new(0);
    let dir = std::env::temp_dir().join(format!(
        "warpspec_retention_{}_{}",
        std::process::id(),
        CASE.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("Retention.tla");
    let config = spec.with_extension("cfg");
    fs::write(&spec, format!("---- MODULE Retention ----\n{body}\n====\n")).unwrap();
    fs::write(
        &config,
        format!("INIT Init\nNEXT Next\nINVARIANT Inv\n{cfg}"),
    )
    .unwrap();
    let options = Options {
        workers,
        ..Options::default()
    };
    let report = check(&spec, &config, &options, limits);
    fs::remove_dir_all(dir).unwrap();
    report.unwrap()
}

/// Passed with these generated and distinct states, to this depth
pub fn assert_passed(report: &Report, counts: (u64, u64, u64)) {
    assert_eq!(report.verdict, Verdict::Passed);
    let stats = &report.stats;
    assert_eq!((stats.generated, stats.distinct, stats.depth), counts);
}
