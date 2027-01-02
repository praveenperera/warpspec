use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use xtask::fuzz::{
    diff::coverage::{Tally, Terminal, Threshold},
    matrix::{self, AggregateSummary, ShardSummary},
    templates::Template,
};
use xtask::verify::tlc_suite::{self, Class, ModelResult, Recorded, SuiteAnswer};

pub const PREVIOUS: &str = "67b6b00dcc2d50fd059a29d8ca277471787706e9";
fn inventory() -> Value {
    serde_json::from_str(include_str!("../../../results/release-inventory.json")).unwrap()
}

pub fn shards(sha: &str) -> Vec<Value> {
    inventory()["audits"]["macos"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
        .map(|(i, row)| {
            json!({
                "platform":"macos","engines":["interp","jit","rustc"],"index":i+1,"passed":row["passed"],"tests_sha256":row["tests_sha256"],
                "failed":0,"status":"passed","commit_sha":sha
            })
        })
        .collect()
}

/// Build complete producer results for the CLI and policy tests
pub fn evidence(sha: &str, shards: Vec<Value>, archive: &[u8]) -> Value {
    let run = |check: &str| json!({"job_id":format!("job-{check}"),"check":check,"commit_sha":sha,"status":"passed"});
    let gpu = |check: &str| json!({"run":run(check),"table_full_error":"ERR_TABLE_FULL","elapsed_ms":14999});
    let workflows: Vec<_> = ["CI","Soundness audit","FuzzTLA stock matrix"].iter().enumerate()
        .map(|(i,name)| json!({"name":name,"run_id":i+11,"attempt":if i==1 {2}else{1},"head_sha":sha,"conclusion":"success"})).collect();
    let baseline =
        tlc_suite::parse_baseline(include_str!("../../../results/tlc-suite/baseline.tsv")).unwrap();
    let models = baseline
        .models
        .iter()
        .map(|(k, b)| (k, tlc_suite_result(&b.class)))
        .collect::<BTreeMap<_, _>>();
    let corpus = corpus_runs();
    let threshold = Threshold {
        min_compared: 25,
        min_coverage_pct: 50,
    };
    let campaigns = std::iter::once(Template::Random)
        .chain(Template::ADVERSARIAL)
        .map(|template| {
            let mut total = Tally::default();
            let mut checks = BTreeMap::new();
            for check in template.default_checks() {
                let mandatory = template.skip_reason(check).is_none();
                let terminal = if mandatory {
                    Terminal::Matched
                } else {
                    Terminal::Skipped
                };
                let outcomes = std::iter::repeat_n(terminal, 100).collect();
                total.merge(&outcomes);
                let mode = check.mode();
                let backend = match mode.requested_backend.name() {
                    _ if !mandatory => "not_run",
                    "auto" => "interp",
                    name => name,
                };
                let matched = if mandatory {
                    json!({(backend):100})
                } else {
                    json!({})
                };
                let cache = if mandatory { "built" } else { "not_run" };
                checks.insert(
                    check,
                    json!({
                        "mode": mode, "mandatory": mandatory, "outcomes": outcomes,
                        "threshold": threshold, "cache": {(cache):100},
                        "actual_backend": {(backend):100}, "matched_backend":matched,
                    }),
                );
            }
            json!({
                "commit_sha":sha,"template":template.label(), "passed":true, "failures":[], "specs":100,
                "comparisons":total, "per_check":checks
            })
        })
        .collect::<Vec<_>>();
    let stock = "fba710857834a9edade03bfcbb5a37ab117d78fe";
    let mut matrix = AggregateSummary {
        fuzztla_ref: stock.into(),
        shards_expected: 8,
        shards_found: 8,
        total_entries: 1600,
        total_agree: 1600,
        agree_by_basis: BTreeMap::from([("states".into(), 1600)]),
        tlc_valid_entries: 1600,
        tlc_valid_agree: 1600,
        passed: true,
        threshold: Some(threshold),
        ..Default::default()
    };
    for p in matrix::plan(1600, 8, 1, stock).unwrap().include {
        let comparisons = std::iter::repeat_n(Terminal::Matched, 200).collect();
        matrix.comparisons.merge(&comparisons);
        matrix.shards.push(ShardSummary {
            shard_index: p.shard_index,
            shard_count: 8,
            start_entry: p.start_entry,
            end_entry: p.end_entry,
            target_entries: 200,
            seed: p.seed,
            fuzztla_ref: stock.into(),
            entries: 200,
            comparisons,
            tlc_valid_entries: 200,
            tlc_valid_agree: 200,
            agree: 200,
            agree_by_basis: BTreeMap::from([("states".into(), 200)]),
            ..Default::default()
        });
    }
    let cells = json!({"commit_sha":sha,"engines":["interp","jit","rustc"],"tests":inventory()["cross_product"]});
    json!({"tlc_version":"2.20","workflows":workflows,"soundness_audit":{"total_shards":18,"shards":shards},
        "summaries":{"candidate":sha,"matrix_run_id":13,"matrix_attempt":1,"tlc_suite":{"commit_sha":sha,"revision":baseline.tlaplus,"models":models},"fuzz_diff":campaigns,"fuzztla":matrix,"cross_product":cells,
        "corpus":{"examples":"286420be198d38e1b61c5d55b6d7a912b6386642","previous":PREVIOUS,
            "default":corpus["default"],"jit":corpus["jit"],"cpu":corpus["cpu"],"cpu_jit":corpus["cpu_jit"]}},
        "hardware_checks":{"direct_ptx":gpu("direct_ptx"),"nvrtc":gpu("nvrtc"),"metal_macos":gpu("metal_macos"),"cargo_less_smoke":{"run":run("cargo_less_smoke"),"archive_sha256":format!("{:x}", Sha256::digest(archive))},"perf_rss":{"run":run("perf_rss"),"previous":PREVIOUS}}})
}

/// A run of a TLC-suite model that its baseline record passes: TLC's answer where it records
/// a match, the recorded answer of a mismatch, and the sound answer of a documented TLC bug
/// beside TLC's known-wrong one
pub fn tlc_suite_result(record: &Recorded) -> Value {
    let tlc = SuiteAnswer::parse("exit=0 distinct=3 generated=5 depth=2").unwrap();
    let (class, tlc, warpspec) = match record {
        Recorded::Match => (Class::Match, Some(tlc.clone()), Some(tlc)),
        Recorded::ExpectedUnsupported => (
            Class::ExpectedUnsupported,
            Some(tlc),
            Some(SuiteAnswer::parse("exit=1 stop=generation").unwrap()),
        ),
        Recorded::Timeout => (Class::Timeout, None, None),
        Recorded::Mismatch(a) => (Class::Mismatch, Some(tlc), Some(a.clone())),
        Recorded::TlcBug(c) => (
            Class::Mismatch,
            Some(c.known_wrong_tlc().clone()),
            Some(c.expected_sound().clone()),
        ),
    };
    let result = ModelResult::new(class, tlc, warpspec).unwrap();
    serde_json::to_value(result).unwrap()
}

/// Every corpus configuration's runs: both releases give TLC's totals where the Examples
/// oracle records a success, and the same answer elsewhere
pub fn corpus_runs() -> Value {
    let oracle: BTreeMap<&str, (u64, u64, u64)> =
        include_str!("../../../results/examples-oracle.tsv")
            .lines()
            .skip(1)
            .filter(|l| l.split('\t').nth(5) == Some("success"))
            .map(|l| {
                let f: Vec<_> = l.split('\t').collect();
                (
                    f[0],
                    (
                        f[1].parse().unwrap(),
                        f[2].parse().unwrap(),
                        f[3].parse().unwrap(),
                    ),
                )
            })
            .collect();
    let models: Vec<&str> = include_str!("../../../results/examples-models.tsv")
        .lines()
        .filter_map(|l| {
            let mut fields = l.split('\t');
            let cfg = fields.nth(1)?;
            (fields.next()? == "exhaustive search").then_some(cfg)
        })
        .collect();
    let configs = [
        ("default", false, "auto", "interp"),
        ("jit", false, "jit", "jit"),
        ("cpu", true, "auto", "interp"),
        ("cpu_jit", true, "jit", "jit"),
    ];
    let mut out = serde_json::Map::new();
    for (label, cpu, requested, backend) in configs {
        let rows: BTreeMap<_, _> = models
            .iter()
            .map(|cfg| {
                let (distinct, generated, depth) = oracle.get(cfg).copied().unwrap_or((3, 5, 2));
                let answer = json!({"answer":{
                    "verdict":"ok","exit_code":0,"backend":backend,"origin":"check",
                    "totals":{"counts":{"distinct":distinct,"generated":generated,"depth":depth}},
                    "failure_sha256":"a".repeat(64),"witness":"none","prints_sha256":"b".repeat(64),
                }});
                (*cfg, json!({"candidate":answer,"baseline":answer}))
            })
            .collect();
        out.insert(
            label.into(),
            json!({"requested":{"cpu":cpu,"cpu_backend":requested},"rows":rows}),
        );
    }
    Value::Object(out)
}
