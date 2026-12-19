//! Release inputs retain the identities behind each comparison so a new match cannot
//! compensate for a lost one

use super::*;
use crate::fuzz::diff::{
    Check, ModeSpec,
    coverage::{Tally, Threshold},
};
use crate::fuzz::matrix::{self, AggregateSummary};
use crate::fuzz::setup::FUZZTLA_REV as STOCK;
use crate::fuzz::templates::Template;
use crate::verify::tlc_suite::{self, Class, WarpspecResult};

#[path = "collect.rs"]
pub(crate) mod collect;
const BASELINE: &str = include_str!("../../../../results/tlc-suite/baseline.tsv");
const MODELS: &str = include_str!("../../../../results/examples-models.tsv");
const EXAMPLES: &str = include_str!("../../../../results/examples-revision.txt");
const ORACLE: &str = include_str!("../../../../results/examples-oracle.tsv");

json_objects!(
    Summaries,
    CrossProduct,
    TlcSuite,
    Campaign,
    CheckResult,
    Corpus,
    Pair,
    Answer,
    Counts
);

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
pub(super) struct Summaries {
    pub(super) candidate: CommitSha,
    matrix_run_id: NonZeroU64,
    matrix_attempt: NonZeroU32,
    tlc_suite: TlcSuite,
    fuzz_diff: Vec<Campaign>,
    fuzztla: AggregateSummary,
    cross_product: CrossProduct,
    corpus: Corpus,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct CrossProduct {
    commit_sha: CommitSha,
    tests: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct TlcSuite {
    commit_sha: CommitSha,
    revision: CommitSha,
    #[serde(deserialize_with = "unique_map")]
    models: BTreeMap<String, Class>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Campaign {
    commit_sha: CommitSha,
    template: Template,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    seed: Option<u64>,
    specs: u64,
    passed: bool,
    failures: Vec<String>,
    comparisons: Tally,
    #[serde(deserialize_with = "unique_map")]
    per_check: BTreeMap<Check, CheckResult>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct CheckResult {
    mode: ModeSpec,
    mandatory: bool,
    outcomes: Tally,
    threshold: Threshold,
    #[serde(deserialize_with = "unique_map")]
    actual_backend: BTreeMap<String, u64>,
    #[serde(deserialize_with = "unique_map")]
    matched_backend: BTreeMap<String, u64>,
    #[serde(deserialize_with = "unique_map")]
    cache: BTreeMap<String, u64>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Corpus {
    examples: CommitSha,
    previous: CommitSha,
    #[serde(deserialize_with = "unique_map")]
    default: BTreeMap<String, Pair>,
    #[serde(deserialize_with = "unique_map")]
    jit: BTreeMap<String, Pair>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Pair {
    baseline: Outcome,
    candidate: Outcome,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Outcome {
    Timeout,
    Stopped,
    Answer(Answer),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Answer {
    verdict: WarpspecResult,
    exit_code: i32,
    totals: Totals,
    trace_sha256: Sha256Digest,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Totals {
    Unreported,
    Counts(Counts),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Counts {
    distinct: u64,
    generated: u64,
    depth: u64,
}

impl Outcome {
    fn matches_success(&self, totals: &Totals) -> bool {
        matches!(self, Self::Answer(a) if a.verdict == WarpspecResult::Ok && &a.totals == totals)
    }

    fn consistent(&self) -> bool {
        match self {
            Self::Timeout | Self::Stopped => true,
            Self::Answer(a) => {
                a.verdict != WarpspecResult::Stopped
                    && a.verdict.exits().contains(&a.exit_code)
                    && (a.verdict != WarpspecResult::Ok || matches!(a.totals, Totals::Counts(_)))
            }
        }
    }
}

impl Summaries {
    pub(super) fn check(
        &self,
        expected: &Expected,
        policy: &Policy,
        workflows: &WorkflowRuns,
        inventory: &TestInventory,
        out: &mut Vec<Violation>,
    ) -> Result<()> {
        let mut invalid = |detail| out.push(Violation::InvalidSummary { detail });
        if self.candidate != expected.commit {
            invalid("suite results are for another commit".into());
        }
        let baseline = tlc_suite::parse_baseline(BASELINE)?;
        let tlc = &self.tlc_suite;
        if tlc.commit_sha != self.candidate
            || baseline.tlaplus.as_deref() != Some(tlc.revision.as_str())
            || !tlc.models.keys().eq(baseline.models.keys())
        {
            invalid("TLC model inventory or revision differs from the baseline".into());
        }
        for (model, &class) in &tlc.models {
            if baseline
                .models
                .get(model)
                .is_some_and(|b| tlc_suite::regression(b.class, class))
            {
                invalid(format!(
                    "TLC regression or failure on {model}: {}",
                    class.label()
                ));
            }
        }
        let mut required: BTreeSet<_> = std::iter::once(Template::Random)
            .chain(Template::ADVERSARIAL)
            .collect();
        let mut fuzz = 0u64;
        for campaign in &self.fuzz_diff {
            if campaign.commit_sha != self.candidate
                || !required.remove(&campaign.template)
                || !campaign.complete()
            {
                invalid(format!(
                    "duplicate, failed or incomplete fuzz campaign: {}",
                    campaign.template.label()
                ));
            }
            fuzz = fuzz.saturating_add(campaign.comparisons.compared());
        }
        for t in required {
            invalid(format!("missing fuzz campaign: {}", t.label()));
        }
        let matrix_run = workflows
            .iter()
            .find(|run| run.name.as_str() == "FuzzTLA stock matrix");
        if matrix_run.is_some_and(|run| {
            run.run_id != self.matrix_run_id || run.attempt != self.matrix_attempt
        }) || !stock_complete(&self.fuzztla)?
        {
            invalid("incomplete or failed stock FuzzTLA matrix".into());
        }

        let tests: BTreeSet<_> = self.cross_product.tests.iter().collect();
        if self.cross_product.commit_sha != self.candidate
            || self.cross_product.tests != inventory.cross_product
        {
            invalid("wrong cross-product inventory or commit".into());
        }
        let mut cells = 0;
        for rep in ["packed", "sparse", "interned", "nullable"] {
            for backend in ["auto_cold", "jit", "rustc"] {
                let test = format!("{rep}_on_{backend}");
                if tests.contains(&test) {
                    cells += 1;
                } else {
                    invalid(format!("missing cross-product test {test}"));
                }
            }
        }
        self.corpus
            .check(&expected.previous, &expected.commit, &mut invalid)?;
        for (suite, compared) in [
            (
                ComparisonSuite::TlcSuite,
                tlc.models.values().filter(|&&c| c == Class::Match).count() as u64,
            ),
            (ComparisonSuite::FuzzDiff, fuzz),
            (
                ComparisonSuite::Fuzztla,
                self.fuzztla.comparisons.compared(),
            ),
            (ComparisonSuite::CrossProduct, cells),
        ] {
            let min_compared = policy.min_compared(suite);
            if compared < min_compared {
                out.push(Violation::ComparisonTooFew {
                    suite,
                    compared,
                    min_compared,
                });
            }
        }
        Ok(())
    }
}

impl Campaign {
    fn complete(&self) -> bool {
        let checks = self.template.default_checks();
        if !self.passed
            || !self.failures.is_empty()
            || self.specs < 100
            || checks.len() != self.per_check.len()
        {
            return false;
        }
        let mut total = Tally::default();
        for check in checks {
            let Some(row) = self.per_check.get(&check) else {
                return false;
            };
            if row.mode != check.mode()
                || row.cache.keys().any(|key| {
                    !matches!(key.as_str(), "built" | "reused" | "unreported" | "not_run")
                })
            {
                return false;
            }
            let t = &row.outcomes;
            total.merge(t);
            if self.template.skip_reason(check).is_some() {
                if t.skipped() != self.specs || t.attempted() != 0 || row.mandatory {
                    return false;
                }
                continue;
            }
            let floor = Threshold {
                min_compared: 25,
                min_coverage_pct: 25,
            };
            if !row.mandatory
                || t.mismatched() != 0
                || t.skipped() != 0
                || t.attempted() != self.specs
                || floor.shortfall(t).is_some()
                || row.threshold.shortfall(t).is_some()
            {
                return false;
            }
            for map in [&row.actual_backend, &row.cache] {
                if map.values().try_fold(0u64, |n, &v| n.checked_add(v)) != Some(self.specs) {
                    return false;
                }
            }
            if row
                .matched_backend
                .values()
                .try_fold(0u64, |n, &v| n.checked_add(v))
                != Some(t.matched())
                || row
                    .matched_backend
                    .iter()
                    .any(|(name, n)| row.actual_backend.get(name).is_none_or(|total| total < n))
            {
                return false;
            }
            if matches!(
                check,
                Check::Bfs | Check::Jit | Check::Interp | Check::ColdAuto
            ) {
                let mut ran = 0;
                for (name, count) in &row.matched_backend {
                    match name.as_str() {
                        "not_run" | "unreported" => (),
                        "jit" | "interp" if check == Check::ColdAuto => ran += count,
                        backend
                            if backend == check.mode().requested_backend.name()
                                && check != Check::ColdAuto =>
                        {
                            ran += count
                        }
                        _ => return false,
                    }
                }
                if ran < 25 || (check == Check::ColdAuto && row.cache.contains_key("reused")) {
                    return false;
                }
            }
        }
        total == self.comparisons
    }
}

fn stock_complete(a: &AggregateSummary) -> Result<bool> {
    let plan = matrix::plan(1600, 8, 1, STOCK)?;
    let Some(threshold) = a.threshold else {
        return Ok(false);
    };
    if !a.passed || a.shards.len() != plan.include.len() || a.total_unchecked != 0 {
        return Ok(false);
    }
    for (s, p) in a.shards.iter().zip(plan.include) {
        if s.shard_index != p.shard_index
            || s.shard_count != p.shard_count
            || s.start_entry != p.start_entry
            || s.end_entry != p.end_entry
            || s.seed != p.seed
            || s.fuzztla_ref != p.fuzztla_ref
            || s.target_entries != p.entries
            || s.entries as u64 != p.entries
            || s.tlc_valid_entries > s.entries
            || !s.complete_counts()
            || s.comparisons.mismatched() != 0
            || s.comparisons.skipped() != 0
            || s.comparisons.attempted() > p.entries
            || s.inconsistency().is_some()
            || s.comparisons.compared() < 2
        {
            return Ok(false);
        }
    }
    let derived = matrix::combine(STOCK.into(), 8, vec![], threshold, a.shards.clone());
    Ok(derived == *a
        && Threshold {
            min_compared: 100,
            min_coverage_pct: 25,
        }
        .shortfall(&a.comparisons)
        .is_none())
}

fn models(tsv: &str) -> Result<BTreeMap<String, String>> {
    let mut models = BTreeMap::new();
    for line in tsv.lines().skip(1) {
        let mut fields = line.split('\t');
        let (Some(spec), Some(cfg), Some(mode)) = (fields.next(), fields.next(), fields.next())
        else {
            bail!("incomplete Examples row");
        };
        if mode != "exhaustive search" {
            continue;
        }
        if spec.is_empty()
            || cfg.is_empty()
            || models.insert(cfg.to_owned(), spec.to_owned()).is_some()
        {
            bail!("empty or duplicate Examples model {cfg}");
        }
    }
    if models.is_empty() {
        bail!("empty Examples inventory");
    }
    Ok(models)
}

impl Corpus {
    fn check(
        &self,
        previous: &CommitSha,
        candidate: &CommitSha,
        invalid: &mut impl FnMut(String),
    ) -> Result<()> {
        if EXAMPLES.trim() != self.examples.as_str()
            || &self.previous != previous
            || &self.previous == candidate
        {
            invalid("unexpected Examples or previous release revision".into());
        }
        let mut oracles = BTreeMap::new();
        for line in ORACLE.lines().skip(1) {
            let fields: Vec<_> = line.split('\t').collect();
            let [cfg, distinct, generated, depth, _, "success", _] = fields.as_slice() else {
                bail!("malformed Examples oracle row: {line}");
            };
            oracles.insert(
                *cfg,
                Totals::Counts(Counts {
                    distinct: distinct.parse()?,
                    generated: generated.parse()?,
                    depth: depth.parse()?,
                }),
            );
        }
        let models = models(MODELS)?;
        for (backend, rows) in [("default", &self.default), ("jit", &self.jit)] {
            if !rows.keys().eq(models.keys()) {
                invalid(format!("incomplete {backend} corpus inventory"));
            }
            let mut matched = 0;
            for (name, pair) in rows {
                if !pair.candidate.consistent() || !pair.baseline.consistent() {
                    invalid(format!("invalid {backend} corpus answer for {name}"));
                } else if let Outcome::Answer(_) = pair.baseline {
                    // only a complete TLC success can override a previously wrong answer
                    let corrected = oracles.get(name.as_str()).is_some_and(|totals| {
                        !pair.baseline.matches_success(totals)
                            && pair.candidate.matches_success(totals)
                    });
                    if pair.candidate != pair.baseline && !corrected {
                        invalid(format!("{backend} lost or changed the answer for {name}"));
                    } else {
                        matched += 1;
                    }
                } else if matches!(pair.candidate, Outcome::Answer(_))
                    && oracles
                        .get(name.as_str())
                        .is_some_and(|totals| !pair.candidate.matches_success(totals))
                {
                    invalid(format!(
                        "{backend} gave a new answer inconsistent with TLC for {name}"
                    ));
                }
            }
            if matched < 25 {
                invalid(format!("{backend} compared only {matched} corpus answers"));
            }
        }
        Ok(())
    }
}
