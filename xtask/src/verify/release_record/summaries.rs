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
use crate::verify::expected::{self as oracle, Agrees, Judgment, Observed};
use crate::verify::tlc_suite::{
    self, CorpusPolicy, Judged, ModelResult, SuiteStop, WarpspecResult,
};

#[path = "collect.rs"]
pub(crate) mod collect;
#[path = "refusals.rs"]
mod refusals;
const BASELINE: &str = include_str!("../../../../results/tlc-suite/baseline.tsv");
pub(super) const MODELS: &str = include_str!("../../../../results/examples-models.tsv");
const EXAMPLES: &str = include_str!("../../../../results/examples-revision.txt");
const ORACLE: &str = include_str!("../../../../results/examples-oracle.tsv");

json_objects!(
    Summaries,
    CrossProduct,
    TlcSuite,
    Campaign,
    CheckResult,
    Corpus,
    CorpusRuns,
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
    engines: SuiteEngines,
    tests: Vec<String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct TlcSuite {
    commit_sha: CommitSha,
    revision: CommitSha,
    #[serde(deserialize_with = "unique_map")]
    models: BTreeMap<String, ModelResult>,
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
pub(super) struct Corpus {
    examples: CommitSha,
    previous: CommitSha,
    default: CorpusRuns,
    jit: CorpusRuns,
    cpu: CorpusRuns,
    cpu_jit: CorpusRuns,
}

/// One release corpus configuration's requested backend and every model's pair of runs
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
pub(super) struct CorpusRuns {
    pub(super) requested: Requested,
    #[serde(deserialize_with = "unique_map")]
    pub(super) rows: BTreeMap<String, Pair>,
}

/// The four configurations a release compares on the corpus
#[derive(strum_macros::IntoStaticStr)]
#[strum(serialize_all = "snake_case")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum CorpusConfig {
    /// `warpspec check` with no backend flags
    Default,
    /// `--cpu-backend jit`
    Jit,
    /// `--cpu`
    Cpu,
    /// `--cpu --cpu-backend jit`
    CpuJit,
}

impl CorpusConfig {
    pub(super) const ALL: [Self; 4] = [Self::Default, Self::Jit, Self::Cpu, Self::CpuJit];

    pub(super) fn label(self) -> &'static str {
        self.into()
    }

    /// The mode and CPU backend this configuration requests
    pub(super) fn requested(self) -> Requested {
        let (cpu, cpu_backend) = match self {
            Self::Default => (false, RequestedCpu::Auto),
            Self::Jit => (false, RequestedCpu::Jit),
            Self::Cpu => (true, RequestedCpu::Auto),
            Self::CpuJit => (true, RequestedCpu::Jit),
        };
        Requested { cpu, cpu_backend }
    }

    /// `warpspec check`'s backend arguments; an automatic CPU backend runs cold
    pub(super) fn args(self) -> &'static [&'static str] {
        match self {
            Self::Default => &["--no-cache"],
            Self::Jit => &["--cpu-backend", "jit"],
            Self::Cpu => &["--cpu", "--cpu-backend", "auto", "--no-cache"],
            Self::CpuJit => &["--cpu", "--cpu-backend", "jit"],
        }
    }

    /// Whether a run of this configuration may have answered on `actual`
    pub(super) fn allows(self, actual: Backend, policy: CorpusPolicy) -> bool {
        let Requested { cpu, cpu_backend } = self.requested();
        let device = matches!(actual, Backend::Metal | Backend::Cuda);
        match (cpu, cpu_backend) {
            (true, _) if device => false,
            (_, RequestedCpu::Jit) => {
                actual == Backend::Jit || (policy == CorpusPolicy::LegacyBaseline && device)
            }
            (_, RequestedCpu::Auto) => true,
        }
    }
}

/// A requested mode and CPU backend
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Requested {
    /// `--cpu`: never a GPU
    pub(super) cpu: bool,
    /// `--cpu-backend`
    pub(super) cpu_backend: RequestedCpu,
}

/// A requested `--cpu-backend`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum RequestedCpu {
    Auto,
    Jit,
}

#[derive(strum_macros::IntoStaticStr)]
#[strum(serialize_all = "snake_case")]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Side {
    Baseline,
    Candidate,
}

/// The old report fields needed to check compatibility again after capture
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct LegacyReport {
    pub(super) version: Version,
    pub(super) cpu_backend: Option<crate::verify::conformance::Engine>,
}

impl Version {
    fn before_05(&self) -> bool {
        let mut parts = self.as_str().split('.');
        parts.next() == Some("0") && matches!(parts.next(), Some("0" | "1" | "2" | "3" | "4"))
    }
}

impl Side {
    pub(super) const BOTH: [Self; 2] = [Self::Baseline, Self::Candidate];

    pub(super) fn label(self) -> &'static str {
        self.into()
    }

    fn policy(
        self,
        legacy: Option<&LegacyReport>,
        backend: Option<Backend>,
    ) -> Result<CorpusPolicy, String> {
        let Some(old) = legacy else {
            return Ok(CorpusPolicy::Strict);
        };
        if self != Side::Baseline || !old.version.before_05() {
            return Err("legacy report requires a baseline before 0.5".into());
        }
        if old.cpu_backend.is_some() && backend != Some(Backend::Cuda) {
            return Err("only a GPU report can echo a CPU engine".into());
        }
        Ok(CorpusPolicy::LegacyBaseline)
    }
}

/// The backend a run actually answered on, from its report's `backend` and `cpu_backend`
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Backend {
    Interp,
    Jit,
    Rustc,
    Metal,
    Cuda,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
pub(super) struct Pair {
    pub(super) baseline: Outcome,
    pub(super) candidate: Outcome,
    /// What TLC prints, where the two answers differ only in their prints and nowhere else
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) tlc_prints: Option<TlcPrints>,
}

/// TLC's own prints on a model. Each answer's prints are right if their digest is this one, so
/// the evidence cannot confirm two different outputs
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum TlcPrints {
    /// A run of TLC that gave the same exit code, and any state counts it reports, printed this
    Printed { sha256: Sha256Digest },
    /// TLC did not run or finish, or it gave another answer
    Unavailable,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Outcome {
    Timeout,
    /// The run was ended at the memory limit, which is no answer either
    Memory,
    Stopped {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        legacy: Option<LegacyReport>,
        backend: Option<Backend>,
        stop: SuiteStop,
        exit_code: i32,
    },
    Answer(Answer),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
pub(super) struct Answer {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) legacy: Option<LegacyReport>,
    pub(super) verdict: WarpspecResult,
    pub(super) exit_code: i32,
    /// The backend it answered on; none only where startup settled the answer
    pub(super) backend: Option<Backend>,
    /// What decided the answer, where a configuration's backend rule turns on it
    pub(super) origin: Origin,
    pub(super) totals: Totals,
    /// What failed: the violation's and error's identity, without any trace
    pub(super) failure_sha256: Sha256Digest,
    /// The counterexample, if the report has one, and TLC's replay of it
    pub(super) witness: Witness,
    /// The model's prints, in order
    pub(super) prints_sha256: Sha256Digest,
}

/// What decided an answer, as far as which backend may give it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Origin {
    /// An error settled before a backend ran
    Startup,
    /// A pass over a model with no states to search, such as one that only checks its
    /// ASSUMEs, settled before a backend ran
    NoStates,
    /// The check itself, on its backend
    Check,
    /// Init's own evaluation fault (`init_evaluation`) on the interpreter. The compiler
    /// declines a model whose Init fails before the first state, so the interpreter reports
    /// the fault whatever backend was requested (`src/dispatch.rs`)
    InitFault,
}

/// A report's counterexample
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Witness {
    None,
    Trace {
        sha256: Sha256Digest,
        check: WitnessCheck,
    },
}

/// TLC's replay of a counterexample, as `verify validate-traces` checks it
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum WitnessCheck {
    /// TLC confirms it is a behavior of the spec that shows the reported failure
    Confirmed,
    /// The counterexample is malformed, or TLC refutes it
    Refuted,
    /// The replay could not run
    Unavailable,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Totals {
    Unreported,
    Counts(Counts),
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
pub(super) struct Counts {
    pub(super) distinct: u64,
    pub(super) generated: u64,
    pub(super) depth: u64,
}

impl Counts {
    /// A check that found no states
    pub(super) const ZERO: Self = Self {
        distinct: 0,
        generated: 0,
        depth: 0,
    };
}

/// A corpus model's TLC success agrees with a successful answer with the same totals
impl Agrees<Answer> for Totals {
    fn agrees(&self, got: &Answer) -> bool {
        got.verdict == WarpspecResult::Ok && got.totals == *self
    }
}

impl Outcome {
    fn answer(&self) -> Option<&Answer> {
        match self {
            Self::Answer(a) => Some(a),
            Self::Timeout | Self::Memory | Self::Stopped { .. } => None,
        }
    }

    fn observed(&self) -> Observed<Answer> {
        match self {
            Self::Answer(a) => Observed::Answer(a.clone()),
            Self::Stopped { .. } => Observed::Refused,
            Self::Timeout | Self::Memory => Observed::Timeout,
        }
    }

    /// Why this cannot be a run of `config`, if it cannot
    pub(super) fn inconsistency(&self, config: CorpusConfig, side: Side) -> Option<String> {
        let (policy, backend) = match self {
            Self::Timeout | Self::Memory => return None,
            Self::Stopped {
                legacy,
                backend,
                stop,
                exit_code,
            } => {
                let policy = match side.policy(legacy.as_ref(), *backend) {
                    Ok(policy) => policy,
                    Err(e) => return Some(e),
                };
                if let Err(e) = stop.corpus_refusal(*exit_code, policy) {
                    return Some(e.to_string());
                }
                // the interpreter may stop during Init after a compiler decline
                if *backend == Some(Backend::Interp) {
                    return None;
                }
                (policy, *backend)
            }
            Self::Answer(a) => {
                let policy = match side.policy(a.legacy.as_ref(), a.backend) {
                    Ok(policy) => policy,
                    Err(e) => return Some(e),
                };
                if a.verdict == WarpspecResult::Stopped || !a.verdict.exits().contains(&a.exit_code)
                {
                    return Some(format!(
                        "verdict {:?} with exit code {}",
                        a.verdict, a.exit_code
                    ));
                }
                if a.verdict == WarpspecResult::Ok && a.totals == Totals::Unreported {
                    return Some("a pass without totals".into());
                }
                match a.origin {
                    Origin::Startup
                        if a.verdict == WarpspecResult::Error
                            && a.totals == Totals::Unreported
                            && a.backend.is_none() =>
                    {
                        return None;
                    }
                    Origin::Startup => return Some("invalid startup error".into()),
                    Origin::NoStates
                        if a.verdict == WarpspecResult::Ok
                            && a.totals == Totals::Counts(Counts::ZERO)
                            && a.witness == Witness::None
                            && a.backend.is_none()
                            && policy == CorpusPolicy::Strict =>
                    {
                        return None;
                    }
                    Origin::NoStates => return Some("invalid pass without states".into()),
                    Origin::Check if a.backend.is_none() => {
                        return Some(format!("a {:?} answer without its backend", a.verdict));
                    }
                    Origin::Check => (policy, a.backend),
                    Origin::InitFault
                        if a.verdict == WarpspecResult::Error
                            && a.backend == Some(Backend::Interp) =>
                    {
                        return None;
                    }
                    Origin::InitFault => {
                        return Some(format!(
                            "Init's fault as a {:?} answer on {:?}, not an error on the interpreter",
                            a.verdict, a.backend
                        ));
                    }
                }
            }
        };
        backend.filter(|b| !config.allows(*b, policy)).map(|b| {
            format!(
                "it answered on {b:?}, which the {} configuration does not request",
                config.label()
            )
        })
    }
}

impl Answer {
    fn refuted(&self) -> bool {
        matches!(
            self.witness,
            Witness::Trace {
                check: WitnessCheck::Refuted,
                ..
            }
        )
    }

    /// Whether two answers are the same: the verdict, exit code, totals, failure and prints
    /// exactly, and equally valid counterexamples
    fn equivalent(&self, other: &Self) -> bool {
        self.same_witness(other) && self.same_result(other)
    }

    /// Whether two answers are the same except for what the model printed
    fn differs_only_in_prints(&self, other: &Self) -> bool {
        self.prints_sha256 != other.prints_sha256
            && self.same_witness(other)
            && self.same_failure(other)
    }

    /// Whether two counterexamples are the same, or both confirmed by TLC, which are equally
    /// valid witnesses of the same failure
    fn same_witness(&self, other: &Self) -> bool {
        match (&self.witness, &other.witness) {
            (Witness::None, Witness::None) => true,
            (
                Witness::Trace {
                    sha256: a,
                    check: x,
                },
                Witness::Trace {
                    sha256: b,
                    check: y,
                },
            ) => a == b || (*x == WitnessCheck::Confirmed && *y == WitnessCheck::Confirmed),
            _ => false,
        }
    }

    /// Whether this answer is `before` with a counterexample TLC refutes replaced by one it
    /// confirms, every other part unchanged
    fn fixes_witness_of(&self, before: &Self) -> bool {
        matches!(
            (&before.witness, &self.witness),
            (
                Witness::Trace {
                    check: WitnessCheck::Refuted,
                    ..
                },
                Witness::Trace {
                    check: WitnessCheck::Confirmed,
                    ..
                },
            )
        ) && self.same_result(before)
    }

    /// Whether two answers agree on everything but their counterexample
    fn same_result(&self, other: &Self) -> bool {
        self.same_failure(other) && self.prints_sha256 == other.prints_sha256
    }

    /// Whether two answers have the same verdict, exit code, totals and failure
    fn same_failure(&self, other: &Self) -> bool {
        self.verdict == other.verdict
            && self.exit_code == other.exit_code
            && self.totals == other.totals
            && self.failure_sha256 == other.failure_sha256
    }
}

impl Pair {
    /// Whether only TLC can tell which of the two answers' prints are right
    pub(super) fn needs_tlc_prints(baseline: &Outcome, candidate: &Outcome) -> bool {
        baseline
            .answer()
            .zip(candidate.answer())
            .is_some_and(|(b, c)| b.differs_only_in_prints(c))
    }

    /// Whether the candidate corrects the baseline's prints to TLC's, or why its different
    /// prints cannot stand. False where the prints are not all that differs
    fn corrects_prints(&self) -> Result<bool, String> {
        let needed = Self::needs_tlc_prints(&self.baseline, &self.candidate);
        match (&self.tlc_prints, self.candidate.answer()) {
            (None, _) if !needed => Ok(false),
            (Some(_), _) if !needed => {
                Err("TLC's prints are recorded for runs that do not differ only in prints".into())
            }
            (Some(TlcPrints::Printed { sha256 }), Some(c)) if *sha256 == c.prints_sha256 => {
                Ok(true)
            }
            (Some(TlcPrints::Printed { .. }), _) => {
                Err("the prints changed, and TLC does not print the candidate's".into())
            }
            (None | Some(TlcPrints::Unavailable), _) => {
                Err("the prints changed, and no run of TLC shows which are right".into())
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
        // the gate's own judgment of each model against its baseline record; only verified
        // answers (TLC parity or a documented bug's sound answer) count as compared
        let mut verified = 0u64;
        for (model, result) in &tlc.models {
            let was = baseline.models.get(model).map(|b| &b.class);
            let (judged, ok) = tlc_suite::judge(was, result, "");
            if let Judged::Failed(why) = judged {
                invalid(format!("TLC regression or failure on {model}: {why}"));
            }
            verified += u64::from(ok);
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
            (ComparisonSuite::TlcSuite, verified),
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
    /// Every configuration's runs
    pub(super) fn configs(&self) -> [(CorpusConfig, &CorpusRuns); 4] {
        [
            (CorpusConfig::Default, &self.default),
            (CorpusConfig::Jit, &self.jit),
            (CorpusConfig::Cpu, &self.cpu),
            (CorpusConfig::CpuJit, &self.cpu_jit),
        ]
    }

    /// The comparison of every configuration
    pub(super) fn from_configs(
        examples: CommitSha,
        previous: CommitSha,
        mut runs: impl FnMut(CorpusConfig) -> CorpusRuns,
    ) -> Self {
        Self {
            examples,
            previous,
            default: runs(CorpusConfig::Default),
            jit: runs(CorpusConfig::Jit),
            cpu: runs(CorpusConfig::Cpu),
            cpu_jit: runs(CorpusConfig::CpuJit),
        }
    }

    /// Reports every invalid or regressed comparison, never stopping at the first
    pub(super) fn check(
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
        let oracles = oracles()?;
        for (config, runs) in self.configs() {
            let label = config.label();
            if runs.requested != config.requested() {
                invalid(format!(
                    "{label} corpus runs record another requested backend"
                ));
            }
            if !runs
                .rows
                .keys()
                .map(String::as_str)
                .eq(oracles.keys().copied())
            {
                invalid(format!("incomplete {label} corpus inventory"));
            }
            let verified = runs.judge(config, &self.previous, &oracles, invalid)?;
            if verified < 25 {
                invalid(format!(
                    "{label} verified only {verified} corpus answers against TLC"
                ));
            }
        }
        Ok(())
    }

    /// Reports the invalid or regressed comparisons among the pairs that ran, for a comparison
    /// that already failed because others did not
    pub(super) fn regressions(&self, invalid: &mut impl FnMut(String)) -> Result<()> {
        let oracles = oracles()?;
        for (config, runs) in self.configs() {
            runs.judge(config, &self.previous, &oracles, invalid)?;
        }
        Ok(())
    }
}

impl CorpusRuns {
    /// Judges every pair, reporting each failure, and counts the answers verified against TLC
    fn judge(
        &self,
        config: CorpusConfig,
        previous: &CommitSha,
        oracles: &BTreeMap<&str, OracleResult>,
        invalid: &mut impl FnMut(String),
    ) -> Result<u64> {
        let label = config.label();
        let mut verified = 0;
        for (name, pair) in &self.rows {
            let Some(result) = oracles.get(name.as_str()) else {
                invalid(format!("{label} unknown corpus model {name}"));
                continue;
            };
            match judge_pair(name, config, pair, result.success()) {
                Ok(PairResult::Verified) => verified += 1,
                Ok(PairResult::NoEvidence) => {}
                Ok(PairResult::StoppedAtLimit { limit, stop }) => {
                    match refusals::accepted_stop(name, config, stop, previous)? {
                        Some(reason) => eprintln!(
                            "note: accepted {label} stop ({stop}) of {name}, where the baseline \
                             reached the {limit} limit: {}",
                            reason.as_str()
                        ),
                        None => invalid(format!(
                            "{label} corpus run of {name}: the candidate stopped ({stop}) where \
                             the baseline reached the {limit} limit, and no accepted stop covers it"
                        )),
                    }
                }
                Err(why) => invalid(format!("{label} corpus answer for {name}: {why}")),
            }
        }
        Ok(verified)
    }
}

#[derive(Debug)]
pub(super) enum OracleResult {
    Success(Totals),
    VariableSuccess,
    SafetyFailure,
    LivenessFailure,
    Error,
    Unsupported,
    Timeout,
}

impl OracleResult {
    pub(super) fn success(&self) -> Option<&Totals> {
        match self {
            Self::Success(totals) => Some(totals),
            Self::VariableSuccess
            | Self::SafetyFailure
            | Self::LivenessFailure
            | Self::Error
            | Self::Unsupported
            | Self::Timeout => None,
        }
    }
}

pub(super) fn oracles() -> Result<BTreeMap<&'static str, OracleResult>> {
    parse_oracles(ORACLE)
}

fn parse_oracles(tsv: &str) -> Result<BTreeMap<&str, OracleResult>> {
    let mut lines = tsv.lines();
    if lines.next() != Some("cfg\tdistinct\ttotal\tdepth\truntime\tresult\tworkers") {
        bail!("unexpected Examples oracle header");
    }
    let mut oracles = BTreeMap::new();
    for line in lines {
        let fields: Vec<_> = line.split('\t').collect();
        let [cfg, distinct, generated, depth, runtime, result, "1"] = fields.as_slice() else {
            bail!("malformed single-worker Examples oracle row: {line}");
        };
        let outcome = match (*result, *distinct, *generated, *depth) {
            ("success", distinct, generated, depth) => {
                OracleResult::Success(Totals::Counts(Counts {
                    distinct: distinct.parse()?,
                    generated: generated.parse()?,
                    depth: depth.parse()?,
                }))
            }
            ("variable success", "", "", "") => OracleResult::VariableSuccess,
            ("safety failure", "", "", "") => OracleResult::SafetyFailure,
            ("liveness failure", "", "", "") => OracleResult::LivenessFailure,
            ("error", "", "", "") => OracleResult::Error,
            ("unsupported", "", "", "") => OracleResult::Unsupported,
            ("timeout", "", "", "") => OracleResult::Timeout,
            _ => bail!("inconsistent Examples oracle result: {line}"),
        };
        if runtime.is_empty() || oracles.insert(*cfg, outcome).is_some() {
            bail!("missing runtime or duplicate Examples oracle row: {line}");
        }
    }
    if !oracles
        .keys()
        .copied()
        .eq(models(MODELS)?.keys().map(String::as_str))
    {
        bail!("Examples oracle differs from the exhaustive model inventory");
    }
    Ok(oracles)
}

/// What a pair that is no failure by itself shows
#[derive(Debug, PartialEq, Eq)]
pub(super) enum PairResult {
    /// The candidate gave TLC's answer
    Verified,
    /// Nothing was lost, and nothing was verified either
    NoEvidence,
    /// The candidate stopped where the baseline only ran out of time or memory. Whether the
    /// baseline would have answered is unknown, so only a listed stop is acceptable
    StoppedAtLimit { limit: Limit, stop: SuiteStop },
}

/// A limit on every corpus run
#[derive(Clone, Copy, Debug, PartialEq, Eq, strum_macros::Display)]
#[strum(serialize_all = "snake_case")]
pub(super) enum Limit {
    Time,
    Memory,
}

/// One pair of `model`'s runs in `config`, against TLC's success where the oracle records one:
/// whether the candidate is verified evidence, or why the pair fails. A candidate that
/// disagrees with TLC fails even when the baseline gave the same wrong answer, though a narrow
/// stop may replace a wrong answer. Without an oracle a candidate may only repeat the
/// baseline's answer, replace a refuted counterexample with a confirmed one or a narrow
/// refusal, or give a reviewed refusal ([`refusals::accepts`]) in place of an unsound answer.
/// None of these changes count as evidence. With or without an oracle, prints that differ from
/// the baseline's pass only when TLC's own run printed exactly the candidate's
pub(super) fn judge_pair(
    model: &str,
    config: CorpusConfig,
    pair: &Pair,
    oracle: Option<&Totals>,
) -> Result<PairResult, String> {
    for (side, run) in [
        (Side::Baseline, &pair.baseline),
        (Side::Candidate, &pair.candidate),
    ] {
        if let Some(why) = run.inconsistency(config, side) {
            return Err(format!("invalid {} run: {why}", side.label()));
        }
    }
    if pair.candidate.answer().is_some_and(Answer::refuted) {
        return Err("TLC refutes the candidate's counterexample".into());
    }
    let corrects_prints = pair.corrects_prints()?;
    let limit = match pair.baseline {
        Outcome::Timeout => Some(Limit::Time),
        Outcome::Memory => Some(Limit::Memory),
        Outcome::Stopped { .. } | Outcome::Answer(_) => None,
    };
    if let (Some(limit), Outcome::Stopped { stop, .. }) = (limit, &pair.candidate) {
        return Ok(PairResult::StoppedAtLimit { limit, stop: *stop });
    }
    let expected = match (oracle, pair.baseline.answer()) {
        // TLC's answer, once given, must stay
        (Some(tlc), Some(b)) if tlc.agrees(b) => oracle::Expected::MatchTlc(tlc.clone()),
        // where the baseline stopped or answered wrong, a narrow stop is sound too
        (Some(tlc), _) => oracle::Expected::NarrowRefusal(Some(tlc.clone())),
        (None, _) => oracle::Expected::Unjudged,
    };
    let same =
        |b: &Answer| corrects_prints || pair.candidate.answer().is_some_and(|c| b.equivalent(c));
    match expected.judge(&pair.candidate.observed()) {
        Judgment::Failed(f) => Err(f.to_string()),
        // where both releases gave TLC's answer, the prints, failure and witness must hold too
        Judgment::Verified(_) => match pair.baseline.answer() {
            Some(b) if oracle.is_some_and(|t| t.agrees(b)) && !same(b) => {
                Err("the prints, failure or counterexample changed".into())
            }
            _ => Ok(PairResult::Verified),
        },
        Judgment::Unjudged => match (pair.baseline.answer(), pair.candidate.answer()) {
            (Some(b), None) if b.refuted() && matches!(pair.candidate, Outcome::Stopped { .. }) => {
                Ok(PairResult::NoEvidence)
            }
            (Some(_), None) if refusals::accepts(model, config, pair) => Ok(PairResult::NoEvidence),
            (Some(b), Some(c)) if c.fixes_witness_of(b) => Ok(PairResult::NoEvidence),
            (Some(b), _) if !same(b) => Err("changed an answer no oracle can judge".into()),
            _ => Ok(PairResult::NoEvidence),
        },
        // a timeout loses even a wrong answer, which only TLC's answer or a stop may replace
        Judgment::Unanswered if pair.baseline.answer().is_some() => {
            Err("the baseline's answer was lost to the time or memory limit".into())
        }
        Judgment::Refused | Judgment::Unanswered | Judgment::Deviation => {
            Ok(PairResult::NoEvidence)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn embedded_oracle_has_every_exhaustive_model_once() {
        let rows = oracles().unwrap();
        assert_eq!(rows.len(), 191);
        for (cfg, distinct, generated, depth) in [
            ("byzpaxos/VoteProof", 6962, 318877, 14),
            ("Prisoners_Single_Switch/PrisonerLightUnknown", 62, 188, 10),
            ("SpanningTree/SpanTree", 1236, 10278, 5),
            ("braf/BufferedRandomAccessFile", 3316, 128581, 10),
            ("MultiCarElevator/ElevatorLivenessMedium", 4122, 14296, 36),
            ("MultiCarElevator/ElevatorLivenessLarge", 50653, 230899, 39),
            (
                "MultiCarElevator/ElevatorSafetyMedium",
                17997111,
                120792180,
                54,
            ),
            (
                "MultiCarElevator/ElevatorSafetyLarge",
                59007145,
                545537067,
                44,
            ),
            ("allocator/SchedulingAllocator", 1690, 5854, 7),
            ("ewd998/SmokeEWD998_SC", 0, 0, 0),
            ("MultiCarElevator/ElevatorSafetySmall", 4122, 14296, 36),
            ("btree/kvstore", 2641, 28585, 9),
            ("ewd840/EWD840", 302, 2001, 9),
            (
                "SpecifyingSystems/AdvancedExamples/MCInnerSerial",
                195,
                6181,
                5,
            ),
            ("KeyValueStore/MCKVsnap", 32293, 63082, 13),
        ] {
            assert_eq!(
                rows[format!("specifications/{cfg}.cfg").as_str()].success(),
                Some(&Totals::Counts(Counts {
                    distinct,
                    generated,
                    depth
                })),
                "{cfg}"
            );
        }
        assert!(matches!(
            rows["specifications/DieHard/MCDieHardest.cfg"],
            OracleResult::SafetyFailure
        ));
        assert!(matches!(
            rows["specifications/SpecifyingSystems/RealTime/MCRealTimeHourClock.cfg"],
            OracleResult::LivenessFailure
        ));
        assert!(matches!(
            rows["specifications/SpecificationRefinement/bad.cfg"],
            OracleResult::LivenessFailure
        ));
        assert!(matches!(
            rows["specifications/ewd998/EWD998.cfg"],
            OracleResult::Timeout
        ));
        let first = ORACLE.lines().nth(1).unwrap();
        assert!(parse_oracles(&ORACLE.replacen(&format!("{first}\n"), "", 1)).is_err());
        assert!(parse_oracles(&format!("{ORACLE}{first}\n")).is_err());
        assert!(parse_oracles(&ORACLE.replacen("\tsuccess\t1", "\ttimeout\t1", 1)).is_err());
        assert!(
            parse_oracles(&ORACLE.replacen("\tsuccess\t1", "\tvariable success\t1", 1)).is_err()
        );
        assert!(parse_oracles(&ORACLE.replacen("\tsuccess\t1", "\tsuccess\t4", 1)).is_err());
    }
}
