//! `cargo xtask verify sweep-check`: runs `warpspec check` on every corpus model and
//! regression fixture the generator accepts, with one compiled engine, and holds each report
//! to TLC's answer. The search, the claim it returns and the report are the ones a user gets.
//! Writes `results/gen/sweep-check.tsv`

use std::collections::BTreeMap;
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;

use color_eyre::eyre::{Result, bail, eyre};
use rayon::prelude::*;
use warpspec_abi::StopKind;
use warpspec_abi::wire::{StopDisposition, StopTag};

use super::checked::{Answer, Checked, check_command};
use super::conformance::Engine;
use super::expected::{
    Agrees, Basis, BugSource, Expected, Failure, Judgment, Observed, SoundCorrection, TlcBug,
    documented_bug,
};
use super::{Oracle, Outcome};
use crate::util::{self, Catalog, Counts, ManifestModel, Waited, capture, first_chars, say};

/// How each check stores its states
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Storage {
    /// The storage `warpspec check` picks
    Default,
    /// An auto-sized table that leaves memory once it and its frontier pass these bytes
    AutoRam(String),
    /// A compact set of this many buckets, a [`SPILL_SLOTS`] level table and [`SPILL_RAM`] of
    /// host memory, past which runs and frontier chunks go to files. It checks safety only
    Spill(u64),
}

/// The sweep's settings
#[derive(Clone, Debug)]
pub struct SweepOpts {
    /// The `warpspec` binary
    pub warpspec: PathBuf,
    /// The compiled engine every check must be answered by
    pub engine: Engine,
    /// Threads each check gets
    pub threads: u32,
    /// Checks run at once
    pub jobs: usize,
    /// One check's limit, generation and compilation included
    pub timeout: Duration,
    /// The output file
    pub tsv: PathBuf,
    /// Check these cfgs instead of the generated ones and the fixtures
    pub cfgs: Option<Vec<String>>,
    /// How each check stores its states
    pub storage: Storage,
}

/// The level table a forced-spill run gets: 2^14 slots, so frontier chunks of 2,048 states
pub const SPILL_SLOTS: u64 = 1 << 14;
/// The host memory a forced-spill run may fill before its runs and chunks go to files
pub const SPILL_RAM: &str = "1M";

/// The host is shared with timing jobs that wait for a quiet box
pub const MAX_SWEEP_THREADS: u64 = 16;

/// The header of `sweep-check.tsv`
pub const CHECK_HEADER: &str = "cfg\tengine\texpected\tgot\tverdict";

/// Which of a cfg's checks a run had
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scope {
    /// Every check the cfg asks for
    Full,
    /// Its `PROPERTIES` were skipped, so the run cannot reproduce a temporal verdict
    SafetyOnly,
}

/// What a row says about one model
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RowVerdict {
    /// It agrees with TLC
    Pass {
        /// Whether TLC's record pins counts or a name, not only the kind of outcome
        exact: bool,
        scope: Scope,
    },
    /// It agrees with the sound verdict where TLC's is known to be wrong, which never counts
    /// as agreeing with TLC
    Sound { tlc: String },
    /// A safety-only run passed a model whose verdict turns on a temporal property
    SafetyOnly { sound: Option<String>, tlc: String },
    /// It gave a wrong answer, or no report an answer can be read from
    Fail(Option<TlcBug>),
    /// The engine stopped without an answer
    NoAnswer,
    /// It ran past the limit
    Timeout,
    /// TLC never finished this model
    NoOracle,
}

impl RowVerdict {
    /// Whether the answer agrees with TLC
    pub fn passed(&self) -> bool {
        matches!(self, Self::Pass { .. })
    }

    /// Whether the engine is wrong or broken on this model
    pub fn failed(&self) -> bool {
        matches!(self, Self::Fail(_))
    }
}

impl fmt::Display for RowVerdict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Pass { exact, scope } => {
                f.write_str("PASS")?;
                if !exact {
                    f.write_str(" (outcome only)")?;
                }
                match scope {
                    Scope::Full => Ok(()),
                    Scope::SafetyOnly => f.write_str(" (safety only)"),
                }
            }
            Self::Sound { tlc } => write!(f, "SOUND (TLC: {tlc})"),
            Self::SafetyOnly { sound: None, tlc } => write!(f, "SAFETY ONLY (TLC: {tlc})"),
            Self::SafetyOnly {
                sound: Some(sound),
                tlc,
            } => write!(f, "SAFETY ONLY (sound: {sound}, TLC: {tlc})"),
            Self::Fail(None) => f.write_str("FAIL"),
            Self::Fail(Some(bug)) => write!(f, "FAIL (TLC's known-wrong answer, {bug})"),
            Self::NoAnswer => f.write_str("NO ANSWER"),
            Self::Timeout => f.write_str("TIMEOUT"),
            Self::NoOracle => f.write_str("NO ORACLE"),
        }
    }
}

/// The bits of slack generated integers get
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum IntBits {
    /// The generator's default. It is left unnamed on the command line, since an explicit
    /// `--int-bits` also lets an integer typed by `Init`'s values reopen below them
    Default,
    /// [`WIDE_INT_BITS`], as a user would ask for after an encoding overflow
    Wide,
}

/// The slack a model gets once its integers outgrow the default
const WIDE_INT_BITS: u32 = 8;

/// One row of `sweep-check.tsv`
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckRow {
    /// The cfg path as the manifest writes it
    pub cfg: String,
    /// The engine the check ran on
    pub engine: Engine,
    /// TLC's verdict, with its source
    pub expected: String,
    /// What the check answered
    pub got: String,
    pub verdict: RowVerdict,
    int_bits: IntBits,
}

impl fmt::Display for CheckRow {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}\t{}\t{}\t{}\t{}",
            self.cfg,
            self.engine.label(),
            self.expected,
            self.got.replace(['\t', '\n'], " "),
            self.verdict
        )?;
        match self.int_bits {
            IntBits::Default => Ok(()),
            IntBits::Wide => write!(f, " (--int-bits {WIDE_INT_BITS})"),
        }
    }
}

/// A sweep answer: a verdict and, where a sound correction records them, the counts the run
/// must also report
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SweepAnswer {
    /// The verdict
    pub outcome: Outcome,
    /// The counts the report must close with, when this answer pins them
    pub counts: Option<Counts>,
}

impl Agrees<Checked> for SweepAnswer {
    fn agrees(&self, got: &Checked) -> bool {
        self.outcome.given_by(&got.answer) && self.counts.is_none_or(|c| got.counts == Some(c))
    }
}

impl Agrees<SweepAnswer> for SweepAnswer {
    fn agrees(&self, other: &SweepAnswer) -> bool {
        self.outcome.agrees(&other.outcome)
            && (self.counts.is_none() || other.counts.is_none() || self.counts == other.counts)
    }
}

/// The expected result of a manifest model whose TLC verdict is `oracle`. A model with a
/// `soundResult` must be a documented TLC soundness bug, whose sound verdict passes and whose
/// TLC verdict always fails; every other model with a TLC verdict must match it
pub fn expected(oracle: &Oracle, m: &ManifestModel) -> Result<Expected<SweepAnswer>> {
    let tlc = SweepAnswer {
        outcome: oracle.outcome.clone(),
        counts: None,
    };
    let documented = documented_bug(BugSource::RegressManifest, &m.cfg_path);
    let Some(s) = &m.sound else {
        if let Some(bug) = documented {
            bail!(
                "{}: a documented TLC soundness bug ({bug}) needs the manifest's soundResult",
                m.cfg_path
            );
        }
        return Ok(if oracle.outcome.comparable() {
            Expected::MatchTlc(tlc)
        } else {
            Expected::Unjudged
        });
    };
    let Some(bug) = documented else {
        bail!(
            "{}: the manifest's soundResult {s:?} is no TLC soundness bug docs/tlc-compatibility.md documents",
            m.cfg_path
        );
    };
    let want = Outcome::from_result(s, m.counts);
    if let Outcome::Other(_) = want {
        bail!(
            "{}: the manifest's soundResult {s:?} is not a verdict",
            m.cfg_path
        );
    }
    // the counts are TLC's whatever the verdict, so the sound answer must report them all
    let Some(c) = m.counts else {
        bail!(
            "{}: a soundResult needs the manifest's distinctStates, totalStates and stateDepth",
            m.cfg_path
        );
    };
    if !oracle.outcome.comparable() {
        bail!(
            "{}: a soundResult needs TLC's known-wrong verdict to reject",
            m.cfg_path
        );
    }
    let sound = SweepAnswer {
        outcome: want,
        counts: Some(c),
    };
    let correction =
        SoundCorrection::new(bug, sound, tlc).map_err(|e| eyre!("{}: {e}", m.cfg_path))?;
    Ok(Expected::SoundCorrection(correction))
}

/// The verdict on a run that answered, judged against `expected`, whose TLC verdict is `tlc`
pub fn judge(
    expected: &Expected<SweepAnswer>,
    tlc: &Outcome,
    got: Checked,
    scope: Scope,
) -> RowVerdict {
    let sound = match expected {
        Expected::SoundCorrection(c) => Some(&c.expected_sound().outcome),
        Expected::MatchTlc(_)
        | Expected::NarrowRefusal(_)
        | Expected::RecordedDeviation { .. }
        | Expected::Unjudged => None,
    };
    let temporal = tlc.is_property_failure() || sound.is_some_and(Outcome::is_property_failure);
    if scope == Scope::SafetyOnly && temporal {
        return match got.answer {
            Answer::Success(_) => RowVerdict::SafetyOnly {
                sound: sound.map(Outcome::result_text),
                tlc: tlc.result_text(),
            },
            Answer::Invariant(_)
            | Answer::Property(..)
            | Answer::Deadlock
            | Answer::Evaluation(_)
            | Answer::Stopped { .. } => RowVerdict::Fail(None),
        };
    }
    match expected.judge(&Observed::Answer(got)) {
        Judgment::Verified(Basis::TlcParity) => RowVerdict::Pass {
            exact: tlc.is_exact(),
            scope,
        },
        Judgment::Verified(Basis::SoundCorrection(_)) => RowVerdict::Sound {
            tlc: tlc.described(),
        },
        Judgment::Failed(Failure::KnownWrongTlc(bug)) => RowVerdict::Fail(Some(bug)),
        Judgment::Failed(
            Failure::DisagreesWithTlc
            | Failure::WrongAnswer(_)
            | Failure::ChangedDeviation
            | Failure::LostAnswer
            | Failure::Unresolved,
        )
        | Judgment::Deviation
        | Judgment::Refused
        | Judgment::Unanswered => RowVerdict::Fail(None),
        Judgment::Unjudged => RowVerdict::NoOracle,
    }
}

/// Whether an engine may stop this way on a model TLC answers. Any other stop blames the
/// model or the command line, which TLC accepts
fn is_refusal(tag: StopTag) -> bool {
    match tag {
        StopTag::Declined
        | StopTag::Reason(
            StopDisposition::Unsupported
            | StopDisposition::Unsettled
            | StopDisposition::InitEncoding,
        )
        | StopTag::Kind(
            StopKind::Generation
            | StopKind::Capacity
            | StopKind::RecountLimit
            | StopKind::EncodingOverflow,
        ) => true,
        StopTag::Reason(StopDisposition::Fault)
        | StopTag::Kind(
            StopKind::Usage
            | StopKind::Spec
            | StopKind::Config
            | StopKind::InvariantLevel
            | StopKind::Tautology
            | StopKind::Build
            | StopKind::GpuUnavailable
            | StopKind::Runner,
        ) => false,
    }
}

struct Sweep<'a> {
    root: &'a Path,
    catalog: &'a Catalog,
    opts: &'a SweepOpts,
    work: PathBuf,
}

/// How one check ended
enum Ended {
    Checked(Checked),
    /// The binary crashed, or printed no report an answer can be read from
    Broken(String),
    TimedOut,
}

impl Sweep<'_> {
    fn oracle(&self, m: &ManifestModel) -> Result<Oracle> {
        Oracle::find(self.root, &m.cfg_path, m.result.as_deref(), m.counts)
    }

    /// Runs `warpspec check` as a user would, from the spec's directory
    fn run(&self, m: &ManifestModel, scope: Scope, int_bits: IntBits) -> Result<Ended> {
        let opts = self.opts;
        let dir = m
            .spec
            .parent()
            .ok_or_else(|| eyre!("{}: spec has no directory", m.cfg_path))?;
        let spec = m
            .spec
            .file_name()
            .ok_or_else(|| eyre!("{}: spec has no name", m.cfg_path))?;
        let mut cmd = check_command(&opts.warpspec);
        cmd.arg(spec)
            .arg(&m.cfg)
            .args(["--cpu", "--cpu-backend", opts.engine.label(), "--json"])
            .arg("--threads")
            .arg(opts.threads.to_string())
            .arg("--cache-dir")
            .arg(self.work.join("cache"))
            .current_dir(dir);
        match scope {
            Scope::Full => {}
            Scope::SafetyOnly => {
                cmd.arg("--skip-liveness");
            }
        }
        match int_bits {
            IntBits::Default => {}
            IntBits::Wide => {
                cmd.arg("--int-bits").arg(WIDE_INT_BITS.to_string());
            }
        }
        match &opts.storage {
            Storage::Default => {}
            Storage::AutoRam(bytes) => {
                cmd.args(["--auto-ram", bytes]);
            }
            Storage::Spill(buckets) => {
                let spill = self.work.join("spill").join(util::slug(&m.cfg_path));
                fs::create_dir_all(&spill)?;
                cmd.arg("--compact")
                    .arg(buckets.to_string())
                    .arg("--slots")
                    .arg(SPILL_SLOTS.to_string())
                    .arg("--spill")
                    .arg(spill)
                    .args(["--spill-ram", SPILL_RAM]);
            }
        }
        let out = match capture(&mut cmd, Some(opts.timeout))? {
            Waited::Done(out) => out,
            Waited::TimedOut => return Ok(Ended::TimedOut),
        };
        let checked = Checked::of(&out).and_then(|c| {
            c.answered_by(opts.engine)?;
            Ok(c)
        });
        Ok(match checked {
            Ok(c) => Ended::Checked(c),
            Err(e) => Ended::Broken(e.to_string()),
        })
    }

    /// The row for one model. Where the engine cannot check the cfg's `PROPERTIES`, the model
    /// runs again without them
    fn check(&self, cfg: &str) -> Result<CheckRow> {
        let m = self.catalog.get(cfg)?;
        let oracle = self.oracle(m)?;
        let want = expected(&oracle, m)?;
        let row = |got: String, verdict: RowVerdict, int_bits: IntBits| CheckRow {
            cfg: cfg.to_string(),
            engine: self.opts.engine,
            expected: oracle.described(),
            got,
            verdict,
            int_bits,
        };
        if want == Expected::Unjudged {
            return Ok(row(
                "not run".into(),
                RowVerdict::NoOracle,
                IntBits::Default,
            ));
        }
        let scopes: &[Scope] = match self.opts.storage {
            Storage::Default | Storage::AutoRam(_) => &[Scope::Full, Scope::SafetyOnly],
            Storage::Spill(_) => &[Scope::SafetyOnly],
        };
        let mut int_bits = IntBits::Default;
        let mut stopped = String::new();
        for &scope in scopes {
            let mut ended = self.run(m, scope, int_bits)?;
            // an integer that outgrows the default slack stops the run, which a user would
            // repeat with more
            if let Ended::Checked(Checked {
                answer:
                    Answer::Stopped {
                        tag: StopTag::Kind(StopKind::EncodingOverflow),
                        ..
                    },
                ..
            }) = &ended
            {
                int_bits = IntBits::Wide;
                ended = self.run(m, scope, int_bits)?;
            }
            match ended {
                Ended::TimedOut => {
                    let got = format!("over {} s", self.opts.timeout.as_secs());
                    return Ok(row(got, RowVerdict::Timeout, int_bits));
                }
                Ended::Broken(why) => {
                    let got = format!("broken: {}", first_chars(&why, 200));
                    return Ok(row(got, RowVerdict::Fail(None), int_bits));
                }
                Ended::Checked(checked) => {
                    let got = checked.answer.to_string();
                    if let Answer::Stopped { tag, .. } = checked.answer {
                        if !is_refusal(tag) {
                            return Ok(row(got, RowVerdict::Fail(None), int_bits));
                        }
                        stopped = got;
                        continue;
                    }
                    let verdict = judge(&want, &oracle.outcome, checked, scope);
                    return Ok(row(got, verdict, int_bits));
                }
            }
        }
        Ok(row(stopped, RowVerdict::NoAnswer, int_bits))
    }
}

/// The cfgs a sweep checks by default: the generated rows of `sweep.tsv`, then the fixtures
/// with a model. `check-sweep` checks the fixtures whose cfg TLC rejects
pub fn default_cfgs(root: &Path, catalog: &Catalog) -> Result<Vec<String>> {
    let rows = util::read_tsv(&root.join("results/gen/sweep.tsv"))?;
    let mut cfgs: Vec<String> = rows
        .iter()
        .filter(|r| r.get(1).is_some_and(|o| o == "ok"))
        .map(|r| r[0].clone())
        .collect();
    for cfg in &catalog.fixtures {
        let result = catalog.get(cfg)?.result.as_deref();
        if result != Some("config error") {
            cfgs.push(cfg.clone());
        }
    }
    Ok(cfgs)
}

/// Runs the sweep, writes the TSV and returns its rows
pub fn sweep_check(root: &Path, opts: &SweepOpts) -> Result<Vec<CheckRow>> {
    if opts.jobs == 0 || opts.threads == 0 {
        bail!("SWEEP_JOBS and SWEEP_THREADS must be at least 1");
    }
    if u64::from(opts.threads) * opts.jobs as u64 > MAX_SWEEP_THREADS {
        bail!(
            "SWEEP_THREADS={} x SWEEP_JOBS={}: sweeps run on at most {MAX_SWEEP_THREADS} threads",
            opts.threads,
            opts.jobs
        );
    }

    let catalog = Catalog::load(root)?;
    let cfgs = match &opts.cfgs {
        Some(c) => c.clone(),
        None => default_cfgs(root, &catalog)?,
    };
    let unknown: Vec<&str> = cfgs
        .iter()
        .filter(|c| !catalog.models.contains_key(*c))
        .map(String::as_str)
        .collect();
    if !unknown.is_empty() {
        bail!("in no manifest: {}", unknown.join(", "));
    }

    let sweep = Sweep {
        root,
        catalog: &catalog,
        opts,
        work: root.join("model/sweep"),
    };
    fs::create_dir_all(&sweep.work)?;
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(opts.jobs)
        .build()?;
    let rows: Vec<CheckRow> = pool.install(|| {
        cfgs.par_iter()
            .map(|cfg| {
                let row = sweep.check(cfg)?;
                say(&row.to_string());
                Ok(row)
            })
            .collect::<Result<_>>()
    })?;

    let mut lines = vec![CHECK_HEADER.to_string()];
    lines.extend(rows.iter().map(CheckRow::to_string));
    util::write_lines(&opts.tsv, &lines)?;

    let (fixtures, corpus): (Vec<&CheckRow>, Vec<&CheckRow>) =
        rows.iter().partition(|r| catalog.fixtures.contains(&r.cfg));
    for (what, rows) in [("corpus models", corpus), ("regression fixtures", fixtures)] {
        if rows.is_empty() {
            continue;
        }
        let mut tally: BTreeMap<&str, usize> = BTreeMap::new();
        for row in &rows {
            *tally.entry(tally_name(&row.verdict)).or_default() += 1;
        }
        let tally: Vec<String> = tally.iter().map(|(k, n)| format!("{n} {k}")).collect();
        say(&format!("{} {what}: {}", rows.len(), tally.join(", ")));
    }
    Ok(rows)
}

fn tally_name(verdict: &RowVerdict) -> &'static str {
    match verdict {
        RowVerdict::Pass { .. } => "agree with TLC",
        RowVerdict::Sound { .. } => "give the sound answer where TLC's is wrong",
        RowVerdict::SafetyOnly { .. } => "checked safety only",
        RowVerdict::Fail(_) => "FAIL",
        RowVerdict::NoAnswer => "have no answer",
        RowVerdict::Timeout => "timed out",
        RowVerdict::NoOracle => "have no oracle",
    }
}

#[cfg(test)]
mod tests {
    use std::path::Path;

    use warpspec_abi::StopKind;
    use warpspec_abi::wire::{StopDisposition, StopTag};

    use super::{
        Answer, Checked, Engine, Oracle, Outcome, RowVerdict, Scope, expected, is_refusal, judge,
    };
    use crate::util::{Counts, ManifestModel, load_manifest};
    use crate::verify::checked::PropertyClass;
    use crate::verify::expected::{BugSource, DOCUMENTED_TLC_BUGS, Expected};

    fn regress(root: &Path) -> Vec<ManifestModel> {
        load_manifest(root, &root.join("specs/regress/manifest.json")).unwrap()
    }

    fn counts(distinct: u64, generated: u64, depth: u64) -> Counts {
        Counts {
            distinct,
            generated,
            depth,
        }
    }

    fn got(answer: Answer, counts: Option<Counts>) -> Checked {
        Checked {
            answer,
            exit: 0,
            counts,
            engine: Some(Engine::Jit),
        }
    }

    fn live(prop: &str) -> Answer {
        Answer::Property(PropertyClass::Temporal, prop.into())
    }

    #[test]
    fn a_safety_run_is_told_apart_from_a_missed_liveness_failure() {
        let tlc = Outcome::LivenessFailure(None);
        let want = Expected::MatchTlc(super::SweepAnswer {
            outcome: tlc.clone(),
            counts: None,
        });
        let c = counts(2, 3, 2);
        for (scope, verdict) in [
            (Scope::SafetyOnly, "SAFETY ONLY (TLC: liveness failure)"),
            (Scope::Full, "FAIL"),
        ] {
            let pass = got(Answer::Success(c), Some(c));
            assert_eq!(judge(&want, &tlc, pass, scope).to_string(), verdict);
        }
    }

    #[test]
    fn only_an_engines_own_refusals_excuse_a_missing_answer() {
        for tag in [
            StopTag::Declined,
            StopTag::Reason(StopDisposition::Unsettled),
            StopTag::Kind(StopKind::Capacity),
        ] {
            assert!(is_refusal(tag), "{tag:?}");
        }
        for tag in [
            StopTag::Reason(StopDisposition::Fault),
            StopTag::Kind(StopKind::Build),
            StopTag::Kind(StopKind::Spec),
            StopTag::Kind(StopKind::Runner),
        ] {
            assert!(!is_refusal(tag), "{tag:?}");
        }
    }

    /// Each regression fixture whose TLC verdict is a documented soundness bug: TLC's verdict
    /// fails, the sound verdict with TLC's counts passes, and another wrong verdict fails
    #[test]
    fn tlcs_known_wrong_verdicts_fail_the_sweep() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let fixtures = regress(root);
        let mut corrected = Vec::new();
        for m in &fixtures {
            let cfg = &m.cfg_path;
            // a fixture whose result is no TLC verdict (a cfg error) is never swept
            let Ok(oracle) = Oracle::find(root, cfg, m.result.as_deref(), m.counts) else {
                assert!(m.sound.is_none(), "{cfg}");
                continue;
            };
            let want = expected(&oracle, m).unwrap();
            if let Expected::SoundCorrection(_) = want {
                corrected.push(cfg.clone());
            }
        }
        let documented: Vec<String> = DOCUMENTED_TLC_BUGS
            .iter()
            .filter(|(_, s, _)| *s == BugSource::RegressManifest)
            .map(|(m, _, _)| m.to_string())
            .collect();
        corrected.sort();
        assert_eq!(corrected, documented);

        // (cfg, TLC's wrong answer, the sound answer, another wrong answer)
        let cases = [
            (
                "specs/regress/SymEdges.cfg",
                Answer::Success(counts(2, 5, 2)),
                live("Prop"),
                Answer::Invariant("Inv".into()),
            ),
            (
                "specs/regress/SymFairExit.cfg",
                live("Prop"),
                Answer::Success(counts(4, 8, 3)),
                Answer::Success(counts(5, 8, 3)),
            ),
            (
                "specs/regress/SymMutexSFStarve.cfg",
                live("Starve"),
                Answer::Success(counts(21, 55, 11)),
                Answer::Deadlock,
            ),
        ];
        for (cfg, tlc, sound, other) in cases {
            let m = fixtures.iter().find(|m| m.cfg_path == cfg).unwrap();
            let oracle = Oracle::find(root, cfg, m.result.as_deref(), m.counts).unwrap();
            let want = expected(&oracle, m).unwrap();
            let verdict = |answer: &Answer, c: Option<Counts>| {
                let run = got(answer.clone(), c);
                judge(&want, &oracle.outcome, run, Scope::Full)
            };
            let c = m.counts;
            assert!(
                matches!(verdict(&tlc, c), RowVerdict::Fail(Some(_))),
                "{cfg}"
            );
            assert!(
                matches!(verdict(&sound, c), RowVerdict::Sound { .. }),
                "{cfg}"
            );
            assert_eq!(verdict(&other, c), RowVerdict::Fail(None), "{cfg}");
            // the sound verdict must come with TLC's counts
            let drifted = c.map(|c| counts(c.distinct + 1, c.generated, c.depth));
            assert_eq!(verdict(&sound, drifted), RowVerdict::Fail(None), "{cfg}");
        }
    }

    #[test]
    fn an_undocumented_sound_result_is_rejected() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let edges = regress(root)
            .into_iter()
            .find(|m| m.cfg_path == "specs/regress/SymEdges.cfg")
            .unwrap();
        let mut m = edges.clone();
        let oracle = Oracle::find(root, &m.cfg_path, m.result.as_deref(), m.counts).unwrap();
        m.cfg_path = "specs/regress/Elsewhere.cfg".into();
        let err = expected(&oracle, &m).unwrap_err().to_string();
        assert!(err.contains("no TLC soundness bug"), "{err}");
        let mut m = edges;
        m.sound = None;
        let err = expected(&oracle, &m).unwrap_err().to_string();
        assert!(err.contains("needs the manifest's soundResult"), "{err}");
    }
}
