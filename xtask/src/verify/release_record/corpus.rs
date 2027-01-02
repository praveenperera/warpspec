//! Capture all CPU comparisons before tagging and project only verified runs
//! into the unchanged release record

use super::*;
use std::io::Write;

#[path = "corpus_parts.rs"]
mod parts;

pub(super) use parts::Step;

pub(super) const THREADS: NonZeroU32 = NonZeroU32::MIN;
pub(super) const TIMEOUT: Duration = Duration::from_secs(120);
/// The memory of a run and everything it starts. v0.4.0 uses more than 8 GiB on some models, and
/// a free GitHub runner has 16
pub(super) const MEMORY_MIB: NonZeroU64 = NonZeroU64::new(9 << 10).expect("not zero");
/// The corpus compares CPU answers, so no run may find an NVIDIA GPU
pub(super) const HIDDEN_GPU: [(&str, &str); 1] = [("CUDA_VISIBLE_DEVICES", "")];

json_objects!(
    Evidence,
    Inputs,
    Execution,
    Toolchain,
    Checks,
    ConfigChecks,
    Comparison,
    Joined,
    PartSource,
    Settings
);

#[derive(Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Evidence {
    inputs: Inputs,
    /// The machine that compared the runs, which also made them unless `joined` says otherwise
    execution: Execution,
    checks: Checks,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    joined: Option<Joined>,
}

/// Where the runs of a comparison in parts came from
#[derive(Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Joined {
    parts: Vec<PartSource>,
    /// The timeouts tried again alone while joining
    retried: Vec<String>,
}

#[derive(Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct PartSource {
    name: String,
    sha256: Sha256Digest,
    hardware_sha256: Sha256Digest,
}

#[derive(PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Inputs {
    previous_commit: CommitSha,
    candidate_commit: CommitSha,
    corpus_rev: CommitSha,
    // the config alone is not enough: it can be paired with a different spec
    #[serde(deserialize_with = "unique_map")]
    models: BTreeMap<String, String>,
}

#[derive(PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Execution {
    profile: Profile,
    settings: Settings,
    platform: Platform,
    arch: Label,
    hardware_sha256: Sha256Digest,
    toolchain: Toolchain,
}

/// Everything besides the binary, the model and the machine that could change a run
#[derive(PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Settings {
    threads: NonZeroU32,
    timeout_secs: NonZeroU64,
    memory_mib: NonZeroU64,
    cache: Cache,
    environment: BTreeMap<String, String>,
    arguments: BTreeMap<CorpusConfig, Vec<String>>,
}

/// The cache the runs of one model on one release share, empty before the first of them
#[derive(PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
enum Cache {
    /// On purpose, `cpu_jit` loads the code `jit` compiled just before, so that the corpus also
    /// checks loading it. The other two configurations pass `--no-cache`
    PerModelSoCpuJitLoadsTheCodeOfJit,
}

impl Cache {
    fn dir(base: &Path, side: Side, cfg: &str) -> PathBuf {
        base.join(side.label()).join(cfg.replace('/', "_"))
    }
}

impl Settings {
    fn current() -> Result<Self> {
        Ok(Self {
            threads: THREADS,
            timeout_secs: TIMEOUT.as_secs().try_into()?,
            memory_mib: MEMORY_MIB,
            cache: Cache::PerModelSoCpuJitLoadsTheCodeOfJit,
            environment: HIDDEN_GPU
                .map(|(name, value)| (name.to_owned(), value.to_owned()))
                .into(),
            arguments: CorpusConfig::ALL
                .map(|config| {
                    let args = config.args().iter().map(|&arg| arg.to_owned());
                    (config, args.collect())
                })
                .into(),
        })
    }
}

/// What cargo compiles both releases with, besides their own sources
#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Toolchain {
    rustc: String,
    // an empty value overrides the flags in cargo's configuration, so it is not a missing one
    rustflags: Option<String>,
    cargo_encoded_rustflags: Option<String>,
}

#[derive(PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Profile {
    Release,
}

#[derive(Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Checks {
    default: ConfigChecks,
    jit: ConfigChecks,
    cpu: ConfigChecks,
    cpu_jit: ConfigChecks,
}

/// One configuration's requested backend and every model's runs under it
#[derive(Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct ConfigChecks {
    requested: Requested,
    #[serde(deserialize_with = "unique_map")]
    rows: BTreeMap<String, Comparison>,
}

#[derive(Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Comparison {
    baseline: Run,
    candidate: Run,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    tlc_prints: Option<TlcPrints>,
}

impl Comparison {
    fn run(&self, side: Side) -> &Run {
        match side {
            Side::Baseline => &self.baseline,
            Side::Candidate => &self.candidate,
        }
    }
}

impl Checks {
    /// Names every run a limit ended, which is no answer and is never compared as one
    fn report_limits(&self) {
        for (config, checks) in [
            (CorpusConfig::Default, &self.default),
            (CorpusConfig::Jit, &self.jit),
            (CorpusConfig::Cpu, &self.cpu),
            (CorpusConfig::CpuJit, &self.cpu_jit),
        ] {
            for side in Side::BOTH {
                for limit in [Limit::Time, Limit::Memory] {
                    let names: Vec<_> = checks
                        .rows
                        .iter()
                        .filter(|(_, row)| row.run(side).limit() == Some(limit))
                        .map(|(cfg, _)| cfg.as_str())
                        .collect();
                    if !names.is_empty() {
                        eprintln!(
                            "note: {} {} {} runs reached the {limit} limit and gave no answer: {}",
                            names.len(),
                            config.label(),
                            side.label(),
                            names.join(", ")
                        );
                    }
                }
            }
        }
    }

    fn take(&mut self, config: CorpusConfig) -> ConfigChecks {
        let slot = match config {
            CorpusConfig::Default => &mut self.default,
            CorpusConfig::Jit => &mut self.jit,
            CorpusConfig::Cpu => &mut self.cpu,
            CorpusConfig::CpuJit => &mut self.cpu_jit,
        };
        std::mem::replace(
            slot,
            ConfigChecks {
                requested: config.requested(),
                rows: BTreeMap::new(),
            },
        )
    }
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "result", rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Run {
    Timeout,
    Memory,
    Stopped {
        #[serde(default, skip_serializing_if = "Option::is_none")]
        legacy: Option<LegacyReport>,
        stop: SuiteStop,
        backend: Option<Backend>,
        exit_code: i32,
    },
    Answer {
        answer: Answer,
    },
}

/// How a process ended, before anything reads its report
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "end", rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum RawRun {
    Timeout,
    Memory,
    Report { exit_code: i32, report: String },
}

impl Run {
    fn limit(&self) -> Option<Limit> {
        match self {
            Self::Timeout => Some(Limit::Time),
            Self::Memory => Some(Limit::Memory),
            Self::Stopped { .. } | Self::Answer { .. } => None,
        }
    }

    pub(super) fn outcome(&self) -> Outcome {
        match self {
            Self::Timeout => Outcome::Timeout,
            Self::Memory => Outcome::Memory,
            Self::Stopped {
                legacy,
                backend,
                stop,
                exit_code,
            } => Outcome::Stopped {
                legacy: legacy.clone(),
                backend: *backend,
                stop: *stop,
                exit_code: *exit_code,
            },
            Self::Answer { answer } => Outcome::Answer(answer.clone()),
        }
    }
}

#[derive(Debug)]
enum Mismatch {
    Previous,
    Candidate,
    Revision,
    Inventory,
    Execution,
    Toolchain,
    NoToolchain,
    Invalid(String),
    Checksum,
}

impl Mismatch {
    fn reason(&self) -> &str {
        match self {
            Self::Previous => "previous_commit differs from the previous release",
            Self::Candidate => "candidate_commit differs from HEAD",
            Self::Revision => "corpus_rev differs from the pinned Examples checkout",
            Self::Inventory => "spec/config inventory differs from the candidate",
            Self::Execution => {
                "build profile, arguments, threads, limits, cache, platform or hardware differs"
            }
            Self::Toolchain => "rustc, RUSTFLAGS or CARGO_ENCODED_RUSTFLAGS differs",
            Self::NoToolchain => {
                "the capture does not record its toolchain, so capture the corpus again"
            }
            Self::Invalid(detail) => detail,
            Self::Checksum => "no matching capture checksum in this Git repository",
        }
    }
}

impl fmt::Display for Mismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "invalid corpus evidence: {}", self.reason())
    }
}

impl std::error::Error for Mismatch {}

impl Inputs {
    /// The checkout's inputs, refused unless they are the ones this tool was built to compare
    fn pinned(root: &Path, head: &CommitSha) -> Result<Self> {
        let tsv = fs::read_to_string(root.join("results/examples-models.tsv"))?;
        let inputs = Self {
            previous_commit: previous_commit(root, head)?,
            candidate_commit: head.clone(),
            corpus_rev: corpus_revision(root)?,
            models: models(&tsv)?,
        };
        ensure!(
            inputs.corpus_rev.as_str() == EXAMPLES.trim(),
            Mismatch::Revision
        );
        ensure!(inputs.models == models(MODELS)?, Mismatch::Inventory);
        Ok(inputs)
    }

    /// Builds both releases, then compares them one run at a time
    fn compare_here(&self, root: &Path, work: &Path) -> Result<Checks> {
        let old = isolated(root, &self.previous_commit, &work.join("previous"))?;
        let new = isolated(root, &self.candidate_commit, &work.join("candidate"))?;
        let (examples, cache) = (root.join("corpus/examples"), work.join("cache"));
        self.compare(root, work, |config, spec, cfg| {
            let run = |side, bin: &Path| {
                let cache = Cache::dir(&cache, side, cfg);
                run_check(
                    bin,
                    &examples.join(spec),
                    &examples.join(cfg),
                    config,
                    &cache,
                )
            };
            (run(Side::Baseline, &old), run(Side::Candidate, &new))
        })
    }

    /// Takes the baseline's and the candidate's run of every model under every configuration
    /// from `run`. Fails only once it has read them all, naming each run that gave no usable
    /// report and each regression among the rest
    fn compare(
        &self,
        root: &Path,
        work: &Path,
        mut run: impl FnMut(CorpusConfig, &str, &str) -> (Result<RawRun>, Result<RawRun>),
    ) -> Result<Checks> {
        let examples = root.join("corpus/examples");
        let witnesses = Witnesses::new(root, work.join("witnesses"))?;
        let mut configs = BTreeMap::new();
        let mut failures = Vec::new();
        for config in CorpusConfig::ALL {
            let mut rows = BTreeMap::new();
            for (cfg, spec) in &self.models {
                let (spec_path, cfg_path) = (examples.join(spec), examples.join(cfg));
                let mut read = |side: Side, raw: Result<RawRun>| {
                    raw.and_then(|raw| {
                        read_run(side, &raw, |report| {
                            witnesses.check(&spec_path, &cfg_path, report)
                        })
                    })
                    .map_err(|e| {
                        let (label, side) = (config.label(), side.label());
                        failures.push(format!("{label} {side} run of {cfg}: {e:#}"));
                    })
                    .ok()
                };
                let (baseline, candidate) = run(config, spec, cfg);
                let baseline = read(Side::Baseline, baseline);
                let candidate = read(Side::Candidate, candidate);
                if let (Some(baseline), Some(candidate)) = (baseline, candidate) {
                    let tlc_prints = witnesses.differing_prints(
                        &spec_path,
                        &cfg_path,
                        &baseline.outcome(),
                        &candidate.outcome(),
                    );
                    rows.insert(
                        cfg.clone(),
                        Comparison {
                            baseline,
                            candidate,
                            tlc_prints,
                        },
                    );
                }
            }
            configs.insert(
                config,
                ConfigChecks {
                    requested: config.requested(),
                    rows,
                },
            );
        }
        let mut take = |c: CorpusConfig| configs.remove(&c).expect("every configuration ran");
        let checks = Checks {
            default: take(CorpusConfig::Default),
            jit: take(CorpusConfig::Jit),
            cpu: take(CorpusConfig::Cpu),
            cpu_jit: take(CorpusConfig::CpuJit),
        };
        checks.report_limits();
        // the same check as before the run, untracked files included
        ensure!(
            corpus_revision(root)? == self.corpus_rev,
            "Examples changed during run"
        );
        if !failures.is_empty() {
            self.summary(checks)
                .regressions(&mut |detail| failures.push(detail))?;
            return Err(Mismatch::Invalid(failures.join("; ")).into());
        }
        Ok(checks)
    }

    fn summary(&self, mut checks: Checks) -> Corpus {
        Corpus::from_configs(
            self.corpus_rev.clone(),
            self.previous_commit.clone(),
            |config| {
                let ConfigChecks { requested, rows } = checks.take(config);
                CorpusRuns {
                    requested,
                    rows: rows
                        .into_iter()
                        .map(|(cfg, row)| {
                            (
                                cfg,
                                Pair {
                                    baseline: row.baseline.outcome(),
                                    candidate: row.candidate.outcome(),
                                    tlc_prints: row.tlc_prints,
                                },
                            )
                        })
                        .collect(),
                }
            },
        )
    }
}

/// Separates this fingerprint from any other hash of the same machine identifier
const HARDWARE_KEY: &[u8] = b"warpspec release corpus hardware v1\0";

impl Toolchain {
    fn current(root: &Path) -> Result<Self> {
        let flags = |name| match env::var(name) {
            Ok(value) => Ok(Some(value)),
            Err(env::VarError::NotPresent) => Ok(None),
            Err(e) => Err(e).wrap_err(name),
        };
        // the build drops the same overrides, so this is the compiler it runs
        let mut rustc = Command::new("rustc");
        util::scrub_toolchain_env(&mut rustc);
        Ok(Self {
            rustc: output(rustc.current_dir(root).arg("-vV"))?,
            rustflags: flags("RUSTFLAGS")?,
            cargo_encoded_rustflags: flags("CARGO_ENCODED_RUSTFLAGS")?,
        })
    }
}

fn arch() -> Result<Label> {
    env::consts::ARCH.parse().map_err(Report::msg)
}

/// This machine, as a fingerprint that never exports its identifier
fn hardware(platform: Platform) -> Result<Sha256Digest> {
    let machine = match platform {
        Platform::Linux => fs::read_to_string("/etc/machine-id")?,
        Platform::Macos => {
            output(Command::new("ioreg").args(["-rd1", "-c", "IOPlatformExpertDevice"]))?
                .lines()
                .find_map(|line| {
                    line.split_once("\"IOPlatformUUID\" = ")
                        .map(|(_, id)| id.to_owned())
                })
                .ok_or_else(|| eyre!("missing Mac hardware UUID"))?
        }
    };
    ensure!(!machine.trim().is_empty(), "empty machine identity");
    let mut hardware = Sha256::new();
    hardware.update(HARDWARE_KEY);
    hardware.update(machine.trim());
    if platform == Platform::Linux {
        // a Linux installation can move between CPUs without changing its machine ID
        let cpu = fs::read_to_string("/proc/cpuinfo")?;
        for line in cpu
            .lines()
            .filter(|line| line.starts_with("model name") || line.starts_with("CPU part"))
        {
            hardware.update(line);
        }
    }
    Ok(Sha256Digest::from_hasher(hardware))
}

impl Execution {
    fn current(root: &Path) -> Result<Self> {
        let platform = platform()?;
        Ok(Self {
            profile: Profile::Release,
            settings: Settings::current()?,
            platform,
            arch: arch()?,
            hardware_sha256: hardware(platform)?,
            toolchain: Toolchain::current(root)?,
        })
    }
}

impl Evidence {
    /// Runs the comparison on a checkout that matches the pinned Examples revision and models
    fn gather(root: &Path, head: &CommitSha, work: &Path) -> Result<Self> {
        let inputs = Inputs::pinned(root, head)?;
        let execution = Execution::current(root)?;
        let checks = inputs.compare_here(root, work)?;
        Ok(Self {
            inputs,
            execution,
            checks,
            joined: None,
        })
    }

    fn parse(bytes: &[u8]) -> Result<Self> {
        #[derive(Deserialize)]
        struct Capture {
            execution: Recorded,
        }
        #[derive(Deserialize)]
        struct Recorded {
            toolchain: Option<de::IgnoredAny>,
        }
        serde_json::from_slice(bytes).map_err(|e| {
            // a capture from before the toolchain was recorded is well formed, only too old
            match serde_json::from_slice::<Capture>(bytes) {
                Ok(old) if old.execution.toolchain.is_none() => Mismatch::NoToolchain.into(),
                Ok(_) | Err(_) => e.into(),
            }
        })
    }

    fn verify(self, expected: &Inputs, execution: &Execution) -> Result<Corpus> {
        ensure!(
            self.inputs.candidate_commit == expected.candidate_commit,
            Mismatch::Candidate
        );
        ensure!(
            self.inputs.previous_commit == expected.previous_commit,
            Mismatch::Previous
        );
        ensure!(
            self.inputs.corpus_rev == expected.corpus_rev,
            Mismatch::Revision
        );
        ensure!(self.inputs.models == expected.models, Mismatch::Inventory);
        ensure!(
            self.execution.toolchain == execution.toolchain,
            Mismatch::Toolchain
        );
        ensure!(self.execution == *execution, Mismatch::Execution);
        let mut errors = Vec::new();
        let corpus = expected.summary(self.checks);
        corpus.check(
            &expected.previous_commit,
            &expected.candidate_commit,
            &mut |detail| errors.push(detail),
        )?;
        // every regression at once, so one rerun can fix them all
        if !errors.is_empty() {
            return Err(Mismatch::Invalid(errors.join("; ")).into());
        }
        Ok(corpus)
    }
}

// a checksum supplied by the JSON itself could be replaced along with the
// answers. Keep a local receipt for each capture, shared by Git worktrees
fn receipts(root: &Path) -> Result<PathBuf> {
    Ok(crate::util::git_common_dir(root)?.join("warpspec/corpus"))
}

fn receipt(root: &Path, bytes: &[u8]) -> Result<PathBuf> {
    Ok(receipts(root)?.join(format!("{:x}", Sha256::digest(bytes))))
}

fn keep_receipt(root: &Path, bytes: &[u8]) -> Result<()> {
    let receipt = receipt(root, bytes)?;
    fs::create_dir_all(receipt.parent().expect("receipt directory"))?;
    File::options().create(true).append(true).open(receipt)?;
    Ok(())
}

/// Saves a comparison only if `load` would accept it
fn finish(root: &Path, evidence: Evidence, path: &Path) -> Result<()> {
    let bytes = serde_json::to_vec(&evidence)?;
    evidence.verify(
        &Inputs::pinned(root, &revision(root)?)?,
        &Execution::current(root)?,
    )?;
    keep_receipt(root, &bytes)?;
    File::create_new(path)?.write_all(&bytes)?;
    Ok(())
}

pub(super) fn capture(root: &Path, head: &CommitSha, work: &Path, path: &Path) -> Result<()> {
    finish(root, Evidence::gather(root, head, work)?, path)
}

pub(super) fn load(root: &Path, head: &CommitSha, path: &Path) -> Result<Corpus> {
    let bytes =
        fs::read(path).wrap_err_with(|| format!("reading corpus evidence {}", path.display()))?;
    let evidence = Evidence::parse(&bytes)
        .wrap_err_with(|| format!("parsing corpus evidence {}", path.display()))?;
    let corpus = evidence.verify(&Inputs::pinned(root, head)?, &Execution::current(root)?)?;
    ensure!(receipt(root, &bytes)?.is_file(), Mismatch::Checksum);
    Ok(corpus)
}

pub(super) fn fresh(root: &Path, head: &CommitSha, work: &Path) -> Result<Corpus> {
    Evidence::gather(root, head, work)?
        .verify(&Inputs::pinned(root, head)?, &Execution::current(root)?)
}
