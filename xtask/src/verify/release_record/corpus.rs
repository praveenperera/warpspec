//! Capture all CPU comparisons before tagging and project only verified runs
//! into the unchanged release record

use super::*;
use std::io::Write;

pub(super) const THREADS: NonZeroU32 = NonZeroU32::MIN;
pub(super) const TIMEOUT: Duration = Duration::from_secs(120);

json_objects!(
    Evidence,
    Inputs,
    Execution,
    Toolchain,
    Checks,
    ConfigChecks,
    Comparison
);

#[derive(Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Evidence {
    inputs: Inputs,
    execution: Execution,
    checks: Checks,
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
    threads: NonZeroU32,
    timeout_secs: NonZeroU64,
    platform: Platform,
    arch: Label,
    hardware_sha256: Sha256Digest,
    toolchain: Toolchain,
}

/// What cargo compiles both releases with, besides their own sources
#[derive(PartialEq, Eq, Serialize, Deserialize)]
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

impl Checks {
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

impl Run {
    pub(super) fn outcome(&self) -> Outcome {
        match self {
            Self::Timeout => Outcome::Timeout,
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

impl fmt::Display for Mismatch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let reason = match self {
            Self::Previous => "previous_commit differs from the previous release",
            Self::Candidate => "candidate_commit differs from HEAD",
            Self::Revision => "corpus_rev differs from the pinned Examples checkout",
            Self::Inventory => "spec/config inventory differs from the candidate",
            Self::Execution => "build profile, threads, timeout, platform or hardware differs",
            Self::Toolchain => "rustc, RUSTFLAGS or CARGO_ENCODED_RUSTFLAGS differs",
            Self::NoToolchain => {
                "the capture does not record its toolchain, so capture the corpus again"
            }
            Self::Invalid(detail) => detail,
            Self::Checksum => "no matching capture checksum in this Git repository",
        };
        write!(f, "invalid corpus evidence: {reason}")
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

    /// Runs every model under every configuration on both releases. Fails only once all of them
    /// have run, naming each run that gave no usable report and each regression among the rest
    fn compare(&self, root: &Path, work: &Path) -> Result<Checks> {
        let examples = root.join("corpus/examples");
        let old = isolated(root, &self.previous_commit, &work.join("previous"))?;
        let new = isolated(root, &self.candidate_commit, &work.join("candidate"))?;
        let witnesses = Witnesses::new(root, work.join("witnesses"))?;
        let mut configs = BTreeMap::new();
        let mut failures = Vec::new();
        for config in CorpusConfig::ALL {
            let mut rows = BTreeMap::new();
            for (cfg, spec) in &self.models {
                let mut run = |side: Side, bin: &Path| {
                    check(side, bin, &examples, spec, cfg, config, &witnesses)
                        .map_err(|e| {
                            let (label, side) = (config.label(), side.label());
                            failures.push(format!("{label} {side} run of {cfg}: {e:#}"));
                        })
                        .ok()
                };
                let (baseline, candidate) = (run(Side::Baseline, &old), run(Side::Candidate, &new));
                if let (Some(baseline), Some(candidate)) = (baseline, candidate) {
                    let tlc_prints = witnesses.differing_prints(
                        &examples.join(spec),
                        &examples.join(cfg),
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

impl Execution {
    fn current(root: &Path) -> Result<Self> {
        let platform = platform()?;
        // never export a machine identifier in release inputs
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
        Ok(Self {
            profile: Profile::Release,
            threads: THREADS,
            timeout_secs: TIMEOUT.as_secs().try_into()?,
            platform,
            arch: env::consts::ARCH.parse().map_err(Report::msg)?,
            hardware_sha256: Sha256Digest::from_hasher(hardware),
            toolchain: Toolchain::current(root)?,
        })
    }
}

impl Evidence {
    /// Runs the comparison on a checkout that matches the pinned Examples revision and models
    fn gather(root: &Path, head: &CommitSha, work: &Path) -> Result<Self> {
        let inputs = Inputs::pinned(root, head)?;
        let execution = Execution::current(root)?;
        let checks = inputs.compare(root, work)?;
        Ok(Self {
            inputs,
            execution,
            checks,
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
fn receipt(root: &Path, bytes: &[u8]) -> Result<PathBuf> {
    let common = crate::util::git_common_dir(root)?;
    Ok(common
        .join("warpspec/corpus")
        .join(format!("{:x}", Sha256::digest(bytes))))
}

pub(super) fn capture(root: &Path, head: &CommitSha, work: &Path, path: &Path) -> Result<()> {
    let evidence = Evidence::gather(root, head, work)?;
    let bytes = serde_json::to_vec(&evidence)?;
    evidence.verify(
        &Inputs::pinned(root, &revision(root)?)?,
        &Execution::current(root)?,
    )?;
    let receipt = receipt(root, &bytes)?;
    fs::create_dir_all(receipt.parent().expect("receipt directory"))?;
    File::options().create(true).append(true).open(receipt)?;
    File::create_new(path)?.write_all(&bytes)?;
    Ok(())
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
