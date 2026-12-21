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
            Self::Invalid(detail) => detail,
            Self::Checksum => "no matching capture checksum in this Git repository",
        };
        write!(f, "invalid corpus evidence: {reason}")
    }
}

impl std::error::Error for Mismatch {}

impl Inputs {
    fn current(root: &Path, head: &CommitSha) -> Result<Self> {
        let tsv = fs::read_to_string(root.join("results/examples-models.tsv"))?;
        Ok(Self {
            previous_commit: previous_commit(root, head)?,
            candidate_commit: head.clone(),
            corpus_rev: corpus_revision(root)?,
            models: models(&tsv)?,
        })
    }

    fn pinned(root: &Path, head: &CommitSha) -> Result<Self> {
        let inputs = Self::current(root, head)?;
        ensure!(
            inputs.corpus_rev.as_str() == EXAMPLES.trim(),
            Mismatch::Revision
        );
        ensure!(inputs.models == models(MODELS)?, Mismatch::Inventory);
        Ok(inputs)
    }

    fn compare(&self, root: &Path, work: &Path) -> Result<Checks> {
        let examples = root.join("corpus/examples");
        let old = isolated(root, &self.previous_commit, &work.join("previous"))?;
        let new = isolated(root, &self.candidate_commit, &work.join("candidate"))?;
        let witnesses = Witnesses::new(root, work.join("witnesses"))?;
        let mut configs = BTreeMap::new();
        for config in CorpusConfig::ALL {
            let mut rows = BTreeMap::new();
            for (cfg, spec) in &self.models {
                let run =
                    |side, bin: &Path| check(side, bin, &examples, spec, cfg, config, &witnesses);
                rows.insert(
                    cfg.clone(),
                    Comparison {
                        baseline: run(Side::Baseline, &old)?,
                        candidate: run(Side::Candidate, &new)?,
                    },
                );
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
                                },
                            )
                        })
                        .collect(),
                }
            },
        )
    }
}

impl Execution {
    fn current() -> Result<Self> {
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
        })
    }
}

impl Evidence {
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
    let common = git(
        root,
        &["rev-parse", "--path-format=absolute", "--git-common-dir"],
    )?;
    Ok(Path::new(&common)
        .join("warpspec/corpus")
        .join(format!("{:x}", Sha256::digest(bytes))))
}

pub(super) fn capture(root: &Path, head: &CommitSha, work: &Path, path: &Path) -> Result<()> {
    let inputs = Inputs::pinned(root, head)?;
    let execution = Execution::current()?;
    let checks = inputs.compare(root, work)?;
    let evidence = Evidence {
        inputs,
        execution,
        checks,
    };
    let bytes = serde_json::to_vec(&evidence)?;
    evidence.verify(
        &Inputs::pinned(root, &revision(root)?)?,
        &Execution::current()?,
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
    let evidence: Evidence = serde_json::from_slice(&bytes)
        .wrap_err_with(|| format!("parsing corpus evidence {}", path.display()))?;
    let corpus = evidence.verify(&Inputs::pinned(root, head)?, &Execution::current()?)?;
    ensure!(receipt(root, &bytes)?.is_file(), Mismatch::Checksum);
    Ok(corpus)
}

pub(super) fn fresh(root: &Path, head: &CommitSha, work: &Path) -> Result<Corpus> {
    let inputs = Inputs::current(root, head)?;
    let execution = Execution::current()?;
    let checks = inputs.compare(root, work)?;
    let expected = Inputs::current(root, head)?;
    // every invalid run at once, as a capture reports them
    Evidence {
        inputs,
        execution,
        checks,
    }
    .verify(&expected, &Execution::current()?)
}
