//! The corpus comparison in parts that can run apart from each other
//!
//! Each release is built once, with a build record beside the binary. A part runs one shard of
//! the models on one release and saves each raw report when its run ends, so a part that dies
//! loses only the run it was making. Joining reads every part's reports as the serial comparison
//! does and refuses a set that is not every model and configuration exactly once on each release

use super::*;
use std::{io::Seek, os::unix::fs::PermissionsExt};

json_objects!(Binary, Plan, Identity, Row, Progress);

/// The measured milliseconds each model's four runs take on each release, which only balance
/// the shards
const COSTS: &str = include_str!("../../../../results/corpus-costs.tsv");

/// The workflow whose runs `import` accepts
const WORKFLOW: &str = "Corpus shards";

/// One step of a comparison in parts, by its `--run` name
pub(in super::super) enum Step {
    /// `corpus-binary-SIDE`
    Binary(Side),
    /// `corpus-SIDE-K-of-N`
    Shard(Side, Plan),
    /// `corpus-baseline-again-K-of-N`
    Again(Plan),
    /// `corpus-import-RUN_ID`
    Import(NonZeroU64),
    /// `corpus-join`
    Join,
}

/// The name prefix of second tries, told apart from the shards by what follows it
const AGAIN: &str = "corpus-baseline-again-";

impl Step {
    /// The step `name` asks for, if it names one
    pub(in super::super) fn parse(name: &str) -> Result<Option<Self>> {
        let Some(step) = name.strip_prefix("corpus-") else {
            return Ok(None);
        };
        if step == "join" {
            return Ok(Some(Self::Join));
        }
        if let Some(id) = step.strip_prefix("import-") {
            return Ok(Some(Self::Import(id.parse().wrap_err("workflow run id")?)));
        }
        if let Some(shard) = name.strip_prefix(AGAIN) {
            return Ok(Some(Self::Again(Plan::parse(Side::Baseline, shard)?)));
        }
        for side in Side::BOTH {
            if step.strip_prefix("binary-") == Some(side.label()) {
                return Ok(Some(Self::Binary(side)));
            }
            if let Some(shard) = name.strip_prefix(&shard_prefix(side)) {
                return Ok(Some(Self::Shard(side, Plan::parse(side, shard)?)));
            }
        }
        bail!("unknown corpus step {name}")
    }

    pub(in super::super) fn run(self, root: &Path, head: &CommitSha, dir: &Path) -> Result<()> {
        let work = || tempfile::tempdir_in(dir);
        match self {
            Self::Binary(side) => Binary::build(root, head, dir, work()?.path(), side),
            Self::Shard(side, plan) => Runner::new(root, head, dir, side)?.shard(plan),
            Self::Again(plan) => Runner::new(root, head, dir, Side::Baseline)?.again(plan),
            Self::Import(id) => import(root, head, dir, work()?.path(), id),
            Self::Join => {
                let path = dir.join("corpus.json");
                ensure!(!path.exists(), "choose a fresh path for corpus.json");
                finish(root, join(root, head, dir, work()?.path())?, &path)
            }
        }
    }
}

fn shard_prefix(side: Side) -> String {
    format!("corpus-{}-", side.label())
}

/// How a release binary was made, kept beside it as `corpus-binary-SIDE.json`
#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Binary {
    /// Its sources were this commit's `git archive`, which no change in a checkout reaches
    commit: CommitSha,
    command: Vec<String>,
    toolchain: Toolchain,
    platform: Platform,
    arch: Label,
    sha256: Sha256Digest,
}

fn file_digest(path: &Path) -> Result<Sha256Digest> {
    let bytes = fs::read(path).wrap_err_with(|| path.display().to_string())?;
    Ok(Sha256Digest::of(Sha256::digest(bytes)))
}

fn release_commit(root: &Path, head: &CommitSha, side: Side) -> Result<CommitSha> {
    match side {
        Side::Baseline => previous_commit(root, head),
        Side::Candidate => Ok(head.clone()),
    }
}

impl Binary {
    fn path(dir: &Path, side: Side) -> PathBuf {
        dir.join(format!("corpus-binary-{}", side.label()))
    }

    fn build(root: &Path, head: &CommitSha, dir: &Path, work: &Path, side: Side) -> Result<()> {
        let path = Self::path(dir, side);
        ensure!(!path.exists(), "choose a fresh path for {}", path.display());
        let commit = release_commit(root, head, side)?;
        let toolchain = Toolchain::current(root)?;
        let built = isolated(root, &commit, &work.join("source"))?;
        ensure!(
            Toolchain::current(root)? == toolchain,
            "the toolchain changed during the build"
        );
        fs::copy(built, &path)?;
        let record = Self {
            commit,
            command: BUILD.map(str::to_owned).to_vec(),
            toolchain,
            platform: platform()?,
            arch: arch()?,
            sha256: file_digest(&path)?,
        };
        serde_json::to_writer(File::create_new(path.with_extension("json"))?, &record)?;
        Ok(())
    }

    /// The binary of `side` in `dir`, only if its record says it is `commit`'s release build and
    /// its bytes are the recorded ones
    fn open(dir: &Path, side: Side, commit: &CommitSha) -> Result<(PathBuf, Self)> {
        let (path, label) = (Self::path(dir, side), side.label());
        let record: Self = read(&path.with_extension("json"))
            .wrap_err_with(|| format!("the {label} binary has no readable build record"))?;
        ensure!(
            record.commit == *commit,
            "the {label} binary was built from {}, not {}",
            record.commit.as_str(),
            commit.as_str()
        );
        ensure!(
            record.command == BUILD,
            "the {label} binary was not built with cargo {}",
            BUILD.join(" ")
        );
        ensure!(
            record.platform == platform()? && record.arch == arch()?,
            "the {label} binary is for another platform"
        );
        ensure!(
            file_digest(&path)? == record.sha256,
            "the {label} binary differs from its build record"
        );
        // a downloaded artifact loses its mode
        fs::set_permissions(&path, fs::Permissions::from_mode(0o755))?;
        Ok((path, record))
    }
}

/// One shard of the plan that `costs_sha256` and `count` fix for the whole inventory. The digest
/// covers only the costs of its release, so new costs for one leave the other's parts valid
#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
pub(in super::super) struct Plan {
    index: NonZeroU32,
    count: NonZeroU32,
    costs_sha256: Sha256Digest,
}

impl Plan {
    fn new(side: Side, index: NonZeroU32, count: NonZeroU32) -> Result<Self> {
        ensure!(index <= count, "no corpus shard {index} of {count}");
        Ok(Self {
            index,
            count,
            costs_sha256: Sha256Digest::of(Sha256::digest(serde_json::to_vec(&costs(side)?)?)),
        })
    }

    /// The shard `K-of-N` names
    fn parse(side: Side, shard: &str) -> Result<Self> {
        let (index, count) = shard
            .split_once("-of-")
            .ok_or_else(|| eyre!("expected K-of-N, not {shard}"))?;
        Self::new(side, index.parse()?, count.parse()?)
    }

    fn file(&self, prefix: &str) -> String {
        format!("{prefix}{}-of-{}.jsonl", self.index, self.count)
    }

    /// This shard's models, which follow from the inventory, the costs and the shard count
    fn models<'a>(&self, side: Side, models: &'a BTreeMap<String, String>) -> Result<Vec<&'a str>> {
        let costs = costs(side)?;
        let mut order = models
            .keys()
            .map(|cfg| {
                let cost = costs
                    .get(cfg.as_str())
                    .ok_or_else(|| eyre!("results/corpus-costs.tsv has no row for {cfg}"))?;
                Ok((*cost, cfg.as_str()))
            })
            .collect::<Result<Vec<_>>>()?;
        ensure!(
            order.len() == costs.len(),
            "results/corpus-costs.tsv has a row for no model"
        );
        // longest first, each to the shard with the least work so far
        order.sort_by_key(|&(cost, cfg)| (std::cmp::Reverse(cost), cfg));
        let mut loads = vec![0u64; usize::try_from(self.count.get())?];
        let mut mine = Vec::new();
        for (cost, cfg) in order {
            let shard = (0..loads.len())
                .min_by_key(|&shard| loads[shard])
                .expect("a shard");
            loads[shard] += cost.max(1);
            if shard + 1 == usize::try_from(self.index.get())? {
                mine.push(cfg);
            }
        }
        ensure!(!mine.is_empty(), "corpus shard {} has no model", self.index);
        mine.sort_unstable();
        Ok(mine)
    }
}

fn costs(side: Side) -> Result<BTreeMap<&'static str, u64>> {
    let mut costs = BTreeMap::new();
    for line in COSTS.lines().skip(1) {
        let [cfg, baseline, candidate] = line
            .split('\t')
            .collect::<Vec<_>>()
            .try_into()
            .map_err(|_| eyre!("invalid corpus cost row {line:?}"))?;
        let cost = match side {
            Side::Baseline => baseline,
            Side::Candidate => candidate,
        };
        ensure!(
            costs.insert(cfg, cost.parse()?).is_none(),
            "duplicate corpus cost of {cfg}"
        );
    }
    Ok(costs)
}

/// What a part's runs are
#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum Runs {
    Baseline,
    /// A second try of each timeout in the baseline part with this checksum
    BaselineAgain {
        first_sha256: Sha256Digest,
    },
    Candidate,
}

/// The first line of a part: everything that could change its runs, and where they were made
#[derive(PartialEq, Eq, Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Identity {
    runs: Runs,
    binary: Binary,
    corpus_rev: CommitSha,
    #[serde(deserialize_with = "unique_map")]
    models: BTreeMap<String, String>,
    settings: Settings,
    hardware_sha256: Sha256Digest,
    plan: Plan,
}

impl Identity {
    /// What ties the part to another comparison than `inputs` on `execution`, other than its
    /// plan and rows
    fn foreign(&self, side: Side, inputs: &Inputs, execution: &Execution) -> Option<&'static str> {
        let (commit, right_side) = match side {
            Side::Baseline => (
                &inputs.previous_commit,
                matches!(self.runs, Runs::Baseline | Runs::BaselineAgain { .. }),
            ),
            Side::Candidate => (
                &inputs.candidate_commit,
                matches!(self.runs, Runs::Candidate),
            ),
        };
        let binary = &self.binary;
        if !right_side {
            Some("is for the other release")
        } else if binary.commit != *commit {
            Some("is for another commit")
        } else if self.corpus_rev != inputs.corpus_rev {
            Some("ran another Examples revision")
        } else if self.models != inputs.models {
            Some("ran another spec/config inventory")
        } else if self.settings != execution.settings {
            Some("ran with other arguments, environment, threads, limits or cache")
        } else if binary.command != BUILD || binary.toolchain != execution.toolchain {
            Some("ran a binary built by another command, rustc or flags")
        } else if binary.platform != execution.platform || binary.arch != execution.arch {
            Some("ran on another platform")
        } else {
            None
        }
    }
}

/// Every later line: one model's run under one configuration
#[derive(Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Row {
    config: CorpusConfig,
    cfg: String,
    /// For balancing shards, never for a speed claim
    wall_ms: u64,
    run: RawRun,
}

/// A part as read back, whose checksum this repository holds
struct Part {
    identity: Identity,
    rows: Vec<Row>,
    sha256: Sha256Digest,
}

/// The JSON of each complete line, or the line that is none
fn parse_part(bytes: &[u8]) -> Result<(Identity, Vec<Row>)> {
    ensure!(bytes.ends_with(b"\n"), "its last row is cut off");
    let mut lines = bytes[..bytes.len() - 1].split(|&byte| byte == b'\n');
    let identity = serde_json::from_slice(lines.next().expect("a first line"))
        .wrap_err("its first line does not say what it ran")?;
    let rows = lines
        .enumerate()
        .map(|(i, line)| {
            serde_json::from_slice(line).wrap_err_with(|| format!("row {} is no run", i + 1))
        })
        .collect::<Result<_>>()?;
    Ok((identity, rows))
}

/// How much of a part in progress this repository wrote, so that resuming trusts nothing else
#[derive(Serialize, Deserialize)]
#[serde(remote = "Self", deny_unknown_fields)]
struct Progress {
    bytes: u64,
    sha256: Sha256Digest,
}

/// A part in progress. Each row is on disk, and its checksum kept, before the next run starts
struct Log {
    file: File,
    path: PathBuf,
    progress: PathBuf,
    hasher: Sha256,
    bytes: u64,
}

impl Log {
    /// Starts the part at `path`, or takes up an interrupted one with the same identity at the
    /// rows it has
    fn open(root: &Path, path: PathBuf, identity: &Identity) -> Result<(Self, Vec<Row>)> {
        let name = path.display().to_string();
        let key = format!("{:x}", Sha256::digest(name.as_bytes()));
        let progress = receipts(root)?.join("open").join(key);
        fs::create_dir_all(progress.parent().expect("receipt directory"))?;
        let file = File::options()
            .read(true)
            .append(true)
            .create(true)
            .open(&path)?;
        let mut log = Self {
            file,
            path,
            progress,
            hasher: Sha256::new(),
            bytes: 0,
        };
        let mut saved = fs::read(&log.path)?;
        if saved.is_empty() {
            log.append(identity)?;
            return Ok((log, Vec::new()));
        }
        let known: Progress = read(&log.progress)
            .wrap_err_with(|| format!("{name} is complete or was not started here"))?;
        // a row whose checksum was not kept yet is run again
        saved.truncate(usize::try_from(known.bytes)?);
        log.file.set_len(known.bytes)?;
        log.file.seek(io::SeekFrom::End(0))?;
        log.hasher.update(&saved);
        log.bytes = known.bytes;
        ensure!(
            Sha256Digest::from_hasher(log.hasher.clone()) == known.sha256,
            "{name} changed since it was interrupted"
        );
        let (was, rows) = parse_part(&saved).wrap_err_with(|| name.clone())?;
        ensure!(
            was == *identity,
            "{name} was started with another binary, setting, revision or machine"
        );
        Ok((log, rows))
    }

    fn append(&mut self, value: &impl Serialize) -> Result<()> {
        let mut line = serde_json::to_vec(value)?;
        line.push(b'\n');
        self.file.write_all(&line)?;
        self.hasher.update(&line);
        self.bytes += line.len() as u64;
        let known = Progress {
            bytes: self.bytes,
            sha256: Sha256Digest::from_hasher(self.hasher.clone()),
        };
        // replaced whole, so an interruption leaves the old count or the new one
        let next = self.progress.with_extension("next");
        fs::write(&next, serde_json::to_vec(&known)?)?;
        fs::rename(next, &self.progress)?;
        Ok(())
    }

    /// Forgets the progress, so nothing resumes a part whose runs cannot be trusted
    fn abandon(self) -> Result<()> {
        Ok(fs::remove_file(self.progress)?)
    }

    fn finish(self, root: &Path) -> Result<()> {
        keep_receipt(root, &fs::read(&self.path)?)?;
        Ok(fs::remove_file(self.progress)?)
    }
}

/// Runs one release's shards, one run at a time
struct Runner<'a> {
    root: &'a Path,
    dir: &'a Path,
    side: Side,
    inputs: Inputs,
    bin: PathBuf,
    binary: Binary,
}

impl<'a> Runner<'a> {
    fn new(root: &'a Path, head: &CommitSha, dir: &'a Path, side: Side) -> Result<Self> {
        let inputs = Inputs::pinned(root, head)?;
        let (bin, binary) = Binary::open(dir, side, &release_commit(root, head, side)?)?;
        Ok(Self {
            root,
            dir,
            side,
            inputs,
            bin,
            binary,
        })
    }

    fn identity(&self, runs: Runs, plan: Plan) -> Result<Identity> {
        Ok(Identity {
            runs,
            binary: self.binary.clone(),
            corpus_rev: self.inputs.corpus_rev.clone(),
            models: self.inputs.models.clone(),
            settings: Settings::current()?,
            hardware_sha256: hardware(platform()?)?,
            plan,
        })
    }

    fn shard(&self, plan: Plan) -> Result<()> {
        let models = plan.models(self.side, &self.inputs.models)?;
        let wanted = models
            .into_iter()
            .flat_map(|cfg| CorpusConfig::ALL.map(|config| (config, cfg.to_owned())))
            .collect();
        let name = plan.file(&shard_prefix(self.side));
        let runs = match self.side {
            Side::Baseline => Runs::Baseline,
            Side::Candidate => Runs::Candidate,
        };
        self.run(&name, &self.identity(runs, plan)?, wanted)
    }

    /// Tries the timeouts of a finished baseline part once more
    fn again(&self, plan: Plan) -> Result<()> {
        let first_name = plan.file(&shard_prefix(self.side));
        let bytes = fs::read(self.dir.join(&first_name)).wrap_err_with(|| first_name.clone())?;
        ensure!(
            receipt(self.root, &bytes)?.is_file(),
            "{first_name}: {}",
            Mismatch::Checksum.reason()
        );
        let (_, rows) = parse_part(&bytes).wrap_err(first_name)?;
        let wanted = rows
            .into_iter()
            .filter(|row| row.run == RawRun::Timeout)
            .map(|row| (row.config, row.cfg))
            .collect();
        let name = plan.file(AGAIN);
        let runs = Runs::BaselineAgain {
            first_sha256: Sha256Digest::of(Sha256::digest(&bytes)),
        };
        self.run(&name, &self.identity(runs, plan)?, wanted)
    }

    /// Makes the `wanted` runs that the part `name` does not have yet. Fails only once it has
    /// tried them all, naming each that gave no usable report
    fn run(
        &self,
        name: &str,
        identity: &Identity,
        wanted: Vec<(CorpusConfig, String)>,
    ) -> Result<()> {
        let path = self.dir.join(name);
        // beside the part, so a resumed `cpu_jit` still finds the code of `jit`
        let cache = path.with_extension("cache");
        let (mut log, done) = Log::open(self.root, path, identity)?;
        let done: BTreeSet<_> = done.into_iter().map(|row| (row.config, row.cfg)).collect();
        let examples = self.root.join("corpus/examples");
        let mut failures = Vec::new();
        for (config, cfg) in wanted {
            let key = (config, cfg);
            if done.contains(&key) {
                continue;
            }
            let (config, cfg) = key;
            let started = std::time::Instant::now();
            let run = run_check(
                &self.bin,
                &examples.join(&self.inputs.models[&cfg]),
                &examples.join(&cfg),
                config,
                &Cache::dir(&cache, self.side, &cfg),
            )
            .and_then(|raw| {
                // a report nobody could read later must fail now
                read_run(self.side, &raw, |_| WitnessCheck::Unavailable)?;
                Ok(raw)
            });
            match run {
                Ok(run) => log.append(&Row {
                    config,
                    cfg,
                    wall_ms: started.elapsed().as_millis().try_into()?,
                    run,
                })?,
                Err(e) => failures.push(format!(
                    "{} {} run of {cfg}: {e:#}",
                    config.label(),
                    self.side.label()
                )),
            }
        }
        if corpus_revision(self.root)? != self.inputs.corpus_rev {
            log.abandon()?;
            bail!("Examples changed during run");
        }
        if file_digest(&self.bin)? != self.binary.sha256 {
            log.abandon()?;
            bail!("the {} binary changed during the run", self.side.label());
        }
        if !failures.is_empty() {
            return Err(Mismatch::Invalid(failures.join("; ")).into());
        }
        if cache.exists() {
            fs::remove_dir_all(cache)?;
        }
        log.finish(self.root)
    }
}

/// The parts in a directory whose names start with a prefix, by name, and everything wrong
/// with them
struct Parts<'a> {
    root: &'a Path,
    inputs: &'a Inputs,
    execution: &'a Execution,
    problems: Vec<String>,
}

impl Parts<'_> {
    fn names(dir: &Path, prefix: &str) -> Result<Vec<String>> {
        let mut names = Vec::new();
        for entry in fs::read_dir(dir)? {
            let name = entry?.file_name().to_string_lossy().into_owned();
            let shard = name
                .strip_prefix(prefix)
                .and_then(|rest| rest.strip_suffix(".jsonl"));
            if shard.is_some_and(|shard| !shard.starts_with("again-")) {
                names.push(name);
            }
        }
        names.sort();
        Ok(names)
    }

    fn read(&mut self, dir: &Path, name: &str, side: Side) -> Result<Option<Part>> {
        let bytes = fs::read(dir.join(name))?;
        let (identity, rows) = match parse_part(&bytes) {
            Ok(part) => part,
            Err(e) => {
                self.problems.push(format!("{name}: {e:#}"));
                return Ok(None);
            }
        };
        if let Some(why) = identity.foreign(side, self.inputs, self.execution) {
            self.problems.push(format!("{name} {why}"));
            return Ok(None);
        }
        if !receipt(self.root, &bytes)?.is_file() {
            let why = Mismatch::Checksum.reason();
            self.problems.push(format!("{name}: {why}"));
        }
        Ok(Some(Part {
            identity,
            rows,
            sha256: Sha256Digest::of(Sha256::digest(&bytes)),
        }))
    }

    fn source(name: String, part: &Part) -> PartSource {
        PartSource {
            name,
            sha256: part.sha256.clone(),
            hardware_sha256: part.identity.hardware_sha256.clone(),
        }
    }

    fn fail<T>(self) -> Result<T> {
        Err(Mismatch::Invalid(self.problems.join("; ")).into())
    }
}

type Key = (CorpusConfig, String);

/// One release's run of every model under every configuration
struct Half {
    binary: Binary,
    runs: BTreeMap<Key, RawRun>,
    sources: Vec<PartSource>,
}

impl Half {
    /// Joins the parts of `side` in `dir`, or names everything that keeps them from being one
    /// complete half
    fn load(
        root: &Path,
        dir: &Path,
        side: Side,
        inputs: &Inputs,
        execution: &Execution,
    ) -> Result<Self> {
        let prefix = shard_prefix(side);
        let mut parts = Parts {
            root,
            inputs,
            execution,
            problems: Vec::new(),
        };
        let mut shared: Option<(Binary, NonZeroU32)> = None;
        let mut seen = BTreeSet::new();
        let (mut runs, mut sources) = (BTreeMap::new(), Vec::new());
        for name in Parts::names(dir, &prefix)? {
            let Some(part) = parts.read(dir, &name, side)? else {
                continue;
            };
            let Identity { binary, plan, .. } = &part.identity;
            let (shared_binary, count) = shared.get_or_insert_with(|| (binary.clone(), plan.count));
            let problem = if binary != shared_binary {
                Some(format!("ran another {} binary", side.label()))
            } else if *plan != Plan::new(side, plan.index, *count)? {
                Some("follows another shard plan".to_owned())
            } else if !seen.insert(plan.index) {
                Some(format!("gives shard {} twice", plan.index))
            } else {
                None
            };
            if let Some(problem) = problem {
                parts.problems.push(format!("{name} {problem}"));
                continue;
            }
            let mut expected: BTreeSet<Key> = plan
                .models(side, &inputs.models)?
                .into_iter()
                .flat_map(|cfg| CorpusConfig::ALL.map(|config| (config, cfg.to_owned())))
                .collect();
            sources.push(Parts::source(name.clone(), &part));
            for row in part.rows {
                let what = format!("the {} run of {}", row.config.label(), row.cfg);
                let key = (row.config, row.cfg);
                if !expected.remove(&key) {
                    let problem = if runs.contains_key(&key) {
                        "is given twice"
                    } else {
                        "is not in its shard"
                    };
                    parts.problems.push(format!("{name}: {what} {problem}"));
                }
                runs.insert(key, row.run);
            }
            for (config, cfg) in expected {
                let what = format!("the {} run of {cfg}", config.label());
                parts.problems.push(format!("{name}: {what} is missing"));
            }
        }
        let Some((binary, count)) = shared else {
            parts
                .problems
                .push(format!("there is no {} part", side.label()));
            return parts.fail();
        };
        for index in (1..=count.get()).filter_map(NonZeroU32::new) {
            if !seen.contains(&index) {
                let missing = Plan::new(side, index, count)?.file(&prefix);
                parts.problems.push(format!("{missing} is missing"));
            }
        }
        if !parts.problems.is_empty() {
            return parts.fail();
        }
        Ok(Self {
            binary,
            runs,
            sources,
        })
    }

    /// The second tries of this half's timeouts that were made on the joining machine. Another
    /// machine's say nothing about what this one had time for
    fn second_tries(
        &mut self,
        root: &Path,
        dir: &Path,
        inputs: &Inputs,
        execution: &Execution,
    ) -> Result<BTreeMap<Key, RawRun>> {
        let mut parts = Parts {
            root,
            inputs,
            execution,
            problems: Vec::new(),
        };
        let mut again = BTreeMap::new();
        for name in Parts::names(dir, AGAIN)? {
            let Some(part) = parts.read(dir, &name, Side::Baseline)? else {
                continue;
            };
            let first = match &part.identity.runs {
                Runs::BaselineAgain { first_sha256 } => {
                    self.sources.iter().any(|s| s.sha256 == *first_sha256)
                }
                Runs::Baseline | Runs::Candidate => false,
            };
            if !first || part.identity.binary != self.binary {
                parts
                    .problems
                    .push(format!("{name} tries the runs of another baseline again"));
                continue;
            }
            if part.identity.hardware_sha256 != execution.hardware_sha256 {
                eprintln!("note: {name} is from another machine, so its runs do not count");
                continue;
            }
            let source = Parts::source(name.clone(), &part);
            for row in part.rows {
                let what = format!("the {} run of {}", row.config.label(), row.cfg);
                let key = (row.config, row.cfg);
                if self.runs.get(&key) != Some(&RawRun::Timeout) {
                    parts
                        .problems
                        .push(format!("{name}: {what} was no timeout"));
                } else if again.insert(key, row.run).is_some() {
                    parts
                        .problems
                        .push(format!("{name}: {what} is given twice"));
                }
            }
            self.sources.push(source);
        }
        if parts.problems.is_empty() {
            Ok(again)
        } else {
            parts.fail()
        }
    }

    fn take(&mut self, key: &Key) -> RawRun {
        self.runs.remove(key).expect("a joined half has every run")
    }
}

/// Whether a run gave an answer, which a timeout of the other release's run could hide or lose
fn answered(side: Side, raw: &RawRun) -> bool {
    matches!(
        read_run(side, raw, |_| WitnessCheck::Unavailable),
        Ok(Run::Answer { .. })
    )
}

/// The two runs to compare, after one more try on this machine of each timeout that matters.
/// A baseline timeout could hide an answer the candidate lacks, and a candidate timeout loses
/// an answer the baseline gave. `again` is the baseline's second try if it was made already
fn settle(
    baseline: RawRun,
    again: Option<RawRun>,
    candidate: RawRun,
    mut rerun: impl FnMut(Side) -> Result<RawRun>,
) -> (Result<RawRun>, Result<RawRun>) {
    let baseline = match (baseline, again) {
        (RawRun::Timeout, Some(again)) => Ok(again),
        (RawRun::Timeout, None) if !answered(Side::Candidate, &candidate) => rerun(Side::Baseline),
        (first, _) => Ok(first),
    };
    let lost = candidate == RawRun::Timeout
        && baseline
            .as_ref()
            .is_ok_and(|raw| answered(Side::Baseline, raw));
    let candidate = if lost {
        rerun(Side::Candidate)
    } else {
        Ok(candidate)
    };
    (baseline, candidate)
}

fn join(root: &Path, head: &CommitSha, dir: &Path, work: &Path) -> Result<Evidence> {
    let inputs = Inputs::pinned(root, head)?;
    let execution = Execution::current(root)?;
    let mut baseline = Half::load(root, dir, Side::Baseline, &inputs, &execution)?;
    let mut candidate = Half::load(root, dir, Side::Candidate, &inputs, &execution)?;
    let mut again = baseline.second_tries(root, dir, &inputs, &execution)?;
    let bin = |side, half: &Half| {
        let (path, binary) = Binary::open(dir, side, &half.binary.commit)?;
        ensure!(
            binary == half.binary,
            Mismatch::Invalid(format!(
                "the {} parts ran another binary than {}",
                side.label(),
                path.display()
            ))
        );
        Ok::<_, Report>(path)
    };
    let (old, new) = (
        bin(Side::Baseline, &baseline)?,
        bin(Side::Candidate, &candidate)?,
    );
    let (examples, cache) = (root.join("corpus/examples"), work.join("cache"));
    let mut retried = Vec::new();
    let checks = inputs.compare(root, work, |config, spec, cfg| {
        let key = (config, cfg.to_owned());
        settle(
            baseline.take(&key),
            again.remove(&key),
            candidate.take(&key),
            |side| {
                retried.push(format!("{} {} {cfg}", config.label(), side.label()));
                let bin = match side {
                    Side::Baseline => &old,
                    Side::Candidate => &new,
                };
                let cache = Cache::dir(&cache, side, cfg);
                run_check(
                    bin,
                    &examples.join(spec),
                    &examples.join(cfg),
                    config,
                    &cache,
                )
            },
        )
    })?;
    let mut parts = baseline.sources;
    parts.append(&mut candidate.sources);
    Ok(Evidence {
        inputs,
        execution,
        checks,
        joined: Some(Joined { parts, retried }),
    })
}

/// Takes the parts and binaries of a successful workflow run. The candidate's must come from this
/// commit's own workflow. Any run may make the previous release's, which no commit here changes:
/// joining checks their binary, models and settings
fn import(root: &Path, head: &CommitSha, dir: &Path, work: &Path, id: NonZeroU64) -> Result<()> {
    #[derive(Deserialize)]
    struct Actual {
        id: NonZeroU64,
        name: String,
        head_sha: CommitSha,
        conclusion: Option<Conclusion>,
    }
    let actual: Actual = serde_json::from_str(&output(
        Command::new("gh")
            .current_dir(root)
            .arg("api")
            .arg(format!("repos/{{owner}}/{{repo}}/actions/runs/{id}")),
    )?)?;
    ensure!(
        actual.id == id && actual.conclusion == Some(Conclusion::Success),
        "workflow run {id} did not succeed"
    );
    let allow = |side| {
        ensure!(
            side == Side::Baseline || (actual.name == WORKFLOW && actual.head_sha == *head),
            "workflow run {id} is not a {WORKFLOW} run on {}",
            head.as_str()
        );
        Ok(())
    };
    let download = work.join("download");
    util::run_checked(
        Command::new("gh")
            .current_dir(root)
            .args(["run", "download", &id.to_string(), "-D"])
            .arg(&download)
            .stdout(Stdio::null()),
    )?;
    let mut sides = BTreeSet::new();
    for artifact in fs::read_dir(download)? {
        for file in fs::read_dir(artifact?.path())? {
            let file = file?;
            let name = file.file_name().to_string_lossy().into_owned();
            if !name.starts_with("corpus-") {
                continue;
            }
            let bytes = fs::read(file.path())?;
            let binary_of = Side::BOTH.into_iter().find(|side| {
                let binary = Binary::path(Path::new(""), *side);
                Path::new(&name) == binary || Path::new(&name) == binary.with_extension("json")
            });
            if let Some(side) = binary_of {
                allow(side)?;
            } else {
                let (identity, _) = parse_part(&bytes).wrap_err_with(|| name.clone())?;
                let side = match identity.runs {
                    Runs::Baseline => Side::Baseline,
                    Runs::Candidate => Side::Candidate,
                    Runs::BaselineAgain { .. } => {
                        bail!("{name}: second tries count only on the machine that joins")
                    }
                };
                ensure!(
                    name == identity.plan.file(&shard_prefix(side)),
                    "{name} holds another corpus part"
                );
                allow(side)?;
                keep_receipt(root, &bytes)?;
                sides.insert(side);
            }
            let to = dir.join(&name);
            if to.exists() {
                // each job of a run may bring the same binary
                ensure!(fs::read(&to)? == bytes, "{name} differs from the one here");
            } else {
                fs::write(to, bytes)?;
            }
        }
    }
    ensure!(!sides.is_empty(), "workflow run {id} has no corpus part");
    for side in sides {
        Binary::open(dir, side, &release_commit(root, head, side)?)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use summaries::{PairResult, judge_pair};

    const MODEL: &str = "specifications/transaction_commit/PaxosCommit.cfg";

    fn ok(counts: &Counts) -> RawRun {
        let report = json!({
            "tool": "warpspec", "version": "0.5.0", "exit_code": 0, "result": "ok",
            "backend": "cpu", "cpu_backend": "jit",
            "stats": {"distinct": counts.distinct, "generated": counts.generated, "depth": counts.depth},
            "violation": null, "trace": null, "lasso_trace": null, "error": null, "prints": [],
        });
        RawRun::Report {
            exit_code: 0,
            report: report.to_string(),
        }
    }

    #[test]
    fn a_timeout_that_could_lose_an_answer_gets_one_more_try() {
        let counts = Counts {
            distinct: 7,
            generated: 9,
            depth: 3,
        };
        let baseline = ok(&counts);
        let judge = |candidate: &RawRun| {
            let outcome = |side, raw: &RawRun| {
                read_run(side, raw, |_| WitnessCheck::Unavailable)
                    .unwrap()
                    .outcome()
            };
            let pair = Pair {
                baseline: outcome(Side::Baseline, &baseline),
                candidate: outcome(Side::Candidate, candidate),
                tlc_prints: None,
            };
            judge_pair(
                MODEL,
                CorpusConfig::Jit,
                &pair,
                Some(&Totals::Counts(counts.clone())),
            )
        };
        let timeout = || RawRun::Timeout;
        let settled = |first: RawRun, again, candidate, tries: &[(Side, RawRun)]| {
            let mut tries = tries.iter();
            let (baseline, candidate) = settle(first, again, candidate, |side| {
                let (expected, raw) = tries.next().expect("no further try");
                assert_eq!(side, *expected);
                Ok(raw.clone())
            });
            assert!(tries.next().is_none(), "a try was not made");
            (baseline.unwrap(), candidate.unwrap())
        };

        // the candidate's one more try gives the answer, or loses it
        let answer = || baseline.clone();
        let (_, again) = settled(answer(), None, timeout(), &[(Side::Candidate, answer())]);
        assert_eq!(judge(&again), Ok(PairResult::Verified));
        for raw in [RawRun::Timeout, RawRun::Memory] {
            let (_, lost) = settled(answer(), None, timeout(), &[(Side::Candidate, raw)]);
            assert_eq!(
                judge(&lost),
                Err("an answer that agreed with TLC is gone".into())
            );
        }

        // a baseline timeout gets its second try here, unless the candidate answered
        let tried = (Side::Baseline, timeout());
        let both = settled(timeout(), None, timeout(), &[tried]);
        assert_eq!(both, (timeout(), timeout()));
        let harmless = settled(timeout(), None, answer(), &[]);
        assert_eq!(harmless, (timeout(), answer()));
        // a second try made before counts, and can show what the candidate lost
        let (found, lost) = settled(
            timeout(),
            Some(answer()),
            timeout(),
            &[(Side::Candidate, timeout())],
        );
        assert_eq!(found, answer());
        assert!(judge(&lost).is_err());
        let ended = settled(RawRun::Memory, None, timeout(), &[]);
        assert_eq!(ended, (RawRun::Memory, timeout()));
    }

    #[test]
    fn every_plan_gives_each_model_to_one_shard_and_balances_the_costs() {
        let models = models(summaries::MODELS).unwrap();
        for side in Side::BOTH {
            let costs = costs(side).unwrap();
            for count in [1, 2, 8, 12].map(|n| NonZeroU32::new(n).unwrap()) {
                let shards: Vec<_> = (1..=count.get())
                    .map(|index| {
                        let plan = Plan::new(side, NonZeroU32::new(index).unwrap(), count).unwrap();
                        plan.models(side, &models).unwrap()
                    })
                    .collect();
                let mut all: Vec<_> = shards.iter().flatten().copied().collect();
                all.sort_unstable();
                assert_eq!(all.len(), 191);
                assert!(all.iter().copied().eq(models.keys().map(String::as_str)));
                let loads: Vec<u64> = shards
                    .iter()
                    .map(|shard| shard.iter().map(|cfg| costs[cfg]).sum())
                    .collect();
                let longest = *costs.values().max().unwrap();
                let (most, least) = (loads.iter().max().unwrap(), loads.iter().min().unwrap());
                assert!(most - least <= longest + 191, "{loads:?}");
            }
        }
        assert!(Plan::parse(Side::Candidate, "3-of-2").is_err());
    }
}
