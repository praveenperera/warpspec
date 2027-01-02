//! Differential testing against TLC and Apalache with FuzzTLA
//! (<https://github.com/tlaplus/model-checker-hardening>): FuzzTLA generates TLA+ modules,
//! checks each with TLC, Apalache and warpspec as its generic checker, and `fuzz report`
//! sorts every entry into agree, refused or disagree against TLC
//!
//! FuzzTLA, its Maven build and the JDK it needs are dev-time oracles, downloaded by
//! `fuzz setup` into `~/.cache/tla-gpu/fuzztla` and never shipped

pub mod adapter;
pub mod corpus;
pub mod diff;
pub mod matrix;
pub mod minimize;
pub mod oracle;
pub mod promoted;
pub mod setup;
pub mod soundness_oracles;
pub mod spec;
pub mod templates;

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use clap::{Args, Subcommand};
use color_eyre::eyre::{Context, Result, bail, eyre};

use crate::util;

/// `cargo xtask fuzz`
#[derive(Debug, Subcommand)]
pub enum FuzzCommand {
    /// Download the pinned JDK, Maven and FuzzTLA into the tools directory and build FuzzTLA
    /// (minutes; run it as a homebased task)
    Setup(ToolsArgs),
    /// Create a pbt corpus that checks every entry with TLC, Apalache and warpspec
    Init(InitArgs),
    /// Run FuzzTLA on a corpus (hours; run it as a homebased task)
    Run(RunArgs),
    /// Classify a corpus's entries against TLC and write the results
    Report(ReportArgs),
    /// Print one entry's module and cfg into a directory, to reproduce or reduce it
    Extract(ExtractArgs),
    /// Rerun TLC and warpspec on the candidates TLC gave no verdict on because it rejected a
    /// constantly FALSE invariant or property, without that invariant or property
    Recheck(ReportArgs),
    /// The generic checker FuzzTLA runs: check a module with warpspec on the CPU and exit
    /// with TLC's status
    Adapter(AdapterArgs),
    /// Generate specs with records, sequences, functions, CHOOSE, LOCAL definitions and
    /// constraints, compare TLC with warpspec's BFS, --threads, --compact, --continue and
    /// --dfid, and its Cranelift and C CPU backends with its rustc runner, and minimize every
    /// mismatch into a reproducer; exits 1 when any mismatch was found
    Diff(diff::DiffArgs),
    /// Split a `fuzz diff` campaign into index ranges and print them as a GitHub Actions matrix
    DiffPlan(diff::shards::PlanArgs),
    /// Combine the ranges' specs.tsv files, and fail unless they hold exactly the campaign's cases
    DiffCases(diff::shards::CasesArgs),
    /// Compare five uncached engines with TLC on sets and functions TLC keeps unbuilt
    Promoted(promoted::PromotedArgs),
    /// Shrink a module and cfg on which a `fuzz diff` check fails, keeping that failure
    Minimize(diff::MinimizeArgs),
    /// Emit a deterministic sharded GitHub Actions matrix plan JSON for stock FuzzTLA
    MatrixPlan(matrix::PlanArgs),
    /// Run one deterministic stock FuzzTLA shard comparing `warpspec tlc` against TLC
    MatrixShard(matrix::ShardArgs),
    /// Aggregate shard summaries and fail if any disagreement occurred on the TLC-valid subset
    MatrixAggregate(matrix::AggregateArgs),
}

/// Where the downloaded tools live
#[derive(Debug, Args)]
pub struct ToolsArgs {
    /// The tools directory (default ~/.cache/tla-gpu/fuzztla)
    #[arg(long, env = "FUZZTLA_TOOLS")]
    pub tools: Option<PathBuf>,
}

/// `cargo xtask fuzz init`
#[derive(Debug, Args)]
pub struct InitArgs {
    #[command(flatten)]
    pub tools: ToolsArgs,
    /// The corpus directory, which must not exist
    #[arg(long)]
    pub corpus: PathBuf,
    /// The warpspec binary (default: a release build of this checkout in ~/.cache/tla-gpu/target-fuzz)
    #[arg(long)]
    pub warpspec: Option<PathBuf>,
    /// Entries the campaign generates
    #[arg(long, default_value_t = 1000)]
    pub max_entries: u64,
    /// Entries per generation, before the quality gate picks mutation parents
    #[arg(long, default_value_t = 500)]
    pub generation_size: u64,
    /// Concurrent warpspec checks; their runner builds take turns on one build lock
    #[arg(long, default_value_t = 4)]
    pub warpspec_workers: u32,
    /// Concurrent Apalache workers, 1 GB of heap each
    #[arg(long, default_value_t = 4)]
    pub apalache_workers: u32,
    /// The limit on one warpspec check in seconds, generation and runner build included
    #[arg(long, default_value_t = 240)]
    pub warpspec_timeout: u64,
    /// The generator seed; FuzzTLA draws one when omitted
    #[arg(long)]
    pub seed: Option<u64>,
    /// Also generate labels, whose parameterized form (`l(p) :: e`) warpspec's parser
    /// rejects, so most such entries come back refused
    #[arg(long)]
    pub labels: bool,
}

/// `cargo xtask fuzz run`
#[derive(Debug, Args)]
pub struct RunArgs {
    #[command(flatten)]
    pub tools: ToolsArgs,
    #[arg(long)]
    pub corpus: PathBuf,
    /// FuzzTLA's limit on concurrent stage jobs
    #[arg(long, default_value_t = 12)]
    pub max_cpus: u32,
    /// Continue a corpus an earlier run wrote
    #[arg(long)]
    pub r#continue: bool,
}

/// `cargo xtask fuzz report`
#[derive(Debug, Args)]
pub struct ReportArgs {
    #[command(flatten)]
    pub tools: ToolsArgs,
    #[arg(long)]
    pub corpus: PathBuf,
    /// Where summary.json, entries.tsv and the disagreements go (default
    /// results/fuzz/<corpus name>)
    #[arg(long)]
    pub out: Option<PathBuf>,
}

/// `cargo xtask fuzz extract`
#[derive(Debug, Args)]
pub struct ExtractArgs {
    #[command(flatten)]
    pub tools: ToolsArgs,
    #[arg(long)]
    pub corpus: PathBuf,
    /// The entry's hash, or a prefix of it
    pub hash: String,
    /// The directory FuzzInput.tla and FuzzInput.cfg go into
    pub out: PathBuf,
}

/// `cargo xtask fuzz adapter`
#[derive(Debug, Args)]
pub struct AdapterArgs {
    /// The warpspec binary; a bare name is looked up on PATH
    #[arg(long)]
    pub warpspec: PathBuf,
    /// warpspec's cache directory
    #[arg(long)]
    pub cache_dir: PathBuf,
    /// The limit on one check in seconds
    #[arg(long, default_value_t = 240)]
    pub timeout: u64,
    /// Keep each checked module and cfg here, for `fuzz extract`
    #[arg(long)]
    pub archive: Option<PathBuf>,
    /// Invoke `warpspec tlc -workers 1 -deadlock` instead of `warpspec check --json`
    #[arg(long)]
    pub tlc: bool,
    /// Optional TLC `-seed` value forwarded when `--tlc` is set
    #[arg(long)]
    pub tlc_seed: Option<u64>,
    /// Optional TLC `-fp` polynomial index forwarded when `--tlc` is set
    #[arg(long)]
    pub tlc_fp: Option<u8>,
    /// The cfg FuzzTLA wrote
    pub cfg: PathBuf,
    /// The module FuzzTLA wrote
    pub module: PathBuf,
}

impl ReportArgs {
    /// The tools, the corpus and the results directory
    fn resolve(&self, root: &Path) -> Result<(Tools, PathBuf, PathBuf)> {
        let tools = Tools::installed(self.tools.dir()?)?;
        let corpus = util::absolute(&self.corpus)?;
        let name = corpus
            .file_name()
            .ok_or_else(|| eyre!("{} has no name", corpus.display()))?
            .to_string_lossy()
            .into_owned();
        let out = match &self.out {
            Some(o) => util::absolute(o)?,
            None => root.join("results/fuzz").join(name),
        };
        Ok((tools, corpus, out))
    }
}

/// Where `fuzz init` pins the warpspec and generator binaries a campaign on `corpus` runs, so
/// a later recheck checks with the same build
pub fn bin_dir(corpus: &Path) -> PathBuf {
    let name = corpus.file_name().unwrap_or_default().to_string_lossy();
    corpus.with_file_name(format!("{name}-bin"))
}

/// Where the adapter keeps what it checked for `corpus`: beside it, since FuzzTLA owns the
/// corpus directory
pub fn archive_dir(corpus: &Path) -> PathBuf {
    let name = corpus.file_name().unwrap_or_default().to_string_lossy();
    corpus.with_file_name(format!("{name}-warpspec-checked"))
}

impl ToolsArgs {
    fn dir(&self) -> Result<PathBuf> {
        match &self.tools {
            Some(d) => util::absolute(d),
            None => Ok(util::cache_dir()?.join("fuzztla")),
        }
    }
}

/// The installed tools: a JDK, Maven and a FuzzTLA build
#[derive(Clone, Debug)]
pub struct Tools {
    pub dir: PathBuf,
}

impl Tools {
    pub fn jdk(&self) -> PathBuf {
        self.dir.join("jdk")
    }

    pub fn maven(&self) -> PathBuf {
        self.dir.join("maven/bin/mvn")
    }

    pub fn source(&self) -> PathBuf {
        self.dir.join("src")
    }

    /// Where `fuzz setup` keeps [`setup::TLC_DEPS`]
    pub fn tlc_deps(&self) -> PathBuf {
        self.dir.join("tlc-deps")
    }

    /// The classpath that runs `jar`, a tla2tools snapshot FuzzTLA staged, as TLC's command
    /// line
    pub fn tlc_classpath(&self, jar: &Path) -> Result<OsString> {
        let mut paths = vec![jar.to_path_buf()];
        for dep in &setup::TLC_DEPS {
            let path = self.tlc_deps().join(dep.file);
            if !path.is_file() {
                bail!(
                    "{} is missing; run `cargo xtask fuzz setup`",
                    path.display()
                );
            }
            paths.push(path);
        }
        Ok(std::env::join_paths(paths)?)
    }

    /// The tools directory, once `fuzz setup` has built FuzzTLA in it
    pub fn installed(dir: PathBuf) -> Result<Self> {
        let t = Self { dir };
        if !t.source().join("target/fuzztla.jar").is_file() {
            bail!(
                "no FuzzTLA build in {}; run `cargo xtask fuzz setup` first",
                t.dir.display()
            );
        }
        Ok(t)
    }

    /// `bin/fuzztla` with the downloaded JDK first on PATH
    pub fn fuzztla(&self) -> Command {
        let mut cmd = Command::new(self.source().join("bin/fuzztla"));
        self.java_env(&mut cmd);
        cmd
    }

    pub fn java_env(&self, cmd: &mut Command) {
        let path = std::env::var_os("PATH").unwrap_or_default();
        let mut paths = vec![self.jdk().join("bin")];
        paths.extend(std::env::split_paths(&path));
        cmd.env("JAVA_HOME", self.jdk())
            .env("PATH", std::env::join_paths(paths).unwrap_or(path));
    }
}

/// Runs a `cargo xtask fuzz` command
pub fn run(root_override: Option<&Path>, command: FuzzCommand) -> Result<std::process::ExitCode> {
    let checkout = || util::repo_root(root_override);
    match command {
        FuzzCommand::Adapter(a) => {
            let opts = adapter::AdapterOpts {
                warpspec: adapter::WarpspecBin::resolve(&a.warpspec)?,
                cache_dir: a.cache_dir,
                timeout: Duration::from_secs(a.timeout),
                archive: a.archive,
            };
            let outcome = if a.tlc {
                adapter::check_tlc(
                    &opts,
                    &a.cfg,
                    &a.module,
                    adapter::TlcSeedOpts {
                        seed: a.tlc_seed,
                        fp: a.tlc_fp,
                    },
                )?
            } else {
                adapter::check(&opts, &a.cfg, &a.module)?
            };
            print!("{}", outcome.render());
            return Ok(std::process::ExitCode::from(outcome.exit_code()));
        }
        FuzzCommand::Setup(t) => setup::setup(&t.dir()?)?,
        FuzzCommand::Diff(a) => {
            if !diff::diff(&checkout()?, &a)? {
                return Ok(std::process::ExitCode::FAILURE);
            }
        }
        FuzzCommand::Promoted(a) => {
            if !promoted::run(&checkout()?, &a)? {
                return Ok(std::process::ExitCode::FAILURE);
            }
        }
        FuzzCommand::DiffPlan(a) => {
            println!("{}", serde_json::to_string(&diff::shards::plan(&a))?);
        }
        FuzzCommand::DiffCases(a) => {
            let count = diff::shards::cases(&a)?;
            util::say(&format!("fuzz diff: all {count} cases ran once"));
        }
        FuzzCommand::Minimize(a) => {
            diff::minimize_files(&checkout()?, &a)?;
        }
        FuzzCommand::Init(a) => {
            init(&checkout()?, &a)?;
        }
        FuzzCommand::Run(a) => {
            checkout()?;
            let tools = Tools::installed(a.tools.dir()?)?;
            let mut cmd = tools.fuzztla();
            cmd.arg("run")
                .arg(format!("--corpus={}", a.corpus.display()))
                .arg(format!("--max-cpus={}", a.max_cpus));
            if a.r#continue {
                cmd.arg("--continue");
            }
            util::run_checked(&mut cmd)?;
        }
        FuzzCommand::Report(a) => {
            let (tools, corpus, out) = a.resolve(&checkout()?)?;
            let summary = corpus::report(&tools, &corpus, &out)?;
            util::say(&summary.to_string());
        }
        FuzzCommand::Recheck(a) => {
            let (tools, corpus, out) = a.resolve(&checkout()?)?;
            let summary = corpus::recheck(&tools, &corpus, &out)?;
            util::say(&summary);
        }
        FuzzCommand::Extract(a) => {
            checkout()?;
            let tools = Tools::installed(a.tools.dir()?)?;
            let corpus = util::absolute(&a.corpus)?;
            let entry = corpus::Corpus::read(&corpus)?.find(&a.hash)?;
            corpus::extract(&tools, &corpus, &entry, &a.out)?;
            util::say(&format!("{} -> {}", entry.hash, a.out.display()));
        }
        FuzzCommand::MatrixPlan(a) => {
            let plan = matrix::plan(a.total_entries, a.shards, a.seed, &a.fuzztla_ref)?;
            println!("{}", serde_json::to_string(&plan)?);
        }
        FuzzCommand::MatrixShard(a) => {
            let summary = matrix::run_shard(&a)?;
            util::say(&format!(
                "shard {}/{}: {} entries ({} TLC-valid: {} agree, {} refused, {} disagree, {} fault)",
                summary.shard_index,
                summary.shard_count,
                summary.entries,
                summary.tlc_valid_entries,
                summary.tlc_valid_agree,
                summary.tlc_valid_refused,
                summary.tlc_valid_disagree,
                summary.fault,
            ));
        }
        FuzzCommand::MatrixAggregate(a) => {
            let agg = matrix::aggregate(&a)?;
            util::say(&format!(
                "aggregate: {}/{} shards, {} entries ({} TLC-valid: {} agree, {} refused, {} disagree, {} fault) -> {}",
                agg.shards_found,
                agg.shards_expected,
                agg.total_entries,
                agg.tlc_valid_entries,
                agg.tlc_valid_agree,
                agg.tlc_valid_refused,
                agg.tlc_valid_disagree,
                agg.total_fault,
                if agg.passed { "PASS" } else { "FAIL" },
            ));
            if !agg.passed {
                return Ok(std::process::ExitCode::FAILURE);
            }
        }
    }
    Ok(std::process::ExitCode::SUCCESS)
}

fn init(root: &Path, a: &InitArgs) -> Result<()> {
    let tools = Tools::installed(a.tools.dir()?)?;
    let corpus = util::absolute(&a.corpus)?;
    if corpus.exists() {
        bail!("{} exists; pick a new corpus directory", corpus.display());
    }
    let warpspec = util::absolute(&match &a.warpspec {
        Some(w) => w.clone(),
        None => util::cache_dir()?.join("target-fuzz/release/warpspec"),
    })?;
    if !warpspec.is_file() {
        bail!(
            "{} is missing; build it with `CARGO_TARGET_DIR=~/.cache/tla-gpu/target-fuzz cargo build --release -p warpspec`",
            warpspec.display()
        );
    }
    let parent = corpus
        .parent()
        .ok_or_else(|| eyre!("{} has no parent", corpus.display()))?;
    fs::create_dir_all(parent)?;
    let cache = util::cache_dir()?.join("fuzz-warpspec-cache");
    // FuzzTLA copies the adapter, this binary, into the corpus; warpspec is copied here,
    // so a rebuild during the run cannot change the checker halfway
    let name = corpus.file_name().unwrap_or_default().to_string_lossy();
    let bin = bin_dir(&corpus);
    fs::create_dir_all(&bin)?;
    let pin = |from: &Path, file: &str| -> Result<PathBuf> {
        let to = bin.join(file);
        fs::copy(from, &to).wrap_err_with(|| format!("copy {}", from.display()))?;
        Ok(to)
    };
    let xtask = std::env::current_exe()?;
    let warpspec = pin(&warpspec, "warpspec")?;
    let generic = parent.join(format!("{name}-warpspec.toml"));
    fs::write(
        &generic,
        generic_table(
            &xtask,
            &warpspec,
            &cache,
            &archive_dir(&corpus),
            a.warpspec_timeout,
        ),
    )?;

    let mut cmd = tools.fuzztla();
    cmd.args(["init", "--how=pbt"])
        .arg(format!("--corpus={}", corpus.display()))
        .arg(format!("--generic={}", generic.display()));
    util::run_checked(&mut cmd)?;

    let config = corpus.join("config.toml");
    let mut text = fs::read_to_string(&config)?;
    let mut settings = vec![
        ("workflow", "max_entries", a.max_entries.to_string()),
        (
            "workflow",
            "checkers",
            r#"["tlc", "apalache", "generic"]"#.to_string(),
        ),
        // FuzzTLA gives warpspec's builds this long; the adapter's own limit is shorter, so
        // it stops warpspec's process group first
        (
            "workflow.generic",
            "timeout_sec",
            (a.warpspec_timeout + 60).to_string(),
        ),
        // the whole invocation, rustc included, runs in this memory scope
        ("workflow.generic", "max_heap_mb", "8192".to_string()),
        (
            "workflow.generic",
            "workers",
            a.warpspec_workers.to_string(),
        ),
        (
            "workflow.apalache",
            "workers",
            a.apalache_workers.to_string(),
        ),
        ("mutator", "generation_size", a.generation_size.to_string()),
    ];
    if !a.labels {
        settings.push((
            "generator",
            "ignore",
            r#"["unbound", "exotic", "label"]"#.to_string(),
        ));
    }
    for (section, key, value) in &settings {
        text = set_key(&text, section, key, value)?;
    }
    if let Some(seed) = a.seed {
        text = set_key(&text, "seeds", "generator", &seed.to_string())?;
    }
    fs::write(&config, text)?;
    util::say(&format!(
        "corpus {} checks TLC, Apalache and warpspec ({}); adapter cache {}; checkout {}",
        corpus.display(),
        warpspec.display(),
        cache.display(),
        root.display()
    ));
    Ok(())
}

/// The `[generic]` table naming the adapter as a TLC-compatible checker
fn generic_table(
    xtask: &Path,
    warpspec: &Path,
    cache: &Path,
    archive: &Path,
    timeout: u64,
) -> String {
    let q = |p: &Path| format!("{:?}", p.display().to_string());
    format!(
        "# warpspec through `cargo xtask fuzz adapter`, compared with TLC (FuzzTLA ADR 0033)\n\
         [generic]\n\
         name = \"warpspec\"\n\
         compatibility = \"tlc\"\n\
         executable = {}\n\
         arguments = [\"fuzz\", \"adapter\", \"--warpspec\", {}, \"--cache-dir\", {}, \"--timeout\", \"{timeout}\", \"--archive\", {}, \"{{config}}\", \"{{module}}\"]\n\
         # warpspec does not read the Apalache and Variants modules\n\
         apalache = false\n",
        q(xtask),
        q(warpspec),
        q(cache),
        q(archive)
    )
}

/// `text` with `key = value` set in its `[section]` table, replacing a commented or set line
pub(crate) fn set_key(text: &str, section: &str, key: &str, value: &str) -> Result<String> {
    let header = format!("[{section}]");
    let mut out = Vec::new();
    let mut inside = false;
    let mut done = false;
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with('[') {
            if inside && !done {
                // the table has no such key; add it at the table's end
                out.push(format!("{key} = {value}"));
                done = true;
            }
            inside = trimmed == header;
        }
        let bare = trimmed.trim_start_matches('#').trim_start();
        let is_key = bare
            .strip_prefix(key)
            .is_some_and(|r| r.trim_start().starts_with('='));
        if inside && !done && is_key {
            out.push(format!("{key} = {value}"));
            done = true;
            continue;
        }
        out.push(line.to_string());
    }
    if inside && !done {
        out.push(format!("{key} = {value}"));
        done = true;
    }
    if !done {
        bail!("config.toml has no [{section}] table");
    }
    Ok(out.join("\n") + "\n")
}

/// Reads a whole file, naming it on failure
pub fn read(path: &Path) -> Result<String> {
    fs::read_to_string(path).wrap_err_with(|| format!("read {}", path.display()))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn set_key_replaces_only_inside_its_table() {
        let text = "[a]\nworkers = 1\n[b]\nworkers = 2\n# max_entries = 5\n[c]\n";
        let t = set_key(text, "b", "workers", "9").unwrap();
        let t = set_key(&t, "b", "max_entries", "7").unwrap();
        let t = set_key(&t, "c", "x", "1").unwrap();
        assert_eq!(
            t,
            "[a]\nworkers = 1\n[b]\nworkers = 9\nmax_entries = 7\n[c]\nx = 1\n"
        );
        assert!(set_key(text, "d", "x", "1").is_err());
    }
}
