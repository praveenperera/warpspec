mod probe;

use std::collections::BTreeSet;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::{Duration, Instant};

use clap::{CommandFactory, FromArgMatches, Parser};
use color_eyre::eyre::{Context, Result, ensure, eyre};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use xtask::cli::{self, Cli};
use xtask::fuzz::diff::{self, Case, Check, CheckResult, Session};
use xtask::fuzz::oracle::{CpuBackend, WsMode};
use xtask::fuzz::templates::Template;
use xtask::util;
use xtask::verify::trace_validate::{tools_dir, warpspec_bin};

use probe::{Manifest, Probe};

/// Check compiler admission, execution, feature combinations and interpreter scaling
#[derive(Parser)]
#[command(name = "sentinel")]
struct Options {
    /// Run the whole inventory (default without a diff)
    #[arg(long, conflicts_with_all = ["base","changed_files"])]
    all: bool,
    /// Select changes from the merge base with this revision to HEAD
    #[arg(long, conflicts_with = "changed_files")]
    base: Option<String>,
    /// Repository-relative paths, separated by spaces or commas
    #[arg(long, num_args=1.., value_delimiter=',')]
    changed_files: Vec<String>,
    #[arg(long)]
    warpspec: Option<PathBuf>,
    #[arg(long)]
    cache_dir: Option<PathBuf>,
    #[arg(long)]
    github_annotations: bool,
    /// Compare targeted adversarial cases against TLC
    #[arg(long)]
    with_fuzz: bool,
    /// Run the differential checks separately from the fixed cases
    #[arg(long, requires = "with_fuzz")]
    fuzz_only: bool,
    /// Replay one adversarial template at a specific case index
    #[arg(long, value_enum, requires = "index")]
    sample: Option<Template>,
    #[arg(long, requires = "sample")]
    index: Option<u64>,
    #[arg(long, default_value_t=45, value_parser=clap::value_parser!(u64).range(1..=180))]
    fuzz_budget_secs: u64,
}

pub fn run() -> Result<ExitCode> {
    let mut args = Cli::command().subcommand(Options::command()).get_matches();
    if let Some(("sentinel", sub)) = args.subcommand() {
        let root = util::repo_root(args.get_one::<PathBuf>("root").map(PathBuf::as_path))?;
        return Options::from_arg_matches(sub)?.run(&root);
    }
    cli::run(Cli::from_arg_matches_mut(&mut args)?)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
enum Area {
    Core,
    Projection,
    Symmetry,
    Temporal,
    Finalize,
    Closures,
}

impl Area {
    const ALL: [Self; 6] = [
        Self::Core,
        Self::Projection,
        Self::Symmetry,
        Self::Temporal,
        Self::Finalize,
        Self::Closures,
    ];

    fn select(files: &[String]) -> BTreeSet<Self> {
        use Area::*;
        let mut areas = BTreeSet::new();
        for path in files {
            let file = path.trim_start_matches("./");
            if file.starts_with("docs/")
                || file.ends_with(".md")
                    && !file.starts_with("crates/")
                    && !file.starts_with("src/")
            {
                continue;
            }
            if file.starts_with("crates/tableau/") || file.starts_with("crates/live/") {
                areas.insert(Temporal);
                continue;
            }
            if file.starts_with("src/")
                || file.starts_with("crates/gen/")
                || file.starts_with("crates/lir/")
                || file.starts_with("crates/interp/")
                || file.starts_with("crates/cranelift/")
            {
                areas.insert(Core);
                if file.starts_with("crates/interp/") {
                    areas.insert(Closures);
                }
                for (area, keywords) in [
                    (
                        Projection,
                        &["view", "action", "constraint", "alias", "trace"][..],
                    ),
                    (Symmetry, &["symmetr", "orbit"]),
                    (Temporal, &["live", "temporal", "fair", "tableau"]),
                    (Finalize, &["post", "final", "report", "effect"]),
                ] {
                    if keywords.iter().any(|key| file.contains(key)) {
                        areas.insert(area);
                    }
                }
                if file.starts_with("src/")
                    || [
                        "search", "lower", "schema", "dispatch", "load", "config", "check/",
                        "lib.rs",
                    ]
                    .iter()
                    .any(|key| file.contains(key))
                {
                    areas.extend(Self::ALL);
                }
            } else {
                areas.extend(Self::ALL);
            }
        }
        areas
    }

    fn family(self) -> (Template, &'static str, [u64; 2]) {
        match self {
            Self::Core => (Template::LazyFunction, "crates/gen/specialize", [0, 1]),
            Self::Projection => (Template::PrunedAction, "src/dispatch", [1, 2]),
            Self::Symmetry => (Template::Symmetry, "crates/interp/symmetry", [0, 1]),
            Self::Temporal => (Template::Temporal, "crates/tableau", [0, 2]),
            Self::Finalize => (Template::ModuleOverrides, "crates/sema", [0, 1]),
            Self::Closures => (Template::StoredFunction, "crates/interp/closures", [0, 2]),
        }
    }
}

struct Cache {
    dir: PathBuf,
    binary: Sha256,
}

impl Cache {
    fn new(dir: PathBuf, bin: &Path) -> Result<Self> {
        fs::create_dir_all(&dir)?;
        let mut binary = Sha256::new();
        io::copy(&mut fs::File::open(bin)?, &mut binary)?;
        Ok(Self { dir, binary })
    }

    fn key(&self, config: impl Serialize, files: &[(String, Vec<u8>)]) -> Result<PathBuf> {
        let mut hash = Sha256::new();
        hash.update(b"sentinel-v1");
        hash.update(self.binary.clone().finalize());
        hash.update(serde_json::to_vec(&config)?);
        for (name, content) in files {
            hash.update(Sha256::digest(name));
            hash.update(Sha256::digest(content));
        }
        Ok(self.dir.join(format!("{:x}", hash.finalize())))
    }
}

#[derive(Clone, Copy)]
enum Success {
    Passed,
    Reused,
}

fn fixed(
    cache: Option<&Cache>,
    source: &Path,
    config: impl Serialize,
    names: &[String],
    check: impl FnOnce(&Path) -> Result<()>,
) -> Result<Success> {
    let files = names
        .iter()
        .map(|name| {
            ensure!(
                name.split_once('.')
                    .is_some_and(|(stem, ext)| !stem.is_empty()
                        && stem.bytes().all(|c| c.is_ascii_alphanumeric())
                        && matches!(ext, "tla" | "cfg")),
                "invalid fixture name {name}"
            );
            let path = source.join(name);
            Ok((
                name.clone(),
                fs::read(&path).wrap_err_with(|| path.display().to_string())?,
            ))
        })
        .collect::<Result<Vec<_>>>()?;
    let entry = cache.map(|c| c.key(config, &files)).transpose()?;
    if let Some(path) = &entry
        && path.try_exists()?
        && fs::read(path)? == b"passed\n"
    {
        return Ok(Success::Reused);
    }
    let dir = tempfile::tempdir()?;
    for (name, content) in files {
        fs::write(dir.path().join(name), content)?;
    }
    check(dir.path())?;
    if let Some(path) = entry {
        fs::write(path, b"passed\n")?;
    }
    Ok(Success::Passed)
}

#[derive(Default)]
struct Summary {
    passed: usize,
    reused: usize,
    failures: Vec<(String, String)>,
    annotate: bool,
}

impl Summary {
    fn record(&mut self, owner: &str, name: &str, repro: &str, result: Result<Success>) {
        match result {
            Ok(Success::Passed) => {
                self.passed += 1;
                println!("PASS {name} ({owner})");
            }
            Ok(Success::Reused) => {
                self.reused += 1;
                println!("REUSED {name} ({owner})");
            }
            Err(error) => {
                let message = format!("{owner} {name}: {error:#} | repro: {repro}");
                eprintln!("FAIL {}", message.replace(['\r', '\n'], " "));
                if self.annotate {
                    let escaped = |s: &str| {
                        s.replace('%', "%25")
                            .replace('\n', "%0A")
                            .replace('\r', "%0D")
                    };
                    let title = escaped(&format!("{owner} {name}"))
                        .replace(':', "%3A")
                        .replace(',', "%2C");
                    eprintln!("::error title={title}::{}", escaped(&message));
                }
                self.failures.push((owner.into(), name.into()));
            }
        }
    }

    fn finish(self) -> Result<ExitCode> {
        let mut text = format!(
            "| Passed | Reused | Failed |\n|---:|---:|---:|\n| {} | {} | {} |\n",
            self.passed,
            self.reused,
            self.failures.len()
        );
        if !self.failures.is_empty() {
            text.push_str("\n| Owner | Failed probe |\n|---|---|\n");
            for (owner, name) in &self.failures {
                text.push_str(&format!("| {owner} | {name} |\n"));
            }
        }
        println!("{text}");
        if let Some(path) = std::env::var_os("GITHUB_STEP_SUMMARY") {
            writeln!(
                fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(path)?,
                "### WarpSpec sentinel\n\n{text}"
            )?;
        }
        Ok(if self.failures.is_empty() {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        })
    }
}

impl Options {
    fn areas(&self, root: &Path) -> Result<BTreeSet<Area>> {
        if let Some(base) = &self.base {
            let out = Command::new("git")
                .current_dir(root)
                .args([
                    "diff",
                    "--name-only",
                    "--no-renames",
                    "-z",
                    "--end-of-options",
                    &format!("{base}...HEAD"),
                    "--",
                ])
                .output()?;
            ensure!(
                out.status.success(),
                "git diff: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            let files = String::from_utf8(out.stdout)?
                .split_terminator('\0')
                .map(String::from)
                .collect::<Vec<_>>();
            Ok(Area::select(&files))
        } else if self.changed_files.is_empty() {
            Ok(Area::ALL.into())
        } else {
            Ok(Area::select(&self.changed_files))
        }
    }

    fn run(self, root: &Path) -> Result<ExitCode> {
        let areas = self.areas(root)?;
        let bin = warpspec_bin(root, self.warpspec.clone())?;
        if let (Some(family), Some(index)) = (self.sample, self.index) {
            sample(root, &bin, family, index)?;
            return Ok(ExitCode::SUCCESS);
        }
        let mut summary = Summary {
            annotate: self.github_annotations,
            ..Default::default()
        };
        let repro = format!(
            "cargo xtask sentinel --all --warpspec '{}'",
            bin.display().to_string().replace('\'', "'\\''")
        );
        println!("Affected: {areas:?}");
        if !self.fuzz_only {
            let source = root.join("specs/sentinel");
            let manifest: Manifest =
                serde_json::from_slice(&fs::read(source.join("manifest.json"))?)?;
            let cache = self
                .cache_dir
                .clone()
                .map(|dir| Cache::new(dir, &bin))
                .transpose()?;
            for model in manifest.models.iter().filter(|m| areas.contains(&m.area)) {
                let files = [format!("{}.tla", model.name), format!("{}.cfg", model.name)];
                for probe in Probe::ALL {
                    let result = fixed(cache.as_ref(), &source, (model, probe), &files, |dir| {
                        model.check(&bin, dir, probe)
                    });
                    summary.record(
                        &model.owner,
                        &format!("{}/{probe:?}", model.name),
                        &repro,
                        result,
                    );
                }
            }
            if areas.contains(&Area::Closures) {
                let scale = manifest.scaling;
                let files = [
                    format!("{}.tla", scale.name),
                    format!("{}.cfg", scale.small.cfg),
                    format!("{}.cfg", scale.large.cfg),
                ];
                let result = fixed(cache.as_ref(), &source, &scale, &files, |dir| {
                    scale.check(&bin, dir)
                });
                summary.record(
                    &scale.owner,
                    &format!("{}/scaling", scale.name),
                    &repro,
                    result,
                );
            }
        }
        if self.with_fuzz && !areas.is_empty() {
            let repro = format!(
                "{repro} --with-fuzz --fuzz-only --fuzz-budget-secs {}",
                self.fuzz_budget_secs
            );
            if let Err(err) = self.fuzz(root, &bin, areas, &repro, &mut summary) {
                summary.record("xtask/fuzz", "differential", &repro, Err(err));
            }
        }
        summary.finish()
    }

    fn fuzz(
        &self,
        root: &Path,
        bin: &Path,
        areas: BTreeSet<Area>,
        repro: &str,
        summary: &mut Summary,
    ) -> Result<()> {
        let deadline = Instant::now() + Duration::from_secs(self.fuzz_budget_secs);
        let jar = std::env::var_os("TLA2TOOLS_JAR")
            .map(PathBuf::from)
            .unwrap_or(tools_dir(root, None)?.join("tla2tools.jar"));
        if !jar.is_file() && !self.fuzz_only {
            println!("SKIP differential fuzz: {} missing", jar.display());
            return Ok(());
        }
        ensure!(jar.is_file(), "missing TLC jar {}", jar.display());
        for sample in 0..2 {
            for &area in &areas {
                let (family, owner, indices) = area.family();
                let index = indices[sample];
                let name = format!("fuzz/{}/{index}", family.label());
                let mut cmd = Command::new(std::env::current_exe()?);
                cmd.arg("--root")
                    .arg(root)
                    .args(["sentinel", "--warpspec"])
                    .arg(bin)
                    .args(["--sample", family.label(), "--index", &index.to_string()])
                    .env("TLA2TOOLS_JAR", &jar);
                let remaining = deadline.saturating_duration_since(Instant::now());
                ensure!(!remaining.is_zero(), "budget exhausted before {name}");
                let result = util::capture(&mut cmd, Some(remaining)).and_then(|out| {
                    let util::Waited::Done(out) = out else {
                        return Err(eyre!("fuzz budget expired"));
                    };
                    ensure!(out.status.success(), "{}", out.both().trim());
                    Ok(Success::Passed)
                });
                let command = format!("{repro} --sample {} --index {index}", family.label());
                summary.record(owner, &name, &command, result);
            }
        }
        Ok(())
    }
}

fn sample(root: &Path, bin: &Path, family: Template, index: u64) -> Result<()> {
    let cache = tempfile::tempdir()?;
    let jar = std::env::var_os("TLA2TOOLS_JAR").map(PathBuf::from);
    let tools = tools_dir(root, None)?;
    let oracles = diff::oracles(
        tools.parent().unwrap_or(root),
        Some(bin),
        jar.as_deref(),
        Path::new("java"),
        cache.path().to_owned(),
        5,
    )?;
    let seed = family.case_seed(42, index);
    let dir = tempfile::tempdir()?;
    Case::generate(family, seed).0.write(dir.path())?;
    let mut session = Session::for_spec(&oracles, dir.path(), diff::dfid_depth(seed));
    let result = session.check(Check::Jit)?;
    let run = session
        .made(WsMode::Backend(CpuBackend::Jit))
        .ok_or_else(|| eyre!("no JIT execution: {result:?}"))?;
    ensure!(
        result == CheckResult::Agree && run.backend.as_deref() == Some("jit") && !run.fallback,
        "expected TLC agreement on jit, got {result:?}, engine={:?} fallback={} {}",
        run.backend,
        run.fallback,
        run.detail
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn selection_unions_affected_families_and_keeps_core() {
        let select = |path: &str| Area::select(&[path.to_string()]);
        for path in [
            "crates/gen/src/value.rs",
            "crates/lir/src/traced.rs",
            "crates/interp/src/eval.rs",
            "src/dispatch.rs",
        ] {
            assert!(select(path).contains(&Area::Core));
        }
        assert_eq!(
            select("crates/tableau/src/lib.rs"),
            BTreeSet::from([Area::Temporal])
        );
        let areas = Area::select(&[
            "crates/interp/src/eval/closures.rs".into(),
            "crates/gen/src/pipeline/view.rs".into(),
        ]);
        assert_eq!(
            areas.into_iter().map(|a| a.family().0).collect::<Vec<_>>(),
            [
                Template::LazyFunction,
                Template::PrunedAction,
                Template::StoredFunction
            ]
        );
        assert_eq!(select("Cargo.lock"), Area::ALL.into());
        assert!(select("docs/cli.md").is_empty());
    }

    #[test]
    fn only_identical_successful_probes_are_reused() -> Result<()> {
        let dir = tempfile::tempdir()?;
        let source = dir.path();
        let bin = source.join("binary");
        fs::write(&bin, "one")?;
        let cache = || Cache::new(source.join("entries"), &bin);
        let names = ["X.tla".to_string(), "X.cfg".to_string()];
        for file in &names {
            fs::write(source.join(file), "input")?;
        }
        let attempt = |probe, pass| {
            fixed(Some(&cache()?), source, probe, &names, |_| {
                ensure!(pass, "probe failed");
                Ok(())
            })
        };
        assert!(attempt(Probe::Build, false).is_err());
        assert!(matches!(attempt(Probe::Build, true)?, Success::Passed));
        assert!(matches!(attempt(Probe::Build, false)?, Success::Reused));
        assert!(matches!(attempt(Probe::Jit, true)?, Success::Passed));
        for file in [source.join("X.cfg"), source.join("X.tla"), bin.clone()] {
            fs::write(file, "changed")?;
            assert!(matches!(attempt(Probe::Jit, true)?, Success::Passed));
        }
        Ok(())
    }
}
