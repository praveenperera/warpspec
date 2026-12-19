//! The generator runs: `cargo xtask gen models` checks `model/gen/`, and `cargo xtask
//! gen sweep` tries every corpus model and writes `results/gen/sweep.tsv`

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;
use std::time::Duration;

use color_eyre::eyre::{Result, bail, eyre};
use regex::Regex;
use sha2::{Digest, Sha256};
use tempfile::TempDir;
use warpspec_syntax::{Library, check_file};

use crate::util::{self, Waited, capture, merged_now, py_splitlines, py_strip, say, strip_ansi};

#[path = "gen/catalog.rs"]
mod catalog;
pub use catalog::{GEN_MODELS, GenModel};

/// Build the CLI that owns the verified generator
pub fn build_generator(root: &Path, target: &Path) -> Result<PathBuf> {
    let target = util::absolute(target)?;
    let status = Command::new("cargo")
        .current_dir(root)
        .args([
            "build",
            "--locked",
            "--release",
            "--bin",
            "warpspec",
            "--target-dir",
        ])
        .arg(&target)
        .status()?;
    if !status.success() {
        bail!("build warpspec: {status}")
    }
    Ok(target
        .join("release")
        .join(format!("warpspec{}", std::env::consts::EXE_SUFFIX)))
}

/// Where `gen models` writes and what it does with the files
#[derive(Clone, Debug)]
pub struct ModelsOpts {
    /// An external inline generator for a separate comparison or output tree
    pub gen_bin: Option<PathBuf>,
    /// The generator's cargo target directory (`GEN_TARGET`)
    pub target: PathBuf,
    /// Write into this directory outside `model/gen`
    pub out: Option<PathBuf>,
    /// Generate into a scratch directory and fail on any file that differs from `model/gen`
    pub check: bool,
}

/// The kernel fixtures include a trace ABI and inline expansion the CLI does not
/// regenerate. Bind each snapshot to its sources, configuration and catalog options
fn snapshots(root: &Path, committed: &Path) -> Result<()> {
    let mut records = String::new();
    for g in GEN_MODELS {
        let source = root.join("specs").join(g.dir);
        let staged = g.stage_sources(&source)?;
        let dir = staged.as_ref().map_or(source.as_path(), TempDir::path);
        let checked = check_file(
            &dir.join(g.spec),
            &Library::new(vec![
                root.join("crates/modules/CommunityModules"),
                root.join("crates/modules/tlapm"),
                root.join("crates/modules/tla2tools"),
            ]),
        );
        if !checked.accepted() {
            bail!(
                "{}: cannot resolve fixture sources: {:?}",
                g.name,
                checked.errors()
            );
        }
        let mut hash = Sha256::new();
        let mut field = |part: &[u8]| {
            hash.update((part.len() as u64).to_le_bytes());
            hash.update(part);
        };
        for arg in [g.dir, g.spec, g.cfg]
            .into_iter()
            .chain(g.extra.iter().copied())
        {
            field(arg.as_bytes());
        }
        for module in checked.sources() {
            field(module.name.as_bytes());
            field(module.text.as_bytes());
        }
        field(&fs::read(dir.join(g.cfg))?);
        field(&fs::read(committed.join(format!("{}.rs", g.name)))?);
        records.push_str(&format!("{:x}  {}.rs\n", hash.finalize(), g.name));
    }
    let expected = fs::read_to_string(root.join("model/builtins.sha256"))?;
    if expected != records {
        for (g, record) in GEN_MODELS.iter().zip(records.lines()) {
            if !expected.lines().any(|line| line == record) {
                eprintln!("changed kernel fixture or inputs: {}", g.name);
            }
        }
        bail!("built-in fixtures do not match model/builtins.sha256");
    }
    for entry in fs::read_dir(committed)? {
        let name = entry?.file_name();
        if !GEN_MODELS
            .iter()
            .any(|g| name == format!("{}.rs", g.name).as_str())
        {
            bail!("unexpected entry in model/gen: {}", name.to_string_lossy());
        }
    }
    Ok(())
}

/// Check the built-in kernel fixtures or run a separate, compatible fixture generator
pub fn models(root: &Path, opts: &ModelsOpts) -> Result<bool> {
    let committed = root.join("model/gen");
    let Some(bin) = &opts.gen_bin else {
        snapshots(root, &committed)?;
        if let Some(out) = &opts.out {
            fs::create_dir_all(out)?;
            if out.canonicalize()?.starts_with(committed.canonicalize()?) {
                bail!("output must be outside model/gen");
            }
            for g in GEN_MODELS {
                let file = format!("{}.rs", g.name);
                util::copy(&committed.join(&file), &out.join(file))?;
            }
        }
        say(&format!(
            "{} built-in model snapshots verified",
            GEN_MODELS.len()
        ));
        return Ok(true);
    };
    let bin = util::absolute(bin)?;
    let out = match (&opts.out, opts.check) {
        (Some(o), _) => util::absolute(o)?,
        (None, true) => util::absolute(&opts.target)?.join("gen-models-check"),
        (None, false) => bail!("an external generator requires --out or --check"),
    };
    fs::create_dir_all(&out)?;
    if out.canonicalize()?.starts_with(committed.canonicalize()?) {
        bail!("the built-in kernel snapshots cannot be overwritten");
    }
    let mut failed = false;
    for g in GEN_MODELS {
        let source = root.join("specs").join(g.dir);
        let staged = g.stage_sources(&source)?;
        let mut cmd = Command::new(&bin);
        cmd.args([g.spec, g.cfg])
            .arg(out.join(format!("{}.rs", g.name)))
            .arg("--inline")
            .args(g.extra);
        cmd.current_dir(staged.as_ref().map_or(source.as_path(), TempDir::path));
        let (status, log) = merged_now(&mut cmd)?;
        // as `log=$(...)` did: trailing newlines go, and an empty log is one empty line
        let log = log.trim_end_matches('\n');
        if !status.success() {
            eprintln!("{}: {log}", g.name);
            failed = true;
        }

        for line in log.split('\n').filter(|l| !l.starts_with("note:")) {
            say(line);
        }
    }

    if opts.check && !failed {
        let mut differ = Vec::new();
        for g in GEN_MODELS {
            let file = format!("{}.rs", g.name);
            let fresh = fs::read(out.join(&file))?;
            if fs::read(committed.join(&file)).ok().as_deref() != Some(fresh.as_slice()) {
                differ.push(file);
            }
        }

        for entry in fs::read_dir(&committed)? {
            let name = entry?.file_name().to_string_lossy().into_owned();
            if name.ends_with(".rs") && !GEN_MODELS.iter().any(|g| format!("{}.rs", g.name) == name)
            {
                differ.push(format!("{name} (in model/gen but not generated)"));
            }
        }

        for d in &differ {
            eprintln!("differs from model/gen: {d}");
        }

        if differ.is_empty() {
            say(&format!("{} models match model/gen", GEN_MODELS.len()));
        }

        failed = !differ.is_empty();
    }

    Ok(!failed)
}

/// How a corpus model fared with the generator
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GenOutcome {
    /// It generated; the detail is the generator's first line
    Ok(String),
    /// The generator refused it; the detail is its reason
    Rejected(String),
    /// The generator ran past the limit
    Timeout(u64),
}

impl GenOutcome {
    /// The outcome column
    pub fn label(&self) -> &'static str {
        match self {
            Self::Ok(_) => "ok",
            Self::Rejected(_) => "rejected",
            Self::Timeout(_) => "timeout",
        }
    }

    /// The detail column, before tabs are replaced and it is cut to 300 characters
    pub fn detail(&self) -> String {
        match self {
            Self::Ok(d) | Self::Rejected(d) => d.clone(),
            Self::Timeout(secs) => format!("over {secs} s"),
        }
    }
}

static REASON: LazyLock<Regex> = LazyLock::new(|| Regex::new(r"0: (.*)").expect("static regex"));

/// Parses a generator run's exit and output (stdout then stderr) into its outcome
pub fn gen_outcome(success: bool, output: &str) -> GenOutcome {
    let text = strip_ansi(output);
    let stripped = py_strip(&text);
    if success {
        let first = py_splitlines(stripped).first().copied().unwrap_or("");
        let detail = first.split_once(": ").map_or(first, |(_, rest)| rest);
        return GenOutcome::Ok(detail.to_string());
    }

    match REASON.captures(&text) {
        Some(c) => GenOutcome::Rejected(c[1].to_string()),
        None => GenOutcome::Rejected(util::last_chars(stripped, 200).to_string()),
    }
}

/// One row of `results/gen/sweep.tsv`
#[derive(Clone, Debug)]
pub struct SweepRow {
    /// The cfg path as the manifest writes it
    pub cfg: String,
    /// How the generator fared
    pub outcome: GenOutcome,
    /// TLC's distinct states from the manifest, if recorded
    pub tlc_distinct: Option<String>,
}

impl SweepRow {
    /// The TSV line
    pub fn line(&self) -> String {
        let detail = self.outcome.detail().replace('\t', " ");
        format!(
            "{}\t{}\t{}\t{}",
            self.cfg,
            self.outcome.label(),
            self.tlc_distinct.as_deref().unwrap_or(""),
            util::first_chars(&detail, 300)
        )
    }
}

/// The header of `results/gen/sweep.tsv`
pub const SWEEP_HEADER: &str = "cfg\toutcome\ttlc_distinct\tdetail";

/// `cargo xtask gen sweep`: runs the generator (with `--skip-liveness`, so a model with
/// PROPERTY entries counts as generated for its safety part) on every exhaustive-search
/// model the tlaplus/Examples manifests list, and writes one row per model to `out`
pub fn sweep(root: &Path, gen_bin: &Path, out: &Path, limit: Duration) -> Result<()> {
    let gen_bin = util::absolute(gen_bin)?;
    let ex = root.join("corpus/examples");
    let mut rows = Vec::new();
    for man in util::corpus_manifests(root)? {
        for model in util::load_manifest(&ex, &man)? {
            if !model.exhaustive {
                continue;
            }

            let spec_dir = model
                .spec
                .parent()
                .ok_or_else(|| eyre!("{}: spec path has no directory", model.cfg_path))?;
            let spec_name = model
                .spec
                .file_name()
                .ok_or_else(|| eyre!("{}: spec path has no file name", model.cfg_path))?;
            let mut cmd = Command::new(&gen_bin);
            cmd.arg("__gen")
                .arg(spec_name)
                .arg(&model.cfg)
                .arg("/dev/null")
                .arg("--skip-liveness")
                .current_dir(spec_dir);
            let outcome = match capture(&mut cmd, Some(limit))? {
                Waited::Done(c) => gen_outcome(c.status.success(), &c.both()),
                Waited::TimedOut => GenOutcome::Timeout(limit.as_secs()),
            };
            rows.push(SweepRow {
                cfg: model.cfg_path.clone(),
                outcome,
                tlc_distinct: model.distinct_text.clone(),
            });
        }
    }

    let mut lines = vec![SWEEP_HEADER.to_string()];
    lines.extend(rows.iter().map(SweepRow::line));
    util::write_lines(out, &lines)?;
    let ok = rows
        .iter()
        .filter(|r| matches!(r.outcome, GenOutcome::Ok(_)))
        .count();
    say(&format!("{ok}/{} generated; {}", rows.len(), out.display()));
    Ok(())
}

#[cfg(test)]
mod tests {
    use std::fs;

    use super::GEN_MODELS;

    #[test]
    fn hanoi_stages_only_its_four_sources_and_requires_each_one() {
        let hanoi = GEN_MODELS.iter().find(|g| g.name == "trace_hanoi").unwrap();
        let source = tempfile::tempdir().unwrap();
        let files = ["MC.tla", "MC.cfg", "Hanoi.tla", "Bits.tla"];
        for file in files.into_iter().chain(["Bits.class", "Other.tla"]) {
            fs::write(source.path().join(file), file).unwrap();
        }

        let staged = hanoi.stage_sources(source.path()).unwrap().unwrap();
        assert_eq!(fs::read_dir(staged.path()).unwrap().count(), files.len());
        for file in files {
            assert_eq!(fs::read_to_string(staged.path().join(file)).unwrap(), file);
            let path = source.path().join(file);
            fs::remove_file(&path).unwrap();
            let error = hanoi.stage_sources(source.path()).unwrap_err();
            assert!(error.to_string().contains(file), "{error}");
            fs::write(path, file).unwrap();
        }
        assert!(source.path().join("Bits.class").is_file());
    }
}
