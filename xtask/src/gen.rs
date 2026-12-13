//! The generator runs: `cargo xtask gen models` regenerates `model/gen/`, and `cargo xtask
//! gen sweep` tries every corpus model and writes `results/gen/sweep.tsv`

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;
use std::time::Duration;

use color_eyre::eyre::{Result, WrapErr, bail, eyre};
use regex::Regex;
use tempfile::TempDir;

use crate::util::{self, Waited, capture, merged_now, py_splitlines, py_strip, say, strip_ansi};

#[path = "../../crates/gen/src/catalog.rs"]
mod catalog;
pub use catalog::{GEN_MODELS, GenModel};

/// Builds `warpspec-gen` from `root/gen` into `target` and returns the binary
pub fn build_generator(root: &Path, target: &Path) -> Result<PathBuf> {
    let mut cmd = util::cargo();
    cmd.args(["build", "-q", "--release"])
        .current_dir(root.join("crates/gen"))
        .env("CARGO_TARGET_DIR", target);
    util::run_checked(&mut cmd)?;
    Ok(target.join("release/warpspec-gen"))
}

/// Where `gen models` writes and what it does with the files
#[derive(Clone, Debug)]
pub struct ModelsOpts {
    /// The generator; built from `gen/` into `target` when absent
    pub gen_bin: Option<PathBuf>,
    /// The generator's cargo target directory (`GEN_TARGET`)
    pub target: PathBuf,
    /// Write into this directory instead of `model/gen`
    pub out: Option<PathBuf>,
    /// Generate into a scratch directory and fail on any file that differs from `model/gen`
    pub check: bool,
}

/// `cargo xtask gen models`: regenerates every `model/gen/*.rs`; a model the generator now
/// refuses fails the run rather than keeping its old file. Returns whether every model
/// generated (and, with `check`, matched)
pub fn models(root: &Path, opts: &ModelsOpts) -> Result<bool> {
    let bin = match &opts.gen_bin {
        Some(b) => util::absolute(b)?,
        None => build_generator(root, &opts.target)?,
    };
    let committed = root.join("model/gen");
    let out = match (&opts.out, opts.check) {
        (Some(o), _) => util::absolute(o)?,
        (None, true) => opts.target.join("gen-models-check"),
        (None, false) => committed.clone(),
    };
    if opts.check && out == committed {
        bail!("--check compares against model/gen, so it can't write there");
    }

    fs::create_dir_all(&out)?;
    let mut failed = false;
    for g in GEN_MODELS {
        let source = root.join("specs").join(g.dir);
        let staged = g.stage_sources(&source)?;
        let mut cmd = Command::new(&bin);
        // the committed models keep the `--inline` ablation, which the kernels' expand_inline
        // and the hand-versus-generated benchmarks run
        cmd.args([g.spec, g.cfg])
            .arg(out.join(format!("{}.rs", g.name)))
            .arg("--inline")
            .args(g.extra)
            .current_dir(staged.as_ref().map_or(source.as_path(), TempDir::path));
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
            cmd.arg(spec_name)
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
impl GenModel {
    fn stage_sources(&self, source: &Path) -> Result<Option<TempDir>> {
        let Some(imports) = self.isolated_imports else {
            return Ok(None);
        };
        let dir = tempfile::tempdir()?;
        for file in [self.spec, self.cfg]
            .into_iter()
            .chain(imports.iter().copied())
        {
            let path = source.join(file);
            fs::copy(&path, dir.path().join(file))
                .wrap_err_with(|| format!("{}: copying {}", self.name, path.display()))?;
        }
        Ok(Some(dir))
    }
}
