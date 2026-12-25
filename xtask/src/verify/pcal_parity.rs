//! `cargo xtask verify pcal-parity`: translates every PlusCal algorithm in the repo with both
//! `warpspec-pcal` and pcal.trans (a dev-time oracle from `tools/tla2tools.jar`) and compares
//! the rewritten modules and generated `.cfg` files byte for byte. With `--sany` it also parses
//! both translations with SANY, and with `--tlc` it model-checks both with TLC and compares
//! the outcomes, so a byte difference can be told apart from a semantic one

use std::fmt::Write as _;
use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use color_eyre::eyre::{Context, Result, bail};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::util::{Waited, capture};

/// The directories searched for PlusCal algorithms, relative to the repo root
pub const ROOTS: &[&str] = &["corpus/examples", "specs"];

/// The module search path SANY and TLC get after the module's own directory
const LIBRARY: &[&str] = &["third_party/CommunityModules/modules", "tools/tlapm-lib"];

/// The TSV's header
pub const HEADER: &str = "file\toracle\trust\ttla\tcfg\tsany\ttlc\tdetail";

/// Options for [`pcal_parity`]
#[derive(Debug)]
pub struct PcalParityOpts {
    /// Directories searched besides [`ROOTS`], such as the TLA+ tools' `test-model/pcal`
    pub extra: Vec<PathBuf>,
    /// Keep only files whose path contains one of these
    pub only: Vec<String>,
    /// The directory holding tla2tools.jar
    pub tools: PathBuf,
    /// Oracle runs at once
    pub jobs: usize,
    /// Parse both translations with SANY
    pub sany: bool,
    /// Model-check both translations with TLC
    pub tlc: bool,
    /// One TLC run's limit
    pub tlc_timeout: Duration,
    /// Ignore and overwrite cached oracle results
    pub no_cache: bool,
    pub tsv: PathBuf,
    /// Also write the SHA-256 of pcal.trans's module and `.cfg` for each module under
    /// [`ROOTS`] here, the manifest `pcal/tests/corpus.rs` checks the port against
    pub manifest: Option<PathBuf>,
}

/// The manifest's header
pub const MANIFEST_HEADER: &str = "file\ttla_sha256\tcfg_sha256";

/// What one translator did to one module
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
enum Outcome {
    Translated { tla: String, cfg: String },
    Failed { message: String },
}

impl Outcome {
    fn label(&self) -> &'static str {
        match self {
            Outcome::Translated { .. } => "ok",
            Outcome::Failed { .. } => "error",
        }
    }
}

/// SANY's verdict on one translation
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sany {
    Accept,
    Reject,
    Timeout,
}

impl Sany {
    fn label(self) -> &'static str {
        match self {
            Sany::Accept => "accept",
            Sany::Reject => "reject",
            Sany::Timeout => "timeout",
        }
    }
}

/// TLC's outcome on one translation
#[derive(Clone, Debug, PartialEq, Eq)]
enum Tlc {
    /// Model checking ran to a verdict; the lines that decide whether two runs agree
    Checked(String),
    /// TLC stopped before model checking, as on a module it cannot parse; what it printed
    NotChecked(String),
    Timeout,
}

impl Tlc {
    fn label(&self) -> &str {
        match self {
            Tlc::Checked(summary) | Tlc::NotChecked(summary) => summary,
            Tlc::Timeout => "timeout",
        }
    }
}

/// One module's comparison
#[derive(Clone, Debug)]
pub struct Row {
    pub file: String,
    oracle: Outcome,
    rust: Outcome,
    /// SANY on the oracle's and the port's translation, with `--sany`
    sany: Option<(Sany, Sany)>,
    /// TLC on the oracle's and the port's translation, with `--tlc`
    tlc: Option<(Tlc, Tlc)>,
}

impl Row {
    /// Both translators wrote the same module and `.cfg`, or both refused it
    pub fn byte_parity(&self) -> bool {
        match (&self.oracle, &self.rust) {
            (Outcome::Translated { .. }, Outcome::Translated { .. }) => self.oracle == self.rust,
            (Outcome::Failed { .. }, Outcome::Failed { .. }) => true,
            _ => false,
        }
    }

    /// SANY accepted both translations and TLC model-checked both to the same verdict and
    /// state counts. Two failures to parse or to check never agree, since nothing was
    /// compared
    fn semantic_parity(&self) -> bool {
        matches!(self.sany, Some((Sany::Accept, Sany::Accept)))
            && matches!(&self.tlc, Some((Tlc::Checked(a), Tlc::Checked(b))) if a == b)
    }

    /// A row that fails the gate: no byte parity, and no SANY and TLC run showing the
    /// translations mean the same
    pub fn is_failure(&self) -> bool {
        !self.byte_parity() && !self.semantic_parity()
    }

    /// The TSV's `sany` cell: `same` only when SANY accepted both
    fn sany_cell(&self) -> String {
        match self.sany {
            None => "-".into(),
            Some((Sany::Accept, Sany::Accept)) => "same".into(),
            Some((a, b)) => format!("oracle {} rust {}", a.label(), b.label()),
        }
    }

    /// The TSV's `tlc` cell: `same` only when TLC checked both to the same result
    fn tlc_cell(&self) -> String {
        match &self.tlc {
            None => "-".into(),
            Some((Tlc::Checked(a), Tlc::Checked(b))) if a == b => "same".into(),
            Some((Tlc::Timeout, Tlc::Timeout)) => "timeout".into(),
            Some((a, b)) => format!("oracle {} | rust {}", a.label(), b.label()),
        }
    }

    fn tsv(&self) -> String {
        let (tla, cfg, detail) = match (&self.oracle, &self.rust) {
            (Outcome::Translated { tla: a, cfg: c }, Outcome::Translated { tla: b, cfg: d }) => (
                same(a == b),
                same(c == d),
                first_difference(a, b).unwrap_or_default(),
            ),
            (Outcome::Failed { message: a }, Outcome::Failed { message: b }) => (
                "-",
                "-",
                if a == b {
                    String::new()
                } else {
                    format!("oracle: {a} | rust: {b}")
                },
            ),
            (Outcome::Failed { message }, _) => ("-", "-", format!("oracle: {message}")),
            (_, Outcome::Failed { message }) => ("-", "-", format!("rust: {message}")),
        };
        format!(
            "{}\t{}\t{}\t{tla}\t{cfg}\t{}\t{}\t{}",
            self.file,
            self.oracle.label(),
            self.rust.label(),
            self.sany_cell(),
            self.tlc_cell(),
            detail.replace(['\t', '\n'], " ")
        )
    }
}

fn same(b: bool) -> &'static str {
    if b { "same" } else { "diff" }
}

/// The first line where two texts differ, for the TSV
fn first_difference(a: &str, b: &str) -> Option<String> {
    let (la, lb): (Vec<&str>, Vec<&str>) = (a.lines().collect(), b.lines().collect());
    let n = la.len().max(lb.len());
    (0..n).find_map(|i| {
        let (x, y) = (la.get(i).copied(), lb.get(i).copied());
        (x != y).then(|| {
            format!(
                "line {}: oracle {:?} rust {:?}",
                i + 1,
                x.unwrap_or("<none>"),
                y.unwrap_or("<none>")
            )
        })
    })
}

/// Whether a module has an algorithm pcal.trans would find
fn has_algorithm(text: &str) -> bool {
    text.contains("--algorithm") || text.contains("--fair")
}

/// Every `.tla` file under `dirs` with an algorithm, sorted
pub fn discover(dirs: &[PathBuf]) -> Result<Vec<PathBuf>> {
    let mut found = Vec::new();
    let mut stack: Vec<PathBuf> = dirs.iter().filter(|d| d.is_dir()).cloned().collect();
    while let Some(dir) = stack.pop() {
        for entry in fs::read_dir(&dir).wrap_err_with(|| format!("reading {}", dir.display()))? {
            let path = entry?.path();
            if path.is_dir() {
                if path.file_name().is_some_and(|n| n != ".git") {
                    stack.push(path);
                }
            } else if path.extension().is_some_and(|e| e == "tla")
                && fs::read_to_string(&path).is_ok_and(|t| has_algorithm(&t))
            {
                found.push(path);
            }
        }
    }
    found.sort();
    Ok(found)
}

/// Runs the comparison and writes the TSV; returns every row
pub fn pcal_parity(root: &Path, opts: &PcalParityOpts) -> Result<Vec<Row>> {
    // java runs in a scratch directory, so the jar and every module directory handed to it
    // must be absolute
    let jar = opts.tools.join("tla2tools.jar");
    let jar = jar
        .canonicalize()
        .wrap_err_with(|| format!("{} not found; pass --tools", jar.display()))?;
    let root = &root
        .canonicalize()
        .wrap_err_with(|| format!("resolving {}", root.display()))?;
    let extra = opts
        .extra
        .iter()
        .map(|d| {
            d.canonicalize()
                .wrap_err_with(|| format!("--extra {}", d.display()))
        })
        .collect::<Result<Vec<_>>>()?;
    let mut dirs: Vec<PathBuf> = ROOTS.iter().map(|r| root.join(r)).collect();
    dirs.extend(extra.iter().cloned());
    let files: Vec<PathBuf> = discover(&dirs)?
        .into_iter()
        .filter(|f| {
            opts.only.is_empty() || opts.only.iter().any(|o| f.to_string_lossy().contains(o))
        })
        .collect();
    // a port stage that panics is reported in its row; the default hook would also print it
    std::panic::set_hook(Box::new(|_| {}));
    let work = root.join("target/pcal-parity");
    fs::create_dir_all(&work)?;
    let library: Vec<PathBuf> = LIBRARY.iter().map(|l| root.join(l)).collect();

    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(opts.jobs.max(1))
        .build()?;
    let jar_hash = jar_digest(&jar)?;
    let rows: Vec<Row> = pool.install(|| {
        files
            .par_iter()
            .enumerate()
            .map(|(i, file)| {
                compare(
                    root,
                    &jar,
                    &jar_hash,
                    &work.join(i.to_string()),
                    &library,
                    &extra,
                    file,
                    opts,
                )
            })
            .collect::<Result<Vec<_>>>()
    })?;

    let mut out = String::from(HEADER);
    out.push('\n');
    for row in &rows {
        out.push_str(&row.tsv());
        out.push('\n');
    }
    if let Some(dir) = opts.tsv.parent() {
        fs::create_dir_all(dir)?;
    }
    fs::write(&opts.tsv, out)?;

    if let Some(manifest) = &opts.manifest {
        let mut out = String::from(MANIFEST_HEADER);
        out.push('\n');
        for row in &rows {
            let in_roots = ROOTS.iter().any(|r| row.file.starts_with(r));
            if let (true, Outcome::Translated { tla, cfg }) = (in_roots, &row.oracle) {
                let sha = |s: &str| format!("{:x}", Sha256::digest(s.as_bytes()));
                let _ = writeln!(out, "{}\t{}\t{}", row.file, sha(tla), sha(cfg));
            }
        }
        fs::write(manifest, out)?;
    }

    let parity = rows.iter().filter(|r| r.byte_parity()).count();
    let translated = rows
        .iter()
        .filter(|r| matches!(r.oracle, Outcome::Translated { .. }))
        .count();
    let mut summary = format!(
        "pcal parity: {parity}/{} byte-identical ({translated} the oracle translates)",
        rows.len()
    );
    let cells = |cell: fn(&Row) -> Option<String>| -> Vec<String> {
        rows.iter().filter_map(cell).collect()
    };
    for (name, vals) in [
        ("sany", cells(|r| r.sany.is_some().then(|| r.sany_cell()))),
        ("tlc", cells(|r| r.tlc.is_some().then(|| r.tlc_cell()))),
    ] {
        if !vals.is_empty() {
            let same = vals.iter().filter(|v| *v == "same").count();
            let _ = write!(summary, ", {name} same {same}/{}", vals.len());
        }
    }
    println!("{summary}; wrote {}", opts.tsv.display());
    for row in rows.iter().filter(|r| r.is_failure()) {
        println!("  FAIL {}", row.tsv());
    }
    Ok(rows)
}

#[allow(clippy::too_many_arguments)]
fn compare(
    root: &Path,
    jar: &Path,
    jar_hash: &[u8; 32],
    work: &Path,
    library: &[PathBuf],
    extra: &[PathBuf],
    file: &Path,
    opts: &PcalParityOpts,
) -> Result<Row> {
    let text = fs::read_to_string(file)?;
    let cfg_path = file.with_extension("cfg");
    let existing_cfg = fs::read_to_string(&cfg_path).ok();
    let oracle = oracle(
        root,
        jar,
        jar_hash,
        work,
        file,
        &text,
        existing_cfg.as_deref(),
        opts.no_cache,
    )?;
    let rust = rust_translate(&text, existing_cfg.as_deref());
    let rel = display_path(root, extra, file);
    let mut row = Row {
        file: rel,
        oracle,
        rust,
        sany: None,
        tlc: None,
    };
    if let (Outcome::Translated { tla: a, cfg: ca }, Outcome::Translated { tla: b, cfg: cb }) =
        (&row.oracle, &row.rust)
    {
        let dir = file.parent().unwrap_or(Path::new("."));
        let mut lib = vec![dir.to_path_buf()];
        lib.extend(library.iter().cloned());
        let name = file.file_name().unwrap_or_default();
        if opts.sany {
            let sa = sany(jar, &work.join("sany-oracle"), name, a, &lib)?;
            let sb = sany(jar, &work.join("sany-rust"), name, b, &lib)?;
            row.sany = Some((sa, sb));
        }
        if opts.tlc {
            let ta = tlc(
                jar,
                &work.join("tlc-oracle"),
                name,
                a,
                ca,
                &lib,
                opts.tlc_timeout,
            )?;
            let tb = tlc(
                jar,
                &work.join("tlc-rust"),
                name,
                b,
                cb,
                &lib,
                opts.tlc_timeout,
            )?;
            row.tlc = Some((ta, tb));
        }
    }
    Ok(row)
}

/// A module's path in the TSV: for an `--extra` directory, starting at that directory's name,
/// even when it sits inside the repo, and otherwise relative to the repo root, so the TSV
/// holds no machine's paths
fn display_path(root: &Path, extra: &[PathBuf], file: &Path) -> String {
    for dir in extra {
        if let (Ok(rel), Some(name)) = (file.strip_prefix(dir), dir.file_name()) {
            return Path::new(name).join(rel).to_string_lossy().into_owned();
        }
    }
    match file.strip_prefix(root) {
        Ok(rel) => rel.to_string_lossy().into_owned(),
        Err(_) => file.to_string_lossy().into_owned(),
    }
}

/// The port's translation, as `warpspec pcal` writes the module and `.cfg`
fn rust_translate(text: &str, existing_cfg: Option<&str>) -> Outcome {
    let run = catch_unwind(AssertUnwindSafe(|| {
        let mut params = warpspec_pcal::Params::default();
        let t = warpspec_pcal::translate_source(text, &mut params)?;
        // a `-nocfg` in the module leaves the `.cfg` as it was, as with pcal.trans
        let cfg = if params.nocfg {
            existing_cfg.unwrap_or_default().to_string()
        } else {
            let existing = existing_cfg.map(warpspec_pcal::split_lines);
            let cfg = warpspec_pcal::build_cfg(existing.as_deref(), &params, &t.flags);
            warpspec_pcal::join_lines(&cfg.lines)
        };
        Ok::<_, warpspec_pcal::PcalError>((warpspec_pcal::join_lines(&t.lines), cfg))
    }));
    match run {
        Ok(Ok((tla, cfg))) => Outcome::Translated { tla, cfg },
        Ok(Err(e)) => Outcome::Failed { message: e.message },
        Err(panic) => Outcome::Failed {
            message: format!(
                "panic: {}",
                panic
                    .downcast_ref::<String>()
                    .cloned()
                    .or_else(|| panic.downcast_ref::<&str>().map(ToString::to_string))
                    .unwrap_or_default()
            ),
        },
    }
}

fn jar_digest(jar: &Path) -> Result<[u8; 32]> {
    Ok(Sha256::digest(fs::read(jar).wrap_err_with(|| format!("read {}", jar.display()))?).into())
}

fn oracle_cache_key(jar_hash: &[u8; 32], text: &str, existing_cfg: Option<&str>) -> String {
    let mut hash = Sha256::new();
    hash.update(jar_hash);
    hash.update([0]);
    hash.update(text.as_bytes());
    hash.update([0]);
    match existing_cfg {
        Some(cfg) => {
            hash.update([1]);
            hash.update(cfg.as_bytes());
        }
        None => hash.update([0]),
    }
    format!("{:x}", hash.finalize())
}

/// pcal.trans's translation, cached by the input's hash under `target/pcal-oracle-cache`
#[allow(clippy::too_many_arguments)]
fn oracle(
    root: &Path,
    jar: &Path,
    jar_hash: &[u8; 32],
    work: &Path,
    file: &Path,
    text: &str,
    existing_cfg: Option<&str>,
    no_cache: bool,
) -> Result<Outcome> {
    let key = oracle_cache_key(jar_hash, text, existing_cfg);
    let cache = root
        .join("target/pcal-oracle-cache")
        .join(format!("{key}.json"));
    if !no_cache
        && let Ok(cached) = fs::read_to_string(&cache)
        && let Ok(outcome) = serde_json::from_str(&cached)
    {
        return Ok(outcome);
    }

    let dir = work.join("oracle");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    let name = file.file_name().unwrap_or_default();
    fs::write(dir.join(name), text)?;
    let cfg_name = Path::new(name).with_extension("cfg");
    if let Some(cfg) = existing_cfg {
        fs::write(dir.join(&cfg_name), cfg)?;
    }
    let mut cmd = Command::new("java");
    cmd.current_dir(&dir)
        .arg("-XX:+UseSerialGC")
        .arg("-Xmx1g")
        .arg("-cp")
        .arg(jar)
        .arg("pcal.trans")
        .arg(name);
    let out = match capture(&mut cmd, Some(Duration::from_secs(120)))? {
        Waited::Done(c) => c,
        Waited::TimedOut => bail!("pcal.trans timed out on {}", file.display()),
    };
    let outcome = if out.status.success() {
        Outcome::Translated {
            tla: fs::read_to_string(dir.join(name))?,
            cfg: fs::read_to_string(dir.join(&cfg_name)).unwrap_or_default(),
        }
    } else {
        Outcome::Failed {
            message: java_error(&out.stdout, &out.stderr),
        }
    };
    if let Some(parent) = cache.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(&cache, serde_json::to_string(&outcome)?)?;
    Ok(outcome)
}

/// The message pcal.trans prints after `Unrecoverable error:\n -- `, without its final `.`,
/// or everything it printed when it failed some other way, as when java could not start it
fn java_error(stdout: &str, stderr: &str) -> String {
    match stdout.split_once("Unrecoverable error:\n -- ") {
        Some((_, rest)) => rest.trim_end().trim_end_matches('.').to_string(),
        None => [stdout.trim(), stderr.trim()]
            .into_iter()
            .filter(|s| !s.is_empty())
            .collect::<Vec<_>>()
            .join("\n"),
    }
}

fn java(jar: &Path, dir: &Path, lib: &[PathBuf], main: &str) -> Command {
    let lib = lib
        .iter()
        .map(|d| d.to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join(":");
    let mut cmd = Command::new("java");
    cmd.current_dir(dir)
        .arg("-XX:+UseSerialGC")
        .arg("-Xmx2g")
        .arg(format!("-DTLA-Library={lib}"))
        .arg("-cp")
        .arg(jar)
        .arg(main);
    cmd
}

/// SANY's verdict on a translation
fn sany(
    jar: &Path,
    dir: &Path,
    name: &std::ffi::OsStr,
    tla: &str,
    lib: &[PathBuf],
) -> Result<Sany> {
    let _ = fs::remove_dir_all(dir);
    fs::create_dir_all(dir)?;
    fs::write(dir.join(name), tla)?;
    let mut cmd = java(jar, dir, lib, "tla2sany.SANY");
    cmd.arg(name);
    Ok(match capture(&mut cmd, Some(Duration::from_secs(120)))? {
        Waited::TimedOut => Sany::Timeout,
        Waited::Done(c) => {
            let out = format!("{}{}", c.stdout, c.stderr);
            if c.status.success()
                && !out.contains("*** Errors")
                && !out.contains("***Parse Error***")
            {
                Sany::Accept
            } else {
                Sany::Reject
            }
        }
    })
}

/// TLC's outcome on a translation with its `.cfg`: the error lines and the state counts
fn tlc(
    jar: &Path,
    dir: &Path,
    name: &std::ffi::OsStr,
    tla: &str,
    cfg: &str,
    lib: &[PathBuf],
    limit: Duration,
) -> Result<Tlc> {
    let _ = fs::remove_dir_all(dir);
    fs::create_dir_all(dir)?;
    fs::write(dir.join(name), tla)?;
    let cfg_name = Path::new(name).with_extension("cfg");
    fs::write(dir.join(&cfg_name), cfg)?;
    let mut cmd = java(jar, dir, lib, "tlc2.TLC");
    cmd.args(["-workers", "1", "-cleanup", "-metadir"])
        .arg(dir.join("states"))
        .arg("-config")
        .arg(&cfg_name)
        .arg(name);
    Ok(match capture(&mut cmd, Some(limit))? {
        Waited::TimedOut => Tlc::Timeout,
        Waited::Done(c) => summarize_tlc(&c.stdout),
    })
}

/// The lines of TLC's output that decide whether two runs agree: errors and the final state
/// counts. Progress reports are left out since they carry wall-clock times and counts. A run
/// with no final state count never model-checked, as when TLC could not parse the module
fn summarize_tlc(out: &str) -> Tlc {
    let checked = out
        .lines()
        .any(|l| l.contains("distinct states found") && !l.starts_with("Progress("));
    let keep: Vec<&str> = out
        .lines()
        .filter(|l| {
            l.starts_with("Error:")
                || (l.contains("distinct states found") && !l.starts_with("Progress("))
                || l.starts_with("Model checking completed")
                || l.contains("is violated")
        })
        .map(|l| l.split(" (20").next().unwrap_or(l))
        .collect();
    let summary = if keep.is_empty() {
        "no-result".into()
    } else {
        keep.join(" / ")
    };
    if checked {
        Tlc::Checked(summary)
    } else {
        Tlc::NotChecked(summary)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn java_error_message_is_extracted() {
        let out = "pcal.trans Version 1.12 of 01 July 2024\n\nUnrecoverable error:\n -- Missing `;'\n    line 3, column 4.\n\n";
        assert_eq!(java_error(out, ""), "Missing `;'\n    line 3, column 4");
        // java failing to start pcal.trans says why only on stderr
        assert_eq!(
            java_error("", "Error: Unable to access jarfile tools/tla2tools.jar\n"),
            "Error: Unable to access jarfile tools/tla2tools.jar"
        );
    }

    #[test]
    fn failing_to_parse_both_translations_is_not_parity() {
        let t = |s: &str| Outcome::Translated {
            tla: s.into(),
            cfg: String::new(),
        };
        let parse_failure = "Error: Parsing or semantic analysis failed.";
        let row = |sany, tlc| Row {
            file: "f".into(),
            oracle: t("a\n"),
            rust: t("b\n"),
            sany: Some(sany),
            tlc: Some(tlc),
        };
        // different translations that both fail SANY, so TLC prints the same parse error
        let both_reject = row(
            (Sany::Reject, Sany::Reject),
            (
                summarize_tlc(&format!("{parse_failure}\n")),
                summarize_tlc(&format!("{parse_failure}\n")),
            ),
        );
        assert!(both_reject.is_failure());
        assert!(both_reject.tsv().contains("oracle reject rust reject"));
        // SANY accepted both but TLC stopped before checking either
        let unchecked = row(
            (Sany::Accept, Sany::Accept),
            (
                Tlc::NotChecked(parse_failure.into()),
                Tlc::NotChecked(parse_failure.into()),
            ),
        );
        assert!(unchecked.is_failure());
        let checked = "Model checking completed. No error has been found.\n12 states generated, 7 distinct states found, 0 states left on queue.\n";
        let agree = row(
            (Sany::Accept, Sany::Accept),
            (summarize_tlc(checked), summarize_tlc(checked)),
        );
        assert!(!agree.is_failure());
        assert!(
            agree
                .tsv()
                .ends_with("\tsame\tsame\tline 1: oracle \"a\" rust \"b\"")
        );
    }

    #[test]
    fn rows_compare_bytes_or_errors() {
        let t = |s: &str| Outcome::Translated {
            tla: s.into(),
            cfg: String::new(),
        };
        let row = |o, r| Row {
            file: "f".into(),
            oracle: o,
            rust: r,
            sany: None,
            tlc: None,
        };
        assert!(row(t("a\n"), t("a\n")).byte_parity());
        let diff = row(t("a\nb\n"), t("a\nc\n"));
        assert!(!diff.byte_parity());
        assert!(diff.tsv().contains("line 2: oracle \"b\" rust \"c\""));
        let both = row(
            Outcome::Failed {
                message: "x".into(),
            },
            Outcome::Failed {
                message: "y".into(),
            },
        );
        assert!(both.byte_parity());
        assert!(
            !row(
                t("a"),
                Outcome::Failed {
                    message: "x".into()
                }
            )
            .byte_parity()
        );
    }

    #[test]
    fn nocfg_in_the_module_leaves_the_cfg_alone() {
        let module = "---- MODULE S ----\n\\* PlusCal options (-nocfg)\n(* --algorithm S\nvariables x = 0;\nbegin\n  a: x := 1;\nend algorithm *)\n====\n";
        let Outcome::Translated { tla, cfg } = rust_translate(module, None) else {
            panic!("a translation");
        };
        assert!(tla.contains("\\* BEGIN TRANSLATION"), "{tla}");
        assert_eq!(cfg, "");
        let Outcome::Translated { cfg, .. } = rust_translate(module, Some("INIT Init\n")) else {
            panic!("a translation");
        };
        assert_eq!(cfg, "INIT Init\n");
    }

    #[test]
    fn extra_modules_are_named_from_their_directory() {
        let root = Path::new("/repo");
        let extra = [PathBuf::from("/elsewhere/test-model/pcal")];
        assert_eq!(
            display_path(root, &extra, Path::new("/repo/specs/a/B.tla")),
            "specs/a/B.tla"
        );
        assert_eq!(
            display_path(
                root,
                &extra,
                Path::new("/elsewhere/test-model/pcal/sub/C.tla")
            ),
            "pcal/sub/C.tla"
        );
        let inside = [PathBuf::from("/repo/_scratch/test-model/pcal")];
        assert_eq!(
            display_path(
                root,
                &inside,
                Path::new("/repo/_scratch/test-model/pcal/D.tla")
            ),
            "pcal/D.tla"
        );
    }

    #[test]
    fn tlc_summary_keeps_verdict_lines() {
        let out = "TLC2 Version\nProgress(3) at 2026-12-03 14:45:06: 9 states generated (9 s/min), 5 distinct states found (5 ds/min), 2 states left on queue.\nModel checking completed. No error has been found.\n12 states generated, 7 distinct states found, 0 states left on queue.\nFinished in 01s at (2026-12-03 15:00:00)\n";
        assert_eq!(
            summarize_tlc(out),
            Tlc::Checked("Model checking completed. No error has been found. / 12 states generated, 7 distinct states found, 0 states left on queue.".into())
        );
        // only progress lines: TLC never finished checking
        assert!(matches!(
            summarize_tlc(
                "Progress(3) at 2026-12-03 14:45:06: 9 states generated, 5 distinct states found, 2 states left on queue.\n"
            ),
            Tlc::NotChecked(_)
        ));
    }

    #[test]
    fn oracle_cache_key_changes_when_jar_content_changes() {
        let dir = tempfile::tempdir().unwrap();
        let jar = dir.path().join("tla2tools.jar");
        fs::write(&jar, b"jar-v1").unwrap();
        let h1 = jar_digest(&jar).unwrap();
        let k1 = oracle_cache_key(&h1, "---- MODULE M ----\n====\n", None);

        // overwriting the same jar path with new bytes must invalidate the cache key
        fs::write(&jar, b"jar-v2").unwrap();
        let h2 = jar_digest(&jar).unwrap();
        let k2 = oracle_cache_key(&h2, "---- MODULE M ----\n====\n", None);
        assert_ne!(k1, k2);
        assert_ne!(
            oracle_cache_key(&h2, "---- MODULE M ----\n====\n", Some("\u{0}none")),
            k2
        );
    }
}
