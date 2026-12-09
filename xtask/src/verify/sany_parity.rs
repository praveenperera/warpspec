//! `cargo xtask verify sany-parity`: runs SANY (a dev-time oracle from `tools/tla2tools.jar`)
//! and the `warpspec-syntax` front end over every TLA+ module in the repo and compares their
//! accept/reject verdicts and, for modules both accept, the normalized semantic dumps

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant, UNIX_EPOCH};

use color_eyre::eyre::{Context, Result, bail};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use warpspec_syntax::{Library, check_file};

use crate::util::{Waited, capture};
use crate::verify::sany_xml;

/// The directories swept, relative to the repo root; missing ones are skipped
pub const ROOTS: &[&str] = &[
    "corpus/examples",
    "specs",
    "third_party/CommunityModules",
    "tools/tlapm-lib",
    "crates/syntax/stdlib",
    "crates/syntax/tests/fixtures",
];

/// The module search path both front ends get, after the root module's directory
pub const LIBRARY: &[&str] = &["third_party/CommunityModules/modules", "tools/tlapm-lib"];

/// The parity TSV's header
pub const HEADER: &str = "file\tsany\trust\tverdict\tstructure\tdetail";

/// The header `syntax/parity-known.tsv` must start with
pub const KNOWN_HEADER: &str = "file\tsany\trust\tstructure\tdetail\treason";

/// The banner SANY prints before it reads anything, which tells a SANY verdict apart from a
/// JVM that never got as far as running it
const SANY_BANNER: &str = "SANY2 Version";

/// Options for [`sany_parity`]
#[derive(Debug)]
pub struct ParityOpts {
    /// Check these files instead of sweeping [`ROOTS`]
    pub files: Vec<PathBuf>,
    /// Keep only files whose repo-relative path contains one of these
    pub only: Vec<String>,
    /// SANY runs at once
    pub jobs: usize,
    /// Ignore and overwrite cached SANY results
    pub no_cache: bool,
    /// The limit on each JVM run
    pub timeout: Duration,
    /// The output TSV
    pub tsv: PathBuf,
}

/// What SANY said about one module
#[derive(Clone, Debug, Serialize, Deserialize)]
struct SanyRun {
    verdict: SanyVerdict,
    /// SANY's report for rejected modules, without the per-file progress lines
    report: String,
    /// XMLExporter's output for accepted modules, or why it failed
    xml: Option<Result<String, String>>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
enum SanyVerdict {
    Accept,
    Reject,
    Timeout,
    /// The JVM or SANY failed before giving a verdict, so it can never agree with ours
    Error,
}

impl SanyVerdict {
    const ALL: [Self; 4] = [Self::Accept, Self::Reject, Self::Timeout, Self::Error];

    fn label(self) -> &'static str {
        match self {
            Self::Accept => "accept",
            Self::Reject => "reject",
            Self::Timeout => "timeout",
            Self::Error => "error",
        }
    }

    fn parse(label: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|v| v.label() == label)
    }
}

/// How SANY's exit status and output map to a verdict: only exit 0 accepts and only 4 (a
/// semantic or level error) and 255 (a parse error or a missing module) reject; any other exit,
/// a signal (`code` is `None`) or output without SANY's banner means it never judged the module
fn classify(code: Option<i32>, output: &str) -> SanyVerdict {
    if !output.contains(SANY_BANNER) {
        return SanyVerdict::Error;
    }
    match code {
        Some(0) => SanyVerdict::Accept,
        Some(4 | 255) => SanyVerdict::Reject,
        _ => SanyVerdict::Error,
    }
}

enum RustRun {
    Accept(Vec<String>),
    Reject(String),
    Panic(String),
}

impl RustRun {
    fn verdict(&self) -> RustVerdict {
        match self {
            Self::Accept(_) => RustVerdict::Accept,
            Self::Reject(_) => RustVerdict::Reject,
            Self::Panic(_) => RustVerdict::Panic,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RustVerdict {
    Accept,
    Reject,
    Panic,
}

impl RustVerdict {
    const ALL: [Self; 3] = [Self::Accept, Self::Reject, Self::Panic];

    fn label(self) -> &'static str {
        match self {
            Self::Accept => "accept",
            Self::Reject => "reject",
            Self::Panic => "panic",
        }
    }

    fn parse(label: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|v| v.label() == label)
    }
}

/// How the two semantic dumps compared
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Structure {
    /// Not both accepted, so there was nothing to compare
    NotCompared,
    Same,
    Differ,
    /// SANY accepted but its XML could not be produced or read
    OracleError,
}

impl Structure {
    const ALL: [Self; 4] = [
        Self::NotCompared,
        Self::Same,
        Self::Differ,
        Self::OracleError,
    ];

    fn label(self) -> &'static str {
        match self {
            Self::NotCompared => "-",
            Self::Same => "same",
            Self::Differ => "differ",
            Self::OracleError => "oracle-error",
        }
    }

    fn parse(label: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|v| v.label() == label)
    }
}

/// One `syntax/parity-known.tsv` entry: the exact outcome a module is expected to have, so a
/// different mismatch in the same module still fails
#[derive(Debug, PartialEq, Eq)]
struct Known {
    sany: SanyVerdict,
    rust: RustVerdict,
    structure: Structure,
    /// Text the row's detail must contain, such as the oracle's error, so another failure
    /// with the same verdicts is not covered
    detail: String,
    reason: String,
}

impl Known {
    fn matches(
        &self,
        sany: SanyVerdict,
        rust: RustVerdict,
        structure: Structure,
        detail: &str,
    ) -> bool {
        self.sany == sany
            && self.rust == rust
            && self.structure == structure
            && detail.contains(&self.detail)
    }
}

/// One TSV row
#[derive(Debug)]
pub struct ParityRow {
    /// The module's path relative to the repo root
    pub file: String,
    /// `accept`, `reject`, `timeout` or `error` when SANY failed to run
    pub sany: String,
    /// `accept`, `reject` or `panic`
    pub rust: String,
    /// `agree`, `disagree` or `known`
    pub verdict: String,
    /// `same`, `differ`, `oracle-error` or `-` when not compared
    pub structure: String,
    /// A one-line explanation
    pub detail: String,
}

impl ParityRow {
    /// Whether this row is an unlisted mismatch or a SANY run that never gave a verdict
    pub fn is_failure(&self) -> bool {
        self.verdict == "disagree" || self.sany == SanyVerdict::Error.label()
    }
}

/// Runs the sweep, writes the TSV and per-file diffs, prints a summary and returns the rows
pub fn sany_parity(root: &Path, opts: &ParityOpts) -> Result<Vec<ParityRow>> {
    let jar = root.join("tools/tla2tools.jar");
    if !jar.is_file() {
        bail!("{} is missing; SANY is the oracle", jar.display());
    }
    let library: Vec<PathBuf> = LIBRARY.iter().map(|d| root.join(d)).collect();
    let files = select_files(root, opts)?;
    if files.is_empty() {
        // an empty sweep would write a bare header and pass, hiding a typo in `--only`
        bail!(
            "no modules selected (files: {:?}, --only: {:?})",
            opts.files,
            opts.only
        );
    }
    let known = known_mismatches(root)?;
    let cache = root.join("target/sany-cache");
    let out_dir = root.join("target/sany-parity");
    fs::create_dir_all(&cache)?;
    fs::create_dir_all(&out_dir)?;

    let oracle = Oracle {
        jar: &jar,
        jar_stamp: stamp(&jar)?,
        library: &library,
        library_stamp: library_stamp(&library)?,
        cache: &cache,
        no_cache: opts.no_cache,
        timeout: opts.timeout,
    };
    let started = Instant::now();
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(opts.jobs.max(1))
        .build()?;
    let sany: Vec<Result<SanyRun>> =
        pool.install(|| files.par_iter().map(|f| oracle.run(f)).collect());
    let sany_time = started.elapsed();

    // the rust side runs on one thread so its total is an honest single-core figure
    let lib = Library::new(library.clone());
    let mut rust_total = Duration::ZERO;
    let mut rust_max = (Duration::ZERO, String::new());
    let mut rows = Vec::with_capacity(files.len());
    for (file, sany) in files.iter().zip(sany) {
        let sany = sany?;
        let rel = relative(root, file);
        let started = Instant::now();
        let rust = run_rust(file, &lib);
        let took = started.elapsed();
        rust_total += took;
        if took > rust_max.0 {
            rust_max = (took, rel.clone());
        }
        let row = compare(&rel, &sany, &rust, &known, &out_dir)?;
        rows.push(row);
    }

    write_tsv(&opts.tsv, &rows)?;
    summarize(&rows, &known, sany_time, rust_total, &rust_max);
    println!("wrote {}", opts.tsv.display());
    Ok(rows)
}

fn select_files(root: &Path, opts: &ParityOpts) -> Result<Vec<PathBuf>> {
    let mut files = Vec::new();
    if opts.files.is_empty() {
        for dir in ROOTS {
            let dir = root.join(dir);
            if dir.is_dir() {
                walk(&dir, &mut files)?;
            }
        }
    } else {
        for file in &opts.files {
            files.push(std::path::absolute(file)?);
        }
    }
    files.retain(|f| {
        let rel = relative(root, f);
        opts.only.is_empty() || opts.only.iter().any(|o| rel.contains(o.as_str()))
    });
    files.sort();
    files.dedup();
    Ok(files)
}

fn walk(dir: &Path, out: &mut Vec<PathBuf>) -> Result<()> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .wrap_err_with(|| format!("reading {}", dir.display()))?
        .map(|e| e.map(|e| e.path()))
        .collect::<Result<_, _>>()?;
    entries.sort();
    for path in entries {
        // `metadata` follows symlinks, which `corpus`, `third_party` and `tools` are
        let Ok(meta) = fs::metadata(&path) else {
            continue;
        };
        if meta.is_dir() {
            if path.file_name().is_some_and(|n| n == ".git") {
                continue;
            }
            walk(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "tla") {
            out.push(path);
        }
    }
    Ok(())
}

fn relative(root: &Path, file: &Path) -> String {
    file.strip_prefix(root)
        .unwrap_or(file)
        .to_string_lossy()
        .into_owned()
}

/// `syntax/parity-known.tsv`: after a [`KNOWN_HEADER`] row,
/// `file\tsany\trust\tstructure\tdetail\treason` rows for mismatches left on purpose; a row is
/// `known` only when its SANY verdict, Rust verdict and structure all equal the listed ones and
/// its detail contains the listed text. A missing file lists nothing
fn known_mismatches(root: &Path) -> Result<BTreeMap<String, Known>> {
    let path = root.join("crates/syntax/parity-known.tsv");
    let Ok(text) = fs::read_to_string(&path) else {
        return Ok(BTreeMap::new());
    };
    parse_known(&text).wrap_err_with(|| format!("reading {}", path.display()))
}

fn parse_known(text: &str) -> Result<BTreeMap<String, Known>> {
    let mut lines = text.lines().enumerate();
    match lines.next() {
        Some((_, header)) if header == KNOWN_HEADER => {}
        other => bail!(
            "line 1 is {:?}, not the header {KNOWN_HEADER:?}",
            other.map(|(_, l)| l)
        ),
    }
    let mut known = BTreeMap::new();
    for (i, line) in lines {
        let n = i + 1;
        if line.trim().is_empty() || line.starts_with('#') {
            continue;
        }
        let fields: Vec<&str> = line.splitn(6, '\t').collect();
        let [file, sany, rust, structure, detail, reason] = fields[..] else {
            bail!("line {n} has {} fields, not 6", fields.len());
        };
        if detail.is_empty() {
            bail!("line {n}: the detail text is empty, which would match any failure");
        }
        let Some(sany) = SanyVerdict::parse(sany) else {
            bail!("line {n}: {sany:?} is not a SANY verdict");
        };
        // a SANY run that never judged the module is an oracle fault, never an expected outcome
        if sany == SanyVerdict::Error {
            bail!("line {n}: a SANY error cannot be listed as known");
        }
        let Some(rust) = RustVerdict::parse(rust) else {
            bail!("line {n}: {rust:?} is not a Rust verdict");
        };
        let Some(structure) = Structure::parse(structure) else {
            bail!("line {n}: {structure:?} is not a structure outcome");
        };
        let entry = Known {
            sany,
            rust,
            structure,
            detail: detail.to_owned(),
            reason: reason.to_owned(),
        };
        if known.insert(file.to_owned(), entry).is_some() {
            bail!("line {n}: {file} is listed twice");
        }
    }
    Ok(known)
}

fn stamp(path: &Path) -> Result<String> {
    let meta = fs::metadata(path)?;
    let mtime = meta
        .modified()?
        .duration_since(UNIX_EPOCH)
        .unwrap_or_default()
        .as_nanos();
    Ok(format!("{}:{mtime}", meta.len()))
}

/// A hash of every module under the library directories (path and contents), computed once
/// per run because SANY resolves any module a spec extends or instantiates from there
fn library_stamp(library: &[PathBuf]) -> Result<String> {
    let mut hash = Sha256::new();
    for dir in library {
        hash.update(dir.as_os_str().as_encoded_bytes());
        hash.update([0]);
        let mut modules = Vec::new();
        if dir.is_dir() {
            walk(dir, &mut modules)?;
        }
        for module in modules {
            hash.update(module.as_os_str().as_encoded_bytes());
            hash.update([0]);
            hash.update(fs::read(&module)?);
            hash.update([0]);
        }
        hash.update([1]);
    }
    Ok(hex(&hash.finalize()))
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::new(), |mut s, b| {
        let _ = write!(s, "{b:02x}");
        s
    })
}

struct Oracle<'a> {
    jar: &'a Path,
    jar_stamp: String,
    library: &'a [PathBuf],
    /// [`library_stamp`] of `library`
    library_stamp: String,
    cache: &'a Path,
    no_cache: bool,
    timeout: Duration,
}

impl Oracle<'_> {
    /// SANY's result for `file`, from the cache when nothing it could depend on changed
    fn run(&self, file: &Path) -> Result<SanyRun> {
        let key = self.key(file)?;
        let cached = self.cache.join(format!("{key}.json"));
        if !self.no_cache
            && let Ok(text) = fs::read_to_string(&cached)
            && let Ok(run) = serde_json::from_str(&text)
        {
            return Ok(run);
        }
        let run = self.run_fresh(file)?;
        // a failed JVM, a timeout or a failed export may be transient and says nothing final
        // about the module, so the next run must try again
        let settled = matches!(run.verdict, SanyVerdict::Accept | SanyVerdict::Reject)
            && !matches!(run.xml, Some(Err(_)));
        if settled {
            fs::write(&cached, serde_json::to_string(&run)?)?;
        }
        Ok(run)
    }

    /// A hash of the jar, the library's modules, the file and every module beside it, which is
    /// where SANY finds the modules a spec extends before it looks in the library
    fn key(&self, file: &Path) -> Result<String> {
        let mut hash = Sha256::new();
        hash.update(self.jar_stamp.as_bytes());
        hash.update([0]);
        hash.update(self.library_stamp.as_bytes());
        hash.update([0]);
        hash.update(file.as_os_str().as_encoded_bytes());
        hash.update([0]);
        let dir = file.parent().unwrap_or(Path::new("."));
        let mut siblings: Vec<PathBuf> = fs::read_dir(dir)?
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|e| e == "tla"))
            .collect();
        siblings.sort();
        for sibling in siblings {
            hash.update(sibling.as_os_str().as_encoded_bytes());
            hash.update([0]);
            hash.update(fs::read(&sibling).unwrap_or_default());
            hash.update([0]);
        }
        Ok(hex(&hash.finalize()))
    }

    fn java(&self, file: &Path, main: &str) -> Command {
        let lib = self
            .library
            .iter()
            .map(|d| d.to_string_lossy().into_owned())
            .collect::<Vec<_>>()
            .join(":");
        let mut cmd = Command::new("java");
        cmd.current_dir(file.parent().unwrap_or(Path::new(".")))
            .arg("-XX:+UseSerialGC")
            .arg(format!("-DTLA-Library={lib}"))
            .arg("-cp")
            .arg(self.jar)
            .arg(main);
        cmd
    }

    fn run_fresh(&self, file: &Path) -> Result<SanyRun> {
        let name = file.file_name().unwrap_or_default();
        let mut sany = self.java(file, "tla2sany.SANY");
        sany.arg("-error-codes").arg(name);
        let checked = match capture(&mut sany, Some(self.timeout))? {
            Waited::TimedOut => {
                return Ok(SanyRun {
                    verdict: SanyVerdict::Timeout,
                    report: String::new(),
                    xml: None,
                });
            }
            Waited::Done(c) => c,
        };
        let output = checked.both();
        match classify(checked.status.code(), &output) {
            SanyVerdict::Accept => {}
            verdict => {
                return Ok(SanyRun {
                    verdict,
                    // last, so the excerpt of a run with no error heading shows how it exited
                    report: format!("{output}\n{}", checked.status),
                    xml: None,
                });
            }
        }

        let mut export = self.java(file, "tla2sany.xml.XMLExporter");
        export.args(["-o", "-t"]);
        for dir in self.library {
            export.arg("-I").arg(dir);
        }
        export.arg(name);
        let xml = match capture(&mut export, Some(self.timeout))? {
            Waited::TimedOut => Err("XMLExporter timed out".to_owned()),
            Waited::Done(c) if c.status.success() && c.stdout.contains("<modules>") => Ok(c.stdout),
            Waited::Done(c) => Err(error_excerpt(&c.both())),
        };
        Ok(SanyRun {
            verdict: SanyVerdict::Accept,
            report: String::new(),
            xml: Some(xml),
        })
    }
}

/// The two lines after SANY's first error heading, or the last two lines when it has none
fn error_excerpt(text: &str) -> String {
    let lines: Vec<&str> = text
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect();
    let heading = lines.iter().position(|l| {
        l.starts_with("***Parse Error***")
            || l.starts_with("*** Errors:")
            || l.starts_with("Lexical error")
    });
    let (start, take) = match heading {
        Some(i) if lines[i].starts_with("Lexical error") => (i, 2),
        Some(i) => (i + 1, 2),
        None => (lines.len().saturating_sub(2), 2),
    };
    lines
        .iter()
        .skip(start)
        .take(take)
        .copied()
        .collect::<Vec<_>>()
        .join(" | ")
}

fn run_rust(file: &Path, library: &Library) -> RustRun {
    let result = catch_unwind(AssertUnwindSafe(|| check_file(file, library)));
    match result {
        Err(payload) => {
            let message = payload
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| payload.downcast_ref::<&str>().map(|s| (*s).to_owned()))
                .unwrap_or_else(|| "panic".to_owned());
            RustRun::Panic(message)
        }
        Ok(checked) if checked.accepted() => {
            RustRun::Accept(checked.dump().map(<[String]>::to_vec).unwrap_or_default())
        }
        Ok(checked) => RustRun::Reject(
            checked
                .errors()
                .first()
                .map(ToString::to_string)
                .unwrap_or_default(),
        ),
    }
}

fn compare(
    rel: &str,
    sany: &SanyRun,
    rust: &RustRun,
    known: &BTreeMap<String, Known>,
    out_dir: &Path,
) -> Result<ParityRow> {
    let agree = matches!(
        (sany.verdict, rust),
        (SanyVerdict::Accept, RustRun::Accept(_)) | (SanyVerdict::Reject, RustRun::Reject(_))
    );
    let mut structure = Structure::NotCompared;
    let mut detail = match rust {
        _ if sany.verdict == SanyVerdict::Error => {
            format!("sany failed to run: {}", error_excerpt(&sany.report))
        }
        RustRun::Reject(e) | RustRun::Panic(e) if sany.verdict == SanyVerdict::Accept => {
            format!("rust: {e}")
        }
        RustRun::Accept(_) if sany.verdict != SanyVerdict::Accept => {
            format!("sany: {}", error_excerpt(&sany.report))
        }
        RustRun::Reject(e) => format!("sany: {} || rust: {e}", error_excerpt(&sany.report)),
        _ => String::new(),
    };
    if let (Some(xml), RustRun::Accept(ours)) = (&sany.xml, rust) {
        let base = out_dir.join(rel.replace('/', "__"));
        match xml.as_ref().map(|x| sany_xml::render(x)) {
            Err(e) => {
                structure = Structure::OracleError;
                detail = e.clone();
            }
            Ok(Err(e)) => {
                structure = Structure::OracleError;
                detail = format!("{e:#}");
            }
            Ok(Ok(theirs)) => {
                fs::write(base.with_extension("sany"), theirs.join("\n") + "\n")?;
                let (only_sany, only_rust) = multiset_diff(&theirs, ours);
                let diff_path = base.with_extension("diff");
                if only_sany.is_empty() && only_rust.is_empty() {
                    structure = Structure::Same;
                    let _ = fs::remove_file(diff_path);
                } else {
                    structure = Structure::Differ;
                    detail = format!(
                        "-{} +{}: {} ~ {}",
                        only_sany.len(),
                        only_rust.len(),
                        clip(only_sany.first().map_or("", |s| s.as_str()), 300),
                        clip(only_rust.first().map_or("", |s| s.as_str()), 300),
                    );
                    let mut text = String::new();
                    for line in &only_sany {
                        let _ = writeln!(text, "- {line}");
                    }
                    for line in &only_rust {
                        let _ = writeln!(text, "+ {line}");
                    }
                    fs::write(diff_path, text)?;
                }
            }
        }
    }
    let same_structure = matches!(structure, Structure::NotCompared | Structure::Same);
    let verdict = if agree && same_structure {
        "agree"
    } else if known
        .get(rel)
        .is_some_and(|k| k.matches(sany.verdict, rust.verdict(), structure, &detail))
    {
        "known"
    } else {
        "disagree"
    };
    Ok(ParityRow {
        file: rel.to_owned(),
        sany: sany.verdict.label().to_owned(),
        rust: rust.verdict().label().to_owned(),
        verdict: verdict.to_owned(),
        structure: structure.label().to_owned(),
        detail: one_line(&detail),
    })
}

/// Lines only in `a` and only in `b`, counting repeats
fn multiset_diff(a: &[String], b: &[String]) -> (Vec<String>, Vec<String>) {
    let mut counts: BTreeMap<&str, i64> = BTreeMap::new();
    for line in a {
        *counts.entry(line).or_default() += 1;
    }
    for line in b {
        *counts.entry(line).or_default() -= 1;
    }
    let mut only_a = Vec::new();
    let mut only_b = Vec::new();
    for (line, n) in counts {
        for _ in 0..n.max(0) {
            only_a.push(line.to_owned());
        }
        for _ in 0..(-n).max(0) {
            only_b.push(line.to_owned());
        }
    }
    (only_a, only_b)
}

fn clip(s: &str, n: usize) -> &str {
    match s.char_indices().nth(n) {
        Some((i, _)) => &s[..i],
        None => s,
    }
}

fn one_line(s: &str) -> String {
    s.replace(['\t', '\n', '\r'], " ")
}

fn write_tsv(path: &Path, rows: &[ParityRow]) -> Result<()> {
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir)?;
    }
    let mut text = format!("{HEADER}\n");
    for r in rows {
        let _ = writeln!(
            text,
            "{}\t{}\t{}\t{}\t{}\t{}",
            r.file, r.sany, r.rust, r.verdict, r.structure, r.detail
        );
    }
    fs::write(path, text).wrap_err_with(|| format!("writing {}", path.display()))
}

fn summarize(
    rows: &[ParityRow],
    known: &BTreeMap<String, Known>,
    sany_time: Duration,
    rust_total: Duration,
    rust_max: &(Duration, String),
) {
    let n = rows.len();
    let verdicts = rows.iter().filter(|r| r.sany == r.rust).count();
    let both = rows
        .iter()
        .filter(|r| r.sany == "accept" && r.rust == "accept")
        .count();
    let same = rows.iter().filter(|r| r.structure == "same").count();
    let failures: Vec<&ParityRow> = rows.iter().filter(|r| r.is_failure()).collect();
    let listed: Vec<&ParityRow> = rows.iter().filter(|r| r.verdict == "known").collect();
    println!("modules compared: {n}");
    println!("accept/reject agreement: {verdicts}/{n}");
    println!("structural agreement: {same}/{both} (modules both accept)");
    println!(
        "known mismatches: {} listed, {} hit",
        known.len(),
        listed.len()
    );
    for r in &listed {
        println!(
            "  known {}: {}",
            r.file,
            known.get(&r.file).map_or("", |k| k.reason.as_str())
        );
    }
    for r in rows.iter().filter(|r| r.verdict != "known") {
        let Some(k) = known.get(&r.file) else {
            continue;
        };
        if r.verdict == "agree" {
            println!("  stale known entry (now agrees): {}", r.file);
        } else {
            println!(
                "  known entry does not match: {} lists sany={} rust={} {}, got sany={} rust={} {}",
                r.file,
                k.sany.label(),
                k.rust.label(),
                k.structure.label(),
                r.sany,
                r.rust,
                r.structure
            );
        }
    }
    println!("unlisted mismatches: {}", failures.len());
    for r in failures.iter().take(40) {
        println!(
            "  {} sany={} rust={} {} {}",
            r.file,
            r.sany,
            r.rust,
            r.structure,
            clip(&r.detail, 200)
        );
    }
    println!(
        "time: SANY {:.1}s (parallel), rust {:.3}s total on one thread, slowest {:.1}ms ({})",
        sany_time.as_secs_f64(),
        rust_total.as_secs_f64(),
        rust_max.0.as_secs_f64() * 1e3,
        rust_max.1
    );
}

#[cfg(test)]
mod tests {
    use std::fs::{self, File};
    use std::time::Duration;

    use tempfile::tempdir;

    use super::*;

    const FILE: &str = "third_party/CommunityModules/tests/AllTests.tla";

    fn known_table() -> BTreeMap<String, Known> {
        parse_known(&format!(
            "{KNOWN_HEADER}\n{FILE}\taccept\taccept\toracle-error\tcharacter 0xc\tXMLExporter cannot write U+000C\n"
        ))
        .unwrap()
    }

    fn accepted_without_xml() -> SanyRun {
        SanyRun {
            verdict: SanyVerdict::Accept,
            report: String::new(),
            xml: Some(Err("Invalid character 0xc".to_owned())),
        }
    }

    #[test]
    fn parses_known_entries() {
        let known = known_table();
        assert_eq!(
            known.get(FILE),
            Some(&Known {
                sany: SanyVerdict::Accept,
                rust: RustVerdict::Accept,
                structure: Structure::OracleError,
                detail: "character 0xc".to_owned(),
                reason: "XMLExporter cannot write U+000C".to_owned(),
            })
        );
        // the old formats, an unknown label, a listed SANY error and an empty detail are refused
        let refused = [
            format!("file\treason\n{FILE}\twhy\n"),
            format!("{KNOWN_HEADER}\n{FILE}\twhy\n"),
            format!("{KNOWN_HEADER}\n{FILE}\taccept\taccept\t-\twhy\n"),
            format!("{KNOWN_HEADER}\n{FILE}\taccept\tok\t-\tx\twhy\n"),
            format!("{KNOWN_HEADER}\n{FILE}\terror\treject\t-\tx\twhy\n"),
            format!("{KNOWN_HEADER}\n{FILE}\taccept\taccept\t-\t\twhy\n"),
        ];
        for text in &refused {
            assert!(parse_known(text).is_err(), "{text}");
        }
    }

    #[test]
    fn known_entry_covers_only_its_listed_outcome() {
        let known = known_table();
        let out = tempdir().unwrap();

        let listed = compare(
            FILE,
            &accepted_without_xml(),
            &RustRun::Accept(Vec::new()),
            &known,
            out.path(),
        )
        .unwrap();
        assert_eq!(
            (
                listed.sany.as_str(),
                listed.rust.as_str(),
                listed.structure.as_str(),
                listed.verdict.as_str()
            ),
            ("accept", "accept", "oracle-error", "known")
        );
        assert!(!listed.is_failure());

        // a rust reject in the same module is a different mismatch than the one listed
        let other = compare(
            FILE,
            &accepted_without_xml(),
            &RustRun::Reject("unknown operator".to_owned()),
            &known,
            out.path(),
        )
        .unwrap();
        assert_eq!(
            (
                other.sany.as_str(),
                other.rust.as_str(),
                other.structure.as_str(),
                other.verdict.as_str()
            ),
            ("accept", "reject", "-", "disagree")
        );
        assert!(other.is_failure());

        // an export failure other than the listed one is not covered either
        let unlisted_export = SanyRun {
            xml: Some(Err("Invalid character 0x1".to_owned())),
            ..accepted_without_xml()
        };
        let export = compare(
            FILE,
            &unlisted_export,
            &RustRun::Accept(Vec::new()),
            &known,
            out.path(),
        )
        .unwrap();
        assert_eq!(
            (export.structure.as_str(), export.verdict.as_str()),
            ("oracle-error", "disagree")
        );
        assert!(export.is_failure());
    }

    #[test]
    fn classifies_sany_exits() {
        let banner = "****** SANY2 Version 2.2 created 08 July 2020\n";
        let jvm = "Unrecognized VM option 'NoSuchVmOption'\n\
                   Error: Could not create the Java Virtual Machine.\n";
        assert_eq!(classify(Some(0), banner), SanyVerdict::Accept);
        assert_eq!(classify(Some(4), banner), SanyVerdict::Reject);
        assert_eq!(classify(Some(255), banner), SanyVerdict::Reject);
        assert_eq!(classify(Some(1), jvm), SanyVerdict::Error);
        assert_eq!(classify(Some(1), banner), SanyVerdict::Error);
        assert_eq!(classify(Some(0), ""), SanyVerdict::Error);
        assert_eq!(classify(Some(255), jvm), SanyVerdict::Error);
        // killed by a signal
        assert_eq!(classify(None, banner), SanyVerdict::Error);
    }

    #[test]
    fn sany_error_never_agrees() {
        let run = SanyRun {
            verdict: SanyVerdict::Error,
            report: "Error: Could not create the Java Virtual Machine.\nexit status: 1".to_owned(),
            xml: None,
        };
        let out = tempdir().unwrap();
        let row = compare(
            "specs/A.tla",
            &run,
            &RustRun::Reject("parse error".to_owned()),
            &BTreeMap::new(),
            out.path(),
        )
        .unwrap();
        assert_eq!(
            (row.sany.as_str(), row.verdict.as_str()),
            ("error", "disagree")
        );
        assert!(row.is_failure());
        assert!(row.detail.starts_with("sany failed to run: "));
    }

    #[test]
    fn cache_key_follows_library_modules() {
        let dir = tempdir().unwrap();
        let lib = dir.path().join("lib");
        let spec = dir.path().join("spec");
        fs::create_dir_all(lib.join("nested")).unwrap();
        fs::create_dir_all(&spec).unwrap();
        fs::write(lib.join("Lib.tla"), "---- MODULE Lib ----\nX == 1\n====\n").unwrap();
        fs::write(
            spec.join("A.tla"),
            "---- MODULE A ----\nEXTENDS Lib\n====\n",
        )
        .unwrap();
        let library = vec![lib.clone(), dir.path().join("missing")];
        let key = |library_stamp: String| {
            Oracle {
                jar: Path::new("tla2tools.jar"),
                jar_stamp: "1:1".to_owned(),
                library: &library,
                library_stamp,
                cache: dir.path(),
                no_cache: false,
                timeout: Duration::from_secs(1),
            }
            .key(&spec.join("A.tla"))
            .unwrap()
        };

        let first = library_stamp(&library).unwrap();
        assert_eq!(library_stamp(&library).unwrap(), first);
        let first_key = key(first.clone());

        // same size and the original mtime restored, so only the contents tell the edit apart
        let mtime = fs::metadata(lib.join("Lib.tla"))
            .unwrap()
            .modified()
            .unwrap();
        fs::write(lib.join("Lib.tla"), "---- MODULE Lib ----\nX == 2\n====\n").unwrap();
        File::options()
            .write(true)
            .open(lib.join("Lib.tla"))
            .unwrap()
            .set_modified(mtime)
            .unwrap();
        let edited = library_stamp(&library).unwrap();
        assert_ne!(edited, first);
        assert_ne!(key(edited.clone()), first_key);

        fs::write(lib.join("nested/Deep.tla"), "---- MODULE Deep ----\n====\n").unwrap();
        let added = library_stamp(&library).unwrap();
        assert_ne!(added, edited);

        // files SANY never reads leave the key alone
        fs::write(lib.join("README.md"), "notes").unwrap();
        assert_eq!(library_stamp(&library).unwrap(), added);
    }

    #[test]
    fn empty_selection_fails() {
        let dir = tempdir().unwrap();
        fs::create_dir_all(dir.path().join("tools")).unwrap();
        fs::write(dir.path().join("tools/tla2tools.jar"), "").unwrap();
        fs::write(dir.path().join("A.tla"), "").unwrap();
        let opts = ParityOpts {
            files: vec![dir.path().join("A.tla")],
            only: vec!["NoSuchModule".to_owned()],
            jobs: 1,
            no_cache: true,
            timeout: Duration::from_secs(1),
            tsv: dir.path().join("out.tsv"),
        };
        let err = sany_parity(dir.path(), &opts).unwrap_err();
        assert!(format!("{err}").starts_with("no modules selected"), "{err}");
        assert!(!opts.tsv.exists());
    }
}
