//! `warpspec sany`: SANY's parser and semantic checker, for the scripts, editors and agents
//! written for `java tla2sany.SANY`, run in-process by the Rust front end (`warpspec-syntax`)
//! with no Java
//!
//! Modules named by EXTENDS and INSTANCE resolve as `warpspec check` resolves them: the spec's
//! directory, then each `--lib` directory, then each `TLA_PATH` directory, then the built-in
//! CommunityModules, TLC and TLAPS modules, then SANY's standard modules. Run as
//! `warpspec java ... tla2sany.SANY`, they resolve as Java SANY resolves them instead
//! ([`Search::Java`]). Each error and warning is printed on stderr as `FILE:LINE:COL: ...`.
//! The specs are checked in order, stopping at the first one rejected, and the exit code is
//! SANY's with `-error-codes`: 0 when every spec is accepted, 4 for a semantic or level error,
//! and 255 for a spec that is missing or does not parse. SANY without `-error-codes` exits 0
//! on a semantic error; warpspec never does, so a rejected spec cannot pass for an accepted one

use std::ffi::OsString;
use std::fmt;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use serde_json::{Value, json};
use warpspec_modules::Standard;
use warpspec_syntax::{Checked, Diagnostic, Library, Phase, SearchDir, check_file};

use crate::java::ModulePath;

/// The colon- (`;` on Windows) separated directories searched after `--lib`
pub const TLA_PATH: &str = "TLA_PATH";

const USAGE: &str = "Usage: warpspec sany [--lib DIR]... [--json] SPEC[.tla]...";

const HELP: &str = "\
Parse and check TLA+ modules without Java

Usage: warpspec sany [--lib DIR]... [--json] SPEC[.tla]...

Checks syntax, name resolution, arities, and levels for each SPEC and its dependencies.
Prints diagnostics to stderr as FILE:LINE:COL and exits with SANY codes:
0 accepted, 4 semantic or level error, 255 missing file or parse error, 1 bad CLI args.

Options:
  --lib DIR           Extra directory to search for modules; repeatable
  --json              Output JSON on stdout instead of stderr diagnostics
  -error-codes        Accepted for compatibility; warpspec always exits non-zero on error
  -h, -help, --help   Print this help";

/// SANY switches warpspec has no counterpart for, refused because ignoring them would lose
/// what they ask for, with why
const UNSUPPORTED: &[(&str, &str)] = &[
    ("-S", "warpspec sany always runs the semantic checks"),
    ("-s", "warpspec sany always runs the semantic checks"),
    ("-L", "warpspec sany always runs the level checks"),
    ("-l", "warpspec sany always runs the level checks"),
    ("-D", "warpspec sany has no SANY debugging output"),
    ("-d", "warpspec sany has no SANY debugging output"),
    ("-STAT", "warpspec sany prints no SANY statistics"),
    ("-stat", "warpspec sany prints no SANY statistics"),
];

/// A `warpspec sany` command line, parsed
#[derive(Debug, PartialEq)]
pub struct Invocation {
    /// The root modules to check, each with its `.tla` extension
    pub specs: Vec<PathBuf>,
    /// The `--lib` directories, in order
    pub libs: Vec<PathBuf>,
    pub json: bool,
}

/// Why a command line cannot run
#[derive(Debug, PartialEq)]
pub enum ArgError {
    /// `-h`, `-help` or `--help`: print the options
    Help,
    Unknown(String),
    Unsupported {
        flag: String,
        why: &'static str,
    },
    MissingValue(String),
    NoSpec,
}

impl fmt::Display for ArgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Help => f.write_str("--help"),
            Self::Unknown(flag) => write!(f, "unrecognized option: {flag}"),
            Self::Unsupported { flag, why } => {
                write!(f, "the SANY option {flag} is not supported: {why}")
            }
            Self::MissingValue(flag) => write!(f, "the option {flag} needs a value"),
            Self::NoSpec => f.write_str("missing input TLA+ module"),
        }
    }
}

/// The specs and options of `warpspec sany`, as `java tla2sany.SANY` takes them plus `--lib`
/// and `--json`
pub fn parse(args: &[OsString]) -> Result<Invocation, ArgError> {
    let mut inv = Invocation {
        specs: Vec::new(),
        libs: Vec::new(),
        json: false,
    };
    let mut args = args.iter();
    let mut only_specs = false;
    while let Some(arg) = args.next() {
        let text = arg.to_string_lossy();
        if only_specs || !text.starts_with('-') || text == "-" {
            inv.specs.push(with_extension(PathBuf::from(arg)));
            continue;
        }
        match &*text {
            "--" => only_specs = true,
            "-h" | "-help" | "--help" => return Err(ArgError::Help),
            "-error-codes" | "--error-codes" => {}
            "--json" => inv.json = true,
            "--lib" => {
                let dir = args
                    .next()
                    .ok_or_else(|| ArgError::MissingValue("--lib".into()))?;
                inv.libs.push(PathBuf::from(dir));
            }
            flag => match flag.strip_prefix("--lib=") {
                Some(dir) => inv.libs.push(PathBuf::from(dir)),
                None => {
                    return Err(match UNSUPPORTED.iter().find(|(name, _)| *name == flag) {
                        Some(&(name, why)) => ArgError::Unsupported {
                            flag: name.into(),
                            why,
                        },
                        None => ArgError::Unknown(flag.into()),
                    });
                }
            },
        }
    }
    if inv.specs.is_empty() {
        return Err(ArgError::NoSpec);
    }
    Ok(inv)
}

/// SANY reads `Spec` as `Spec.tla`; an extension in any case is kept
fn with_extension(spec: PathBuf) -> PathBuf {
    if spec
        .extension()
        .is_some_and(|e| e.eq_ignore_ascii_case("tla"))
    {
        return spec;
    }
    let mut name = spec.into_os_string();
    name.push(".tla");
    PathBuf::from(name)
}

/// How a spec fared
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    Accepted,
    /// A semantic or level error: SANY's exit 4 under `-error-codes`
    SemanticError,
    /// A spec or module that is missing or does not parse: SANY's exit 255 (its -1)
    ParseError,
}

impl Outcome {
    fn of(checked: &Checked) -> Self {
        let parse = |d: &Diagnostic| matches!(d.phase, Phase::Load | Phase::Parse);
        match checked.errors() {
            [] => Self::Accepted,
            errors if errors.iter().any(parse) => Self::ParseError,
            _ => Self::SemanticError,
        }
    }

    pub fn exit_code(self) -> u8 {
        match self {
            Self::Accepted => 0,
            Self::SemanticError => 4,
            Self::ParseError => 255,
        }
    }
}

/// One spec, checked
pub struct SpecResult {
    pub spec: PathBuf,
    pub checked: Checked,
    pub pcal_warnings: Vec<Diagnostic>,
}

impl SpecResult {
    pub fn outcome(&self) -> Outcome {
        Outcome::of(&self.checked)
    }
}

/// Where a run looks for the specs and their modules
#[derive(Debug)]
pub enum Search {
    /// As `warpspec check` looks: the spec's directory, `--lib`, then `TLA_PATH`
    Warpspec,
    /// As Java SANY looks under `warpspec java`: the working directory, then the Java
    /// command line's module path, never the spec's own directory. A spec not found where
    /// its path points is looked up there too, as SANY looks up its root module
    Java(ModulePath),
}

/// The library `inv`'s specs resolve through under `search`, with `tla_path` the `TLA_PATH`
/// directories; SANY's standard modules always keep SANY's text
fn library(inv: &Invocation, search: &Search, tla_path: &[PathBuf]) -> Library {
    let path = match search {
        Search::Warpspec => std::iter::once(SearchDir::RootDir)
            .chain(inv.libs.iter().chain(tla_path).cloned().map(SearchDir::Dir))
            .collect(),
        // the empty path is the working directory, and keeps the names SANY prints relative
        Search::Java(java) => std::iter::once(PathBuf::new())
            .chain(java.dirs())
            .chain(inv.libs.iter().cloned())
            .map(SearchDir::Dir)
            .collect(),
    };
    warpspec_modules::add_to(Library::with_path(path), Standard::Sany)
}

/// Checks the specs of `inv` in order, stopping after the first one rejected, as SANY does
/// under `-error-codes`
pub fn run(inv: &Invocation, search: &Search, tla_path: &[PathBuf]) -> Vec<SpecResult> {
    let library = library(inv, search, tla_path);
    let mut results = Vec::new();
    for spec in &inv.specs {
        let spec = match search {
            Search::Warpspec => spec.clone(),
            Search::Java(java) => java.find(spec),
        };
        let checked = check_file(&spec, &library);
        let accepted = checked.accepted();
        let paths: Vec<PathBuf> = checked
            .sources()
            .iter()
            .filter_map(|s| s.path.clone())
            .collect();
        let pcal_warnings = crate::pcal::check_stale_files(&paths)
            .into_iter()
            .map(|(module, path, msg)| {
                Diagnostic::new(Phase::Parse, module, None, msg).in_file(Some(path))
            })
            .collect();
        results.push(SpecResult {
            spec,
            checked,
            pcal_warnings,
        });
        if !accepted {
            break;
        }
    }
    results
}

/// The directories `TLA_PATH` names, in order
pub fn tla_path() -> Vec<PathBuf> {
    std::env::var_os(TLA_PATH)
        .map(|v| {
            std::env::split_paths(&v)
                .filter(|d| !d.as_os_str().is_empty())
                .collect()
        })
        .unwrap_or_default()
}

/// The banner SANY prints first, which tools read to tell that SANY ran
const BANNER: &str = "****** SANY2 Version 2.2 (warpspec sany)";

/// `warpspec sany`: checks the specs the command line `args` names, looking for them and their
/// modules as `search` says. Under [`Search::Java`] it also prints SANY's banner and progress
/// lines on stdout, as Java SANY does, for tools that read them
pub fn main(args: &[OsString], search: Search) -> ExitCode {
    let inv = match parse(args) {
        Ok(inv) => inv,
        Err(ArgError::Help) => {
            println!("{HELP}");
            return ExitCode::SUCCESS;
        }
        Err(e) => {
            if args.iter().any(|a| a == "--json") {
                println!(
                    "{}",
                    json!({ "accepted": false, "exit_code": 1, "error": e.to_string(), "specs": [] })
                );
            } else {
                eprintln!("warpspec sany: {e}\n{USAGE}");
            }
            return ExitCode::from(1);
        }
    };
    // Java SANY knows no TLA_PATH
    let tla_path = match search {
        Search::Warpspec => tla_path(),
        Search::Java(_) => Vec::new(),
    };
    let results = run(&inv, &search, &tla_path);
    let last = results
        .last()
        .map_or(Outcome::Accepted, SpecResult::outcome);
    if inv.json {
        println!("{}", to_json(&results, last));
        return ExitCode::from(last.exit_code());
    }
    let java = matches!(search, Search::Java(_));
    if java {
        println!("\n{BANNER}\n");
    }
    for r in &results {
        if java {
            print_progress(r);
        }
        for d in r.checked.errors() {
            eprintln!("{}", Shown::new(d, &r.spec, "error"));
        }
        for d in r.checked.warnings().iter().chain(&r.pcal_warnings) {
            eprintln!("{}", Shown::new(d, &r.spec, "warning"));
        }
    }
    ExitCode::from(last.exit_code())
}

/// SANY's progress lines for one spec: each file it parsed, then each module it processed
fn print_progress(r: &SpecResult) {
    let sources = r.checked.sources();
    if sources.is_empty() {
        println!("Parsing file {}", r.spec.display());
        return;
    }
    let mut parsed: Vec<_> = sources.iter().collect();
    parsed.sort_by_key(|f| f.parsed);
    for f in parsed {
        match &f.path {
            Some(p) => println!("Parsing file {}", p.display()),
            None => println!("Parsing file (built-in) {}.tla", f.name),
        }
    }
    if r.checked.errors().iter().all(|d| d.phase != Phase::Parse) {
        for f in sources {
            println!("Semantic processing of module {}", f.name);
        }
    }
}

/// A diagnostic as `warpspec sany` prints it: `FILE:LINE:COL: PHASE error in module M: ...`
struct Shown<'a> {
    d: &'a Diagnostic,
    file: Option<&'a Path>,
    severity: &'static str,
}

impl<'a> Shown<'a> {
    fn new(d: &'a Diagnostic, spec: &'a Path, severity: &'static str) -> Self {
        Self {
            d,
            file: file_of(d, spec),
            severity,
        }
    }
}

impl fmt::Display for Shown<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let d = self.d;
        match (self.file, &d.range) {
            (Some(file), Some(r)) => {
                write!(f, "{}:{}:{}: ", file.display(), r.begin_line, r.begin_col)?
            }
            (Some(file), None) => write!(f, "{}: ", file.display())?,
            // a standard or built-in module, or SANY's built-ins, have no file
            (None, Some(r)) => write!(f, "{}:{}:{}: ", d.module, r.begin_line, r.begin_col)?,
            (None, None) => {}
        }
        write!(
            f,
            "{} {} in module {}: {}",
            d.phase, self.severity, d.module, d.message
        )
    }
}

/// The file `d` is in: the one the front end read its module from, or else the spec itself
/// when the error is in the spec's own module, as when the spec is missing
fn file_of<'a>(d: &'a Diagnostic, spec: &'a Path) -> Option<&'a Path> {
    d.file.as_deref().or_else(|| {
        spec.file_stem()
            .is_some_and(|stem| *stem == *d.module)
            .then_some(spec)
    })
}

fn diagnostic_json(d: &Diagnostic, spec: &Path) -> Value {
    json!({
        "phase": d.phase.to_string(),
        "module": d.module,
        "file": file_of(d, spec),
        "range": d.range.map(|r| json!({
            "begin_line": r.begin_line,
            "begin_col": r.begin_col,
            "end_line": r.end_line,
            "end_col": r.end_col,
        })),
        "message": d.message,
    })
}

/// The JSON report: whether every spec was accepted, the exit code, and the errors and
/// warnings of each spec checked, the last of them the first rejected
fn to_json(results: &[SpecResult], last: Outcome) -> Value {
    let specs: Vec<Value> = results
        .iter()
        .map(|r| {
            let diags = |list: &[Diagnostic]| -> Vec<Value> {
                list.iter().map(|d| diagnostic_json(d, &r.spec)).collect()
            };
            let warnings: Vec<Value> = r
                .checked
                .warnings()
                .iter()
                .chain(&r.pcal_warnings)
                .map(|d| diagnostic_json(d, &r.spec))
                .collect();
            json!({
                "spec": r.spec,
                "module": r.checked.root(),
                "accepted": r.checked.accepted(),
                "errors": diags(r.checked.errors()),
                "warnings": warnings,
            })
        })
        .collect();
    json!({
        "accepted": last == Outcome::Accepted,
        "exit_code": last.exit_code(),
        "specs": specs,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(a: &[&str]) -> Vec<OsString> {
        a.iter().map(OsString::from).collect()
    }

    #[test]
    fn parses_sany_and_warpspec_options() {
        let inv = parse(&args(&[
            "-error-codes",
            "--lib",
            "a",
            "--lib=b",
            "--json",
            "Spec",
            "dir/Other.tla",
        ]))
        .expect("the arguments parse");
        assert_eq!(
            inv,
            Invocation {
                specs: vec!["Spec.tla".into(), "dir/Other.tla".into()],
                libs: vec!["a".into(), "b".into()],
                json: true,
            }
        );
        assert_eq!(
            parse(&args(&["--", "-odd"])).expect("parses").specs,
            vec![PathBuf::from("-odd.tla")]
        );
        assert_eq!(parse(&args(&["-error-codes"])), Err(ArgError::NoSpec));
        assert_eq!(
            parse(&args(&["--lib"])),
            Err(ArgError::MissingValue("--lib".into()))
        );
        assert_eq!(
            parse(&args(&["-x", "S"])),
            Err(ArgError::Unknown("-x".into()))
        );
        assert!(matches!(
            parse(&args(&["-S", "S"])),
            Err(ArgError::Unsupported { flag, .. }) if flag == "-S"
        ));
    }

    #[test]
    fn keeps_an_extension_in_any_case() {
        assert_eq!(with_extension("V.TLA".into()), PathBuf::from("V.TLA"));
        assert_eq!(with_extension("V".into()), PathBuf::from("V.tla"));
        assert_eq!(with_extension("a.b/V".into()), PathBuf::from("a.b/V.tla"));
    }
}
