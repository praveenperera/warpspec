//! The generic-checker shim FuzzTLA runs in place of a TLC-compatible tool: it checks the
//! generated module with `warpspec check` on the CPU and turns warpspec's JSON report into
//! TLC's exit status and statistics line, which FuzzTLA classifies (its ADR 0033)
//!
//! FuzzTLA files every exit status outside TLC's table as a crash and compares no crash, so
//! a refusal, an encoding stop, a warpspec fault and a timeout leave the entry out of
//! FuzzTLA's comparison. The first line of the output names which one it was, and
//! `fuzz report` reads it back
//!
//! FuzzTLA keeps no copy of the cfg it wrote, so with `--archive` the adapter keeps the module
//! and the cfg warpspec checked, under the module's digest and then the cfg's, with the
//! verdict FuzzTLA records for the check, for `fuzz extract`

use std::ffi::OsStr;
use std::fmt;
use std::fs;
use std::path::{Component, Path, PathBuf};
use std::process::Command;
use std::sync::LazyLock;
use std::time::Duration;

use color_eyre::eyre::{Context, Result, eyre};
use regex::Regex;
use serde::Deserialize;
use sha2::{Digest, Sha256};

use super::corpus::Verdict;
use crate::util::{self, Waited};

/// The prefix of the adapter's first output line, which `fuzz report` parses
pub const TAG: &str = "warpspec-fuzz:";
const INTEGER_TOO_BIG: &str = "TLC can't handle a number this big.";

/// Exit status for a refusal, outside TLC's table so FuzzTLA files it as a crash
pub const EXIT_REFUSED: u8 = 1;
/// Exit status for a warpspec fault: a failed build, an unexpected runner failure or
/// unreadable output
pub const EXIT_FAULT: u8 = 3;
/// Exit status when warpspec ran past the adapter's limit
pub const EXIT_TIMEOUT: u8 = 4;
/// Exit status for an encoding stop, outside TLC's table so it is never compared as a failure
pub const EXIT_ENCODING: u8 = 5;

/// How one warpspec check ended, in the terms FuzzTLA compares
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The search completed with no violation
    Passed { generated: u64, distinct: u64 },
    /// A violation TLC reports with a counterexample: an assumption (10), a deadlock (11), a
    /// safety (12) or a liveness (13) violation
    Counterexample { exit: TlcViolation, what: String },
    /// An error TLC reports as a failed evaluation, with TLC's exit code: a false `Assert` (14),
    /// an action whose evaluation failed or the cfg's VIEW on an initial state (75), an
    /// invariant whose evaluation failed (76), or a standard-module exception computing a
    /// successor, such as `\div` by 0, or a `[][A]_v` property's other error (255)
    EvalError { exit: u8, message: String },
    /// A spec SANY rejects (150) or a cfg TLC rejects (151), with TLC's exit code
    Rejected { exit: u8, message: String },
    /// warpspec's `encoding_overflow`: a successor value outside the state encoding. Also a
    /// generation stop on an initial value outside the encoding, the same stop in the first
    /// state. It is no verdict TLC could match, so it stays out of FuzzTLA's comparison
    EncodingStop { message: String },
    /// warpspec declined the spec: a construct it does not support, or a full table
    Refused { reason: Refusal, message: String },
    /// warpspec failed in a way that is a bug in warpspec itself
    Fault { kind: String, message: String },
    /// The check ran past the adapter's limit
    Timeout { seconds: u64 },
}

/// TLC's exit statuses for a counterexample
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TlcViolation {
    Assumption = 10,
    Deadlock = 11,
    Safety = 12,
    /// A temporal property, and, as TLC files them, an initial-state or action property
    Liveness = 13,
}

/// Why warpspec declined a spec
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The generator rejected a construct
    Unsupported,
    /// The fingerprint table or frontier filled up
    Capacity,
}

impl Refusal {
    pub fn label(self) -> &'static str {
        match self {
            Self::Unsupported => "unsupported",
            Self::Capacity => "capacity",
        }
    }

    pub fn parse(label: &str) -> Option<Self> {
        [Self::Unsupported, Self::Capacity]
            .into_iter()
            .find(|r| r.label() == label)
    }
}

impl Outcome {
    /// The verdict FuzzTLA records for this outcome's exit status: anything outside TLC's
    /// table is a crash
    pub fn verdict(&self) -> Verdict {
        match self {
            Self::Passed { .. } => Verdict::Pass,
            Self::Counterexample { .. } => Verdict::Counterexample,
            Self::EvalError { .. } | Self::Rejected { .. } => Verdict::Fail,
            _ => Verdict::Crashed,
        }
    }

    /// Stock FuzzTLA accepts 255 only for an oversized literal. Keep the raw exit in the
    /// diagnostic and send its evaluation status for other module errors
    pub fn exit_code(&self) -> u8 {
        match self {
            Self::Passed { .. } => 0,
            Self::Counterexample { exit, .. } => *exit as u8,
            Self::EvalError { exit: 255, message } if !message.contains(INTEGER_TOO_BIG) => 75,
            Self::EvalError { exit, .. } | Self::Rejected { exit, .. } => *exit,
            Self::EncodingStop { .. } => EXIT_ENCODING,
            Self::Refused { .. } => EXIT_REFUSED,
            Self::Fault { .. } => EXIT_FAULT,
            Self::Timeout { .. } => EXIT_TIMEOUT,
        }
    }

    /// The adapter's output: the tag line, then, for a pass, TLC's statistics line, which
    /// FuzzTLA reads into the entry's distinct-state count, or, for a failure, TLC's `Error:`
    /// line, which FuzzTLA reads into the entry's failure detail
    pub fn render(&self) -> String {
        let mut out = format!("{TAG} {self}\n");
        match self {
            Self::Passed {
                generated,
                distinct,
            } => out.push_str(&format!(
                "{generated} states generated, {distinct} distinct states found, 0 states left on queue.\n"
            )),
            // FuzzTLA reads a TLC-style checker's failure detail from its first `Error:` line,
            // which tells TLC's integer limit apart from the spec's own errors
            Self::EvalError { message, .. } | Self::Rejected { message, .. } => {
                out.push_str(&format!("Error: {message}\n"));
            }
            _ => {}
        }
        out
    }

    /// Parses warpspec's `--json` report, given the status its process exited with (`None`
    /// for a signal). warpspec exits with the code its report names, so a report from a
    /// process that died or exited otherwise is not trusted
    pub fn from_report(json: &str, status: Option<i32>) -> Self {
        let report: Report = match serde_json::from_str(json.trim()) {
            Ok(r) => r,
            Err(e) => {
                return Self::Fault {
                    kind: "output".into(),
                    message: format!("warpspec's output is not its JSON report: {e}"),
                };
            }
        };
        if status != Some(i32::from(report.exit_code)) {
            return Self::Fault {
                kind: "process".into(),
                message: format!(
                    "warpspec's report says exit code {}, but it exited otherwise",
                    report.exit_code
                ),
            };
        }
        let error = report.error.unwrap_or_default();
        let message = || one_line(error.message.as_deref().unwrap_or(""));
        match report.result.as_str() {
            "ok" => match report.stats {
                Some(s) => Self::Passed {
                    generated: s.generated,
                    distinct: s.distinct,
                },
                None => Self::Fault {
                    kind: "output".into(),
                    message: "a pass without statistics".into(),
                },
            },
            "violation" => {
                let v = report.violation.unwrap_or_default();
                let exit = if matches!(v.kind.as_deref(), Some("temporal" | "initial" | "action")) {
                    TlcViolation::Liveness
                } else {
                    TlcViolation::Safety
                };
                Self::Counterexample {
                    exit,
                    what: v.property.unwrap_or_default(),
                }
            }
            "deadlock" => Self::Counterexample {
                exit: TlcViolation::Deadlock,
                what: "deadlock".into(),
            },
            "error" => match error.kind.as_str() {
                "assumption" => Self::Counterexample {
                    exit: TlcViolation::Assumption,
                    what: message(),
                },
                _ => Self::EvalError {
                    exit: report.exit_code,
                    message: message(),
                },
            },
            "stopped" => Self::from_stop(&error, report.exit_code),
            other => Self::Fault {
                kind: "output".into(),
                message: format!("unknown result {other:?}"),
            },
        }
    }

    /// The outcome of a stop warpspec reported as `error`, exiting `exit`: one rule for its
    /// JSON report and the stop line `warpspec tlc` prints
    fn from_stop(error: &ReportError, exit: u8) -> Self {
        let message = one_line(error.message.as_deref().unwrap_or(""));
        match error.stopped(i32::from(exit)) {
            Stopped::Encoding | Stopped::InitEncoding => Self::EncodingStop { message },
            Stopped::Rejected => Self::Rejected { exit, message },
            Stopped::Unsupported | Stopped::Unsettled => Self::Refused {
                reason: Refusal::Unsupported,
                message,
            },
            Stopped::Capacity => Self::Refused {
                reason: Refusal::Capacity,
                message,
            },
            Stopped::Fault => Self::Fault {
                kind: if error.kind == "generation" {
                    "generator".into()
                } else {
                    error.kind.clone()
                },
                message,
            },
        }
    }

    /// Parses `warpspec tlc` stdout/stderr and exit status into the FuzzTLA outcome model
    pub fn from_tlc_output(stdout: &str, stderr: &str, status: Option<i32>) -> Self {
        static TLC_STATS: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"(?m)^(\d+) states generated, (\d+) distinct states found")
                .expect("valid regex")
        });
        static TLC_INV: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(r"^Error: Invariant (\S+) is violated").expect("valid regex")
        });
        static TLC_PROP: LazyLock<Regex> = LazyLock::new(|| {
            Regex::new(
                r"^Error: (?:Temporal property|Action property|Property) (.+?) (?:was|is) violated",
            )
            .expect("valid regex")
        });

        let combined = if stderr.is_empty() {
            stdout.to_string()
        } else if stdout.is_empty() {
            stderr.to_string()
        } else {
            format!("{stdout}\n{stderr}")
        };
        let first_error = || -> String {
            combined
                .lines()
                .find_map(|l| l.trim().strip_prefix("Error:"))
                .map(one_line)
                .filter(|s| !s.is_empty())
                .unwrap_or_else(|| {
                    combined
                        .lines()
                        .map(str::trim)
                        .find(|l| {
                            !l.is_empty()
                                && !l.starts_with("TLC2 Version")
                                && !l.starts_with("Running ")
                                && !l.starts_with("Starting ")
                                && !l.starts_with("Finished in ")
                        })
                        .map(one_line)
                        .unwrap_or_default()
                })
        };

        // only stderr is warpspec's own; the model's prints go to stdout
        if panicked(stderr) {
            return Self::Fault {
                kind: "process".into(),
                message: first_error(),
            };
        }
        match status {
            Some(0) => match TLC_STATS.captures_iter(stdout).last() {
                Some(caps) => match (caps[1].parse::<u64>(), caps[2].parse::<u64>()) {
                    (Ok(generated), Ok(distinct)) => Self::Passed {
                        generated,
                        distinct,
                    },
                    _ => Self::Fault {
                        kind: "output".into(),
                        message: "warpspec tlc printed unparseable statistics".into(),
                    },
                },
                None => Self::Fault {
                    kind: "output".into(),
                    message: "warpspec tlc exited 0 without a statistics line".into(),
                },
            },
            Some(10) => Self::Counterexample {
                exit: TlcViolation::Assumption,
                what: first_error(),
            },
            Some(11) => Self::Counterexample {
                exit: TlcViolation::Deadlock,
                what: "deadlock".into(),
            },
            Some(12) => {
                let what = combined
                    .lines()
                    .find_map(|l| TLC_INV.captures(l.trim()).map(|c| c[1].to_string()))
                    .unwrap_or_else(first_error);
                Self::Counterexample {
                    exit: TlcViolation::Safety,
                    what,
                }
            }
            Some(13) => {
                let what = combined
                    .lines()
                    .find_map(|l| TLC_PROP.captures(l.trim()).map(|c| c[1].to_string()))
                    .unwrap_or_else(first_error);
                Self::Counterexample {
                    exit: TlcViolation::Liveness,
                    what,
                }
            }
            Some(code @ (14 | 75 | 76 | 77)) => Self::EvalError {
                exit: code as u8,
                message: first_error(),
            },
            Some(255) => {
                // warpspec stops on its encoding with exit 1, so a 255 is always an evaluation
                // error, whatever the model printed
                let message = first_error();
                if combined.contains(INTEGER_TOO_BIG) {
                    Self::EvalError {
                        exit: 255,
                        message: INTEGER_TOO_BIG.into(),
                    }
                } else {
                    Self::EvalError { exit: 255, message }
                }
            }
            Some(code @ (150 | 151)) => Self::Rejected {
                exit: code as u8,
                message: first_error(),
            },
            Some(1) => match ReportError::from_text(stderr) {
                Some(error) => Self::from_stop(&error, 1),
                None => {
                    let msg = first_error();
                    Self::Fault {
                        kind: "process".into(),
                        message: if msg.is_empty() {
                            "warpspec tlc exited 1 with no diagnostic".into()
                        } else {
                            format!("warpspec tlc exited 1 without a stop line: {msg}")
                        },
                    }
                }
            },
            Some(code) => Self::Fault {
                kind: "process".into(),
                message: format!(
                    "warpspec tlc exited with status {code}: {}",
                    one_line(&util::tail_lines(&combined, 5))
                ),
            },
            None => Self::Fault {
                kind: "process".into(),
                message: format!(
                    "warpspec tlc terminated by signal: {}",
                    one_line(&util::tail_lines(&combined, 5))
                ),
            },
        }
    }
}

impl Outcome {
    /// The outcome with `prefix` removed from its message
    fn without_prefix(self, prefix: &str) -> Self {
        let strip = |m: String| m.replace(prefix, "");
        match self {
            Self::Refused { reason, message } => Self::Refused {
                reason,
                message: strip(message),
            },
            Self::Fault { kind, message } => Self::Fault {
                kind,
                message: strip(message),
            },
            Self::EvalError { exit, message } => Self::EvalError {
                exit,
                message: strip(message),
            },
            Self::Rejected { exit, message } => Self::Rejected {
                exit,
                message: strip(message),
            },
            Self::EncodingStop { message } => Self::EncodingStop {
                message: strip(message),
            },
            other => other,
        }
    }
}

impl fmt::Display for Outcome {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Passed { distinct, .. } => write!(f, "pass distinct={distinct}"),
            Self::Counterexample { exit, what } => {
                write!(f, "counterexample exit={} {what}", *exit as u8)
            }
            Self::EvalError { exit, message } => write!(f, "error exit={exit} {message}"),
            Self::Rejected { exit, message } => write!(f, "rejected exit={exit} {message}"),
            Self::EncodingStop { message } => write!(f, "encoding: {message}"),
            Self::Refused { reason, message } => {
                write!(f, "refused {}: {message}", reason.label())
            }
            Self::Fault { kind, message } => write!(f, "fault {kind}: {message}"),
            Self::Timeout { seconds } => write!(f, "timeout after {seconds}s"),
        }
    }
}

/// The adapter's first output line, read back from a crash diagnostic
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tagged {
    Refused(Refusal, String),
    EncodingStop(String),
    Fault(String),
    Timeout,
}

/// Finds the adapter's tag line in a diagnostic and parses the outcomes FuzzTLA files as a
/// crash; `None` when the text holds no such line, as for a crash of the adapter itself
pub fn parse_tag(diagnostic: &str) -> Option<Tagged> {
    let line = diagnostic
        .lines()
        .find_map(|l| l.trim().strip_prefix(TAG))?
        .trim();
    if let Some(rest) = line.strip_prefix("refused ") {
        let (label, message) = rest.split_once(':').unwrap_or((rest, ""));
        let (reason, message) = (Refusal::parse(label.trim())?, message.trim().to_string());
        return Some(Tagged::Refused(reason, message));
    }
    if let Some(rest) = line.strip_prefix("encoding:") {
        return Some(Tagged::EncodingStop(rest.trim().to_string()));
    }
    if let Some(rest) = line.strip_prefix("fault ") {
        return Some(Tagged::Fault(rest.to_string()));
    }
    if line.starts_with("timeout") {
        return Some(Tagged::Timeout);
    }
    None
}

#[derive(Deserialize)]
struct Report {
    result: String,
    exit_code: u8,
    stats: Option<ReportStats>,
    violation: Option<ReportViolation>,
    error: Option<ReportError>,
}

#[derive(Deserialize)]
struct ReportStats {
    generated: u64,
    distinct: u64,
}

#[derive(Default, Deserialize)]
struct ReportViolation {
    kind: Option<String>,
    property: Option<String>,
}

#[derive(Default, Deserialize)]
pub(crate) struct ReportError {
    reason: Option<warpspec_abi::wire::StopDisposition>,
    #[serde(default)]
    pub(super) kind: String,
    /// Where an integer error was raised
    pub(super) site: Option<String>,
    pub(super) message: Option<String>,
}

/// The first line of the trace warpspec prints when an invariant left its encoding
const OVERFLOW_TRACE_PREFIX: &str = "Error: Encoding overflow ";

/// Classification of a reported stop with its process exit status
#[derive(Clone, Copy, Debug, PartialEq, Eq, serde::Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Stopped {
    /// A specification or configuration error
    Rejected,
    /// A value exceeded the compiled encoding
    Encoding,
    /// The inferred layout cannot hold an initial value
    InitEncoding,
    /// The requested backend cannot run this check
    Unsupported,
    /// The checker could not establish a result
    Unsettled,
    /// A resource or replay limit stopped the search
    Capacity,
    /// A tool failure or invalid stop report
    Fault,
}

impl Stopped {
    /// What a stop tag says beside the process's exit status: the one reading of a tag that
    /// the fuzz, conformance and TLC suite comparisons share. A stop exits with its kind's
    /// code, so a tag beside any other exit is a fault
    pub(crate) fn of(tag: warpspec_abi::wire::StopTag, exit: i32) -> Self {
        use warpspec_abi::{
            StopKind,
            wire::{StopDisposition, StopTag},
        };
        if exit != i32::from(tag.kind().exit_code()) {
            return Self::Fault;
        }
        match tag {
            StopTag::Kind(StopKind::Spec | StopKind::Config) => Self::Rejected,
            StopTag::Kind(StopKind::EncodingOverflow) => Self::Encoding,
            StopTag::Kind(StopKind::Capacity | StopKind::RecountLimit) => Self::Capacity,
            StopTag::Kind(
                StopKind::Usage
                | StopKind::InvariantLevel
                | StopKind::Tautology
                | StopKind::Generation
                | StopKind::Build
                | StopKind::GpuUnavailable
                | StopKind::Runner,
            )
            | StopTag::Reason(StopDisposition::Fault) => Self::Fault,
            StopTag::Reason(StopDisposition::InitEncoding) => Self::InitEncoding,
            StopTag::Reason(StopDisposition::Unsupported) | StopTag::Declined => Self::Unsupported,
            StopTag::Reason(StopDisposition::Unsettled) => Self::Unsettled,
        }
    }
}

impl ReportError {
    /// The stop `warpspec check` and `warpspec tlc` print on stderr without `--json`: a
    /// `<tag>: <message>` line, where the tag is a runner stop's reason or else the stop's
    /// kind, with the message running to any `hint:` line, or the trace of an invariant that
    /// left the encoding. Only blank lines and fallback notes may come before it; None where
    /// the first other line is neither, as for a crash, a panic or an untagged diagnostic
    pub(super) fn from_text(stderr: &str) -> Option<Self> {
        use warpspec_abi::{StopKind, wire::StopTag};
        let mut lines = stderr
            .lines()
            .skip_while(|l| l.trim().is_empty() || l.starts_with("note: "));
        let first = lines.next()?;
        // a run whose invariant left the encoding prints its trace instead, under this line
        // (`crates/trace/src/render.rs`), with no stop line
        if first.starts_with(OVERFLOW_TRACE_PREFIX) {
            return Some(Self {
                reason: None,
                kind: StopKind::EncodingOverflow.as_wire().into(),
                site: None,
                message: first.strip_prefix("Error: ").map(str::to_owned),
            });
        }
        let (tag, first) = first.split_once(": ")?;
        let tag = StopTag::from_text(tag)?;
        let rest = lines.take_while(|l| !l.starts_with("hint: "));
        let message = std::iter::once(first)
            .chain(rest)
            .collect::<Vec<_>>()
            .join("\n");
        Some(Self {
            message: Some(message),
            kind: tag.kind().as_wire().into(),
            site: None,
            reason: tag.reason(),
        })
    }

    /// What the stop is, given the process's exit status (see [`Stopped::of`])
    pub(crate) fn stopped(&self, exit: i32) -> Stopped {
        use warpspec_abi::wire::{StopDisposition, StopTag};
        // a reason beside a kind it does not belong to is no stop warpspec writes
        let Some(tag) = StopTag::from_error(&self.kind, self.reason.map(StopDisposition::as_wire))
        else {
            return Stopped::Fault;
        };
        Stopped::of(tag, exit)
    }
}

/// Whether warpspec's own stderr shows a Rust panic: a crash, whatever stop it printed
pub(super) fn panicked(stderr: &str) -> bool {
    stderr.contains("panicked at")
}

pub(crate) fn one_line(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

/// A warpspec binary by absolute path, so the generator beside it can be named
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WarpspecBin(PathBuf);

impl WarpspecBin {
    /// `program` found as a shell would find it: a bare name through `PATH`, any other path
    /// against the working directory
    pub fn resolve(program: &Path) -> Result<Self> {
        Self::resolve_in(program, std::env::var_os("PATH").as_deref())
    }

    fn resolve_in(program: &Path, path_var: Option<&OsStr>) -> Result<Self> {
        let bare = program.components().count() == 1
            && matches!(program.components().next(), Some(Component::Normal(_)));
        if !bare {
            return Ok(Self(util::absolute(program)?));
        }
        let found = path_var
            .into_iter()
            .flat_map(std::env::split_paths)
            .map(|dir| dir.join(program))
            .find(|p| is_executable(p))
            .ok_or_else(|| eyre!("{} is not on PATH", program.display()))?;
        Ok(Self(util::absolute(&found)?))
    }

    pub fn path(&self) -> &Path {
        &self.0
    }
}

/// Whether a shell would run `path`: a file this process may execute, where the platform
/// has execute permission
fn is_executable(path: &Path) -> bool {
    if !path.is_file() {
        return false;
    }
    #[cfg(unix)]
    {
        use std::ffi::CString;
        use std::os::unix::ffi::OsStrExt;
        // access checks the bits that apply to this process's user and groups, not any bit
        CString::new(path.as_os_str().as_bytes())
            .is_ok_and(|p| unsafe { libc::access(p.as_ptr(), libc::X_OK) } == 0)
    }
    #[cfg(not(unix))]
    {
        true
    }
}

/// What the adapter runs
#[derive(Clone, Debug)]
pub struct AdapterOpts {
    /// The warpspec binary
    pub warpspec: WarpspecBin,
    /// warpspec's cache, whose shared build directory every invocation reuses
    pub cache_dir: PathBuf,
    /// The limit on one check, below FuzzTLA's own timeout so warpspec's builds are stopped
    pub timeout: Duration,
    /// Where to keep each checked module and cfg, under [`archive_key`] and [`cfg_key`]
    pub archive: Option<PathBuf>,
}

/// The archive directory name for a module: the digest of its lines but the EXTENDS clause,
/// where `fuzztla print` names more modules than the file FuzzTLA checks. Layout is kept, as
/// indentation decides which conjunction list a TLA+ line belongs to
pub fn archive_key(module: &str) -> String {
    let body: Vec<&str> = module.lines().filter(|l| !is_extends_clause(l)).collect();
    digest(&body.join("\n"))
}

/// Whether `line` is an EXTENDS clause, not a definition whose name starts with EXTENDS
fn is_extends_clause(line: &str) -> bool {
    line.strip_prefix("EXTENDS")
        .is_some_and(|rest| rest.is_empty() || rest.starts_with(char::is_whitespace))
}

/// The archive directory name for a cfg under its module's: FuzzTLA checks one module text
/// under cfgs that differ in whether they name the property, so the module alone cannot
/// tell which cfg an entry was checked with. It is the digest of the cfg as checked, since a
/// line break can end a comment
pub fn cfg_key(cfg: &str) -> String {
    digest(cfg)
}

fn digest(text: &str) -> String {
    format!("{:x}", Sha256::digest(text.as_bytes()))[..16].to_string()
}

/// The file in an archived check's directory naming the verdict FuzzTLA records for it
pub const ARCHIVED_VERDICT: &str = "verdict";

/// The cfg FuzzTLA wrote, with deadlock checking off: FuzzTLA runs TLC with `-deadlock`,
/// which overrides the cfg, and a generic checker gets the cfg TLC reads
pub fn without_deadlock(cfg: &str) -> String {
    let mut out: String = cfg
        .lines()
        .filter(|l| !l.trim_start().starts_with("CHECK_DEADLOCK"))
        .flat_map(|l| [l, "\n"])
        .collect();
    out.push_str("CHECK_DEADLOCK FALSE\n");
    out
}

/// The `warpspec check` of `module` under `cfg` with `opts.warpspec`
pub fn warpspec_command(opts: &AdapterOpts, module: &Path, cfg: &Path) -> Command {
    let mut cmd = Command::new(opts.warpspec.path());
    cmd.arg("check")
        .arg(module)
        .arg(cfg)
        .args([
            "--cpu",
            "--tlc-ints",
            "--threads",
            "1",
            "--json",
            "--no-trace",
            "--no-cache",
        ])
        // 128 MB of fingerprint table: a generated module's steps are bounded, and a full
        // table is a refusal, not a wrong answer
        .args(["--slots", "2^24"])
        .arg("--cache-dir")
        .arg(&opts.cache_dir)
        .env_remove("WARPSPEC_CACHE_DIR");
    cmd
}

/// Optional TLC seed/fingerprint settings passed to `warpspec tlc`
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TlcSeedOpts {
    pub seed: Option<u64>,
    pub fp: Option<u8>,
}

/// The `warpspec tlc` check of `module` under `cfg` with `opts.warpspec`
pub fn warpspec_tlc_command(
    opts: &AdapterOpts,
    module: &Path,
    cfg: &Path,
    seeds: TlcSeedOpts,
) -> Command {
    let mut cmd = Command::new(opts.warpspec.path());
    cmd.arg("tlc").args(["-workers", "1", "-deadlock"]);
    if let Some(seed) = seeds.seed {
        cmd.arg("-seed").arg(seed.to_string());
    }
    if let Some(fp) = seeds.fp {
        cmd.arg("-fp").arg(fp.to_string());
    }
    cmd.arg("-config")
        .arg(cfg)
        .arg(module)
        .env(warpspec_abi::stop::TLC_STOP_TAG_ENV, "1")
        .env("WARPSPEC_NO_GPU", "1")
        .env("WARPSPEC_CACHE_DIR", &opts.cache_dir);
    cmd
}

/// Checks `module` under `cfg` with `warpspec tlc` on one CPU worker
pub fn check_tlc(
    opts: &AdapterOpts,
    cfg: &Path,
    module: &Path,
    seeds: TlcSeedOpts,
) -> Result<Outcome> {
    let cfg = &util::absolute(cfg)?;
    let module = &util::absolute(module)?;
    let text = fs::read_to_string(cfg).wrap_err_with(|| format!("read {}", cfg.display()))?;
    let ours = cfg.with_extension("warpspec.cfg");
    let checked = without_deadlock(&text);
    fs::write(&ours, &checked).wrap_err_with(|| format!("write {}", ours.display()))?;
    let kept = match &opts.archive {
        Some(archive) => {
            let source = fs::read_to_string(module)
                .wrap_err_with(|| format!("read {}", module.display()))?;
            let dir = archive.join(archive_key(&source)).join(cfg_key(&checked));
            fs::create_dir_all(&dir).wrap_err_with(|| format!("create {}", dir.display()))?;
            fs::write(dir.join("FuzzInput.tla"), &source)?;
            fs::write(dir.join("FuzzInput.cfg"), &checked)?;
            Some(dir)
        }
        None => None,
    };

    let mut cmd = warpspec_tlc_command(opts, module, &ours, seeds);
    if let Some(dir) = module.parent() {
        cmd.current_dir(dir);
    }
    let dir = module
        .parent()
        .map(|d| format!("{}/", d.display()))
        .unwrap_or_default();
    let outcome = match util::capture(&mut cmd, Some(opts.timeout))? {
        Waited::TimedOut => Outcome::Timeout {
            seconds: opts.timeout.as_secs(),
        },
        Waited::Done(c) => Outcome::from_tlc_output(&c.stdout, &c.stderr, c.status.code()),
    };
    let outcome = outcome.without_prefix(&dir);
    if let Some(kept) = kept {
        fs::write(kept.join(ARCHIVED_VERDICT), outcome.verdict().label())?;
    }
    Ok(outcome)
}

/// Checks `module` under `cfg` with warpspec on one CPU thread
pub fn check(opts: &AdapterOpts, cfg: &Path, module: &Path) -> Result<Outcome> {
    let cfg = &util::absolute(cfg)?;
    let module = &util::absolute(module)?;
    let text = fs::read_to_string(cfg).wrap_err_with(|| format!("read {}", cfg.display()))?;
    let ours = cfg.with_extension("warpspec.cfg");
    let checked = without_deadlock(&text);
    fs::write(&ours, &checked).wrap_err_with(|| format!("write {}", ours.display()))?;
    let kept = match &opts.archive {
        Some(archive) => {
            let source = fs::read_to_string(module)
                .wrap_err_with(|| format!("read {}", module.display()))?;
            let dir = archive.join(archive_key(&source)).join(cfg_key(&checked));
            fs::create_dir_all(&dir).wrap_err_with(|| format!("create {}", dir.display()))?;
            fs::write(dir.join("FuzzInput.tla"), &source)?;
            fs::write(dir.join("FuzzInput.cfg"), &checked)?;
            Some(dir)
        }
        None => None,
    };

    let mut cmd = warpspec_command(opts, module, &ours);
    if let Some(dir) = module.parent() {
        cmd.current_dir(dir);
    }
    // FuzzTLA's scratch directory is gone once the check ends; messages name the file alone
    let dir = module
        .parent()
        .map(|d| format!("{}/", d.display()))
        .unwrap_or_default();
    let outcome = match util::capture(&mut cmd, Some(opts.timeout))? {
        Waited::TimedOut => Outcome::Timeout {
            seconds: opts.timeout.as_secs(),
        },
        Waited::Done(c) => {
            let outcome = Outcome::from_report(&c.stdout, c.status.code());
            match (&outcome, c.status.code()) {
                // a signal or a panic leaves no report, or one the exit status contradicts
                (Outcome::Fault { kind, .. }, code) if kind == "output" || kind == "process" => {
                    Outcome::Fault {
                        kind: "process".into(),
                        message: format!(
                            "warpspec exited with {}: {}",
                            code.map_or_else(|| c.status.to_string(), |c| format!("status {c}")),
                            one_line(&util::tail_lines(&c.stderr, 5))
                        ),
                    }
                }
                _ => outcome,
            }
        }
    };
    let outcome = outcome.without_prefix(&dir);
    if let Some(kept) = kept {
        fs::write(kept.join(ARCHIVED_VERDICT), outcome.verdict().label())?;
    }
    Ok(outcome)
}

#[cfg(test)]
mod tests {
    use super::*;

    const PASS_REPORT: &str = r#"{"result":"ok","exit_code":0,"stats":{"init":1,"distinct":7,"generated":12,"depth":3,"widest_level":2,"seconds":0.1,"distinct_per_s":1.0,"generated_per_s":1.0}}"#;

    #[test]
    fn the_check_uses_the_pinned_warpspec() {
        let opts = AdapterOpts {
            warpspec: WarpspecBin::resolve(Path::new("/pinned/warpspec")).unwrap(),
            cache_dir: PathBuf::from("/cache"),
            timeout: Duration::from_secs(1),
            archive: None,
        };
        let cmd = warpspec_command(&opts, Path::new("M.tla"), Path::new("M.cfg"));
        assert_eq!(cmd.get_program(), Path::new("/pinned/warpspec"));
        let envs: Vec<_> = cmd.get_envs().collect();
        assert!(envs.contains(&("WARPSPEC_CACHE_DIR".as_ref(), None)));
    }

    #[test]
    fn a_bare_warpspec_is_found_on_path() {
        use std::os::unix::fs::PermissionsExt;
        let (shadow, dir) = (tempfile::tempdir().unwrap(), tempfile::tempdir().unwrap());
        // files a shell would not run, earlier on PATH, are passed over: one with no execute
        // bit, and one only others may execute
        fs::write(shadow.path().join("warpspec"), "").unwrap();
        let others = tempfile::tempdir().unwrap();
        fs::write(others.path().join("warpspec"), "").unwrap();
        fs::set_permissions(
            others.path().join("warpspec"),
            fs::Permissions::from_mode(0o001),
        )
        .unwrap();
        let bin = dir.path().join("warpspec");
        fs::write(&bin, "").unwrap();
        fs::set_permissions(&bin, fs::Permissions::from_mode(0o755)).unwrap();
        // root may execute a file with any execute bit, as its shell would
        let root = unsafe { libc::geteuid() } == 0;
        let mut dirs = vec![shadow.path()];
        if !root {
            dirs.push(others.path());
        }
        dirs.push(dir.path());
        let path_var = std::env::join_paths(dirs).unwrap();
        let found = WarpspecBin::resolve_in(Path::new("warpspec"), Some(&path_var)).unwrap();
        assert_eq!(found.path(), bin);
        assert!(WarpspecBin::resolve_in(Path::new("warpspec"), None).is_err());
        // a relative path is taken against the working directory, not PATH
        let relative = WarpspecBin::resolve_in(Path::new("bin/warpspec"), None).unwrap();
        assert_eq!(
            relative.path(),
            std::env::current_dir().unwrap().join("bin/warpspec")
        );
    }

    #[test]
    fn archive_keys_keep_layout_but_not_extends() {
        let key = archive_key("Init == x = 1\nNext ==\n  /\\ x' = 2\n  /\\ y = 2\n");
        assert_eq!(
            key,
            archive_key("EXTENDS Naturals\nInit == x = 1\nNext ==\n  /\\ x' = 2\n  /\\ y = 2")
        );
        // indentation decides which conjunction list a line belongs to
        assert_ne!(
            key,
            archive_key("Init == x = 1\nNext ==\n  /\\ x' = 2\n     /\\ y = 2\n")
        );
        assert_ne!(archive_key("x = DOMAIN f"), archive_key("x = DOMAINf"));
        // only the EXTENDS clause is left out, not a name that starts with it
        assert_ne!(
            archive_key("EXTENDS_FLAG == x = 0\n"),
            archive_key("EXTENDS_FLAG == x = 1\n")
        );
        assert_ne!(archive_key("x = \"a b\""), archive_key("x = \"ab\""));
        // a line break ends a comment, so it can bring a line into effect
        assert_ne!(
            cfg_key("INIT Init \\* NEXT Next\nINVARIANT Inv\n"),
            cfg_key("INIT Init \\* NEXT Next INVARIANT Inv\n")
        );
    }

    #[test]
    fn pass_prints_tlc_statistics() {
        let o = Outcome::from_report(PASS_REPORT, Some(0));
        assert_eq!(
            o,
            Outcome::Passed {
                generated: 12,
                distinct: 7
            }
        );
        assert_eq!(o.exit_code(), 0);
        assert_eq!(
            o.render(),
            "warpspec-fuzz: pass distinct=7\n12 states generated, 7 distinct states found, 0 states left on queue.\n"
        );
    }

    #[test]
    fn a_report_the_exit_status_contradicts_is_a_fault() {
        // killed by a signal after printing a complete report
        for status in [None, Some(12)] {
            let o = Outcome::from_report(PASS_REPORT, status);
            assert!(
                matches!(&o, Outcome::Fault { kind, .. } if kind == "process"),
                "{o:?}"
            );
            assert_eq!(o.exit_code(), EXIT_FAULT);
        }
    }

    #[test]
    fn refusals_round_trip_through_the_tag_line() {
        let o = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"runner","reason":"unsupported","message":"unsupported:\n  RandomElement","hint":null}}"#,
            Some(1),
        );
        assert_eq!(o.exit_code(), EXIT_REFUSED);
        let diagnostic = format!("warpspec exited with status 1\n{}", o.render());
        assert_eq!(
            parse_tag(&diagnostic),
            Some(Tagged::Refused(
                Refusal::Unsupported,
                "unsupported: RandomElement".into()
            ))
        );
    }

    #[test]
    fn generator_panic_is_a_fault_not_a_refusal() {
        let o = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"generation","message":"thread 'main' panicked at gen/src/ty.rs:12:5:\nindex out of bounds\nnote: run with `RUST_BACKTRACE=1`","hint":null}}"#,
            Some(1),
        );
        assert!(
            matches!(&o, Outcome::Fault { kind, message } if kind == "generator" && message.contains("index out of bounds")),
            "{o:?}"
        );
        assert_eq!(o.exit_code(), EXIT_FAULT);
        let killed = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"generation","message":"","hint":null}}"#,
            Some(1),
        );
        assert!(matches!(killed, Outcome::Fault { .. }), "{killed:?}");
        // the warpspec command line's text for a generator that died with nothing on stderr
        let silent = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"generation","message":"no error message","hint":null}}"#,
            Some(1),
        );
        assert!(matches!(silent, Outcome::Fault { .. }), "{silent:?}");
    }

    #[test]
    fn a_mode_the_view_rules_out_is_a_refusal_and_other_runner_errors_are_faults() {
        let o = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"runner","reason":"unsupported","message":"--compact under the cfg's VIEW is not supported: a compact run checks the invariants of states whose view it has already seen, so it can report a violation TLC does not","hint":null}}"#,
            Some(1),
        );
        assert!(
            matches!(&o, Outcome::Refused { reason: Refusal::Unsupported, message } if message.starts_with("--compact under")),
            "{o:?}"
        );
        let crashed = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"runner","message":"the runner stopped with signal 11","hint":null}}"#,
            Some(1),
        );
        assert!(
            matches!(&crashed, Outcome::Fault { kind, .. } if kind == "runner"),
            "{crashed:?}"
        );
    }

    #[test]
    fn json_diagnostics_do_not_select_the_outcome() {
        let typed = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"runner","reason":"unsettled","message":"panicked at example"}}"#,
            Some(1),
        );
        assert!(matches!(
            typed,
            Outcome::Refused {
                reason: Refusal::Unsupported,
                ..
            }
        ));
        let build = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"build","reason":"unsupported"}}"#,
            Some(1),
        );
        assert!(matches!(build, Outcome::Fault {kind, ..} if kind == "build"));
        let untyped = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"runner","message":"Invariant Quit reached an unsupported runtime effect. The search stopped without a verdict."}}"#,
            Some(1),
        );
        assert!(matches!(untyped,Outcome::Fault{kind,..} if kind=="runner"));
    }

    #[test]
    fn a_reason_beside_another_kind_is_a_fault() {
        for (kind, reason, expected) in [
            ("runner", "unsupported", Stopped::Unsupported),
            ("generation", "unsupported", Stopped::Unsupported),
            ("usage", "unsupported", Stopped::Fault),
            ("runner", "unsettled", Stopped::Unsettled),
            ("generation", "unsettled", Stopped::Fault),
            ("generation", "init_encoding", Stopped::InitEncoding),
            ("runner", "init_encoding", Stopped::Fault),
        ] {
            let error: super::ReportError =
                serde_json::from_value(serde_json::json!({"kind": kind, "reason": reason}))
                    .unwrap();
            assert_eq!(error.stopped(1), expected, "{kind}:{reason}");
        }
    }

    #[test]
    fn runner_fault_is_not_a_refusal() {
        let error: super::ReportError =
            serde_json::from_str(r#"{"kind":"runner","reason":"fault"}"#).unwrap();
        assert!(matches!(error.stopped(1), super::Stopped::Fault));
        for tag in ["fault", "runner:fault"] {
            assert!(matches!(
                Outcome::from_tlc_output("", &format!("{tag}: unsupported"), Some(1)),
                Outcome::Fault { kind, .. } if kind == "runner"
            ));
        }
    }

    #[test]
    fn encoding_stop_is_no_tlc_failure() {
        let o = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"encoding_overflow","message":"Encoding overflow"}}"#,
            Some(1),
        );
        assert_eq!(
            o,
            Outcome::EncodingStop {
                message: "Encoding overflow".into()
            }
        );
        // outside TLC's table, so FuzzTLA never compares it with TLC's failures
        assert_eq!(o.exit_code(), EXIT_ENCODING);
        let diagnostic = format!("warpspec exited with status 5\n{}", o.render());
        assert_eq!(
            parse_tag(&diagnostic),
            Some(Tagged::EncodingStop("Encoding overflow".into()))
        );
        // the same stop in the first state, which warpspec reports as a generation stop
        let init = Outcome::from_report(
            r#"{"result":"stopped","exit_code":1,"error":{"kind":"generation","reason":"init_encoding","message":"unsupported:\n  initial value 7 does not fit Int { lo: Some(0), hi: Some(1), lo_c: false, hi_c: false }","hint":null}}"#,
            Some(1),
        );
        assert!(
            matches!(&init, Outcome::EncodingStop { message } if message.contains("initial value 7")),
            "{init:?}"
        );
        assert_eq!(init.exit_code(), EXIT_ENCODING);
        // a tagged refusal keeps its meaning even if the message resembles an encoding error
        assert_eq!(
            parse_tag(
                "warpspec-fuzz: refused unsupported: initial value 7 does not fit Int { lo: Some(0), hi: Some(1) }"
            ),
            Some(Tagged::Refused(
                Refusal::Unsupported,
                "initial value 7 does not fit Int { lo: Some(0), hi: Some(1) }".into()
            ))
        );
        // an invariant that fails to evaluate stays TLC's 76
        let inv = Outcome::from_report(
            r#"{"result":"error","exit_code":76,"error":{"kind":"evaluation","message":"Evaluating invariant Inv failed"}}"#,
            Some(76),
        );
        assert_eq!(inv.exit_code(), 76);
    }

    #[test]
    fn temporal_violation_is_tlc_liveness() {
        let o = Outcome::from_report(
            r#"{"result":"violation","exit_code":13,"violation":{"kind":"temporal","property":"Liveness","lasso":null}}"#,
            Some(13),
        );
        assert_eq!(o.exit_code(), 13);
        // TLC files initial-state and action properties with liveness too
        for kind in ["initial", "action"] {
            let o = Outcome::from_report(
                &format!(
                    r#"{{"result":"violation","exit_code":13,"violation":{{"kind":"{kind}","property":"Prop"}}}}"#
                ),
                Some(13),
            );
            assert_eq!(o.exit_code(), 13, "{kind}");
            assert_eq!(o.verdict(), Verdict::Counterexample, "{kind}");
        }
    }

    #[test]
    fn a_rejected_spec_or_cfg_fails_with_tlcs_code() {
        for (kind, exit) in [("spec", 150), ("config", 151)] {
            let o = Outcome::from_report(
                &format!(
                    r#"{{"result":"stopped","exit_code":{exit},"error":{{"kind":"{kind}","message":"bad","hint":null}}}}"#
                ),
                Some(exit),
            );
            assert_eq!(
                o,
                Outcome::Rejected {
                    exit: exit as u8,
                    message: "bad".into()
                }
            );
            assert_eq!((o.verdict(), o.exit_code()), (Verdict::Fail, exit as u8));
        }
    }

    #[test]
    fn deadlock_checking_is_always_off() {
        assert_eq!(
            without_deadlock("SPECIFICATION Spec\nCHECK_DEADLOCK TRUE\n"),
            "SPECIFICATION Spec\nCHECK_DEADLOCK FALSE\n"
        );
    }

    #[test]
    fn stock_fuzztla_gets_an_evaluation_failure_from_both_checkers() {
        let cli = Outcome::from_tlc_output(
            "Error: Overflow when computing 2147483647+1\n",
            "",
            Some(255),
        );
        let json = Outcome::from_report(
            r#"{"result":"error","exit_code":255,"error":{"kind":"int_overflow","message":"Error: Overflow when computing 2147483647+1"}}"#,
            Some(255),
        );
        for outcome in [cli, json] {
            assert_eq!(outcome.exit_code(), 75);
            assert_eq!(outcome.verdict(), Verdict::Fail);
            assert!(outcome.render().contains("error exit=255"));
            assert!(
                outcome
                    .render()
                    .contains("Overflow when computing 2147483647+1")
            );
        }
        let literal = Outcome::from_tlc_output(
            "Error: Earlier diagnostic.\nError: TLC can't handle a number this big.\n",
            "",
            Some(255),
        );
        assert_eq!(literal.exit_code(), 255);
        let panic = Outcome::from_tlc_output("", "thread 'main' panicked at arithmetic", Some(101));
        assert_eq!(panic.exit_code(), EXIT_FAULT);
    }

    #[test]
    fn tlc_output_maps_to_fuzztla_outcomes() {
        let pass = "TLC2 Version 2.19\nModel checking completed. No error has been found.\n15 states generated, 7 distinct states found, 0 states left on queue.\n";
        assert_eq!(
            Outcome::from_tlc_output(pass, "", Some(0)),
            Outcome::Passed {
                generated: 15,
                distinct: 7
            }
        );
        assert!(matches!(
            Outcome::from_tlc_output("TLC2 Version 2.19\n", "", Some(0)),
            Outcome::Fault { kind, .. } if kind == "output"
        ));

        assert_eq!(
            Outcome::from_tlc_output("Error: Invariant Inv is violated.\n", "", Some(12)),
            Outcome::Counterexample {
                exit: TlcViolation::Safety,
                what: "Inv".into()
            }
        );
        assert_eq!(
            Outcome::from_tlc_output(
                "Error: Temporal property Prop was violated.\n",
                "",
                Some(13)
            ),
            Outcome::Counterexample {
                exit: TlcViolation::Liveness,
                what: "Prop".into()
            }
        );
        assert_eq!(
            Outcome::from_tlc_output("Error: Deadlock reached.\n", "", Some(11)),
            Outcome::Counterexample {
                exit: TlcViolation::Deadlock,
                what: "deadlock".into()
            }
        );
        assert_eq!(
            Outcome::from_tlc_output("Error: Evaluating Next failed.\n", "", Some(75)),
            Outcome::EvalError {
                exit: 75,
                message: "Evaluating Next failed.".into()
            }
        );
        assert_eq!(
            Outcome::from_tlc_output("Error: Division by zero.\n", "", Some(255)),
            Outcome::EvalError {
                exit: 255,
                message: "Division by zero.".into()
            }
        );
        assert_eq!(
            Outcome::from_tlc_output(
                "Error: TLC can't handle a number this big.\n",
                "",
                Some(255)
            ),
            Outcome::EvalError {
                exit: 255,
                message: "TLC can't handle a number this big.".into()
            }
        );
        // warpspec stops on its encoding with exit 1, so text at 255 cannot hide an error
        assert!(matches!(
            Outcome::from_tlc_output(
                "Error: liveness evaluation failed or hit encoding overflow\n",
                "",
                Some(255)
            ),
            Outcome::EvalError { exit: 255, .. }
        ));
        assert_eq!(
            Outcome::from_tlc_output("Error: Parse error.\n", "", Some(150)),
            Outcome::Rejected {
                exit: 150,
                message: "Parse error.".into()
            }
        );
        assert_eq!(
            Outcome::from_tlc_output("", "unsupported: RandomElement\n", Some(1)),
            Outcome::Refused {
                reason: Refusal::Unsupported,
                message: "RandomElement".into()
            }
        );
        assert_eq!(
            Outcome::from_tlc_output("", "capacity: table full at depth 3\n", Some(1)),
            Outcome::Refused {
                reason: Refusal::Capacity,
                message: "table full at depth 3".into()
            }
        );
        // the engines disagreeing and a failed runner build are faults by their tags
        assert!(matches!(
            Outcome::from_tlc_output(
                "",
                "runner: tier-0 interpreter and compiled engine disagreed\nhint: check this spec with TLC\n",
                Some(1)
            ),
            Outcome::Fault { kind, .. } if kind == "runner"
        ));
        assert!(matches!(
            Outcome::from_tlc_output(
                "",
                "build: compiling the runner failed:\nerror[E0277]: trait bound not implemented\n",
                Some(1)
            ),
            Outcome::Fault { kind, message } if kind == "build" && message.contains("E0277")
        ));
        // an exit 1 without a stop line is a fault, whatever it says
        for out in [
            "Error: the runner printed no summary\n",
            "Error: unsupported: RandomElement\n",
            "Error: table full at depth 3\n",
        ] {
            assert!(
                matches!(
                    Outcome::from_tlc_output(out, "", Some(1)),
                    Outcome::Fault { kind, .. } if kind == "process"
                ),
                "{out}"
            );
        }
        // a model's print on stdout cannot pose as a stop
        assert!(matches!(
            Outcome::from_tlc_output("unsupported: printed by the spec\n", "", Some(1)),
            Outcome::Fault { kind, .. } if kind == "process"
        ));
        // an encoding stop's own line, or the trace of an invariant that left the encoding
        for stderr in [
            "encoding_overflow: Encoding overflow: x 0..=7\n",
            "Error: Encoding overflow evaluating invariant Inv\nError: The behavior up to this point is:\n",
        ] {
            assert!(
                matches!(
                    Outcome::from_tlc_output("", stderr, Some(1)),
                    Outcome::EncodingStop { .. }
                ),
                "{stderr}"
            );
        }
        // the model's prints cannot pose as one, nor can a runner fault be one
        for (stdout, stderr) in [
            ("Error: Encoding overflow evaluating invariant Inv\n", ""),
            ("encoding overflow\n", "runner: the runner died\n"),
            ("Error: initial value 7 does not fit Int\n", ""),
        ] {
            assert!(
                matches!(
                    Outcome::from_tlc_output(stdout, stderr, Some(1)),
                    Outcome::Fault { .. }
                ),
                "{stdout}"
            );
        }
        assert!(matches!(
            Outcome::from_tlc_output("", "thread 'main' panicked at x.rs:1", Some(1)),
            Outcome::Fault { kind, .. } if kind == "process"
        ));
        assert!(matches!(
            Outcome::from_tlc_output("", "", Some(1)),
            Outcome::Fault { kind, .. } if kind == "process"
        ));
        assert!(matches!(
            Outcome::from_tlc_output("", "killed", None),
            Outcome::Fault { kind, .. } if kind == "process"
        ));
    }

    #[test]
    fn a_tlc_stop_is_classified_by_its_tag_as_the_json_report_is() {
        // every tag `warpspec tlc` can print, against the same stop through `--json`
        for (stderr, json) in [
            (
                "unsupported: the cfg's _POSSIBLE\n",
                r#"{"kind":"runner","reason":"unsupported","message":"the cfg's _POSSIBLE"}"#,
            ),
            (
                "unsettled: Invariant Inv is violated: whether TLC fails rebuilding the counterexample's last step is not known\nhint: check this spec with TLC\n",
                r#"{"kind":"runner","reason":"unsettled","message":"Invariant Inv is violated: whether TLC fails rebuilding the counterexample's last step is not known"}"#,
            ),
            (
                "capacity: the fingerprint table is full\n",
                r#"{"kind":"capacity","message":"the fingerprint table is full"}"#,
            ),
            (
                "runner: the compiled pipeline met `deadlock`, where the interpreter found `ok`\n",
                r#"{"kind":"runner","message":"the compiled pipeline met `deadlock`, where the interpreter found `ok`"}"#,
            ),
            (
                "generation: no error\n",
                r#"{"kind":"generation","message":"no error"}"#,
            ),
            (
                "fault: a protocol failure\n",
                r#"{"kind":"runner","reason":"fault","message":"a protocol failure"}"#,
            ),
            (
                "encoding_overflow: Encoding overflow: x 0..=7\n",
                r#"{"kind":"encoding_overflow","message":"Encoding overflow: x 0..=7"}"#,
            ),
            (
                "init_encoding: initial value 9 does not fit x\n",
                r#"{"kind":"generation","reason":"init_encoding","message":"initial value 9 does not fit x"}"#,
            ),
        ] {
            let report = format!(r#"{{"result":"stopped","exit_code":1,"error":{json}}}"#);
            assert_eq!(
                Outcome::from_tlc_output("", stderr, Some(1)),
                Outcome::from_report(&report, Some(1)),
                "{stderr}"
            );
        }
        // a message runs over lines until its hint
        let error =
            ReportError::from_text("note: fell back\nunsettled: one\ntwo\nhint: three\n").unwrap();
        assert_eq!(
            (error.kind.as_str(), error.message.as_deref()),
            ("runner", Some("one\ntwo"))
        );
        // nor is an untagged line or a TLC argument refusal a stop
        assert!(ReportError::from_text("unsupported TLC argument: -simulate\n").is_none());
        assert!(ReportError::from_text("Error: unsupported: x\n").is_none());
        // a panic is a crash even after a stop line
        assert!(matches!(
            Outcome::from_tlc_output("", "unsupported: x\nthread 'main' panicked at x.rs:1\n", Some(1)),
            Outcome::Fault { kind, .. } if kind == "process"
        ));
    }

    #[test]
    fn a_crash_is_never_a_refusal_whatever_stop_it_printed() {
        let fault = |o: Outcome| matches!(o, Outcome::Fault { .. });
        // a panic is a crash at any exit, before or after a stop line
        for (stderr, exit) in [
            ("thread 'main' panicked at x.rs:1\nunsupported: x\n", 1),
            ("unsupported: x\nthread 'main' panicked at x.rs:1\n", 1),
            ("unsupported: x\nthread 'main' panicked at x.rs:1\n", 101),
            ("thread 'main' panicked at x.rs:1\n", 12),
        ] {
            assert!(
                fault(Outcome::from_tlc_output("", stderr, Some(exit))),
                "{exit} {stderr}"
            );
        }
        // every stop but a spec or cfg rejection exits 1, so another exit is a crash
        for (stderr, exit) in [
            ("unsupported: x\n", 101),
            ("unsupported: x\n", 2),
            ("unsettled: x\n", 139),
            ("init_encoding: initial value 9 does not fit x\n", 101),
            ("capacity: the fingerprint table is full\n", 101),
            ("encoding_overflow: Encoding overflow: x 0..=7\n", 101),
        ] {
            let error = ReportError::from_text(stderr).unwrap();
            assert!(
                matches!(error.stopped(exit), Stopped::Fault),
                "{exit} {stderr}"
            );
            assert!(
                fault(Outcome::from_tlc_output("", stderr, Some(exit))),
                "{exit} {stderr}"
            );
        }
        // the JSON report is held to the same rule
        let report = r#"{"result":"stopped","exit_code":101,"error":{"kind":"runner","reason":"unsupported","message":"x"}}"#;
        assert!(fault(Outcome::from_report(report, Some(101))));
        let report = r#"{"result":"stopped","exit_code":1,"error":{"kind":"runner","reason":"unsupported","message":"x"}}"#;
        assert!(matches!(
            Outcome::from_report(report, Some(1)),
            Outcome::Refused { .. }
        ));
        // only blank lines and notes may come before the stop: an untagged diagnostic or an
        // explicit runner stop first is a crash, whatever line follows
        for stderr in [
            "runner: internal crash\nError: Encoding overflow evaluating invariant Inv\n",
            "fatal crash message\nunsupported: x\n",
            "build: rustc failed\nunsupported: x\n",
            "internal: x\nunsupported: x\n",
        ] {
            assert!(
                fault(Outcome::from_tlc_output("", stderr, Some(1))),
                "{stderr}"
            );
        }
        assert!(matches!(
            Outcome::from_tlc_output(
                "",
                "\nnote: fell back\nError: Encoding overflow evaluating invariant Inv\n",
                Some(1)
            ),
            Outcome::EncodingStop { .. }
        ));
        // an initial value outside the encoding is an encoding stop at exit 1, as in JSON
        let error =
            ReportError::from_text("init_encoding: initial value 9 does not fit x\n").unwrap();
        assert_eq!(error.kind, "generation");
        assert!(matches!(error.stopped(1), Stopped::InitEncoding));
    }

    #[test]
    fn a_failure_renders_tlcs_error_line_for_fuzztlas_detail() {
        let too_big = Outcome::from_tlc_output(
            "Error: TLC can't handle a number this big.\n",
            "",
            Some(255),
        );
        assert_eq!(
            too_big.render(),
            format!(
                "{TAG} error exit=255 TLC can't handle a number this big.\nError: TLC can't handle a number this big.\n"
            )
        );
        let refused = Outcome::Refused {
            reason: Refusal::Unsupported,
            message: "x".into(),
        };
        assert_eq!(refused.render(), format!("{TAG} refused unsupported: x\n"));
    }
}
