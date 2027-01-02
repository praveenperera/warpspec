//! Compares what models print and what their TLC registers hold on TLC, a baseline release and
//! a candidate build, in every engine and storage mode

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use clap::Args;
use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};
use rayon::prelude::*;
use serde::Serialize;
use serde_json::Value;

use super::trace_validate::{self, driver};
use crate::util::{self, Captured, Waited};

#[derive(Debug, Args)]
pub struct EffectsArgs {
    /// The warpspec build to judge (default: target/release/warpspec)
    #[arg(long)]
    candidate: Option<PathBuf>,
    /// An earlier warpspec release whose matching answers the candidate must keep
    #[arg(long)]
    baseline: Option<PathBuf>,
    /// Run the models of this directory instead of the repository's own; repeatable
    #[arg(long)]
    spec_dir: Vec<PathBuf>,
    /// Run only specs whose name contains this; repeatable
    #[arg(long)]
    only: Vec<String>,
    /// Run only these modes; repeatable
    #[arg(long, value_enum)]
    mode: Vec<Mode>,
    /// Processes to run at once
    #[arg(long, default_value_t = 4)]
    jobs: usize,
    /// Seconds before one run is stopped
    #[arg(long, default_value_t = 120)]
    timeout: u64,
    /// Directory holding tla2tools.jar
    #[arg(long)]
    tools: Option<PathBuf>,
    /// Where the answers and the table go
    #[arg(long)]
    out_dir: Option<PathBuf>,
}

/// One way to run a model
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, clap::ValueEnum)]
#[serde(rename_all = "kebab-case")]
enum Mode {
    Interp,
    /// The default engine with an empty cache, so the interpreter's probe may answer
    AutoCold,
    /// The default engine on the cache its own first run filled
    AutoWarm,
    /// The default engine with every core
    AutoThreads,
    Jit,
    JitThreads,
    Rustc,
    JitCompact,
    JitSpill,
    RustcCompact,
    /// Saves a checkpoint at every level
    Checkpoint,
    /// Resumes the last checkpoint `Checkpoint` saved
    Recover,
    Dfid,
    JitDfid,
    /// `warpspec tlc -continue`, which goes on from a false invariant
    Continue,
    JitContinue,
    /// `warpspec tlc`, TLC's own command line
    Tlc,
    Simulate,
    Generate,
}

/// The TLC search a mode is judged against
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Reference {
    Breadth,
    Deepening,
    Continued,
    Simulate,
    Generate,
}

const DFID_DEPTH: &str = "8";
const DFID_RUNS: usize = 4;
const WALK: [&str; 6] = ["-depth", "8", "-seed", "7", "-aril", "0"];

impl Mode {
    const ALL: [Self; 19] = [
        Self::Interp,
        Self::AutoCold,
        Self::AutoWarm,
        Self::AutoThreads,
        Self::Jit,
        Self::JitThreads,
        Self::Rustc,
        Self::JitCompact,
        Self::JitSpill,
        Self::RustcCompact,
        Self::Checkpoint,
        Self::Recover,
        Self::Dfid,
        Self::JitDfid,
        Self::Continue,
        Self::JitContinue,
        Self::Tlc,
        Self::Simulate,
        Self::Generate,
    ];

    fn reference(self) -> Reference {
        match self {
            Self::Dfid | Self::JitDfid => Reference::Deepening,
            Self::Continue | Self::JitContinue => Reference::Continued,
            Self::Simulate => Reference::Simulate,
            Self::Generate => Reference::Generate,
            Self::Interp
            | Self::AutoCold
            | Self::AutoWarm
            | Self::AutoThreads
            | Self::Jit
            | Self::JitThreads
            | Self::Rustc
            | Self::JitCompact
            | Self::JitSpill
            | Self::RustcCompact
            | Self::Checkpoint
            | Self::Recover
            | Self::Tlc => Reference::Breadth,
        }
    }

    fn backend(self) -> &'static str {
        match self {
            Self::Interp => "interp",
            Self::AutoCold
            | Self::AutoWarm
            | Self::AutoThreads
            | Self::Dfid
            | Self::Continue
            | Self::Tlc
            | Self::Simulate
            | Self::Generate => "auto",
            Self::Jit
            | Self::JitThreads
            | Self::JitCompact
            | Self::JitSpill
            | Self::JitDfid
            | Self::JitContinue
            | Self::Checkpoint
            | Self::Recover => "jit",
            Self::Rustc | Self::RustcCompact => "rustc",
        }
    }

    fn threads(self) -> &'static str {
        match self {
            Self::AutoThreads | Self::JitThreads => "4",
            _ => "1",
        }
    }
}

impl Reference {
    const ALL: [Self; 5] = [
        Self::Breadth,
        Self::Deepening,
        Self::Continued,
        Self::Simulate,
        Self::Generate,
    ];

    fn flags(self) -> Vec<&'static str> {
        match self {
            Self::Breadth => vec![],
            Self::Deepening => vec!["-dfid", DFID_DEPTH],
            Self::Continued => vec!["-continue"],
            Self::Simulate => [&["-simulate", "num=5"][..], &WALK].concat(),
            Self::Generate => [&["-generate", "num=5"][..], &WALK].concat(),
        }
    }
}

/// A model: a spec and one of its configurations
#[derive(Clone, Debug)]
struct Model {
    name: String,
    dir: PathBuf,
    module: String,
    cfg: String,
}

/// Everything the panel compares
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
struct Answer {
    exit: i32,
    counts: Option<Counts>,
    /// Each state's assignments, without layout
    trace: Vec<Vec<String>>,
    printed: Vec<String>,
    /// TLC crashed while it built the trace again, so `trace` holds only its first states
    #[serde(skip_serializing_if = "std::ops::Not::not")]
    cut_trace: bool,
}

/// TLC's answer, and what it changes from one run to the next
#[derive(Clone, Debug)]
struct Expected {
    run: Run,
    /// The lines come in another order
    any_order: bool,
    /// The counterexample is another of the same length
    any_trace: bool,
}

/// Which of TLC's lines a mode shows
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Lines {
    All,
    /// A resumed check shows what startup prints, then what follows the checkpoint
    AfterCheckpoint,
    /// TLC's worker walks on behind the report of a failure, for as long as that takes
    FirstWalks,
}

impl Lines {
    fn agree(self, tlc: &[String], got: &[String]) -> bool {
        match self {
            Self::All => tlc == got,
            Self::AfterCheckpoint => {
                let startup = tlc.iter().zip(got).take_while(|(a, b)| a == b).count();
                (0..=startup).any(|n| tlc.ends_with(&got[n..]))
            }
            Self::FirstWalks => {
                let mut left = tlc.iter();
                got.iter().all(|line| left.any(|l| l == line))
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
struct Counts {
    generated: u64,
    distinct: u64,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
enum Run {
    Answered(Answer),
    /// The tool stopped without an answer
    Refused(String),
    TimedOut,
}

/// How one run compares with TLC's
#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
enum Cell {
    Match,
    Differs(Vec<&'static str>),
    Refused(String),
    TimedOut,
    /// TLC itself gave no answer to compare with
    NoReference,
}

impl Cell {
    fn of(mode: Mode, expected: &Expected, run: &Run) -> Self {
        let Run::Answered(tlc) = &expected.run else {
            return Self::NoReference;
        };
        let got = match run {
            Run::Answered(got) => got,
            Run::Refused(why) => return Self::Refused(why.clone()),
            Run::TimedOut => return Self::TimedOut,
        };
        let lines = match mode {
            Mode::Recover => Lines::AfterCheckpoint,
            Mode::Simulate | Mode::Generate if tlc.exit != 0 => Lines::FirstWalks,
            _ => Lines::All,
        };
        let sorted = |lines: &[String]| {
            let mut lines = lines.to_vec();
            lines.sort();
            lines
        };
        let prints = if expected.any_order {
            sorted(&tlc.printed) == sorted(&got.printed)
        } else {
            lines.agree(&tlc.printed, &got.printed)
        };
        let trace = if expected.any_trace {
            tlc.trace.len() == got.trace.len()
        } else if tlc.cut_trace {
            got.trace.starts_with(&tlc.trace)
        } else {
            tlc.trace == got.trace
        };
        let differs: Vec<_> = [
            ("exit", tlc.exit != got.exit),
            (
                "counts",
                matches!((tlc.counts, got.counts), (Some(a), Some(b)) if a != b),
            ),
            ("trace", !trace),
            ("prints", !prints),
        ]
        .into_iter()
        .filter_map(|(field, differs)| differs.then_some(field))
        .collect();
        if differs.is_empty() {
            Self::Match
        } else {
            Self::Differs(differs)
        }
    }

    fn text(&self) -> String {
        match self {
            Self::Match => "ok".into(),
            Self::Differs(fields) => format!("DIFF {}", fields.join("+")),
            Self::Refused(_) => "refused".into(),
            Self::TimedOut => "timeout".into(),
            Self::NoReference => "-".into(),
        }
    }
}

#[derive(Debug, Serialize)]
struct Row {
    model: String,
    mode: Mode,
    tlc: Run,
    baseline: Option<(Cell, Run)>,
    candidate: (Cell, Run),
}

impl Row {
    fn lost(&self) -> bool {
        matches!(self.baseline, Some((Cell::Match, _))) && self.candidate.0 != Cell::Match
    }
}

/// The repository's models that print or use registers: a directory, and how their names start
const MODELS: [(&str, &str); 4] = [
    ("specs/regress", "Runtime"),
    ("tests/specs", "Runtime"),
    ("specs/effects", ""),
    ("corpus/examples/specifications/echo", "MCEcho"),
];

fn models(root: &Path, dirs: &[PathBuf], only: &[String]) -> Result<Vec<Model>> {
    let places: Vec<(PathBuf, &str)> = if dirs.is_empty() {
        MODELS.map(|(dir, prefix)| (root.join(dir), prefix)).into()
    } else {
        dirs.iter().map(|dir| (dir.clone(), "")).collect()
    };
    let mut specs = Vec::new();
    for (dir, prefix) in places {
        let entries = fs::read_dir(&dir).wrap_err_with(|| format!("reading {}", dir.display()))?;
        for entry in entries {
            let path = entry?.path();
            let Some(stem) = path.file_stem().and_then(|s| s.to_str()) else {
                continue;
            };
            if stem.starts_with(prefix) && path.extension().is_some_and(|e| e == "tla") {
                specs.push((dir.clone(), stem.to_owned()));
            }
        }
    }
    let modules: Vec<_> = specs.iter().map(|(_, m)| m.clone()).collect();
    let mut models = Vec::new();
    for (dir, module) in specs {
        for entry in fs::read_dir(&dir)? {
            let path = entry?.path();
            let Some(cfg) = path.file_stem().and_then(|s| s.to_str()) else {
                continue;
            };
            let owner = modules
                .iter()
                .filter(|m| cfg.starts_with(m.as_str()))
                .max_by_key(|m| m.len());
            if path.extension().is_some_and(|e| e == "cfg") && owner == Some(&module) {
                models.push(Model {
                    name: cfg.to_owned(),
                    dir: dir.clone(),
                    module: module.clone(),
                    cfg: cfg.to_owned(),
                });
            }
        }
    }
    models.retain(|m| only.is_empty() || only.iter().any(|o| m.name.contains(o)));
    models.sort_by(|a, b| a.name.cmp(&b.name));
    ensure!(!models.is_empty(), "no model matches --only");
    Ok(models)
}

/// A private copy of the model's directory, since runs leave files beside the spec
fn workspace(model: &Model) -> Result<tempfile::TempDir> {
    let dir = tempfile::tempdir()?;
    for entry in fs::read_dir(&model.dir)? {
        let path = entry?.path();
        if path.extension().is_some_and(|e| e == "tla" || e == "cfg") {
            fs::copy(
                &path,
                dir.path().join(path.file_name().expect("a listed file")),
            )?;
        }
    }
    Ok(dir)
}

struct Panel {
    tools: PathBuf,
    timeout: Duration,
}

impl Panel {
    /// TLC searches depth first in a random order, so several runs say what it changes
    fn expected(&self, model: &Model, reference: Reference) -> Result<Expected> {
        let run = self.tlc(model, reference)?;
        let mut expected = Expected {
            run,
            any_order: false,
            any_trace: false,
        };
        let Run::Answered(first) = &expected.run else {
            return Ok(expected);
        };
        let again =
            if reference == Reference::Deepening && first.printed.len() + first.trace.len() > 1 {
                DFID_RUNS
            } else {
                0
            };
        for _ in 0..again {
            if let Run::Answered(next) = self.tlc(model, reference)? {
                expected.any_order |= next.printed != first.printed;
                expected.any_trace |= next.trace != first.trace;
            }
        }
        Ok(expected)
    }

    fn tlc(&self, model: &Model, reference: Reference) -> Result<Run> {
        let dir = workspace(model)?;
        let mut cmd = Command::new("java");
        cmd.current_dir(dir.path())
            .args(["-XX:+UseParallelGC", "-Xmx4g"])
            // without it TLC refuses every action composition
            .arg("-Dtlc2.tool.impl.Tool.cdot=true")
            .arg(format!(
                "-DTLA-Library={}",
                self.tools.join("tlapm-lib").display()
            ))
            .arg("-cp")
            .arg(format!(
                "{}:{}",
                self.tools.join("tla2tools.jar").display(),
                self.tools.join("CommunityModules-deps.jar").display()
            ))
            .args(["tlc2.TLC", "-tool", "-workers", "1", "-noGenerateSpecTE"])
            .args(["-metadir", "states", "-config"])
            .arg(format!("{}.cfg", model.cfg))
            .args(reference.flags())
            .arg(format!("{}.tla", model.module));
        match util::capture(&mut cmd, Some(self.timeout))? {
            Waited::TimedOut => Ok(Run::TimedOut),
            Waited::Done(out) => Ok(tool_run(&out).unwrap_or_else(|e| {
                Run::Refused(format!("TLC's {reference:?} output does not read: {e:#}"))
            })),
        }
    }

    /// Every requested mode's answer from one binary, in one workspace so a recovery finds the
    /// checkpoint and a warm run the cache
    fn warpspec(&self, bin: &Path, model: &Model, modes: &[Mode]) -> Result<BTreeMap<Mode, Run>> {
        let dir = workspace(model)?;
        let mut runs = BTreeMap::new();
        for &mode in modes {
            if mode == Mode::AutoWarm {
                self.one(bin, model, mode, dir.path())?;
            }
            if mode == Mode::Recover && !modes.contains(&Mode::Checkpoint) {
                self.one(bin, model, Mode::Checkpoint, dir.path())?;
            }
            runs.insert(mode, self.one(bin, model, mode, dir.path())?);
        }
        Ok(runs)
    }

    fn one(&self, bin: &Path, model: &Model, mode: Mode, dir: &Path) -> Result<Run> {
        let mut cmd = Command::new(bin);
        cmd.current_dir(dir)
            .env("CUDA_VISIBLE_DEVICES", "")
            .env("WARPSPEC_NO_GPU", "1")
            .env("WARPSPEC_CACHE_DIR", dir.join("warm-cache"));
        let compatible = match mode {
            Mode::Tlc | Mode::Continue | Mode::JitContinue => true,
            Mode::Simulate | Mode::Generate => true,
            _ => false,
        };
        if compatible {
            cmd.env("WARPSPEC_CPU_BACKEND", mode.backend());
            cmd.args(["tlc", "-tool", "-workers", "1", "-noGenerateSpecTE"]);
            cmd.arg("-config")
                .arg(format!("{}.cfg", model.cfg))
                .args(mode.reference().flags())
                .arg(format!("{}.tla", model.module));
        } else {
            cmd.arg("check")
                .arg(format!("{}.tla", model.module))
                .arg(format!("{}.cfg", model.cfg))
                .args(["--cpu", "--json", "--cpu-backend", mode.backend()])
                .args(["--threads", mode.threads()]);
            match mode {
                Mode::AutoWarm => {}
                _ => {
                    cmd.arg("--no-cache");
                }
            }
            match mode {
                Mode::JitCompact | Mode::RustcCompact => {
                    cmd.args(["--compact", "2^16"]);
                }
                Mode::JitSpill => {
                    cmd.args(["--compact", "64", "--spill", "spill", "--spill-ram", "0"]);
                }
                Mode::Checkpoint => {
                    cmd.args(["--checkpoint", "saved", "--checkpoint-interval", "0"]);
                }
                Mode::Recover => {
                    cmd.args(["--recover", "saved"]);
                }
                Mode::Dfid | Mode::JitDfid => {
                    cmd.args(["--dfid", DFID_DEPTH]);
                }
                Mode::Interp
                | Mode::AutoCold
                | Mode::AutoWarm
                | Mode::AutoThreads
                | Mode::Jit
                | Mode::JitThreads
                | Mode::Rustc
                | Mode::Continue
                | Mode::JitContinue
                | Mode::Tlc
                | Mode::Simulate
                | Mode::Generate => {}
            }
        }
        let out = match util::capture(&mut cmd, Some(self.timeout))? {
            Waited::TimedOut => return Ok(Run::TimedOut),
            Waited::Done(out) => out,
        };
        if compatible {
            return Ok(tool_run(&out).unwrap_or_else(|e| Run::Refused(format!("{e:#}"))));
        }
        Ok(report_run(&out).unwrap_or_else(|e| Run::Refused(format!("{e:#}"))))
    }
}

fn exit_code(out: &Captured) -> Result<i32> {
    out.status
        .code()
        .ok_or_else(|| eyre!("killed by a signal: {}", out.status))
}

/// Reads TLC's `-tool` output
fn tool_run(out: &Captured) -> Result<Run> {
    let exit = exit_code(out)?;
    if exit == 1 {
        return Ok(Run::Refused(refusal(out)));
    }
    let frames = driver::tool_output(&out.stdout)?;
    let counts = frames
        .messages
        .iter()
        .rev()
        .find(|m| matches!(m.code.as_str(), "2199" | "2204"))
        .map(|m| counts(&m.text))
        .transpose()?;
    let trace = frames
        .messages
        .iter()
        .filter_map(|m| match m.code.as_str() {
            "2216" | "2217" => m.text.split_once('\n').map(|(_, state)| assignments(state)),
            "2107" => m.text.split_once('\n').map(|(_, state)| assignments(state)),
            _ => None,
        })
        .collect();
    Ok(Run::Answered(Answer {
        exit,
        counts,
        trace,
        cut_trace: frames
            .messages
            .iter()
            .any(|m| m.text.contains("java.lang.NullPointerException")),
        printed: frames.printed,
    }))
}

/// The last thing `warpspec tlc` said before it stopped, without its farewell
fn refusal(out: &Captured) -> String {
    const FINISHED: &str = "2186";
    let said = driver::tool_output(&out.stdout).ok().and_then(|o| {
        let last = o.messages.into_iter().rev().find(|m| m.code != FINISHED)?;
        Some(last.text)
    });
    said.unwrap_or_else(|| last_line(&out.stderr, &out.stdout))
}

fn last_line(stderr: &str, stdout: &str) -> String {
    let last = |text: &str| {
        text.lines()
            .rev()
            .find(|l| !l.trim().is_empty())
            .map(str::to_owned)
    };
    last(stderr).or_else(|| last(stdout)).unwrap_or_default()
}

fn counts(text: &str) -> Result<Counts> {
    let number = |before: &str| -> Result<u64> {
        let end = text
            .find(before)
            .ok_or_else(|| eyre!("no `{before}` in {text}"))?;
        let digits = text[..end]
            .rsplit(|c: char| !c.is_ascii_digit() && c != ',')
            .next()
            .unwrap_or_default()
            .replace(',', "");
        digits.parse().wrap_err_with(|| format!("reading {text}"))
    };
    Ok(Counts {
        generated: number(" states generated")?,
        distinct: number(" distinct states found")?,
    })
}

fn bare(text: &str) -> String {
    text.chars().filter(|c| !c.is_whitespace()).collect()
}

fn assignments(state: &str) -> Vec<String> {
    let mut each: Vec<String> = Vec::new();
    for line in state.lines().filter(|l| !l.trim().is_empty()) {
        match line.strip_prefix("/\\ ") {
            Some(first) => each.push(bare(first)),
            None => match each.last_mut() {
                Some(open) => open.push_str(&bare(line)),
                None => each.push(bare(line)),
            },
        }
    }
    each.sort();
    each
}

/// Reads `warpspec check --json`
fn report_run(out: &Captured) -> Result<Run> {
    let exit = exit_code(out)?;
    let report: Value = serde_json::from_str(&out.stdout)
        .wrap_err_with(|| format!("no report: {}", last_line(&out.stderr, &out.stdout)))?;
    if report["result"] == "stopped" {
        let why = report["error"]["message"].as_str().unwrap_or("no reason");
        return Ok(Run::Refused(why.to_owned()));
    }
    let totals = ["stats", "stopped_bfs", "compiled_bfs"]
        .into_iter()
        .map(|field| &report[field])
        .find(|v| !v.is_null());
    let counts = totals.and_then(|t| {
        Some(Counts {
            generated: t["generated"].as_u64()?,
            distinct: t["distinct"].as_u64()?,
        })
    });
    let steps = [&report["trace"], &report["lasso_trace"]["states"]]
        .into_iter()
        .find_map(Value::as_array);
    let trace = steps
        .into_iter()
        .flatten()
        .map(|step| {
            let vars = step["tla"]
                .as_object()
                .ok_or_else(|| eyre!("a trace state has no values"))?;
            let mut each: Vec<String> = vars
                .iter()
                .map(|(name, value)| bare(&format!("{name}={}", value.as_str().unwrap_or("?"))))
                .collect();
            each.sort();
            Ok(each)
        })
        .collect::<Result<_>>()?;
    let printed = report["prints"]
        .as_array()
        .ok_or_else(|| eyre!("the report has no prints field"))?
        .iter()
        .flat_map(|p| p.as_str().unwrap_or("?").lines())
        .map(str::to_owned)
        .collect();
    Ok(Run::Answered(Answer {
        exit,
        counts,
        trace,
        printed,
        cut_trace: false,
    }))
}

/// Runs the panel, writes `answers.json` and `report.md`, and says whether the candidate
/// answered as TLC in every cell where the baseline did
pub fn run(root: &Path, args: EffectsArgs) -> Result<bool> {
    let panel = Panel {
        tools: util::absolute(&trace_validate::tools_dir(root, args.tools)?)?,
        timeout: Duration::from_secs(args.timeout),
    };
    if !panel.tools.join("tla2tools.jar").is_file() {
        bail!("no tla2tools.jar in {}", panel.tools.display());
    }
    let candidate = trace_validate::warpspec_bin(root, args.candidate)?;
    let baseline = args.baseline.map(|b| util::absolute(&b)).transpose()?;
    let models = models(root, &args.spec_dir, &args.only)?;
    let modes: Vec<Mode> = Mode::ALL
        .into_iter()
        .filter(|m| args.mode.is_empty() || args.mode.contains(m))
        .collect();
    let out_dir = args
        .out_dir
        .map_or_else(|| Ok(root.join("results/effects")), |d| util::absolute(&d))?;
    fs::create_dir_all(&out_dir)?;
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(args.jobs)
        .build()?;
    let rows: Vec<Row> = pool
        .install(|| {
            models
                .par_iter()
                .map(|model| rows(&panel, model, &modes, &candidate, baseline.as_deref()))
                .collect::<Result<Vec<_>>>()
        })?
        .into_iter()
        .flatten()
        .collect();
    fs::write(
        out_dir.join("answers.json"),
        serde_json::to_vec_pretty(&rows)?,
    )?;
    let report = table(&rows, &modes);
    fs::write(out_dir.join("report.md"), &report)?;
    print!("{report}");
    Ok(!rows
        .iter()
        .any(|r| r.lost() || matches!(r.candidate.0, Cell::Differs(_) | Cell::TimedOut)))
}

fn rows(
    panel: &Panel,
    model: &Model,
    modes: &[Mode],
    candidate: &Path,
    baseline: Option<&Path>,
) -> Result<Vec<Row>> {
    let references = Reference::ALL
        .into_iter()
        .filter(|r| modes.iter().any(|m| m.reference() == *r))
        .map(|r| Ok((r, panel.expected(model, r)?)))
        .collect::<Result<BTreeMap<_, _>>>()?;
    let mut old = baseline
        .map(|bin| panel.warpspec(bin, model, modes))
        .transpose()?;
    let new = panel.warpspec(candidate, model, modes)?;
    Ok(new
        .into_iter()
        .map(|(mode, run)| {
            let tlc = &references[&mode.reference()];
            let judged = |run: Run| (Cell::of(mode, tlc, &run), run);
            Row {
                model: model.name.clone(),
                mode,
                tlc: tlc.run.clone(),
                baseline: old.as_mut().and_then(|o| o.remove(&mode)).map(judged),
                candidate: judged(run),
            }
        })
        .collect())
}

/// Each cell shows the candidate, then the baseline when it differs from it
fn table(rows: &[Row], modes: &[Mode]) -> String {
    use clap::ValueEnum;
    let mut text = String::from("| model |");
    for mode in modes {
        let name = mode.to_possible_value().expect("no mode is hidden");
        let _ = write!(text, " {} |", name.get_name());
    }
    let _ = write!(text, "\n|---|{}\n", "---|".repeat(modes.len()));
    for model in rows.chunk_by(|a, b| a.model == b.model) {
        let _ = write!(text, "| {} |", model[0].model);
        for row in model {
            let now = row.candidate.0.text();
            match &row.baseline {
                Some((was, _)) if was.text() != now => {
                    let _ = write!(text, " {now} (was {}) |", was.text());
                }
                _ => {
                    let _ = write!(text, " {now} |");
                }
            }
        }
        text.push('\n');
    }
    let count = |keep: &dyn Fn(&Row) -> bool| rows.iter().filter(|r| keep(r)).count();
    let _ = writeln!(
        text,
        "\n{} cells: {} match TLC, {} differ, {} refused, {} lost since the baseline",
        rows.len(),
        count(&|r| r.candidate.0 == Cell::Match),
        count(&|r| matches!(r.candidate.0, Cell::Differs(_))),
        count(&|r| matches!(r.candidate.0, Cell::Refused(_))),
        count(&Row::lost),
    );
    for row in rows.iter().filter(|r| r.lost()) {
        let _ = writeln!(
            text,
            "- lost: {} {:?}: {}",
            row.model,
            row.mode,
            match &row.candidate.0 {
                Cell::Refused(why) => why.clone(),
                other => other.text(),
            }
        );
    }
    text
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_mode_shows_only_the_lines_it_should() {
        let lines = |text: &str| text.chars().map(String::from).collect::<Vec<_>>();
        let tlc = lines("sabcd");
        for (kept, rule, got) in [
            (true, Lines::All, "sabcd"),
            (false, Lines::All, "sabdc"),
            (true, Lines::AfterCheckpoint, "scd"),
            (true, Lines::AfterCheckpoint, "cd"),
            (false, Lines::AfterCheckpoint, "sbd"),
            (false, Lines::AfterCheckpoint, "cb"),
            (true, Lines::FirstWalks, "sad"),
            (false, Lines::FirstWalks, "das"),
        ] {
            assert_eq!(rule.agree(&tlc, &lines(got)), kept, "{rule:?} {got}");
        }
    }
}
