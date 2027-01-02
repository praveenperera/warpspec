//! Running one case: TLC once for each search, and a WarpSpec binary once in each mode

use std::fs;
use std::os::unix::process::ExitStatusExt as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use color_eyre::eyre::{Result, bail};

use super::answer::{self, Answer, Limit, Run, State};
use super::gpu::{self, GpuBackend, Said};
use super::matrix::{Outcome, matrix};
use super::record::{Case, Engine, Flags, Inputs, Mode, PerSearch, Search, Tlc, Way};
use super::replay::{Judge, Replay, Replays};
use super::walks::Ending;
use crate::util::{self, Waited};
use crate::verify::trace_validate::driver::TraceSpec;
use crate::verify::trace_validate::oracle::{Oracle, ToolRun};

/// One run's limit. What an unbounded search, as after `-continue`, would use in full
pub(super) const TIMEOUT: Duration = Duration::from_secs(120);

/// The limit of one question to the GPU compiler. The baseline evaluates the constants of a few
/// models for more than a minute on a fast machine before it can say
const GPU_TIMEOUT: Duration = Duration::from_secs(300);

/// The slowest case v0.4.0 has an answer for takes it 7 minutes
const BASELINE_GPU_TIMEOUT: Duration = Duration::from_secs(1200);

/// WarpSpec's integers have 64 bits by default, so TLC does not decide what such a model gives
const TLC_INT_OVERFLOW: &str = "Overflow when computing";

/// The signal the kernel ends a process with when memory runs out
const OOM_KILL: i32 = 9;

/// The checkpoint a search is resumed from, and the compiled models
const SAVED: &str = "saved";
const CACHE: &str = "cache";

const DFID_DEPTH: &str = "8";
const WALKS: &str = "30";
const WALK_DEPTH: &str = "8";
/// The seeds of what TLC draws at random. WarpSpec, which draws otherwise, runs the first
const SEEDS: [&str; 16] = [
    "7", "8", "9", "10", "11", "12", "13", "14", "15", "16", "17", "18", "19", "20", "21", "22",
];

/// Every walk of a crossing meets its outcome, so few seeds show what depends on them
const MATRIX_SEEDS: usize = 4;

/// TLC's answers to the case, which `inputs` holds, and the one of its defaults where that differs
pub(super) fn tlc(judge: &Judge, case: &Case, inputs: &Inputs) -> Result<(PerSearch, Option<Tlc>)> {
    let replays = Replays::new(judge, case, inputs)?;
    let oracle = &inputs.oracle(judge.oracle());
    let run_with = |inputs: &Inputs, trace_spec: TraceSpec, search: Search, flags: &[&str]| {
        let dir = tempfile::tempdir()?;
        inputs.write(dir.path())?;
        let flags: Vec<String> = (["-tool", "-fp", "0", "-aril", "0"].iter().chain(flags))
            .map(|&flag| flag.to_owned())
            .collect();
        let (module, cfg) = case.asked_of_tlc()?;
        let spec = dir.path().join(format!("{module}.tla"));
        let cfg = dir.path().join(format!("{cfg}.cfg"));
        let ran = match oracle.tool_run(&spec, &cfg, trace_spec, &flags)? {
            ToolRun::Exited { exit, stdout } => ToolRun::Exited {
                exit,
                stdout: (oracle.directories().iter().map(PathBuf::as_path))
                    .chain([dir.path()])
                    .fold(stdout, |text, dir| without_dir(&text, dir)),
            },
            cut_off @ (ToolRun::TimedOut | ToolRun::Killed) => cut_off,
        };
        if let ToolRun::Exited { exit, stdout } = &ran
            && !case.flags.tlc_ints
            && let Some(message) = stdout.lines().find(|l| l.contains(TLC_INT_OVERFLOW))
        {
            return Ok(Tlc::NoAnswer {
                exit: *exit,
                message: message.to_owned(),
            });
        }
        answer::of_tool_run(ran, search)
    };
    let run_on =
        |inputs: &Inputs, search, flags: &[&str]| run_with(inputs, TraceSpec::None, search, flags);
    let run = |search, flags: &[&str]| run_on(inputs, search, flags);
    let unaliased = inputs.unaliased(case.asked_of_tlc()?.1);
    let seeded = |search: Search, flags: &[&str]| -> Result<Tlc> {
        let (mut answers, mut seeds, mut none) = (Vec::new(), Vec::new(), None);
        for (at, seed) in SEEDS.into_iter().enumerate() {
            if at == MATRIX_SEEDS && matrix().has(&case.id) && !Ending::needs_more(&answers) {
                break;
            }
            match run(search, &[&["-seed", seed], flags].concat())? {
                Tlc::Answered(answer) => {
                    answers.push(answer);
                    seeds.push(seed);
                }
                // the search has no answer then, whatever the other seeds give
                cut @ Tlc::NotCaptured(_) => return Ok(cut),
                other @ (Tlc::NoAnswer { .. } | Tlc::Walks(_)) => none = none.or(Some(other)),
            }
        }
        let same = answers.windows(2).all(|two| two[0] == two[1]);
        match (answers.first(), none) {
            (None, Some(none)) => return Ok(none),
            (Some(first), None) if same => return Ok(Tlc::Answered(first.clone())),
            _ => {}
        }
        let endings = Ending::each(&answers, search, |at| {
            let answer = &answers[at];
            let Some(plain) = &unaliased else {
                return replays.of(answer, answer.trace.clone(), search);
            };
            let plain = run_on(plain, search, &[&["-seed", seeds[at]], flags].concat())?;
            match plain {
                Tlc::Answered(plain) => replays.of(&plain, plain.trace.clone(), search),
                other => Ok(Replay::Unknown(format!(
                    "without its ALIAS, TLC ends in {other}"
                ))),
            }
        })?;
        Ok(Tlc::Walks(endings))
    };
    let walks = |search: Search, flag: &str| {
        let num = format!("num={WALKS}");
        seeded(search, &["-depth", WALK_DEPTH, flag, &num])
    };
    let searched = |search: Search, flags: &[&str]| {
        if inputs.draw_values() {
            seeded(search, flags)
        } else {
            run(search, &[&["-seed", "0"], flags].concat())
        }
    };
    // TLC draws the order it deepens in, which changes nothing unless a failure ends the search
    let deepening = match searched(Search::Deepening, &["-dfid", DFID_DEPTH])? {
        Tlc::Answered(answer) if answer.failure.is_some() => {
            seeded(Search::Deepening, &["-dfid", DFID_DEPTH])?
        }
        all => all,
    };
    let breadth = searched(Search::Breadth, &[])?;
    let by_default = match &breadth {
        Tlc::Answered(_) => {
            let given = run_with(inputs, TraceSpec::Written, Search::Breadth, &["-seed", "0"])?;
            (given != breadth).then_some(given)
        }
        Tlc::Walks(_) | Tlc::NoAnswer { .. } | Tlc::NotCaptured(_) => None,
    };
    let tlc = PerSearch {
        breadth,
        r#continue: searched(Search::Continue, &["-continue"])?,
        deepening,
        simulate: walks(Search::Simulate, "-simulate")?,
        generate: walks(Search::Generate, "-generate")?,
    };
    Ok((tlc, by_default))
}

/// The run of a model that draws values at random. `check` has a seed for walks alone, so any other
/// search may draw what ends it otherwise than TLC's sixteen seeds did, as 1 of 1,001 values does in
/// `SeedVerdict`. A build that is wrong is so again
pub(super) fn drawn(known: &Tlc, mode: Mode, ask: impl Fn() -> Result<Run>) -> Result<Run> {
    match ask()? {
        Run::Answered { answer, .. }
            if (known.differences(&answer, mode)).is_some_and(|parts| !parts.is_empty()) =>
        {
            ask()
        }
        run => Ok(run),
    }
}

/// How TLC's output says the search of a crossing ended
pub(super) fn ended(oracle: &Oracle, case: &Case, inputs: &Inputs) -> Result<Option<Outcome>> {
    let dir = tempfile::tempdir()?;
    inputs.write(dir.path())?;
    let spec = dir.path().join(format!("{}.tla", case.module()?));
    let cfg = dir.path().join(format!("{}.cfg", case.cfg));
    let flags = ["-tool", "-fp", "0", "-seed", "0"].map(str::to_owned);
    let oracle = oracle.clone().without_library();
    match oracle.tool_run(&spec, &cfg, TraceSpec::None, &flags)? {
        ToolRun::Exited { exit, stdout } => Outcome::of_tlc(exit, &stdout),
        ToolRun::TimedOut | ToolRun::Killed => bail!("TLC did not finish"),
    }
}

/// `output` with the files in `dir`, whose name is random, named from it
pub(super) fn without_dir(output: &str, dir: &Path) -> String {
    output.replace(&format!("{}/", dir.display()), "")
}

/// Makes Linux end this process's runs, the largest first, before anything else on the machine
pub(super) fn end_first_when_memory_runs_out() {
    // elsewhere there is no such file, and a run is ended at its time limit
    let _ = fs::write("/proc/self/oom_score_adj", "1000");
}

/// Makes `cmd` run in `dir`, without a GPU or the caller's WarpSpec settings
pub(super) fn hermetic(cmd: &mut Command, dir: &Path) {
    for (key, _) in std::env::vars_os() {
        if key.as_encoded_bytes().starts_with(b"WARPSPEC_") {
            cmd.env_remove(key);
        }
    }
    cmd.current_dir(dir)
        .env("CUDA_VISIBLE_DEVICES", "")
        .env("WARPSPEC_NO_GPU", "1");
}

/// Which GPU a binary is asked about
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum AskGpu {
    Named(GpuBackend),
    /// The one it picks itself on this system, since the baseline cannot be told another
    Hosts,
}

impl AskGpu {
    pub fn backend(self) -> GpuBackend {
        match self {
            Self::Named(backend) => backend,
            Self::Hosts => GpuBackend::HOST,
        }
    }

    fn limit(self) -> Duration {
        match self {
            Self::Named(_) => GPU_TIMEOUT,
            Self::Hosts => BASELINE_GPU_TIMEOUT,
        }
    }

    fn flag(self) -> String {
        match self {
            Self::Named(backend) => format!("--gpu-report={}", backend.name()),
            Self::Hosts => "--gpu-report".to_owned(),
        }
    }
}

/// A WarpSpec binary under test
pub(super) struct Warpspec {
    pub bin: PathBuf,
}

impl Warpspec {
    /// Runs the case in one mode
    pub fn run(
        &self,
        case: &Case,
        inputs: &Inputs,
        mode: Mode,
        judge: impl Fn(&mut Answer, Vec<State>) -> Result<()>,
    ) -> Result<Run> {
        let dir = tempfile::tempdir()?;
        inputs.write(dir.path())?;
        if mode.engine() == Engine::AutoWarm {
            self.capture(
                case,
                mode,
                mode.way(),
                &["--build-only"],
                dir.path(),
                &judge,
            )?;
        }
        if mode.way() != Way::Recover {
            return self.capture(case, mode, mode.way(), &[], dir.path(), &judge);
        }
        self.capture(case, mode, Way::Checkpoint, &[], dir.path(), &judge)?;
        // the model starts again, so it must not find the files its first start wrote
        let resumed = tempfile::tempdir()?;
        inputs.write(resumed.path())?;
        for kept in [SAVED, CACHE] {
            let from = dir.path().join(kept);
            if from.exists() {
                fs::rename(from, resumed.path().join(kept))?;
            }
        }
        self.capture(case, mode, mode.way(), &[], resumed.path(), &judge)
    }

    /// Asks whether the GPU `asked` can check the case, without a GPU and without a search
    pub fn gpu_report(&self, case: &Case, inputs: &Inputs, asked: AskGpu) -> Result<Said> {
        let dir = tempfile::tempdir()?;
        let dir = dir.path();
        inputs.write(dir)?;
        let mut cmd = self.check(case, dir)?;
        cmd.args([&asked.flag(), "--json"]);
        let no_report = |detail| Said::NoReport { detail };
        let out = match util::capture(&mut cmd, Some(asked.limit()))? {
            Waited::TimedOut => return Ok(no_report("ran out of time".to_owned())),
            Waited::Done(out) => out,
        };
        let Some(exit) = out.status.code() else {
            return Ok(no_report(format!("ended by a signal: {}", out.status)));
        };
        let report = without_dir(&out.stdout, dir);
        Ok(gpu::of_report(asked.backend(), exit, &report)
            .unwrap_or_else(|e| no_report(format!("exit {exit}, {e:#}"))))
    }

    fn capture(
        &self,
        case: &Case,
        mode: Mode,
        way: Way,
        extra: &[&str],
        dir: &Path,
        judge: &impl Fn(&mut Answer, Vec<State>) -> Result<()>,
    ) -> Result<Run> {
        let mut cmd = self.command(case, mode.engine(), way, dir)?;
        cmd.args(extra);
        let out = match util::capture(&mut cmd, Some(TIMEOUT))? {
            Waited::TimedOut => return Ok(Run::CutOff(Limit::Time)),
            Waited::Done(out) => out,
        };
        let read = match out.status.code() {
            Some(exit) => {
                let report = without_dir(&out.stdout, dir);
                let mut run = answer::of_report(exit, &report, mode.search());
                if let Ok(Run::Answered { answer, .. }) = &mut run {
                    judge(answer, answer::variables(&report)?)?;
                }
                run
            }
            None if out.status.signal() == Some(OOM_KILL) => Ok(Run::CutOff(Limit::Memory)),
            None => Err(color_eyre::eyre::eyre!("ended by a signal: {}", out.status)),
        };
        Ok(read.unwrap_or_else(|e| Run::NoReport {
            detail: format!("{e:#}"),
        }))
    }

    fn command(&self, case: &Case, engine: Engine, way: Way, dir: &Path) -> Result<Command> {
        let mut cmd = self.check(case, dir)?;
        if engine == Engine::AutoUnprobed {
            cmd.env("WARPSPEC_TIER0", "off");
        }
        cmd.args(["--cpu", "--json"]);
        let threads = if way == Way::Table && !case.flags.one_worker {
            "4"
        } else {
            "1"
        };
        cmd.args(["--threads", threads]);
        cmd.args(["--cpu-backend", engine_flag(engine)]);
        cmd.args(way_flags(way));
        Ok(cmd)
    }

    /// `check` on the case in `dir`, with the flags it has in every mode
    fn check(&self, case: &Case, dir: &Path) -> Result<Command> {
        let mut cmd = Command::new(&self.bin);
        hermetic(&mut cmd, dir);
        cmd.arg("check")
            .arg(format!("{}.tla", case.module()?))
            .arg(format!("{}.cfg", case.cfg));
        let Flags {
            tlc_ints,
            slots,
            int_bits,
            set_cap,
            no_auto_widen,
            one_worker: _,
        } = case.flags;
        if tlc_ints {
            cmd.arg("--tlc-ints");
        }
        if let Some(slots) = slots {
            cmd.args(["--slots", &slots.to_string()]);
        }
        if let Some(bits) = int_bits {
            cmd.args(["--int-bits", &bits.to_string()]);
        }
        if let Some(cap) = set_cap {
            cmd.args(["--set-cap", &cap.to_string()]);
        }
        if no_auto_widen {
            cmd.arg("--no-auto-widen");
        }
        let cache = dir.join(CACHE);
        fs::create_dir_all(&cache)?;
        cmd.arg("--cache-dir").arg(cache);
        Ok(cmd)
    }
}

fn engine_flag(engine: Engine) -> &'static str {
    match engine {
        Engine::Interp => "interp",
        Engine::AutoCold | Engine::AutoWarm | Engine::AutoUnprobed => "auto",
        Engine::Jit => "jit",
    }
}

fn way_flags(way: Way) -> Vec<&'static str> {
    let walks = |flag| {
        let depth = ["--num-traces", WALKS, "--depth", WALK_DEPTH];
        [&[flag][..], &depth, &["--seed", SEEDS[0], "--aril", "0"]].concat()
    };
    match way {
        Way::Plain => vec![],
        Way::Table => vec!["--no-dense-bitmap"],
        Way::Fp128 => vec!["--fp128"],
        Way::Compact => vec!["--compact", "65536"],
        Way::Spill => vec!["--compact", "64", "--spill", "spill", "--spill-ram", "0"],
        Way::Checkpoint => vec!["--checkpoint", SAVED, "--checkpoint-interval", "0"],
        Way::Recover => vec!["--recover", SAVED],
        Way::Continue => vec!["--continue"],
        Way::Dfid => vec!["--dfid", DFID_DEPTH],
        Way::Simulate => walks("--simulate"),
        Way::Generate => walks("--generate"),
    }
}
