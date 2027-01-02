//! Running one case: TLC once for each search, and a WarpSpec binary once in each mode

use std::fs;
use std::os::unix::process::ExitStatusExt as _;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use color_eyre::eyre::Result;

use super::answer::{self, Limit, Run};
use super::record::{Case, Engine, Flags, Inputs, Mode, PerSearch, Search, Tlc, Way};
use crate::util::{self, Waited};
use crate::verify::trace_validate::oracle::{Oracle, ToolRun};

/// One run's limit. What an unbounded search, as after `-continue`, would use in full
pub(super) const TIMEOUT: Duration = Duration::from_secs(120);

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

/// TLC's answers to the case, which `inputs` holds
pub(super) fn tlc(oracle: &Oracle, case: &Case, inputs: &Inputs) -> Result<PerSearch> {
    let oracle = &if inputs.use_proofs() {
        oracle.clone()
    } else {
        oracle.clone().without_library()
    };
    let run = |search: Search, flags: &[&str]| {
        let dir = tempfile::tempdir()?;
        inputs.write(dir.path())?;
        let flags: Vec<String> = (["-tool", "-fp", "0", "-aril", "0"].iter().chain(flags))
            .map(|&flag| flag.to_owned())
            .collect();
        let (module, cfg) = case.asked_of_tlc()?;
        let spec = dir.path().join(format!("{module}.tla"));
        let cfg = dir.path().join(format!("{cfg}.cfg"));
        let ran = match oracle.tool_run(&spec, &cfg, &flags)? {
            ToolRun::Exited { exit, stdout } => ToolRun::Exited {
                exit,
                stdout: (oracle.directory().into_iter())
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
    let seeded = |search: Search, flags: &[&str]| -> Result<Tlc> {
        let mut answers = Vec::new();
        for seed in SEEDS {
            let answer = run(search, &[&["-seed", seed], flags].concat())?;
            // the search has no answer then, whatever the other seeds give
            if let Tlc::NotCaptured(_) = answer {
                return Ok(answer);
            }
            answers.push(answer);
        }
        Ok(Tlc::of_walks(answers))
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
    Ok(PerSearch {
        breadth: searched(Search::Breadth, &[])?,
        r#continue: searched(Search::Continue, &["-continue"])?,
        deepening,
        simulate: walks(Search::Simulate, "-simulate")?,
        generate: walks(Search::Generate, "-generate")?,
    })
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

/// A WarpSpec binary under test
pub(super) struct Warpspec {
    pub bin: PathBuf,
}

impl Warpspec {
    /// Runs the case in one mode
    pub fn run(&self, case: &Case, inputs: &Inputs, mode: Mode) -> Result<Run> {
        let dir = tempfile::tempdir()?;
        inputs.write(dir.path())?;
        if mode.engine() == Engine::AutoWarm {
            self.capture(case, mode, mode.way(), &["--build-only"], dir.path())?;
        }
        if mode.way() != Way::Recover {
            return self.capture(case, mode, mode.way(), &[], dir.path());
        }
        self.capture(case, mode, Way::Checkpoint, &[], dir.path())?;
        // the model starts again, so it must not find the files its first start wrote
        let resumed = tempfile::tempdir()?;
        inputs.write(resumed.path())?;
        for kept in [SAVED, CACHE] {
            let from = dir.path().join(kept);
            if from.exists() {
                fs::rename(from, resumed.path().join(kept))?;
            }
        }
        self.capture(case, mode, mode.way(), &[], resumed.path())
    }

    fn capture(
        &self,
        case: &Case,
        mode: Mode,
        way: Way,
        extra: &[&str],
        dir: &Path,
    ) -> Result<Run> {
        let mut cmd = self.command(case, mode.engine(), way, dir)?;
        cmd.args(extra);
        let out = match util::capture(&mut cmd, Some(TIMEOUT))? {
            Waited::TimedOut => return Ok(Run::CutOff(Limit::Time)),
            Waited::Done(out) => out,
        };
        let read = match out.status.code() {
            Some(exit) => answer::of_report(exit, &without_dir(&out.stdout, dir), mode.search()),
            None if out.status.signal() == Some(OOM_KILL) => Ok(Run::CutOff(Limit::Memory)),
            None => Err(color_eyre::eyre::eyre!("ended by a signal: {}", out.status)),
        };
        Ok(read.unwrap_or_else(|e| Run::NoReport {
            detail: format!("{e:#}"),
        }))
    }

    fn command(&self, case: &Case, engine: Engine, way: Way, dir: &Path) -> Result<Command> {
        let mut cmd = Command::new(&self.bin);
        hermetic(&mut cmd, dir);
        if engine == Engine::AutoUnprobed {
            cmd.env("WARPSPEC_TIER0", "off");
        }
        cmd.arg("check")
            .arg(format!("{}.tla", case.module()?))
            .arg(format!("{}.cfg", case.cfg))
            .args(["--cpu", "--json"]);
        let Flags {
            tlc_ints,
            slots,
            int_bits,
            set_cap,
            no_auto_widen,
            one_worker,
        } = case.flags;
        let threads = if way == Way::Table && !one_worker {
            "4"
        } else {
            "1"
        };
        cmd.args(["--threads", threads]);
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
        cmd.args(["--cpu-backend", engine_flag(engine)]);
        cmd.args(way_flags(way));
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
