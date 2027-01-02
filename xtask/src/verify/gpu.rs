//! `cargo xtask verify gpu`: the CUDA kernels of a built WarpSpec under compute-sanitizer's
//! memcheck, racecheck and synccheck, with both kernel compilers
//!
//! `specs/gpu/sanitizer.toml` names small models for each kernel family and the answer each
//! must give. A run passes only if the GPU gave that answer and the tool's own summary counts
//! nothing. A tool that never reported is a failure, not a clean run, so every pass also runs
//! kernels with a planted fault, which the tools must report, and a program without CUDA, on
//! which the tool must not count as clean. A tool that looks at nothing the kernels hold is
//! recorded as not applicable, which the kernels' machine code decides.
//!
//! It starts only inside a job of the GPU queue. An empty `CUDA_VISIBLE_DEVICES` hides no GPU
//! here, since compute-sanitizer starts its target without it. Each finished run is saved, so
//! a job that had to yield goes on where it stopped

mod fault;
mod sees;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, ExitStatus};
use std::sync::LazyLock;
use std::time::Duration;

use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};
use regex::Regex;
use serde::{Deserialize, Serialize};
use serde_json::Value;

pub use self::fault::Fault;
use self::sees::Toolkit;
use crate::util::{self, Waited, say};
use crate::verify::kept_answers::sha256;
use crate::verify::release_record::Sha256Digest;

/// What compute-sanitizer exits with after a finding (`--error-exitcode`), which the checker
/// never does
const FINDING_EXIT: i32 = 9;

/// The queue's request to run the job again later
const YIELD_EXIT: u8 = 75;

const CASES: &str = "specs/gpu/sanitizer.toml";

/// What a clean record does not show, as the record says itself
const NOT_COVERED: [&str; 1] = [
    "races on global memory, which no tool of compute-sanitizer looks at. Every table, queue and \
     counter of the search is there",
];

#[derive(Debug, clap::Args)]
pub struct GpuArgs {
    /// The WarpSpec to check, built before the job
    #[arg(long)]
    pub bin: PathBuf,
    /// Where each run's log and result go, and `gpu.json` once all have ended. A second run
    /// with the same binary goes on from there
    #[arg(long)]
    pub out: PathBuf,
    /// The folder with compute-sanitizer, ptxas and nvdisasm
    #[arg(long, default_value = "/usr/local/cuda/bin")]
    pub toolkit: PathBuf,
    /// The limit of one run
    #[arg(long, default_value_t = 180)]
    pub timeout_secs: u64,
}

/// Proof that this process runs in a job that holds the GPU
#[derive(Debug)]
pub struct GpuJob {
    /// The one GPU it holds, as `CUDA_VISIBLE_DEVICES` names it
    device: String,
}

impl GpuJob {
    pub fn from_env() -> Result<Self> {
        Self::of(|name| std::env::var(name).ok())
    }

    fn of(var: impl Fn(&str) -> Option<String>) -> Result<Self> {
        let set = |name: &str| var(name).filter(|value| !value.trim().is_empty());
        let (Some(_), Some(device)) = (set("HOMEBASED_JOB_ID"), set("CUDA_VISIBLE_DEVICES")) else {
            bail!(
                "this runs kernels on the GPU, so it starts only in a job of the GPU queue, \
                 which sets HOMEBASED_JOB_ID and CUDA_VISIBLE_DEVICES"
            );
        };
        ensure!(
            !device.contains(','),
            "the job holds several GPUs: {device}"
        );
        Ok(Self { device })
    }

    /// What nvidia-smi says of the GPU for `query`
    fn ask(&self, query: &str) -> Result<String> {
        printed(
            Command::new("nvidia-smi")
                .args(["--id", &self.device, "--format=csv,noheader"])
                .arg(format!("--query-gpu={query}")),
        )
    }

    /// Whether the queue wants the GPU back
    fn must_yield(&self) -> bool {
        std::env::var_os("HOMEBASED_YIELD_FILE").is_some_and(|file| Path::new(&file).exists())
    }
}

/// A tool of compute-sanitizer
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum Tool {
    /// Device memory accesses out of bounds or misaligned
    Memcheck,
    /// Races on a block's shared memory. It sees none on global memory
    Racecheck,
    /// Barriers and warp operations with a divergent or invalid mask
    Synccheck,
}

impl Tool {
    pub const ALL: [Self; 3] = [Self::Memcheck, Self::Racecheck, Self::Synccheck];

    fn name(self) -> &'static str {
        match self {
            Self::Memcheck => "memcheck",
            Self::Racecheck => "racecheck",
            Self::Synccheck => "synccheck",
        }
    }
}

/// What a tool's summary lines say
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Summary {
    /// Every summary counts no error, hazard or leak
    Clean,
    /// A summary that counts one, as printed
    Finding(String),
    /// No ERROR or RACECHECK summary, so the tool never got to report
    Missing,
}

static SUMMARY: LazyLock<Regex> = LazyLock::new(|| {
    Regex::new(r"(?m)^=+ (?:ERROR SUMMARY: (\d+) errors?|RACECHECK SUMMARY: (\d+) hazards? displayed \((\d+) errors?, (\d+) warnings?\)|LEAK SUMMARY: (\d+) bytes leaked.*)\s*$").expect("static regex")
});

impl Summary {
    /// Reads the tool's output: memcheck and synccheck end with an ERROR summary, racecheck
    /// with a RACECHECK one, and a leak check adds a LEAK one
    fn of(text: &str) -> Self {
        let mut seen = false;
        for found in SUMMARY.captures_iter(text) {
            let counts = found.iter().skip(1).flatten();
            if counts.into_iter().any(|n| n.as_str().parse() != Ok(0_u64)) {
                return Self::Finding(found[0].trim().to_owned());
            }
            // a leak summary alone is not the tool's last word
            seen |= found.get(5).is_none();
        }
        if seen { Self::Clean } else { Self::Missing }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize)]
#[serde(rename_all = "lowercase")]
enum Family {
    Search,
    Symmetry,
    Trace,
    Simulation,
    Liveness,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Compiler {
    Ptx,
    Nvrtc,
}

impl Compiler {
    const ALL: [Self; 2] = [Self::Ptx, Self::Nvrtc];

    /// The name `WARPSPEC_CUDA_BACKEND` takes
    fn name(self) -> &'static str {
        match self {
            Self::Ptx => "ptx",
            Self::Nvrtc => "nvrtc",
        }
    }
}

/// The answer a model must give
#[derive(Clone, Debug, PartialEq, Eq, Deserialize)]
struct Answer {
    exit: i32,
    property: Option<String>,
    /// Generated and distinct states, and the depth
    counts: Option<[u64; 3]>,
}

impl Answer {
    /// Fails unless `report` is this answer and the GPU gave it
    fn check(&self, report: &str) -> Result<()> {
        let report: Value = serde_json::from_str(report).wrap_err("no JSON report")?;
        ensure!(
            report["backend"] == "gpu",
            "the GPU did not answer: backend {}, {}",
            report["backend"],
            report["gpu_ineligible"]
        );
        let got = Self {
            exit: i32::try_from(report["exit_code"].as_i64().unwrap_or(-1))?,
            property: report["violation"]["property"].as_str().map(str::to_owned),
            counts: self.counts.map(|_| {
                ["generated", "distinct", "depth"]
                    .map(|count| report["stats"][count].as_u64().unwrap_or(u64::MAX))
            }),
        };
        ensure!(got == *self, "expected {self:?}, got {got:?}");
        Ok(())
    }
}

#[derive(Clone, Debug, Deserialize)]
struct Case {
    family: Family,
    spec: PathBuf,
    cfg: PathBuf,
    #[serde(default)]
    flags: Vec<String>,
    #[serde(flatten)]
    answer: Answer,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Cases {
    case: Vec<Case>,
}

impl Cases {
    fn load(root: &Path) -> Result<Vec<Case>> {
        let text = fs::read_to_string(root.join(CASES)).wrap_err(CASES)?;
        let Self { case } = toml::from_str(&text).wrap_err(CASES)?;
        for Case { spec, cfg, .. } in &case {
            for file in [spec, cfg] {
                ensure!(root.join(file).is_file(), "{CASES}: no {}", file.display());
            }
        }
        Ok(case)
    }
}

/// What a run must show
#[derive(Clone, Debug)]
enum Want {
    /// The model's answer, and nothing found
    Clean(Answer),
    /// A planted kernel without a fault, and nothing found
    Nothing,
    /// The planted fault
    Finding,
    /// That the tool never reported
    Missing,
}

/// One program under one tool
#[derive(Clone, Debug)]
struct Run {
    /// Unique, and a file name
    name: String,
    tool: Tool,
    program: PathBuf,
    args: Vec<String>,
    env: Vec<(&'static str, String)>,
    /// Where a model's kernels are once its memcheck run has ended
    cache: Option<PathBuf>,
    want: Want,
}

impl Run {
    /// Every run of a pass: the planted ones first, since a tool that misses its fault makes
    /// the rest worthless
    fn plan(root: &Path, opts: &GpuArgs, cases: &[Case], this: &Path) -> Vec<Self> {
        let mut runs = Vec::new();
        for fault in Fault::ALL {
            for &tool in fault.tools() {
                runs.push(Self {
                    name: format!("planted-{}-{}", fault.name(), tool.name()),
                    tool,
                    program: this.to_owned(),
                    args: ["verify", "gpu-fault", fault.name()]
                        .map(str::to_owned)
                        .into(),
                    env: vec![],
                    cache: None,
                    want: match fault {
                        Fault::None => Want::Nothing,
                        Fault::Bounds | Fault::Race | Fault::Barrier => Want::Finding,
                    },
                });
            }
        }
        for tool in Tool::ALL {
            runs.push(Self {
                name: format!("no-cuda-{}", tool.name()),
                tool,
                program: "/bin/true".into(),
                args: vec![],
                env: vec![],
                cache: None,
                want: Want::Missing,
            });
        }
        for (index, case) in cases.iter().enumerate() {
            let model = case.cfg.file_stem().unwrap_or_default().to_string_lossy();
            for compiler in Compiler::ALL {
                let family = format!("{:?}", case.family).to_lowercase();
                let by = compiler.name();
                let model = format!("{index:02}-{family}-{model}-{by}");
                let cache = opts.out.join("cache").join(&model);
                for tool in Tool::ALL {
                    let path = |file: &Path| root.join(file).display().to_string();
                    let mut args = vec!["check".to_owned(), path(&case.spec), path(&case.cfg)];
                    args.extend(["--gpu", "--json", "--cache-dir"].map(str::to_owned));
                    args.push(cache.display().to_string());
                    args.extend(case.flags.iter().cloned());
                    runs.push(Self {
                        name: format!("{model}-{}", tool.name()),
                        tool,
                        program: opts.bin.clone(),
                        args,
                        env: vec![("WARPSPEC_CUDA_BACKEND", by.to_owned())],
                        cache: Some(cache.clone()),
                        want: Want::Clean(case.answer.clone()),
                    });
                }
            }
        }
        runs
    }

    fn command(&self, _: &GpuJob, toolkit: &Toolkit<'_>, log: &Path) -> Command {
        let mut cmd = toolkit.tool("compute-sanitizer");
        for (key, _) in std::env::vars_os() {
            if key.as_encoded_bytes().starts_with(b"WARPSPEC_") {
                cmd.env_remove(key);
            }
        }
        cmd.args(["--tool", self.tool.name()])
            .args(["--error-exitcode", &FINDING_EXIT.to_string()])
            // a violation exits nonzero, which is the answer and no error
            .args(["--check-exit-code", "no"])
            .arg("--log-file")
            .arg(log)
            .arg(&self.program)
            .args(&self.args)
            .envs(self.env.iter().cloned());
        cmd
    }

    /// Runs the tool where it can look at anything, and keeps its output in `file`
    fn outcome(
        &self,
        job: &GpuJob,
        toolkit: &Toolkit<'_>,
        limit: Duration,
        file: impl Fn(&str) -> PathBuf,
    ) -> Result<Outcome> {
        let unrun = |verdict| Outcome {
            name: self.name.clone(),
            tool: self.tool,
            exit: None,
            summary: None,
            verdict,
        };
        // memcheck looks at every kernel, and its run is the one that fills the cache
        if let (Some(cache), Tool::Racecheck | Tool::Synccheck) = (&self.cache, self.tool) {
            match toolkit.cached(cache).map(|sees| sees.blind(self.tool)) {
                Ok(Some(why)) => return Ok(unrun(Verdict::NotApplicable(why.to_owned()))),
                Ok(None) => {}
                Err(e) => return Ok(unrun(Verdict::Failed(format!("{e:#}")))),
            }
        }
        let log = file("log");
        let (waited, stdout, stderr) =
            util::capture_parts(&mut self.command(job, toolkit, &log), Some(limit))?;
        fs::write(file("out"), format!("{stdout}{stderr}"))?;
        let summary = Summary::of(&fs::read_to_string(&log).unwrap_or_default());
        let (exit, judged) = match waited {
            Waited::Done(status) => {
                let exit = ExitStatus::code(&status);
                (exit, self.judge(exit, &stdout, &summary))
            }
            Waited::TimedOut => (None, Err(eyre!("no result in {} s", limit.as_secs()))),
        };
        let verdict = match (judged, &self.want) {
            (Err(e), _) => Verdict::Failed(format!("{e:#}")),
            (Ok(()), Want::Clean(_)) => Verdict::Clean,
            (Ok(()), Want::Nothing | Want::Finding | Want::Missing) => Verdict::ControlHeld,
        };
        Ok(Outcome {
            exit,
            summary: Some(summary),
            ..unrun(verdict)
        })
    }

    /// Why the run is not what it must be
    fn judge(&self, exit: Option<i32>, stdout: &str, summary: &Summary) -> Result<()> {
        match (&self.want, summary) {
            (Want::Clean(_) | Want::Nothing, Summary::Finding(line)) => bail!("{line}"),
            (Want::Clean(_) | Want::Nothing | Want::Finding, Summary::Missing) => {
                bail!("the tool printed no summary (exit {exit:?})")
            }
            (Want::Clean(_) | Want::Nothing, Summary::Clean) => {
                ensure!(exit != Some(FINDING_EXIT), "the tool exited with a finding");
            }
            (Want::Finding, Summary::Finding(_)) => {
                ensure!(
                    exit == Some(FINDING_EXIT),
                    "a finding must exit {FINDING_EXIT}, not {exit:?}"
                );
            }
            (Want::Finding, Summary::Clean) => bail!("the planted fault was not found"),
            (Want::Missing, Summary::Missing) => {}
            (Want::Missing, Summary::Clean | Summary::Finding(_)) => {
                bail!("the tool gave a summary for a program without CUDA")
            }
        }
        match &self.want {
            Want::Clean(answer) => answer.check(stdout),
            Want::Nothing => {
                ensure!(exit == Some(0), "the planted kernel did not run: {stdout}");
                Ok(())
            }
            Want::Finding | Want::Missing => Ok(()),
        }
    }
}

/// What a run showed
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", tag = "verdict", content = "reason")]
enum Verdict {
    /// The tool looked at the kernels and found nothing
    Clean,
    /// A control gave what it must
    ControlHeld,
    /// The tool looks at nothing these kernels hold, so it was not run
    NotApplicable(String),
    Failed(String),
}

/// A finished run, as its file keeps it
#[derive(Clone, Debug, Serialize, Deserialize)]
struct Outcome {
    name: String,
    tool: Tool,
    exit: Option<i32>,
    /// Absent where the tool was not run
    summary: Option<Summary>,
    #[serde(flatten)]
    verdict: Verdict,
}

impl Outcome {
    fn failed(&self) -> bool {
        match self.verdict {
            Verdict::Failed(_) => true,
            Verdict::Clean | Verdict::ControlHeld | Verdict::NotApplicable(_) => false,
        }
    }
}

/// What was checked, and with what
#[derive(Debug, PartialEq, Eq, Serialize, Deserialize)]
struct Subject {
    binary_sha256: Sha256Digest,
    version: String,
    sanitizer: String,
    device: String,
    /// The architecture kernels are built for, such as `sm_120`
    arch: String,
    cases_sha256: Sha256Digest,
}

/// What `gpu.json` holds, for the release record
#[derive(Serialize)]
struct Evidence<'a> {
    #[serde(flatten)]
    subject: &'a Subject,
    job_id: String,
    passed: bool,
    not_covered: [&'static str; 1],
    runs: Vec<Outcome>,
}

fn printed(cmd: &mut Command) -> Result<String> {
    let out = util::capture_now(cmd)?;
    ensure!(out.status.success(), "{cmd:?} failed: {}", out.both());
    Ok(out.stdout.trim().to_owned())
}

fn save(path: &Path, value: &impl Serialize) -> Result<()> {
    let part = path.with_extension("part");
    fs::write(&part, serde_json::to_vec_pretty(value)?)?;
    fs::rename(&part, path).wrap_err_with(|| path.display().to_string())
}

impl Subject {
    fn read(root: &Path, opts: &GpuArgs, toolkit: &Toolkit<'_>, job: &GpuJob) -> Result<Self> {
        let sanitizer = printed(toolkit.tool("compute-sanitizer").arg("--version"))?;
        let device = job.ask("name,driver_version")?;
        let arch = format!("sm_{}", job.ask("compute_cap")?.replace('.', ""));
        Ok(Self {
            binary_sha256: sha256(&fs::read(&opts.bin).wrap_err("--bin")?),
            version: printed(Command::new(&opts.bin).arg("--version"))?,
            sanitizer: (sanitizer.lines().last())
                .ok_or_else(|| eyre!("compute-sanitizer printed no version"))?
                .to_owned(),
            device,
            arch,
            cases_sha256: sha256(&fs::read(root.join(CASES))?),
        })
    }

    /// Fails where `out` holds the runs of anything else
    fn claim(&self, out: &Path) -> Result<()> {
        fs::create_dir_all(out.join("runs"))?;
        let path = out.join("subject.json");
        if path.exists() {
            let saved: Self = serde_json::from_slice(&fs::read(&path)?)?;
            ensure!(
                saved == *self,
                "{} holds runs of {saved:?}, not {self:?}",
                out.display()
            );
        }
        save(&path, self)
    }
}

/// Runs what is not saved yet, or stops early where the queue wants the GPU back
pub fn run(root: &Path, mut opts: GpuArgs) -> Result<ExitCode> {
    let job = GpuJob::from_env()?;
    fs::create_dir_all(&opts.out)?;
    opts.out = opts.out.canonicalize()?;
    opts.bin = opts.bin.canonicalize().wrap_err("--bin")?;
    let cases = Cases::load(root)?;
    let toolkit = Toolkit {
        bin: &opts.toolkit,
        scratch: opts.out.join("kernels"),
    };
    let subject = Subject::read(root, &opts, &toolkit, &job)?;
    subject.claim(&opts.out)?;
    toolkit.check_planted(&subject.arch)?;
    let limit = Duration::from_secs(opts.timeout_secs);
    let this = std::env::current_exe()?;
    let mut runs = Vec::new();
    for run in Run::plan(root, &opts, &cases, &this) {
        let file = |ending: &str| opts.out.join("runs").join(format!("{}.{ending}", run.name));
        if let Ok(saved) = fs::read(file("json")) {
            runs.push(serde_json::from_slice::<Outcome>(&saved)?);
            continue;
        }
        if job.must_yield() {
            say("the queue wants the GPU back; the next attempt goes on from here");
            return Ok(ExitCode::from(YIELD_EXIT));
        }
        let outcome = run.outcome(&job, &toolkit, limit, file)?;
        say(&match &outcome.verdict {
            Verdict::Clean | Verdict::ControlHeld => format!("PASS {}", run.name),
            Verdict::NotApplicable(why) => format!("N/A  {}: {why}", run.name),
            Verdict::Failed(why) => format!("FAIL {}: {why}", run.name),
        });
        save(&file("json"), &outcome)?;
        runs.push(outcome);
    }
    let failed = runs.iter().filter(|run| run.failed()).count();
    let blind = (runs.iter())
        .filter(|run| matches!(run.verdict, Verdict::NotApplicable(_)))
        .count();
    let all = runs.len();
    say(&format!(
        "{all} runs, {failed} failed, {blind} not applicable"
    ));
    save(
        &opts.out.join("gpu.json"),
        &Evidence {
            subject: &subject,
            job_id: std::env::var("HOMEBASED_JOB_ID").unwrap_or_default(),
            passed: failed == 0,
            not_covered: NOT_COVERED,
            runs,
        },
    )?;
    Ok(if failed == 0 {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    })
}

#[cfg(test)]
mod tests;
