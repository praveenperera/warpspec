//! CPU benchmark arms: the hand-compiled and generated CPU checkers in warpspec-host, and
//! tla-mc, each recorded under results/

pub mod host;
pub mod tlamc;

use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;
use std::time::Duration;

use clap::{Args, Subcommand, ValueEnum};
use color_eyre::eyre::{Result, WrapErr, bail, eyre};
use serde::Deserialize;

use crate::bench::host::{IdleGate, LoadAvg, RepoRoot, StdoutSink, Tag};
use crate::bench::tlamc::{Mode, TlamcArgs, TlamcRun};

#[derive(Debug, Subcommand)]
pub enum BenchCommand {
    /// Run the hand-compiled CPU checker and keep its JSON in results/cpu/<tag>.json
    Cpu(CpuArgs),
    /// Compiler-gate CPU arms on 24 threads: hand-compiled against generated models, ABBA
    GenCpuSuite(HostBinArgs),
    /// LamportMutex CPU arms one after another: both successor variants and tla-mc
    LmCpuSuite(HostBinArgs),
    /// Size test CPU arm: the generated checker on the compact set in a 20 GiB scope
    SizeCpuArm(SizeArgs),
    /// Build tla-mc once, then time one compiled run into results/tlamc/<tag>.log
    Tlamc(TlamcArgs),
}

/// Dispatches one `bench` subcommand
pub fn run(root: &RepoRoot, command: BenchCommand) -> Result<()> {
    match command {
        BenchCommand::Cpu(args) => {
            let bin = args.host.resolve(DEFAULT_HOST)?;
            let check = host::flag_or_env(args.cmd, "CPU_CMD")?.unwrap_or(HostCheck::Ewd998);
            cpu(root, &bin, check, &args.tag, &args.args)
        }
        BenchCommand::GenCpuSuite(args) => gen_cpu_suite(root, &args.resolve(DEFAULT_HOST)?),
        BenchCommand::LmCpuSuite(args) => lm_cpu_suite(root, &args.resolve(DEFAULT_HOST)?),
        BenchCommand::SizeCpuArm(args) => size_cpu_arm(root, &args),
        BenchCommand::Tlamc(args) => tlamc::command(root, &args),
    }
}

/// The release host binary built under ~/.cache/tla-gpu/target-host
const DEFAULT_HOST: &str = ".cache/tla-gpu/target-host/release/warpspec-host";
/// The compact-set host binary built under ~/.cache/tla-gpu/target-compact
pub(crate) const COMPACT_HOST: &str = ".cache/tla-gpu/target-compact/release/warpspec-host";

#[derive(Debug, Args)]
pub struct HostBinArgs {
    /// warpspec-host binary [default: ~/.cache/tla-gpu/target-host/release/warpspec-host]
    #[arg(long)]
    host_bin: Option<PathBuf>,
}

impl HostBinArgs {
    fn resolve(&self, default_below_home: &str) -> Result<PathBuf> {
        match &self.host_bin {
            Some(bin) => Ok(bin.clone()),
            None => Ok(host::home()?.join(default_below_home)),
        }
    }
}

/// The CPU checker subcommands of warpspec-host a benchmark runs
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum HostCheck {
    /// Hand-compiled EWD998
    #[value(name = "cpu-bfs")]
    Ewd998,
    /// Hand-compiled LamportMutex
    #[value(name = "lm-cpu-bfs")]
    LamportMutex,
    /// A model warpspec-gen wrote
    #[value(name = "gen-cpu-bfs")]
    Generated,
}

impl FromStr for HostCheck {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        <Self as ValueEnum>::from_str(s, false)
    }
}

impl HostCheck {
    fn as_arg(self) -> &'static str {
        match self {
            Self::Ewd998 => "cpu-bfs",
            Self::LamportMutex => "lm-cpu-bfs",
            Self::Generated => "gen-cpu-bfs",
        }
    }
}

#[derive(Debug, Args)]
pub struct CpuArgs {
    #[command(flatten)]
    host: HostBinArgs,
    /// Checker subcommand [env: CPU_CMD] [default: cpu-bfs]
    #[arg(long, value_enum)]
    cmd: Option<HostCheck>,
    /// Run name: the JSON goes to results/cpu/<tag>.json
    tag: Tag,
    /// Arguments for the checker, such as --n 4 --threads 24
    #[arg(trailing_var_arg = true, allow_hyphen_values = true)]
    args: Vec<String>,
}

/// The summary JSON every warpspec-host checker prints, down to the fields reports read
#[derive(Debug, Deserialize)]
pub struct HostReport {
    pub seconds: f64,
    pub distinct: u64,
    pub generated_all: u64,
    pub depth: u64,
    #[serde(default)]
    pub extra: Option<HostExtra>,
}

#[derive(Debug, Deserialize)]
pub struct HostExtra {
    pub compact: Option<CompactExtra>,
}

#[derive(Debug, Deserialize)]
pub struct CompactExtra {
    pub bytes_per_state: f64,
}

/// Runs `bin check args`, copying its stdout to `json` (and to the console when `echo`), as
/// `| tee` did; returns the captured stdout
fn tee_stdout(
    bin: &Path,
    check: HostCheck,
    args: &[String],
    json: &Path,
    echo: bool,
) -> Result<Vec<u8>> {
    // the log opens first, so a bad path fails before the checker starts
    let mut file =
        File::create(json).wrap_err_with(|| format!("could not create {}", json.display()))?;
    let mut child = Command::new(bin)
        .arg(check.as_arg())
        .args(args)
        .stdout(Stdio::piped())
        .spawn()
        .wrap_err_with(|| format!("could not start {}", bin.display()))?;
    let mut pipe = child.stdout.take().ok_or_else(|| eyre!("no stdout pipe"))?;
    let mut captured = Vec::new();
    let mut buf = [0u8; 8192];
    loop {
        let n = pipe.read(&mut buf)?;
        if n == 0 {
            break;
        }

        file.write_all(&buf[..n])?;
        if echo {
            let mut stdout = io::stdout().lock();
            stdout.write_all(&buf[..n])?;
            stdout.flush()?;
        }

        captured.extend_from_slice(&buf[..n]);
    }

    let status = child.wait()?;
    host::check_status(check.as_arg(), status)?;
    Ok(captured)
}

/// Runs the hand-compiled CPU checker and keeps its JSON, as scripts/cpu_bench.sh did
fn cpu(root: &RepoRoot, bin: &Path, check: HostCheck, tag: &Tag, args: &[String]) -> Result<()> {
    let out = root.join("results/cpu");
    fs::create_dir_all(&out)?;
    host::print_uptime()?;
    tee_stdout(bin, check, args, &out.join(format!("{tag}.json")), true)?;
    Ok(())
}

/// One arm of the compiler-gate suite
struct SuiteArm {
    tag: String,
    check: HostCheck,
    args: Vec<String>,
}

impl SuiteArm {
    fn new(tag: String, check: HostCheck, args: &[&str]) -> Self {
        Self {
            tag,
            check,
            args: args.iter().map(|&a| a.to_owned()).collect(),
        }
    }
}

/// The compiler-gate arms in run order: EWD998 N4, LamportMutex N4 c5 and the PaxosCommit
/// models, two rounds each in ABBA order
fn gen_suite_arms() -> Vec<SuiteArm> {
    use HostCheck::{Ewd998, Generated, LamportMutex};
    let ewd_slots = (1u64 << 29).to_string();
    let lm_slots = (1u64 << 30).to_string();
    let pc_a4_slots = (1u64 << 27).to_string();
    let (ewd, lm, a4) = (ewd_slots.as_str(), lm_slots.as_str(), pc_a4_slots.as_str());
    let mut arms = Vec::new();
    for r in 1..=2 {
        arms.extend([
            SuiteArm::new(
                format!("ewd-hand-r{r}-a"),
                Ewd998,
                &["--n", "4", "--slots", ewd],
            ),
            SuiteArm::new(
                format!("ewd-gen-r{r}-a"),
                Generated,
                &["--model", "ewd998_n4", "--slots", ewd],
            ),
            SuiteArm::new(
                format!("ewd-geninline-r{r}"),
                Generated,
                &["--model", "ewd998_n4", "--slots", ewd, "--inline"],
            ),
            SuiteArm::new(
                format!("ewd-gen-r{r}-b"),
                Generated,
                &["--model", "ewd998_n4", "--slots", ewd],
            ),
            SuiteArm::new(
                format!("ewd-hand-r{r}-b"),
                Ewd998,
                &["--n", "4", "--slots", ewd],
            ),
        ]);
    }

    for r in 1..=2 {
        let hand = ["--n", "4", "--max-clock", "5", "--slots", lm];
        let hand_inline = ["--n", "4", "--max-clock", "5", "--slots", lm, "--inline"];
        arms.extend([
            SuiteArm::new(format!("lm-hand-r{r}-a"), LamportMutex, &hand),
            SuiteArm::new(
                format!("lm-gen-r{r}-a"),
                Generated,
                &["--model", "lm_n4c5", "--slots", lm],
            ),
            SuiteArm::new(format!("lm-handinline-r{r}"), LamportMutex, &hand_inline),
            SuiteArm::new(
                format!("lm-geninline-r{r}"),
                Generated,
                &["--model", "lm_n4c5", "--slots", lm, "--inline"],
            ),
            SuiteArm::new(
                format!("lm-gen-r{r}-b"),
                Generated,
                &["--model", "lm_n4c5", "--slots", lm],
            ),
            SuiteArm::new(format!("lm-hand-r{r}-b"), LamportMutex, &hand),
        ]);
    }

    for r in 1..=2 {
        arms.extend([
            SuiteArm::new(
                format!("pc_a4-r{r}"),
                Generated,
                &["--model", "pc_a4", "--slots", a4],
            ),
            SuiteArm::new(
                format!("pc_a4-inline-r{r}"),
                Generated,
                &["--model", "pc_a4", "--slots", a4, "--inline"],
            ),
            SuiteArm::new(
                format!("pc_r3-r{r}"),
                Generated,
                &["--model", "pc_r3", "--slots", "1800000000"],
            ),
            SuiteArm::new(
                format!("pc_r3-inline-r{r}"),
                Generated,
                &["--model", "pc_r3", "--slots", "1800000000", "--inline"],
            ),
        ]);
    }

    arms
}

/// Runs the compiler-gate arms on 24 threads after waiting (up to 2 h) for an idle box,
/// printing `load <1-min load> <tag> <seconds> <distinct> <generated> <depth>` per arm, as
/// scripts/gen_cpu_suite.sh did; a failed arm is reported and the suite goes on
fn gen_cpu_suite(root: &RepoRoot, bin: &Path) -> Result<()> {
    let out = root.join("results/cpu");
    fs::create_dir_all(&out)?;
    // timing needs an idle box: wait up to 2 h for the 1-minute load to drop below 2
    IdleGate::LOAD_UNDER_2.wait_bounded(720, Duration::from_secs(10))?;

    let mut failed = Vec::new();
    for arm in gen_suite_arms() {
        let load = LoadAvg::read()?;
        let mut args = arm.args.clone();
        args.extend(["--threads".to_owned(), "24".to_owned()]);
        let json = out.join(format!("gen-{}.json", arm.tag));
        let summary = tee_stdout(bin, arm.check, &args, &json, false).and_then(|stdout| {
            let report: HostReport =
                serde_json::from_slice(&stdout).wrap_err("could not read the checker's JSON")?;
            Ok(format!(
                "{} {} {} {}",
                host::py_round(report.seconds, 3),
                report.distinct,
                report.generated_all,
                report.depth
            ))
        });
        match summary {
            Ok(summary) => println!("load {} {} {summary}", load.one_text(), arm.tag),
            Err(report) => {
                println!("load {} {} ", load.one_text(), arm.tag);
                eprintln!("{}: {report:?}", arm.tag);
                failed.push(arm.tag);
            }
        }
    }

    if !failed.is_empty() {
        bail!("{} arms failed: {}", failed.len(), failed.join(", "));
    }

    Ok(())
}

/// One step of the LamportMutex suite
enum LmStep {
    Cpu {
        tag: String,
        args: Vec<String>,
    },
    Tlamc {
        cfg: &'static str,
        tag: &'static str,
    },
}

fn lm_suite_steps() -> Vec<LmStep> {
    let cpu = |tag: String, args: &[&str]| LmStep::Cpu {
        tag,
        args: args.iter().map(|&a| a.to_owned()).collect(),
    };
    let mut steps = Vec::new();
    for variant in ["inline", "mask"] {
        for r in 1..=2 {
            let mut args = vec![
                "--n",
                "4",
                "--max-clock",
                "5",
                "--threads",
                "24",
                "--slots",
                "1073741824",
            ];
            if variant == "inline" {
                args.push("--inline");
            }

            steps.push(cpu(format!("lm-n4-c5-t24-{variant}-run{r}"), &args));
        }
    }

    steps.extend([
        cpu(
            "lm-n4-c4-t24-inline".to_owned(),
            &[
                "--n",
                "4",
                "--max-clock",
                "4",
                "--threads",
                "24",
                "--inline",
            ],
        ),
        cpu(
            "lm-n4-c4-t1-inline".to_owned(),
            &["--n", "4", "--max-clock", "4", "--threads", "1", "--inline"],
        ),
        LmStep::Tlamc {
            cfg: "MC_n4_c4.cfg",
            tag: "lm-n4-c4-w24",
        },
        LmStep::Tlamc {
            cfg: "MC_n4_c5.cfg",
            tag: "lm-n4-c5-w24",
        },
        cpu(
            "lm-n4-c5-t1-inline".to_owned(),
            &[
                "--n",
                "4",
                "--max-clock",
                "5",
                "--threads",
                "1",
                "--slots",
                "1073741824",
                "--inline",
            ],
        ),
    ]);
    steps
}

/// The LamportMutex CPU arms, one after another so they don't share cores, as
/// scripts/lm_cpu_suite.sh did; stops at the first failure
fn lm_cpu_suite(root: &RepoRoot, bin: &Path) -> Result<()> {
    let parse_tag = |tag: &str| tag.parse::<Tag>().map_err(|e| eyre!(e));
    for step in lm_suite_steps() {
        match step {
            LmStep::Cpu { tag, args } => {
                cpu(root, bin, HostCheck::LamportMutex, &parse_tag(&tag)?, &args)?;
            }
            LmStep::Tlamc { cfg, tag } => {
                let run = TlamcRun {
                    workers: "24".parse().map_err(|e: String| eyre!(e))?,
                    spec: "specs/lamport_mutex/MCLamportMutex.tla".into(),
                    cfg: cfg.to_owned(),
                    tag: parse_tag(tag)?,
                };
                tlamc::run(root, &run, &Mode::from_env(), &mut StdoutSink)?;
            }
        }
    }

    Ok(())
}

#[derive(Debug, Args)]
pub struct SizeArgs {
    /// warpspec-host binary built with the compact set [env: HOST_BIN]
    /// [default: ~/.cache/tla-gpu/target-compact/release/warpspec-host]
    #[arg(long)]
    host_bin: Option<PathBuf>,
    /// Run name: results go to results/cpu/<tag>/
    tag: Tag,
    /// Generated model, such as pc_r3
    model: String,
    /// Compact-set buckets
    buckets: u64,
    /// Level slots
    slots: u64,
    /// Rounds to run
    #[arg(default_value_t = 2)]
    rounds: u32,
    /// Checker threads
    #[arg(default_value_t = 24)]
    threads: u32,
}

/// Runs inside the memory-capped scope: the checker, then the scope cgroup's own peak, which
/// covers every allocation of the run
const SCOPED_RUN: &str = r#"
    "$0" gen-cpu-bfs --model "$1" --compact "$2" --slots "$3" --threads "$4" > "$5.json" 2> "$5.err"; s=$?
    cat "/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)/memory.peak" > "$5.peak"
    exit $s"#;

/// The interim size test's CPU arm, as scripts/size_cpu_arm.sh did: per round, wait for an
/// idle box (load under 2, 25 GB available), run the generated checker on the compact set in
/// a systemd scope capped at 20 GiB, and print its counts, speed, density and peak memory
fn size_cpu_arm(root: &RepoRoot, args: &SizeArgs) -> Result<()> {
    let bin = match host::flag_or_env(args.host_bin.clone(), "HOST_BIN")? {
        Some(bin) => bin,
        None => host::home()?.join(COMPACT_HOST),
    };
    let out = root.join(format!("results/cpu/{}", args.tag));
    fs::create_dir_all(&out)?;
    let gate = IdleGate {
        max_load: 2.0,
        min_available_gib: Some(25),
    };

    for r in 1..=args.rounds {
        gate.wait(Duration::from_secs(60))?;
        println!(
            "round {r} start {} loadavg {} available {} GB",
            host::chicago_date("%F %H:%M %Z")?,
            LoadAvg::read()?.three_text(),
            host::mem_available_gib()?
        );
        let stem = out.join(format!("{}-r{r}", args.model));
        let with_ext = |ext: &str| {
            let mut path = stem.clone().into_os_string();
            path.push(ext);
            PathBuf::from(path)
        };
        let status = Command::new("systemd-run")
            .args([
                "--user",
                "--scope",
                "-p",
                "MemoryMax=20G",
                "-q",
                "bash",
                "-c",
                SCOPED_RUN,
            ])
            .arg(&bin)
            .arg(&args.model)
            .arg(args.buckets.to_string())
            .arg(args.slots.to_string())
            .arg(args.threads.to_string())
            .arg(&stem)
            .status()
            .wrap_err("could not run systemd-run")?;
        if !status.success() {
            println!("round {r} failed:");
            let err = fs::read(with_ext(".err")).unwrap_or_default();
            let err = String::from_utf8_lossy(&err);
            let lines: Vec<&str> = err.lines().collect();
            for line in &lines[lines.len().saturating_sub(3)..] {
                println!("{line}");
            }

            bail!("round {r} failed: {status}");
        }

        let json = fs::read(with_ext(".json"))?;
        let report: HostReport =
            serde_json::from_slice(&json).wrap_err("could not read the checker's JSON")?;
        let bytes_per_state = report
            .extra
            .as_ref()
            .and_then(|extra| extra.compact.as_ref())
            .ok_or_else(|| eyre!("the checker's JSON has no extra.compact"))?
            .bytes_per_state;
        let peak: u64 = fs::read_to_string(with_ext(".peak"))?
            .trim()
            .parse()
            .wrap_err("bad memory.peak")?;
        println!(
            "{}",
            size_line(&args.model, r, &report, bytes_per_state, peak)
        );
        println!("round {r} end loadavg {}", LoadAvg::read()?.three_text());
    }

    Ok(())
}

/// `<model> r<round> <distinct> <generated> <depth> <s> s <M/s> M states/s <B> B/state <GiB>
/// GiB peak`
fn size_line(
    model: &str,
    round: u32,
    report: &HostReport,
    bytes_per_state: f64,
    peak: u64,
) -> String {
    let peak_gib = peak as f64 / f64::from(1u32 << 30);
    format!(
        "{model} r{round} {} {} {} {} s {} M states/s {} B/state {} GiB peak",
        report.distinct,
        report.generated_all,
        report.depth,
        host::py_round(report.seconds, 2),
        host::py_round(report.distinct as f64 / report.seconds / 1e6, 1),
        host::py_round(bytes_per_state, 2),
        host::py_round(peak_gib, 2)
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn gen_suite_order_and_args_match_the_script() {
        let arms = gen_suite_arms();
        assert_eq!(arms.len(), 10 + 12 + 8);
        assert_eq!(arms[0].tag, "ewd-hand-r1-a");
        assert_eq!(arms[0].args, ["--n", "4", "--slots", "536870912"]);
        assert_eq!(
            arms[2].args,
            ["--model", "ewd998_n4", "--slots", "536870912", "--inline"]
        );
        assert_eq!(arms[12].tag, "lm-handinline-r1");
        assert_eq!(arms[12].check, HostCheck::LamportMutex);
        assert_eq!(
            arms[12].args,
            [
                "--n",
                "4",
                "--max-clock",
                "5",
                "--slots",
                "1073741824",
                "--inline"
            ]
        );
        assert_eq!(arms[29].tag, "pc_r3-inline-r2");
        assert_eq!(
            arms[29].args,
            ["--model", "pc_r3", "--slots", "1800000000", "--inline"]
        );
    }

    #[test]
    fn lm_suite_order_matches_the_script() {
        let tags: Vec<String> = lm_suite_steps()
            .into_iter()
            .map(|step| match step {
                LmStep::Cpu { tag, .. } => tag,
                LmStep::Tlamc { tag, .. } => format!("tlamc:{tag}"),
            })
            .collect();
        assert_eq!(
            tags,
            [
                "lm-n4-c5-t24-inline-run1",
                "lm-n4-c5-t24-inline-run2",
                "lm-n4-c5-t24-mask-run1",
                "lm-n4-c5-t24-mask-run2",
                "lm-n4-c4-t24-inline",
                "lm-n4-c4-t1-inline",
                "tlamc:lm-n4-c4-w24",
                "tlamc:lm-n4-c5-w24",
                "lm-n4-c5-t1-inline",
            ]
        );
    }

    #[test]
    fn size_line_matches_the_python_print() {
        let report = HostReport {
            seconds: 12.0,
            distinct: 24_000_000,
            generated_all: 90_000_000,
            depth: 31,
            extra: None,
        };
        assert_eq!(
            size_line("pc_r3", 1, &report, 6.123, 3 << 30),
            "pc_r3 r1 24000000 90000000 31 12.0 s 2.0 M states/s 6.12 B/state 3.0 GiB peak"
        );
    }
}
