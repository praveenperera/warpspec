//! CPU benchmarks: the `warpspec check` command against a pinned release, engine
//! microbenchmarks of the hand-compiled checkers in warpspec-host, and tla-mc

pub mod cli;
pub mod host;
pub mod tlamc;

use std::fs::{self, File};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::str::FromStr;

use clap::{Args, Subcommand, ValueEnum};
use color_eyre::eyre::{Result, WrapErr, eyre};

use crate::bench::host::{RepoRoot, StdoutSink, Tag};
use crate::bench::tlamc::{Mode, TlamcArgs, TlamcRun};

#[derive(Debug, Subcommand)]
pub enum BenchCommand {
    /// Time `warpspec check` against a pinned release on the cases in specs/bench/cases.toml
    Cli(cli::CliBenchArgs),
    /// List the regression models that ran on the JIT in a pinned release and no longer do
    JitCoverage(cli::JitCoverageArgs),
    /// Engine microbenchmark: run a hand-compiled model, not the CLI, and keep its JSON in
    /// results/cpu/<tag>.json
    Cpu(CpuArgs),
    /// Engine microbenchmark: the hand-compiled LamportMutex arms, not the CLI, one after
    /// another with both successor variants, then tla-mc
    LmCpuSuite(HostBinArgs),
    /// Build tla-mc once, then time one compiled run into results/tlamc/<tag>.log
    Tlamc(TlamcArgs),
}

/// Dispatches one `bench` subcommand
pub fn run(root: &RepoRoot, command: BenchCommand) -> Result<()> {
    match command {
        BenchCommand::Cli(args) => cli::run(root, args),
        BenchCommand::JitCoverage(args) => cli::jit_coverage(root, args),
        BenchCommand::Cpu(args) => {
            let bin = args.host.resolve()?;
            let check = host::flag_or_env(args.cmd, "CPU_CMD")?.unwrap_or(HostCheck::Ewd998);
            cpu(root, &bin, check, &args.tag, &args.args)
        }
        BenchCommand::LmCpuSuite(args) => lm_cpu_suite(root, &args.resolve()?),
        BenchCommand::Tlamc(args) => tlamc::command(root, &args),
    }
}

/// The release host binary built under ~/.cache/tla-gpu/target-host
const DEFAULT_HOST: &str = ".cache/tla-gpu/target-host/release/warpspec-host";

#[derive(Debug, Args)]
pub struct HostBinArgs {
    /// warpspec-host binary [default: ~/.cache/tla-gpu/target-host/release/warpspec-host]
    #[arg(long)]
    host_bin: Option<PathBuf>,
}

impl HostBinArgs {
    fn resolve(&self) -> Result<PathBuf> {
        match &self.host_bin {
            Some(bin) => Ok(bin.clone()),
            None => Ok(host::home()?.join(DEFAULT_HOST)),
        }
    }
}

/// The hand-compiled models of warpspec-host. They time the search engine alone: no spec is
/// parsed, generated or compiled, so they say nothing about `warpspec check`
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum HostCheck {
    /// Hand-compiled EWD998
    #[value(name = "cpu-bfs")]
    Ewd998,
    /// Hand-compiled LamportMutex
    #[value(name = "lm-cpu-bfs")]
    LamportMutex,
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

/// Runs `bin check args`, copying its stdout to `json` and the console, as `| tee` did
fn tee_stdout(bin: &Path, check: HostCheck, args: &[String], json: &Path) -> Result<()> {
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
    let mut buf = [0u8; 8192];
    loop {
        let n = pipe.read(&mut buf)?;
        if n == 0 {
            break;
        }

        file.write_all(&buf[..n])?;
        let mut stdout = io::stdout().lock();
        stdout.write_all(&buf[..n])?;
        stdout.flush()?;
    }

    let status = child.wait()?;
    host::check_status(check.as_arg(), status)
}

/// Runs the hand-compiled CPU checker and keeps its JSON, as scripts/cpu_bench.sh did
fn cpu(root: &RepoRoot, bin: &Path, check: HostCheck, tag: &Tag, args: &[String]) -> Result<()> {
    let out = root.join("results/cpu");
    fs::create_dir_all(&out)?;
    host::print_uptime()?;
    tee_stdout(bin, check, args, &out.join(format!("{tag}.json")))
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

#[cfg(test)]
mod tests {
    use super::*;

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
}
