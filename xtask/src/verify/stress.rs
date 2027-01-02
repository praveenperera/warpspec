//! `cargo xtask verify stress`: the chaos-sizing and metamorphic suites at full depth. The
//! same test files run in `cargo test` on a small matrix; here they get every spill budget
//! on the larger models, EWD998 and LamportMutex through the `warpspec check` modes, a thread
//! list and repeats, through the variables the tests read:
//!
//! - `WARPSPEC_STRESS_DEEP=1`: the larger models and every sizing
//! - `WARPSPEC_STRESS_REPS=N`: each run N times, so a race that loses one run in a few shows
//! - `WARPSPEC_STRESS_THREADS=1,4,24`: the thread counts each run takes

use std::fmt;
use std::num::NonZeroUsize;
use std::path::Path;
use std::process::Command;
use std::str::FromStr;

use color_eyre::eyre::{Context, Result, bail, eyre};

use crate::util::{self, say};
use crate::verify::release_record::SuiteEngines;

/// A comma-separated list of thread counts, each at least 1
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThreadList(Vec<NonZeroUsize>);

impl FromStr for ThreadList {
    type Err = color_eyre::Report;

    fn from_str(s: &str) -> Result<Self> {
        let list = s
            .split(',')
            .map(str::trim)
            .filter(|t| !t.is_empty())
            .map(|t| {
                t.parse::<NonZeroUsize>()
                    .map_err(|e| eyre!("thread count {t:?}: {e}"))
            })
            .collect::<Result<Vec<_>>>()?;
        if list.is_empty() {
            bail!("name at least one thread count, such as 1,4,24");
        }

        Ok(Self(list))
    }
}

impl fmt::Display for ThreadList {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let names: Vec<String> = self.0.iter().map(|n| n.to_string()).collect();
        f.write_str(&names.join(","))
    }
}

impl ThreadList {
    /// 1, 4 and every core (at least 8), so one run is serial, one contends lightly and one
    /// oversubscribes a small machine
    pub fn spread() -> Self {
        let cpus = std::thread::available_parallelism().map_or(8, NonZeroUsize::get);
        let mut list = vec![1, 4, cpus.max(8)];
        list.dedup();
        Self(
            list.into_iter()
                .map(|n| NonZeroUsize::new(n).expect("nonzero"))
                .collect(),
        )
    }
}

/// One `cargo xtask verify stress` run
#[derive(Clone, Debug)]
pub struct StressOpts {
    /// Repeats of every run
    pub reps: NonZeroUsize,
    /// The thread counts each run takes
    pub threads: ThreadList,
}

/// A labelled cargo command the stress run executes
pub struct Step {
    /// What the step checks, for the summary
    pub label: &'static str,
    /// The cargo command, with the stress variables set
    pub cmd: Command,
}

/// The cargo test runs `stress` makes, in order: the host's chaos and spill suites, then
/// the CLI's metamorphic suite
pub fn plan(root: &Path, opts: &StressOpts) -> Vec<Step> {
    let env = |cmd: &mut Command| {
        cmd.current_dir(root)
            .env("WARPSPEC_STRESS_DEEP", "1")
            .env("WARPSPEC_STRESS_REPS", opts.reps.to_string())
            .env("WARPSPEC_STRESS_THREADS", opts.threads.to_string());
    };
    let mut host = util::cargo();
    host.args(["test", "--release", "--manifest-path"])
        .arg(root.join("crates/host/Cargo.toml"))
        .args(["--test", "chaos", "--test", "spill"]);
    env(&mut host);
    let mut cli = util::cargo();
    cli.args(["test", "--release", "--manifest-path"])
        .arg(root.join("Cargo.toml"))
        .args(["-p", "warpspec", "--test", "metamorphic"]);
    env(&mut cli);
    SuiteEngines::EVERY.require(&mut cli);
    vec![
        Step {
            label: "host chaos sizing and forced spill",
            cmd: host,
        },
        Step {
            label: "warpspec check metamorphic modes",
            cmd: cli,
        },
    ]
}

/// Runs every step of `plan`, each to its end even when one fails; whether all passed
pub fn stress(root: &Path, opts: &StressOpts) -> Result<bool> {
    say(&format!(
        "stress: threads {}, {} rep(s) per run",
        opts.threads, opts.reps
    ));
    run_steps("stress", plan(root, opts))
}

/// Runs `steps` with the terminal's stdio and prints a PASS or FAIL line for each; whether
/// all passed
pub fn run_steps(what: &str, steps: Vec<Step>) -> Result<bool> {
    let mut failed = Vec::new();
    for Step { label, mut cmd } in steps {
        say(&format!("{what}: {label}"));
        let status = cmd.status().wrap_err_with(|| format!("starting {cmd:?}"))?;
        if status.success() {
            say(&format!("PASS {label}"));
        } else {
            say(&format!("FAIL {label}: {status}"));
            failed.push(label);
        }
    }

    if failed.is_empty() {
        say(&format!("{what}: every step passed"));
    } else {
        say(&format!(
            "{what}: {} step(s) failed: {}",
            failed.len(),
            failed.join("; ")
        ));
    }

    Ok(failed.is_empty())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(cmd: &Command) -> Vec<String> {
        cmd.get_args()
            .map(|a| a.to_string_lossy().into_owned())
            .collect()
    }

    fn env(cmd: &Command, key: &str) -> Option<String> {
        cmd.get_envs()
            .find(|(k, _)| *k == key)
            .and_then(|(_, v)| v.map(|v| v.to_string_lossy().into_owned()))
    }

    #[test]
    fn thread_lists_parse_and_refuse_zero() {
        let t: ThreadList = "1, 4,24".parse().unwrap();
        assert_eq!(t.to_string(), "1,4,24");
        assert!("1,0".parse::<ThreadList>().is_err());
        assert!("".parse::<ThreadList>().is_err());
        assert!("four".parse::<ThreadList>().is_err());
    }

    #[test]
    fn the_plan_runs_both_suites_deep() {
        let opts = StressOpts {
            reps: NonZeroUsize::new(3).unwrap(),
            threads: "1,4,24".parse().unwrap(),
        };
        let steps = plan(Path::new("/repo"), &opts);
        assert_eq!(steps.len(), 2);
        assert_eq!(
            args(&steps[0].cmd),
            [
                "test",
                "--release",
                "--manifest-path",
                "/repo/crates/host/Cargo.toml",
                "--test",
                "chaos",
                "--test",
                "spill"
            ]
        );
        assert_eq!(
            args(&steps[1].cmd),
            [
                "test",
                "--release",
                "--manifest-path",
                "/repo/Cargo.toml",
                "-p",
                "warpspec",
                "--test",
                "metamorphic"
            ]
        );
        // without it the metamorphic suite leaves out the rustc runner
        assert_eq!(
            env(&steps[1].cmd, "WARPSPEC_TEST_RUSTC").as_deref(),
            Some("1")
        );
        for s in &steps {
            assert_eq!(env(&s.cmd, "WARPSPEC_STRESS_DEEP").as_deref(), Some("1"));
            assert_eq!(env(&s.cmd, "WARPSPEC_STRESS_REPS").as_deref(), Some("3"));
            assert_eq!(
                env(&s.cmd, "WARPSPEC_STRESS_THREADS").as_deref(),
                Some("1,4,24")
            );
        }
    }
}
