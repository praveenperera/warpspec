//! Job submission through homebased: CPU tasks in a niced user scope, and GPU queue jobs that
//! run `xtask verify gpu-suite`

use std::fmt;
use std::fs;
use std::process::Command;
use std::str::FromStr;

use clap::error::ErrorKind;
use clap::{Args, Subcommand};
use color_eyre::eyre::{Result, WrapErr, eyre};
use serde::Serialize;
use uuid::Uuid;

use crate::bench::host::{self, RepoRoot, Tag};

#[derive(Debug, Subcommand)]
pub enum SubmitCommand {
    /// Submit a CPU job as a homebased task in its own user scope at nice 10
    Cpu(CpuSubmitArgs),
    /// Submit `xtask verify gpu-suite` to the homebased GPU queue; prints the job id
    Gpu(GpuSubmitArgs),
}

/// Dispatches one `submit` subcommand
pub fn run(root: &RepoRoot, command: SubmitCommand) -> Result<()> {
    match command {
        SubmitCommand::Cpu(args) => host::exec("homebased", cpu_command(&args.task())),
        SubmitCommand::Gpu(args) => gpu(root, &args),
    }
}

#[derive(Debug, Args)]
#[command(override_usage = "xtask submit cpu <NAME> [HOMEBASED_OPTION]... -- <COMMAND> [ARG]...")]
pub struct CpuSubmitArgs {
    /// Task name for the dashboard and events
    name: String,
    /// `homebased task run` options passed through as given (such as `--timeout 6h`,
    /// `--after <task>` or `--dry-run`), then `--` and the command with its arguments
    #[arg(
        trailing_var_arg = true,
        allow_hyphen_values = true,
        required = true,
        value_name = "ARGS"
    )]
    rest: Vec<String>,
}

/// A CPU task split at its first `--`: homebased options before it, the command after
#[derive(Debug, PartialEq)]
struct CpuTask<'a> {
    name: &'a str,
    options: &'a [String],
    command: &'a [String],
}

impl CpuSubmitArgs {
    /// Splits the arguments, exiting with clap's usage status 2 when no command follows `--`,
    /// as the script's own usage check did
    fn task(&self) -> CpuTask<'_> {
        let split = self.rest.iter().position(|arg| arg == "--");
        let (options, command) = match split {
            Some(at) if at + 1 < self.rest.len() => (&self.rest[..at], &self.rest[at + 1..]),
            _ => clap::Error::raw(
                ErrorKind::MissingRequiredArgument,
                "usage: xtask submit cpu <NAME> [HOMEBASED_OPTION]... -- <COMMAND> [ARG]...\n",
            )
            .exit(),
        };
        CpuTask {
            name: &self.name,
            options,
            command,
        }
    }
}

/// The task runs in its own user scope at nice 10, so it neither sits in the daemon's cgroup
/// nor holds the load up at normal priority while timing jobs wait for a quiet box; thread
/// caps are the job's own
fn cpu_command(task: &CpuTask) -> Command {
    let mut cmd = Command::new("homebased");
    cmd.args(["task", "run", "--name", task.name])
        .args(task.options);

    // --expand-environment=no: systemd would otherwise expand ${var} in the command itself,
    // before the program (a `bash -c` script, say) sees its arguments
    cmd.args([
        "--",
        "systemd-run",
        "--user",
        "--scope",
        "-q",
        "--nice=10",
        "--expand-environment=no",
        "--",
    ])
    .args(task.command);
    cmd
}

/// A job duration such as `30m`, `1h` or `1h30m`
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct JobDuration {
    text: String,
    seconds: u64,
}

impl FromStr for JobDuration {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        let refuse = || format!("'{s}': use a duration such as 30m, 1h or 1h30m");
        let mut seconds = 0u64;
        let mut digits = String::new();
        for c in s.chars() {
            if c.is_ascii_digit() {
                digits.push(c);
                continue;
            }

            let unit = match c {
                'd' => 86_400,
                'h' => 3_600,
                'm' => 60,
                's' => 1,
                _ => return Err(refuse()),
            };
            let n: u64 = digits.parse().map_err(|_| refuse())?;
            seconds = n
                .checked_mul(unit)
                .and_then(|part| seconds.checked_add(part))
                .ok_or_else(refuse)?;
            digits.clear();
        }

        if s.is_empty() || !digits.is_empty() {
            return Err(refuse());
        }

        Ok(Self {
            text: s.to_owned(),
            seconds,
        })
    }
}

impl fmt::Display for JobDuration {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.text)
    }
}

/// A queue priority level
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum Priority {
    Medium,
    Low,
}

impl fmt::Display for Priority {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Medium => "medium",
            Self::Low => "low",
        })
    }
}

/// Queue rule: medium is for quick jobs (30 min or less), blockers and the jobs with the best
/// chance of success; everything else is low. A quick job gets medium on its own; a longer one
/// needs a reason, which goes into the job name. `low` forces low, for follow-ups nothing
/// waits on. Returns the priority and the job name
pub fn priority_and_name(
    tag: &Tag,
    timeout: &JobDuration,
    medium: Option<&str>,
    low: bool,
) -> (Priority, String) {
    let name = format!("tla-gpu {tag}");
    if low {
        (Priority::Low, name)
    } else if timeout.seconds <= 1800 {
        (Priority::Medium, name)
    } else if let Some(why) = medium {
        (Priority::Medium, format!("{name} (medium: {why})"))
    } else {
        (Priority::Low, name)
    }
}

/// The comma-separated gpu-run.sh phases; `build` is refused because a build inside the job
/// would hold the GPU for minutes of CPU work
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Phases(String);

impl FromStr for Phases {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, Self::Err> {
        if s.split(',').any(|phase| phase == "build") {
            return Err(
                "run cargo xtask build gpu as a homebased task first; build is not a GPU phase"
                    .to_owned(),
            );
        }

        Ok(Self(s.to_owned()))
    }
}

#[derive(Debug, Args)]
pub struct GpuSubmitArgs {
    /// Job timeout, which also sets the priority [env: GPU_TIMEOUT] [default: 1h]
    #[arg(long)]
    timeout: Option<JobDuration>,
    /// The blocker or reason a job over 30 minutes runs at medium [env: GPU_MEDIUM]
    #[arg(long)]
    medium: Option<String>,
    /// Run at low even when quick (also set by a non-empty GPU_LOW)
    #[arg(long)]
    low: bool,
    /// Run name, used in the job name and the result directory
    tag: Tag,
    /// gpu-run.sh phases
    #[arg(default_value = "check,bench,fp")]
    phases: Phases,
}

/// A homebased JobSpec for one gpu-run.sh job
#[derive(Debug, Serialize)]
pub struct JobSpec {
    api_version: u32,
    name: String,
    cwd: String,
    timeout: String,
    priority: Priority,
    preempt: Preempt,
    resource: &'static str,
    steps: Vec<Step>,
}

#[derive(Debug, Serialize)]
struct Preempt {
    mode: &'static str,
}

#[derive(Debug, Serialize)]
struct Step {
    #[serde(rename = "type")]
    kind: &'static str,
    command: Vec<String>,
}

/// Quotes `s` for a POSIX shell as Python's `shlex.quote` does
pub fn shell_quote(s: &str) -> String {
    if s.is_empty() {
        return "''".to_owned();
    }

    let safe = s
        .chars()
        .all(|c| c.is_ascii_alphanumeric() || "_@%+=:,./-".contains(c));
    if safe {
        s.to_owned()
    } else {
        format!("'{}'", s.replace('\'', r#"'"'"'"#))
    }
}

/// Writes the job spec to jobs/<tag>-<id8>.json, submits it, prints the job id (from
/// homebased) and the log path, as scripts/gpu-submit.sh did
fn gpu(root: &RepoRoot, args: &GpuSubmitArgs) -> Result<()> {
    let low = args.low || host::env_nonempty("GPU_LOW").is_some();
    let medium: Option<String> = host::flag_or_env(args.medium.clone(), "GPU_MEDIUM")?;
    let medium = medium.filter(|why| !why.is_empty());
    let timeout = match host::flag_or_env(args.timeout.clone(), "GPU_TIMEOUT")? {
        Some(timeout) => timeout,
        None => "1h".parse().map_err(|e: String| eyre!(e))?,
    };
    let id = Uuid::new_v4().to_string();
    let short = &id[..8];
    let jobs = root.join("jobs");
    fs::create_dir_all(&jobs)?;
    let log = jobs.join(format!("{}-{short}.log", args.tag));
    let spec_path = jobs.join(format!("{}-{short}.json", args.tag));

    let (priority, name) = priority_and_name(&args.tag, &timeout, medium.as_deref(), low);
    let here = root.path().display().to_string();
    let exe = std::env::current_exe()
        .wrap_err("could not locate the running xtask binary")?
        .display()
        .to_string();
    let command = format!(
        "{} verify gpu-suite {} {} > {} 2>&1",
        shell_quote(&exe),
        shell_quote(args.tag.as_str()),
        shell_quote(&args.phases.0),
        shell_quote(&log.display().to_string())
    );
    let spec = JobSpec {
        api_version: 1,
        name,
        cwd: here,
        timeout: timeout.to_string(),
        priority,
        preempt: Preempt { mode: "wait" },
        resource: "gpu0",
        steps: vec![Step {
            kind: "task",
            command: vec!["bash".to_owned(), "-c".to_owned(), command],
        }],
    };
    fs::write(&spec_path, serde_json::to_string_pretty(&spec)?)
        .wrap_err_with(|| format!("could not write {}", spec_path.display()))?;

    let mut submit = Command::new("homebased");
    submit
        .args(["resource", "job", "submit", "--job-id", &id, "--spec"])
        .arg(&spec_path)
        .arg("--quiet");
    host::run_status("homebased resource job submit", &mut submit)?;
    eprintln!(
        "log: {} (priority {priority}, timeout {})",
        log.display(),
        timeout
    );
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn durations_parse_like_the_python_check() {
        let secs = |s: &str| s.parse::<JobDuration>().map(|d| d.seconds);
        assert_eq!(secs("30m"), Ok(1800));
        assert_eq!(secs("1h30m"), Ok(5400));
        assert_eq!(secs("1d2s"), Ok(86_402));
        for bad in ["", "1", "h", "1x", "1.5h", "m30"] {
            assert!(secs(bad).is_err(), "{bad} should be refused");
        }

        assert_eq!(
            "".parse::<JobDuration>().unwrap_err(),
            "'': use a duration such as 30m, 1h or 1h30m"
        );
    }

    #[test]
    fn priority_follows_the_queue_rule() {
        let tag: Tag = "lm-big".parse().unwrap();
        let d = |s: &str| s.parse::<JobDuration>().unwrap();
        assert_eq!(
            priority_and_name(&tag, &d("30m"), None, false),
            (Priority::Medium, "tla-gpu lm-big".into())
        );
        assert_eq!(
            priority_and_name(&tag, &d("30m"), None, true),
            (Priority::Low, "tla-gpu lm-big".into())
        );
        assert_eq!(
            priority_and_name(&tag, &d("31m"), None, false),
            (Priority::Low, "tla-gpu lm-big".into())
        );
        assert_eq!(
            priority_and_name(&tag, &d("2h"), Some("blocks release"), false),
            (
                Priority::Medium,
                "tla-gpu lm-big (medium: blocks release)".into()
            )
        );
    }

    #[test]
    fn phases_refuse_build_and_quote_like_shlex() {
        assert!("check,build".parse::<Phases>().is_err());
        assert!("check,rebuild".parse::<Phases>().is_ok());
        assert_eq!(shell_quote("check,bench,fp"), "check,bench,fp");
        assert_eq!(shell_quote("a b"), "'a b'");
        assert_eq!(shell_quote("it's"), r#"'it'"'"'s'"#);
        assert_eq!(shell_quote(""), "''");
    }
}
