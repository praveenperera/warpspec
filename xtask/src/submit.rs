//! Job submission through homebased: CPU tasks in a niced user scope

use std::process::Command;

use clap::error::ErrorKind;
use clap::{Args, Subcommand};
use color_eyre::eyre::Result;

use crate::bench::host;

#[derive(Debug, Subcommand)]
pub enum SubmitCommand {
    /// Submit a CPU job as a homebased task in its own user scope at nice 10
    Cpu(CpuSubmitArgs),
}

/// Dispatches one `submit` subcommand
pub fn run(command: SubmitCommand) -> Result<()> {
    match command {
        SubmitCommand::Cpu(args) => host::exec("homebased", cpu_command(&args.task())),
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
