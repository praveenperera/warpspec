//! Runs a runner as a child and reads its evidence back, as the product reads the JIT's

use std::io::{BufRead, BufReader, Read};
use std::process::{Command, Stdio};

use color_eyre::eyre::{Result, ensure};
use warpspec_abi::wire::claim::Request;
use warpspec_host::{EXIT_REQUEST_ENV, HostExit};

use super::{Runner, pause::PausableChild};
use crate::runner::{Conformance, proc, receive};

enum Running {
    Tracked(proc::Group),
    Checkpointing(Box<PausableChild>),
}

impl Running {
    fn spawn(command: &mut Command, checkpointing: bool) -> std::io::Result<Self> {
        command.stdout(Stdio::piped()).stderr(Stdio::piped());
        if checkpointing {
            PausableChild::spawn(command).map(|child| Self::Checkpointing(Box::new(child)))
        } else {
            proc::Group::spawn(command).map(Self::Tracked)
        }
    }

    fn finish(mut self, take: Option<TakeLine>) -> Result<Vec<u8>> {
        let (stdout, stderr) = match &mut self {
            Self::Tracked(group) => (group.take_stdout(), group.take_stderr()),
            Self::Checkpointing(child) => (child.take_stdout(), child.take_stderr()),
        };
        let mut stdout = stdout.ok_or_else(|| std::io::Error::other("missing runner stdout"))?;
        let stderr = stderr.ok_or_else(|| std::io::Error::other("missing runner stderr"))?;
        std::thread::scope(|scope| {
            let log = scope.spawn(move || read_log(stderr, take));
            // On a read error the process must drop before the scope joins the other pipe.
            let mut running = self;
            let mut bytes = Vec::new();
            stdout.read_to_end(&mut bytes)?;
            let status = match &mut running {
                Self::Tracked(group) => group.wait()?,
                Self::Checkpointing(child) => child.wait()?,
            };
            let stderr = log
                .join()
                .map_err(|_| std::io::Error::other("runner stderr reader panicked"))??;
            ensure!(
                status.success(),
                "runner failed ({status}):\n{}",
                tail(&String::from_utf8_lossy(&stderr), 60)
            );
            Ok(bytes)
        })
    }
}

fn read_log(stderr: impl Read, take: Option<TakeLine>) -> std::io::Result<Vec<u8>> {
    let mut log = Vec::new();
    let mut lines = BufReader::new(stderr);
    let mut line = Vec::new();
    while lines.read_until(b'\n', &mut line)? != 0 {
        if !take.is_some_and(|take| take(&String::from_utf8_lossy(&line))) {
            log.extend_from_slice(&line);
        }
        line.clear();
    }
    Ok(log)
}

/// Takes a line of a child's stderr as it is written, or leaves it for the child's log
pub type TakeLine = fn(&str) -> bool;

/// Run a compiled child and forward pause signals when checkpointing is active. With `take`,
/// the child writes its progress and `take` sees each line of its stderr as it comes
pub fn child_pausable(
    expected: &Request,
    command: &mut Command,
    checkpointing: bool,
    take: Option<TakeLine>,
) -> Result<HostExit> {
    command.env(EXIT_REQUEST_ENV, serde_json::to_string(expected)?);
    match take {
        Some(_) => command.env(warpspec_host::progress::ENV, "1"),
        None => command.env_remove(warpspec_host::progress::ENV),
    };
    let bytes = Running::spawn(command, checkpointing)?.finish(take)?;
    receive(expected, &bytes)
}

/// The last `n` lines of `text`
pub(super) fn tail(text: &str, n: usize) -> String {
    let lines: Vec<&str> = text.lines().collect();
    lines[lines.len().saturating_sub(n)..].join("\n")
}

/// Match the log captured before startup and check the child's status against its reply
pub fn conform_child<T: serde::de::DeserializeOwned>(
    runner: &Runner,
    job: warpspec_host::conform::Match<'_>,
    text: &str,
) -> Result<Conformance<T>> {
    use std::io::Write;
    // the runner must see exactly what was read before startup
    let mut log = tempfile::NamedTempFile::new()?;
    log.write_all(text.as_bytes())?;
    let c = job.options;
    let mut command = Command::new(runner.path());
    command
        .env_remove(EXIT_REQUEST_ENV)
        .args([
            "gen-cpu-conform",
            "--model",
            runner.model(),
            "--no-trace",
            "--log",
        ])
        .arg(log.path())
        .arg("--hidden")
        .arg(c.hidden.to_string())
        .arg("--nearest")
        .arg(c.nearest.to_string())
        .arg("--max-frontier")
        .arg(c.max_frontier.to_string());
    for (enabled, flag) in [
        (c.no_stutter, "--no-stutter"),
        (c.no_invariants, "--no-invariants"),
        (c.behavior, "--behavior"),
        (job.skip_liveness, "--skip-liveness"),
    ] {
        if enabled {
            command.arg(flag);
        }
    }
    let out = proc::output(&mut command)?;
    let report = serde_json::from_slice::<Conformance<T>>(&out.stdout).map_err(|e| {
        color_eyre::eyre::eyre!(
            "invalid conformance report ({e}): {}",
            tail(&String::from_utf8_lossy(&out.stderr), 60)
        )
    })?;
    let expected = match report {
        Conformance::Ok { .. } => 0,
        Conformance::Nonconforming { .. }
        | Conformance::Incomplete { .. }
        | Conformance::LogError { .. }
        | Conformance::Limit { .. } => 1,
    };
    ensure!(
        out.status.code() == Some(expected),
        "conformance report disagrees with runner exit ({})",
        out.status
    );
    Ok(report)
}

#[cfg(test)]
mod lifecycle_tests {
    use super::*;

    #[test]
    fn progress_filter_preserves_diagnostics_and_propagates_pipe_errors() {
        let bytes = b"progress 12\nwarning\npartial";
        let filtered =
            read_log(bytes.as_slice(), Some(|line| line.starts_with("progress "))).unwrap();
        assert_eq!(filtered, b"warning\npartial");
        assert_eq!(read_log(bytes.as_slice(), None).unwrap(), bytes);

        struct Broken;
        impl Read for Broken {
            fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
                Err(std::io::ErrorKind::BrokenPipe.into())
            }
        }
        let err = read_log(bytes.as_slice().chain(Broken), None).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::BrokenPipe);
    }
}
