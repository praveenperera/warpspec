//! Admit search evidence. Only the supervisor can turn it into a report.
use std::fmt;
use std::io::{BufRead, BufReader, Read};
use std::marker::PhantomData;
use std::process::{Child, Command, Output, Stdio};

use color_eyre::eyre::{Result, ensure};
use serde::Deserialize;
use serde::de::value::MapAccessDeserializer;
use serde::de::{Deserializer, MapAccess, Visitor};
use warpspec_abi::wire::claim::{ExitClaim, Request};
use warpspec_host::{EXIT_REQUEST_ENV, HOST_VERSION, HostExit, Registers, SeenStates};

#[path = "runner/dfid.rs"]
pub mod dfid;
#[path = "runner/jit.rs"]
pub mod jit;
#[path = "runner/native.rs"]
pub mod native;
#[path = "runner/pause.rs"]
mod pause;
#[path = "proc.rs"]
pub mod proc;
#[path = "runner/storage.rs"]
pub mod storage;

// remote derivation keeps the host independent of serde's derive dependency
#[derive(Deserialize)]
#[serde(
    remote = "Registers",
    tag = "kind",
    rename_all = "snake_case",
    deny_unknown_fields
)]
enum RegisterWire {
    Unchanged {},
    Recorded { entries: Vec<(i64, i64)> },
    Unavailable {},
}

#[derive(Deserialize)]
#[serde(
    remote = "SeenStates",
    tag = "kind",
    rename_all = "snake_case",
    deny_unknown_fields
)]
enum SeenWire {
    Recorded { states: Vec<Vec<u64>> },
    Verify {},
    NotTracked {},
    Unavailable {},
}

// named by path so the modules resolve the same from the binary and from a test that
// includes this file by path
#[path = "runner/runtime.rs"]
pub mod runtime;
#[path = "runner/rustc.rs"]
pub mod rustc;

/// Host evidence decoded by its remote wire definition
trait Wire<'de>: Sized {
    fn decode<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error>;
}

impl<'de> Wire<'de> for Registers {
    fn decode<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        RegisterWire::deserialize(d)
    }
}

impl<'de> Wire<'de> for SeenStates {
    fn decode<D: Deserializer<'de>>(d: D) -> std::result::Result<Self, D::Error> {
        SeenWire::deserialize(d)
    }
}

/// Accepts only a JSON object: serde reads an internally tagged enum from an array too, a
/// second spelling of the same evidence that the host never writes
struct ObjectOnly<T>(PhantomData<T>);

impl<'de, T: Wire<'de>> Visitor<'de> for ObjectOnly<T> {
    type Value = T;

    fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a JSON object")
    }

    fn visit_map<A: MapAccess<'de>>(self, map: A) -> std::result::Result<T, A::Error> {
        T::decode(MapAccessDeserializer::new(map))
    }
}

fn object<'de, D: Deserializer<'de>, T: Wire<'de>>(d: D) -> std::result::Result<T, D::Error> {
    d.deserialize_map(ObjectOnly(PhantomData))
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct WalkFaultWire {
    which: warpspec_abi::wire::claim::Check,
    behavior: u64,
    generated: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    walk_fault: Option<WalkFaultWire>,
    index: Option<warpspec_abi::wire::VisitedIndex>,
    liveness: Option<warpspec_abi::wire::LivenessStats>,
    version: u64,
    claim: String,
    #[serde(deserialize_with = "object")]
    registers: Registers,
    #[serde(deserialize_with = "object")]
    seen_states: SeenStates,
    arena: Option<Vec<u8>>,
    checkpoint: Option<warpspec_abi::wire::CheckpointReport>,
}

/// Decode one complete envelope and bind its claim to the independent request
pub fn receive(expected: &Request, bytes: &[u8]) -> Result<HostExit> {
    ensure!(
        bytes.iter().find(|b| !b.is_ascii_whitespace()) == Some(&b'{'),
        "expected a host object"
    );
    let envelope: Envelope = serde_json::from_slice(bytes)?;
    ensure!(envelope.version == HOST_VERSION, "unsupported host version");
    let claim = ExitClaim::decode(envelope.claim.as_bytes(), expected)?;
    Ok(
        HostExit::admit(claim, envelope.registers, envelope.seen_states)?
            .with_walk_fault(envelope.walk_fault.map(|f| warpspec_host::WalkFault {
                which: f.which,
                behavior: f.behavior,
                generated: f.generated,
            }))?
            .with_state(envelope.arena, envelope.checkpoint)
            .with_index(envelope.index)
            .with_liveness(envelope.liveness),
    )
}

/// Apply the child decoder even to native producers
pub fn in_process(
    expected: &Request,
    run: impl FnOnce(Request) -> Result<Vec<u8>>,
) -> Result<HostExit> {
    receive(expected, &run(expected.clone())?)
}

/// Reject a failed child even if it wrote a complete claim, naming what it wrote to stderr
pub fn child(expected: &Request, command: &mut Command) -> Result<HostExit> {
    child_pausable(expected, command, false, None)
}

/// What `child` wrote once it exits, without the stderr lines `take` took
fn finished(mut child: Child, take: Option<TakeLine>) -> std::io::Result<Output> {
    let Some(take) = take else {
        return child.wait_with_output();
    };
    let stderr = child.stderr.take();
    std::thread::scope(|s| {
        // both pipes drain at once, so the child never waits on one for the other
        let log = s.spawn(move || {
            let mut log = Vec::new();
            let mut lines = BufReader::new(stderr?);
            let mut line = Vec::new();
            while lines.read_until(b'\n', &mut line).is_ok_and(|n| n > 0) {
                if !take(&String::from_utf8_lossy(&line)) {
                    log.extend_from_slice(&line);
                }
                line.clear();
            }
            Some(log)
        });
        let mut output = child.wait_with_output()?;
        output.stderr = log.join().ok().flatten().unwrap_or_default();
        Ok(output)
    })
}

/// What `group` wrote once it exits, without the stderr lines `take` took; dropping early kills
/// and reaps the tracked process group
fn finished_group(mut group: proc::Group, take: Option<TakeLine>) -> std::io::Result<Output> {
    let Some(take) = take else {
        return group.wait_with_output();
    };
    let stderr = group.take_stderr();
    // drain stderr on an unscoped thread so an error reading stdout drops `group` immediately
    // and kills the child instead of waiting for stderr EOF
    let log = std::thread::spawn(move || {
        let mut log = Vec::new();
        let mut lines = BufReader::new(stderr?);
        let mut line = Vec::new();
        while lines.read_until(b'\n', &mut line).is_ok_and(|n| n > 0) {
            if !take(&String::from_utf8_lossy(&line)) {
                log.extend_from_slice(&line);
            }
            line.clear();
        }
        Some(log)
    });
    let mut stdout = Vec::new();
    if let Some(mut out) = group.take_stdout() {
        out.read_to_end(&mut stdout)?;
    }
    let status = group.wait()?;
    let stderr = log.join().ok().flatten().unwrap_or_default();
    Ok(Output {
        status,
        stdout,
        stderr,
    })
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
    command.stdout(Stdio::piped()).stderr(Stdio::piped());
    let output = if checkpointing {
        let guard = pause::hold();
        pause::own_group(command);
        let spawned = command.spawn()?;
        guard.forward_to(spawned.id());
        finished(spawned, take)?
    } else {
        finished_group(proc::Group::spawn(command)?, take)?
    };
    ensure!(
        output.status.success(),
        "runner failed ({}):\n{}",
        output.status,
        tail(&String::from_utf8_lossy(&output.stderr), 60)
    );
    receive(expected, &output.stdout)
}

/// The last `n` lines of `text`
fn tail(text: &str, n: usize) -> String {
    let lines: Vec<&str> = text.lines().collect();
    lines[lines.len().saturating_sub(n)..].join("\n")
}

/// The host's conformance reply, separate from a search claim
#[derive(Deserialize)]
#[serde(tag = "status", rename_all = "snake_case")]
pub enum Conformance<T> {
    Ok {
        conform: Box<T>,
    },
    Nonconforming {
        conform: Box<T>,
    },
    LogError {
        log_error: warpspec_abi::wire::observe::LogError,
    },
    Limit {
        message: String,
    },
    Incomplete {
        message: String,
    },
}

/// Match the log captured before startup and check the child's status against its reply
pub fn conform_child<T: serde::de::DeserializeOwned>(
    runner: &rustc::Runner,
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
