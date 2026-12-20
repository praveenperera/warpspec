//! Admit search evidence. Only the supervisor can turn it into a report.
use std::fmt;
use std::marker::PhantomData;
use std::process::Command;

use color_eyre::eyre::{Result, ensure};
use serde::Deserialize;
use serde::de::value::MapAccessDeserializer;
use serde::de::{Deserializer, MapAccess, Visitor};
use warpspec_abi::wire::claim::{ExitClaim, Request};
use warpspec_host::{EXIT_REQUEST_ENV, HOST_VERSION, HostExit, Registers, SeenStates};
use warpspec_trace::{Layout, Val};
use warpspec_value::canon::{CanonValue, Tree};

#[path = "runner/dfid.rs"]
pub mod dfid;
#[path = "runner/jit.rs"]
pub mod jit;
#[path = "runner/native.rs"]
pub mod native;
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
struct Envelope {
    version: u64,
    claim: String,
    #[serde(deserialize_with = "object")]
    registers: Registers,
    #[serde(deserialize_with = "object")]
    seen_states: SeenStates,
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
    HostExit::admit(claim, envelope.registers, envelope.seen_states)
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
    let output = command
        .env(EXIT_REQUEST_ENV, serde_json::to_string(expected)?)
        .output()?;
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

/// One state of a compiled `layout` as its variables' canonical values in the projection's
/// `tree`, which a packed claim binds through
pub fn canonical(layout: &Layout, tree: &Tree, state: &[u64]) -> Result<Vec<CanonValue>, String> {
    layout
        .try_decode(state)?
        .into_iter()
        .map(|(_, v)| canon(v, tree))
        .collect()
}

/// A value of the compiled layout as a canonical value of the projection's `tree`
fn canon(v: Val, tree: &Tree) -> Result<CanonValue, String> {
    let ranked = |s: &str| {
        tree.names()
            .get(s)
            .ok_or_else(|| format!("unranked compiled name {s:?}"))
    };
    let err = |e: &dyn std::fmt::Display| e.to_string();
    match v {
        Val::Int(i) => Ok(tree.int(i.try_into().map_err(|e| err(&e))?)),
        Val::Bool(b) => Ok(tree.bool(b)),
        Val::Str(s) => tree.str(ranked(&s)?).map_err(|e| err(&e)),
        Val::Model(s) => tree.model(ranked(&s)?).map_err(|e| err(&e)),
        Val::Set(xs) => {
            let members = xs
                .into_iter()
                .map(|x| canon(x, tree))
                .collect::<Result<Vec<_>, _>>()?;
            tree.set(members).map_err(|e| err(&e))
        }
        Val::Seq(xs) => {
            let elems = xs
                .into_iter()
                .map(|x| canon(x, tree))
                .collect::<Result<Vec<_>, _>>()?;
            tree.seq(elems).map_err(|e| err(&e))
        }
        Val::Rec(fs) => {
            let fields = fs
                .into_iter()
                .map(|(k, x)| Ok((ranked(&k)?, canon(x, tree)?)))
                .collect::<Result<Vec<_>, String>>()?;
            tree.record(fields).map_err(|e| err(&e))
        }
        Val::Fun(kvs) => {
            let graph = kvs
                .into_iter()
                .map(|(k, x)| Ok((canon(k, tree)?, canon(x, tree)?)))
                .collect::<Result<Vec<_>, String>>()?;
            tree.function(graph).map_err(|e| err(&e))
        }
    }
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
    let out = command.output()?;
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
