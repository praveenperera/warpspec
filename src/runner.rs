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

// the dispatcher does not run models in-process yet, so only the tests reach these runners
#[allow(dead_code)]
#[path = "runner/jit.rs"]
pub mod jit;
#[allow(dead_code)]
#[path = "runner/native.rs"]
pub mod native;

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

/// Reject a failed child even if it wrote a complete claim
pub fn child(expected: &Request, command: &mut Command) -> Result<HostExit> {
    let output = command
        .env(EXIT_REQUEST_ENV, serde_json::to_string(expected)?)
        .output()?;
    ensure!(output.status.success(), "runner failed: {}", output.status);
    receive(expected, &output.stdout)
}
