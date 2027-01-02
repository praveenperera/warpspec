//! Admit search evidence. Only the supervisor can turn it into a report.
use std::fmt;
use std::marker::PhantomData;

use color_eyre::eyre::{Result, ensure};
use serde::Deserialize;
use serde::de::value::MapAccessDeserializer;
use serde::de::{Deserializer, MapAccess, Visitor};
use warpspec_abi::wire::claim::{ExitClaim, Request};
<<<<<<< HEAD
use warpspec_abi::wire::graph::GraphLog;
use warpspec_host::{EXIT_REQUEST_ENV, HOST_VERSION, HostExit, Registers, SeenStates};
||||||| 3e86a7b80
use warpspec_host::{EXIT_REQUEST_ENV, HOST_VERSION, HostExit, Registers, SeenStates};
=======
use warpspec_host::{HOST_VERSION, HostExit, Registers, SeenStates};
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f

#[path = "runner/dfid.rs"]
pub mod dfid;
#[path = "runner/jit.rs"]
pub mod jit;
#[path = "runner/native.rs"]
pub mod native;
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
    Recorded(warpspec_abi::wire::ProposedEffects),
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
#[path = "runner/probe.rs"]
pub mod probe;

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
    walk_handoff: Option<warpspec_host::WalkHandoff>,
    behaviors: Vec<warpspec_abi::wire::claim::Path>,
    index: Option<warpspec_abi::wire::VisitedIndex>,
    liveness: Option<warpspec_abi::wire::LivenessStats>,
    version: u64,
    claim: String,
    #[serde(deserialize_with = "object")]
    registers: Registers,
    #[serde(deserialize_with = "object")]
    seen_states: SeenStates,
    arena: Option<Vec<u8>>,
    graph: Option<Vec<u8>>,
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
            .with_walks(envelope.walk_handoff, envelope.behaviors)?
            .with_state(envelope.arena, envelope.checkpoint)
            .with_index(envelope.index)
            .with_liveness(envelope.liveness)
            .with_graph(envelope.graph.map(GraphLog::received)),
    )
}

/// Apply the child decoder even to native producers
pub fn in_process(
    expected: &Request,
    run: impl FnOnce(Request) -> Result<Vec<u8>>,
) -> Result<HostExit> {
    receive(expected, &run(expected.clone())?)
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
