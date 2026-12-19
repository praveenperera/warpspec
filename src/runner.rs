//! Admit search evidence. Only the supervisor can turn it into a report.
use std::process::Command;

use color_eyre::eyre::{Result, ensure};
use serde::Deserialize;
use warpspec_abi::wire::claim::{ExitClaim, Request};
use warpspec_host::{EXIT_REQUEST_ENV, HOST_VERSION, HostExit, Registers, SeenStates};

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

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Envelope {
    version: u64,
    claim: String,
    #[serde(with = "RegisterWire")]
    registers: Registers,
    #[serde(with = "SeenWire")]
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
