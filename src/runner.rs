//! A runner supplies search evidence, never a report or a finalizer decision.
use std::process::Command;

use color_eyre::eyre::{Result, ensure};
use warpspec_abi::wire::claim::{ExitClaim, Request};
use warpspec_interp::{CompiledRegisters, CompiledSeenStates};

/// Only the supervisor can supply canonical values or prove a lookup unused
pub struct Lookups<'run> {
    /// Registers bound to this run before the runner starts
    pub registers: CompiledRegisters<'run>,
    /// States, a verification obligation, or the run's proof of non-use
    pub seen: CompiledSeenStates<'run>,
}

/// A request bound to the supervisor's own lookup requirements
pub struct Pending<'run> {
    /// Expected model and search, independent of the response
    pub request: Request,
    /// These values never cross the untrusted process boundary
    pub lookups: Lookups<'run>,
}

/// Structural admission is not model verification
pub struct Received<'run> {
    /// Original search evidence for the verifier
    pub claim: ExitClaim,
    /// The obligations retained by the supervisor
    pub lookups: Lookups<'run>,
}

impl<'run> Pending<'run> {
    fn receive(self, bytes: &[u8]) -> Result<Received<'run>> {
        Ok(Received {
            claim: ExitClaim::decode(bytes, &self.request)?,
            lookups: self.lookups,
        })
    }

    /// Apply the child decoder even to native producers
    pub fn in_process(
        self,
        run: impl FnOnce(Request) -> Result<Vec<u8>>,
    ) -> Result<Received<'run>> {
        let bytes = run(self.request.clone())?;
        self.receive(&bytes)
    }

    /// Reject a failed child even if it wrote a complete claim
    pub fn child(self, command: &mut Command) -> Result<Received<'run>> {
        let output = command
            .env(
                "WARPSPEC_EXIT_REQUEST",
                serde_json::to_string(&self.request)?,
            )
            .output()?;
        ensure!(output.status.success(), "runner failed: {}", output.status);
        self.receive(&output.stdout)
    }
}
