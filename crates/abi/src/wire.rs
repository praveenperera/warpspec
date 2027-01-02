//! The private runner protocol, shared by native and subprocess checks
mod canonical;
pub mod envelope;
pub mod graph;
pub mod observe;

mod checkpoint;
mod effects;
mod stop;
mod summary;

pub use checkpoint::*;
pub use effects::*;
pub use stop::*;
pub use summary::*;

use serde::{Deserialize, Serialize};
use std::string::String;

/// A required model name, diagnostic or checkpoint directory
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "String")]
pub struct NonEmpty(String);
impl TryFrom<String> for NonEmpty {
    type Error = &'static str;
    fn try_from(s: String) -> Result<Self, Self::Error> {
        if s.trim().is_empty() {
            Err("empty runner field")
        } else {
            Ok(Self(s))
        }
    }
}
impl NonEmpty {
    /// Returns the original spelling
    pub fn as_str(&self) -> &str {
        &self.0
    }
    /// Takes the original spelling
    pub fn into_string(self) -> String {
        self.0
    }
}

/// Versioned evidence a compiled search hands to replay, not a public report
///
/// Native producers use [`claim::ExitClaim::new`]; readers use [`claim::ExitClaim::decode`] with
/// the independently supplied request. A claim proves structural consistency, not
/// that the model actually generated these states, prints or fingerprints. Replay
/// must still establish slot results, configured checks, omitted events, acceptance
/// and scheduling before giving totals to finalization
///
/// [`claim::History`] numbers discoveries by insertion, not by emission. Each
/// expansion refers to a parent ID and lists its emissions once. A continued
/// check indexes that tape; the terminal check uses its last occurrence. The
/// first fatal error ends the tape, even under continuation. Only nonfatal
/// violations may precede it. A failed Next does not prove deadlock, and an
/// incomplete expansion cannot supply a successor set for liveness.
///
/// Unlike TLC's worker loop, a claim cannot replace a failure with a later
/// deadlock or temporal error, clear it, or restart Init or Next for diagnostics.
/// TLC's repeated trace printers and process exits are not model transitions.
/// The interpreter verifies the original history and any temporal witness;
/// missing evidence must stop verification, not produce a different verdict.
/// Counts come only from that search, never from diagnostic queue or set changes
pub mod claim;
