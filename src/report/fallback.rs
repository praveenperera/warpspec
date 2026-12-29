//! Why the interpreter took over a check that automatic selection gave to a compiled engine
use serde_json::{Value, json};
use warpspec_abi::TrapReason;

/// The class of one takeover, `tier0.fallback_kind` in the JSON report
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum FallbackKind {
    /// The compiled pipeline refused the check before any of the model's code ran
    Declined,
    /// The compiled search refused an operation once its code ran
    Unsupported,
    /// The compiled search could not prove TLC's verdict
    Unsettled,
    /// A value left the compiled encoding, with the trap that caught it where one was recorded
    Encoding(Option<TrapReason>),
    /// Compilation passed an automatic size or time limit
    Limit,
}

impl FallbackKind {
    fn as_wire(self) -> &'static str {
        match self {
            Self::Declined => "declined",
            Self::Unsupported => "unsupported",
            Self::Unsettled => "unsettled",
            Self::Encoding(_) => "encoding",
            Self::Limit => "limit",
        }
    }

    fn trap(self) -> Option<TrapReason> {
        match self {
            Self::Encoding(trap) => trap,
            Self::Declined | Self::Unsupported | Self::Unsettled | Self::Limit => None,
        }
    }
}

/// Why the interpreter took a check over, as its class and in words
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Fallback {
    pub(crate) kind: FallbackKind,
    pub(crate) why: String,
}

impl Fallback {
    /// Adds why it took over to the `tier0` object of a check the interpreter answered
    pub(super) fn describe(&self, tier0: &mut Value) {
        tier0["reason"] = json!(self.why);
        tier0["fallback_kind"] = json!(self.kind.as_wire());
        if let Some(trap) = self.kind.trap() {
            tier0["fallback_trap"] = json!(trap.as_wire());
        }
    }
}
