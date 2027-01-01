//! The trait each sink protocol's functions are generic over

use crate::ir::SinkProtocol;

/// The emitted trait a function of `protocol` bounds its sink with
pub(super) fn trait_name(protocol: SinkProtocol) -> &'static str {
    match protocol {
        SinkProtocol::Search => "Sink",
        SinkProtocol::Initial => "InitialSink",
        SinkProtocol::Trace => "TraceSink",
    }
}

/// The declaration of [`trait_name`]'s trait
pub(super) fn trait_source(protocol: SinkProtocol) -> &'static str {
    match protocol {
        SinkProtocol::Search => {
            "
pub trait Sink {
    const PRUNED: bool = true;
    fn generated(&mut self);
    fn emit(&mut self, s: &State);
    fn overflow(&mut self);
    fn pruned(&mut self, code: u32);
}

"
        }
        SinkProtocol::Initial => {
            "
pub trait InitialSink {
    fn initial(&mut self, state: &State) -> bool;
}

"
        }
        SinkProtocol::Trace => {
            "
pub trait TraceSink {
    fn trace_kept(&mut self, slot: u32, copies: u32, state: &State) -> bool;
    fn trace_overflow(&mut self, slot: u32, site: u64, check: bool, cursor: &[u64]) -> bool;
    fn trace_pruned(&mut self, slot: u32, code: u32, cursor: &[u64]) -> bool;
    fn trace_build(&mut self, slot: u32, copies: u32, outcome: u32, code: u32, site: u64, cursor: &[u64], state: &State) -> bool;
}

"
        }
    }
}
