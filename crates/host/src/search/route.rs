//! How a request searches, decided once before Init

use std::num::NonZeroU64;

use warpspec_abi::wire::claim::{Request, Search};
use warpspec_abi::{AfterSearch, EffectGate, SpeculativeRun};

use crate::ResolvedStorage;
use crate::generated::{InitReplay, Spec};

/// Proof that evaluating rows early, or rows a stop discards, has no effect
#[derive(Clone, Copy, Debug)]
pub(crate) struct Quiet(());

impl Quiet {
    /// The proof for `P`, None for a model with runtime operators, whose callbacks cannot be
    /// intercepted once they start
    pub(super) fn of<P: Spec>() -> Option<Self> {
        let gate = EffectGate::new(AfterSearch::Nothing).ok()?;
        let mut probe = gate.probe_ledger(SpeculativeRun::Generation);
        if let Some(runtime) = P::meta().runtime {
            runtime.check_probe(&mut probe);
        }
        probe.refusal().is_none().then_some(Self(()))
    }
}

/// How a request that keeps every state it finds searches
#[derive(Clone, Copy, Debug)]
pub(crate) enum Route {
    /// Workers settle rows together, and only a row that may fail is walked in order
    Parallel(Quiet),
    /// One thread admits and checks every row. With `ahead` the workers build rows before it
    /// reaches them
    Ordered { because: OrderedBecause, ahead: Option<Quiet> },
}

/// Why one thread has to walk every row in order
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum OrderedBecause {
    /// The claim lists every row: a depth-first one expands a state at several depths
    DepthFirst { max_set_size: NonZeroU64 },
    /// The claim lists every row, as each event of a continued search names its own
    Continue,
    /// The request asks for the state graph, whose steps are logged as one worker takes them
    Graph,
    /// Next writes registers, so its rows have one order and no second expansion
    RegisterWrites,
    /// Next prints, which the same holds of
    Prints,
    /// Next reads what the running search changes
    RuntimeReads,
}

/// Why no search of a request can start
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RouteRefusal(pub(crate) &'static str);

impl RouteRefusal {
    /// The refusal of a model whose prints or Init order the claim has no evidence of
    pub(crate) fn of<P: Spec>() -> Option<Self> {
        let meta = P::meta();
        // `prints` declares the search's prints alone, so Init's come from the model's start
        (meta.runtime.is_some_and(|rt| rt.prints || crate::rt::start_prints(rt.start))
            || matches!(meta.init_replay, InitReplay::AllBeforeFirstCheck))
        .then_some(Self("missing print or Init order evidence"))
    }
}

impl Route {
    /// None for random walks, which keep no states
    pub(crate) fn of<P: Spec>(request: &Request, storage: &ResolvedStorage) -> Option<Self> {
        let quiet = Quiet::of::<P>();
        let runtime = P::meta().runtime;
        let because = match request.search {
            Search::Simulate(_) | Search::Generate(_) => return None,
            // its iterations choose the next state from what the last one found
            Search::Dfid { max_set_size, .. } => {
                return Some(Self::Ordered { because: OrderedBecause::DepthFirst { max_set_size }, ahead: None });
            }
            Search::Continue => OrderedBecause::Continue,
            Search::Bfs => match (quiet, runtime) {
                (Some(_), _) if storage.graph.is_some() => OrderedBecause::Graph,
                (Some(quiet), _) => return Some(Self::Parallel(quiet)),
                (None, Some(rt)) if rt.one_worker => OrderedBecause::RegisterWrites,
                (None, Some(rt)) if rt.prints => OrderedBecause::Prints,
                (None, _) => OrderedBecause::RuntimeReads,
            },
        };
        // an operation an arena declines leaves the whole run without an answer, so a row past
        // the one the search ends at must not be built
        let ahead = quiet.filter(|_| P::meta().intern.is_none());
        Some(Self::Ordered { because, ahead })
    }

    /// Whether the claim lists every row the search expands. Another search makes the rows its
    /// stop needs again, which takes a model that answers alike when asked again
    pub(crate) fn lists_rows(self) -> bool {
        match self {
            Self::Parallel(_) => false,
            Self::Ordered { because, .. } => match because {
                OrderedBecause::DepthFirst { .. }
                | OrderedBecause::Continue
                | OrderedBecause::RegisterWrites
                | OrderedBecause::Prints => true,
                OrderedBecause::Graph | OrderedBecause::RuntimeReads => false,
            },
        }
    }
}
