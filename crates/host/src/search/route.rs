//! How a request searches, decided once before Init

use warpspec_abi::wire::claim::{Request, Search};
use warpspec_abi::{AfterSearch, EffectGate, SpeculativeRun};

use crate::Storage;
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
    Ordered { ahead: Option<Quiet> },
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
    /// None for random walks, which keep no states, and for a breadth-first search of a model
    /// with runtime operators, which the LIR verifier admits none of
    pub(crate) fn of<P: Spec>(request: &Request, storage: &Storage) -> Option<Self> {
        let quiet = Quiet::of::<P>();
        Some(match request.search {
            Search::Simulate(_) | Search::Generate(_) => return None,
            // its iterations choose the next state from what the last one found
            Search::Dfid { .. } => Self::Ordered { ahead: None },
            // each event of a continued search names its own row, and a graph lists them all
            Search::Continue => Self::Ordered { ahead: quiet },
            Search::Bfs if storage.graph => Self::Ordered { ahead: quiet },
            Search::Bfs => return quiet.map(Self::Parallel),
        })
    }

    /// Whether the claim lists every row the search expands. Another search makes the rows its
    /// stop needs again, which takes a model that answers alike when asked again
    pub(crate) fn lists_rows(self) -> bool {
        match self {
            Self::Parallel(_) => false,
            Self::Ordered { .. } => true,
        }
    }
}
