//! How a request searches, decided once before Init

use warpspec_abi::wire::claim::{Request, Search};

use crate::ResolvedStorage;
use crate::generated::{InitReplay, Spec};

/// How a request that keeps every state it finds searches
#[derive(Clone, Copy, Debug)]
pub(crate) enum Route {
    /// Workers settle rows together, and only a row that may fail, prints or writes a register
    /// is walked in order
    Parallel,
    /// One thread admits and checks every row, and with `listed` the claim lists them. With `ahead` the workers build rows before it
    /// reaches them, which the rows of a model that reads the run cannot be
    Ordered { ahead: bool, listed: bool },
}

/// Why no search of a request can start
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct RouteRefusal(pub(crate) &'static str);

impl RouteRefusal {
    /// The refusal of a model whose Init order the claim has no evidence of
    pub(crate) fn of<P: Spec>() -> Option<Self> {
        matches!(P::meta().init_replay, InitReplay::AllBeforeFirstCheck).then_some(Self("missing Init order evidence"))
    }
}

impl Route {
    /// None for random walks, which keep no states
    pub(crate) fn of<P: Spec>(request: &Request, storage: &ResolvedStorage) -> Option<Self> {
        let runtime = P::meta().runtime;
        let ordered = match request.search {
            Search::Simulate(_) | Search::Generate(_) => return None,
            // its iterations choose the next state from what the last one found, and a claim
            // names the iteration that expanded each row
            Search::Dfid { .. } => return Some(Self::Ordered { ahead: false, listed: true }),
            // each event of a continued search names its own row
            Search::Continue => true,
            // a temporal counterexample may step through rows that read registers other rows wrote
            Search::Bfs => request.liveness && runtime.is_some_and(|rt| rt.one_worker),
        };
        // an operation an arena declines leaves the whole run without an answer, so a row past
        // the one the search ends at must not be built
        let ahead = runtime.is_none() && P::meta().intern.is_none();
        Some(match ordered || storage.graph.is_some() {
            true => Self::Ordered { ahead, listed: ordered },
            false => Self::Parallel,
        })
    }

    /// Whether the claim lists every row the search expands. Another search makes the rows its
    /// stop needs again, which takes a model that answers alike when asked again
    pub(crate) fn lists_rows(self) -> bool {
        match self {
            Self::Parallel => false,
            Self::Ordered { listed, .. } => listed,
        }
    }
}
