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
    /// One thread admits and checks every row, and the claim lists them. With `ahead` the workers build rows before it
    /// reaches them, which the rows of a model that reads the run cannot be
    Ordered { ahead: bool },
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
            Search::Dfid { .. } => return Some(Self::Ordered { ahead: false }),
            // each event of a continued search names its own row
            Search::Continue => true,
            // a temporal counterexample may step through rows that read registers other rows wrote
            Search::Bfs => storage.graph || request.liveness && runtime.is_some_and(|rt| rt.one_worker),
        };
        Some(match ordered {
            true => Self::Ordered { ahead: runtime.is_none() },
            false => Self::Parallel,
        })
    }

    /// Whether the claim lists every row the search expands. Another search makes the rows its
    /// stop needs again, which takes a model that answers alike when asked again
    pub(crate) fn lists_rows(self) -> bool {
        match self {
            Self::Parallel => false,
            Self::Ordered { .. } => true,
        }
    }
}
