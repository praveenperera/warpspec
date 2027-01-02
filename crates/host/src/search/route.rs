//! How a request searches, decided once before Init

use warpspec_abi::wire::claim::{Request, Search};

use crate::ResolvedStorage;
use crate::generated::{InitReplay, Spec};

/// How a request that keeps every state it finds searches
#[derive(Clone, Copy, Debug)]
pub(crate) enum Route {
<<<<<<< HEAD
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
||||||| 3e86a7b80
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
    /// The request asks for the whole state graph
    Graph,
    /// Next writes registers, so its rows have one order and no second expansion
    RegisterWrites,
    /// Next prints, which the same holds of
    Prints,
    /// Next reads what the running search changes
    RuntimeReads,
=======
    /// Workers settle rows together, and only a row that may fail, prints or writes a register
    /// is walked in order
    Parallel,
    /// One thread admits and checks every row, and the claim lists them. With `ahead` the workers build rows before it
    /// reaches them, which the rows of a model that reads the run cannot be
    Ordered { ahead: bool },
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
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
<<<<<<< HEAD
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
||||||| 3e86a7b80
            // its iterations choose the next state from what the last one found
            Search::Dfid { max_set_size, .. } => {
                return Some(Self::Ordered { because: OrderedBecause::DepthFirst { max_set_size }, ahead: None });
            }
            Search::Continue => OrderedBecause::Continue,
            Search::Bfs if storage.graph => OrderedBecause::Graph,
            Search::Bfs => match (quiet, runtime) {
                (Some(quiet), _) => return Some(Self::Parallel(quiet)),
                (None, Some(rt)) if rt.one_worker => OrderedBecause::RegisterWrites,
                (None, Some(rt)) if rt.prints => OrderedBecause::Prints,
                (None, _) => OrderedBecause::RuntimeReads,
            },
=======
            // its iterations choose the next state from what the last one found, and a claim
            // names the iteration that expanded each row
            Search::Dfid { .. } => return Some(Self::Ordered { ahead: false }),
            // each event of a continued search names its own row
            Search::Continue => true,
            // a temporal counterexample may step through rows that read registers other rows wrote
            Search::Bfs => storage.graph || request.liveness && runtime.is_some_and(|rt| rt.one_worker),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        };
<<<<<<< HEAD
        // an operation an arena declines leaves the whole run without an answer, so a row past
        // the one the search ends at must not be built
        let ahead = quiet.filter(|_| P::meta().intern.is_none());
        Some(Self::Ordered { because, ahead })
||||||| 3e86a7b80
        Some(Self::Ordered { because, ahead: quiet })
=======
        Some(match ordered {
            true => Self::Ordered { ahead: runtime.is_none() },
            false => Self::Parallel,
        })
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
    }

    /// Whether the claim lists every row the search expands. Another search makes the rows its
    /// stop needs again, which takes a model that answers alike when asked again
    pub(crate) fn lists_rows(self) -> bool {
        match self {
<<<<<<< HEAD
            Self::Parallel(_) => false,
            Self::Ordered { because, .. } => match because {
                OrderedBecause::DepthFirst { .. }
                | OrderedBecause::Continue
                | OrderedBecause::RegisterWrites
                | OrderedBecause::Prints => true,
                OrderedBecause::Graph | OrderedBecause::RuntimeReads => false,
            },
||||||| 3e86a7b80
            Self::Parallel(_) => false,
            Self::Ordered { because, .. } => match because {
                OrderedBecause::DepthFirst { .. }
                | OrderedBecause::Continue
                | OrderedBecause::Graph
                | OrderedBecause::RegisterWrites
                | OrderedBecause::Prints => true,
                OrderedBecause::RuntimeReads => false,
            },
=======
            Self::Parallel => false,
            Self::Ordered { .. } => true,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        }
    }
}
