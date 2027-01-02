use warpspec_abi::wire::claim::{Encoding, ExecutionId, Request, Search, StartupId};

use crate::generated::{ClaimSearch, Spec, WithModel};
use crate::{HostExit, Storage};

crate::models! {
    div => "../../tests/fixtures/ordered/ordered_div.rs",
    family => "../../tests/fixtures/ordered/ordered_family_inv.rs",
    pruned => "../../tests/fixtures/ordered/ordered_family_cut.rs",
}

/// What `warpspec check` asks of model `P`
pub(crate) fn request<P: Spec>(search: Search) -> Request {
    let meta = P::meta();
    Request {
        startup: StartupId::fresh(),
        execution: ExecutionId::fresh(),
        encoding: Encoding::Scalar,
        model: meta.name.to_owned().try_into().expect("a model name"),
        words: (P::words() as u64).try_into().expect("a state width"),
        deadlock: meta.check_deadlock,
        liveness: meta.live.checks_temporal(),
        seen_states: false,
        search,
    }
}

/// `P`'s answer to `request`
pub(crate) fn claim<P: Spec>(request: &Request, storage: &Storage) -> color_eyre::Result<HostExit> {
    ClaimSearch { model: P::meta().name, request, storage }.run::<P>()
}
