//! Depth-limited search uses the ordinary compiled entry table and claim transport

use std::num::{NonZeroU32, NonZeroU64};
use warpspec_abi::wire::claim::{Request, Search, SearchRefusal};

/// Bind the depth in states and reject unsupported bounds or temporal checks before compilation
pub fn request(
    mut model: Request,
    depth: NonZeroU32,
    max_set_size: u64,
) -> Result<Request, SearchRefusal> {
    model.search = Search::Dfid {
        bound: depth.into(),
        max_set_size: NonZeroU64::new(max_set_size).ok_or(SearchRefusal::DepthLimited)?,
    };
    model.admit_search()?;
    Ok(model)
}
