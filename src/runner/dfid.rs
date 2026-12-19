//! Depth-limited search uses the ordinary compiled entry table and claim transport

use std::num::NonZeroU32;
use warpspec_abi::wire::claim::{Request, Search, SearchRefusal};

/// Bind the depth in states and reject unsupported bounds or temporal checks before compilation
pub fn request(mut model: Request, depth: NonZeroU32) -> Result<Request, SearchRefusal> {
    model.search = Search::Dfid {
        bound: depth.into(),
    };
    model.admit_search()?;
    Ok(model)
}
