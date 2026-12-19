pub(super) mod source;

use warpspec_lir::{Dialect, lower_module};
use warpspec_metal::Model;

pub fn lowered(name: &str) -> Model {
    let low = lower_module(source::compile(name), name, Dialect::Msl)
        .unwrap_or_else(|e| panic!("{name}: {e}"));
    assert_eq!(low.live_off, None, "{name}");
    Model {
        meta: low.meta,
        msl: low.code,
        defines: Vec::new(),
        pipeline_cache: None,
    }
}
