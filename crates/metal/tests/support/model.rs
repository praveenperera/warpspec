pub(super) mod source;

use warpspec_lir::{Dialect, lower_module};
use warpspec_metal::Model;

pub fn lowered(name: &str) -> Model {
    let runnable = lower_module(source::compile(name), name, Dialect::Msl)
        .unwrap_or_else(|e| panic!("{name}: {e}"))
        .into_runnable();
    Model::from_runnable(&runnable).unwrap_or_else(|e| panic!("{name}: {e}"))
}
