use std::time::Instant;

use warpspec_gpu::bfs::{BfsDevice, PlainConfig, run_plain};
use warpspec_lir::meta::ModelMeta;

fn launch<D: BfsDevice>(dev: &D, meta: &ModelMeta, cfg: &PlainConfig) {
    let _ = run_plain(dev, meta, cfg, Instant::now());
}

fn main() {}
