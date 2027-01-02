use warpspec_gpu::spill::{SpillAdapter, SpillDevice, run_spill};
use warpspec_lir::meta::ModelMeta;
use warpspec_store::spill::Config;

fn launch<D: SpillDevice>(adapter: &mut SpillAdapter<D>, meta: &ModelMeta, cfg: &Config) {
    let _ = run_spill(adapter, meta, cfg, 1, false);
}

fn main() {}
