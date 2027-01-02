use warpspec_gpu::live::{LiveDevice, RunParams, run};
use warpspec_lir::meta::ModelMeta;

fn launch<D: LiveDevice>(dev: &mut D, meta: &ModelMeta, params: RunParams) {
    let _ = run(dev, meta, params);
}

fn main() {}
