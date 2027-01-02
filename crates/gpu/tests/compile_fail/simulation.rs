use warpspec_gpu::sim::{SimDevice, SimOptions, run};
use warpspec_lir::meta::ModelMeta;

fn launch<D: SimDevice>(dev: &D, meta: &ModelMeta, opts: &SimOptions) {
    let _ = run(dev, meta, opts, 0.0);
}

fn main() {}
