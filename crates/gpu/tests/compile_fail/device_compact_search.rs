use std::time::Instant;

use warpspec_gpu::compact::{CompactDevice, DeviceCompactConfig, run_device_compact};
use warpspec_lir::meta::ModelMeta;

fn launch<D: CompactDevice>(dev: &mut D, meta: &ModelMeta, cfg: &DeviceCompactConfig) {
    let _ = run_device_compact(dev, meta, cfg, Instant::now());
}

fn main() {}
