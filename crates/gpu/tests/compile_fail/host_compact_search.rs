use warpspec_gpu::compact::run_host_compact;
use warpspec_gpu::spill::{SpillAdapter, SpillDevice};
use warpspec_lir::meta::ModelMeta;

fn launch<D: SpillDevice>(adapter: &mut SpillAdapter<D>, meta: &ModelMeta) {
    let _ = run_host_compact(adapter, meta, 1, false);
}

fn main() {}
