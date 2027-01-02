use warpspec_gpu::compact::run_host_compact;
use warpspec_gpu::spill::{SpillAdapter, SpillDevice};
use warpspec_lir::admission::{Admitted, Search};

fn launch<D: SpillDevice>(adapter: &mut SpillAdapter<D>, admitted: Admitted<'_, Search>) {
    let _ = run_host_compact(adapter, admitted, 1, false);
}

fn main() {}
