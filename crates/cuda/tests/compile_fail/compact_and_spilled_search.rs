use warpspec_cuda::Kernels;
use warpspec_cuda::search::{CompactOptions, Options, compact};

fn launch(kernels: &Kernels, opts: &Options, tier: &CompactOptions) {
    let _ = compact(kernels, opts, tier);
}

fn main() {}
