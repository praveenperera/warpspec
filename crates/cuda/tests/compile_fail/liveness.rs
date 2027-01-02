use warpspec_cuda::live::{Cuda, Device, LiveKernels, Options, run, run_cuda};

fn launch<D: Device>(dev: &D, kernels: &LiveKernels, opts: &Options) {
    let _ = run(dev, kernels.model().meta(), opts);
    let _ = run_cuda(kernels, opts);
    let _ = Cuda::open(kernels, 0);
}

fn main() {}
