//! The CUDA toolchain of a test that runs the device boundary itself: the NVRTC installed on
//! this machine, which nothing here downloads

use crate::device::{
    cpu_blocker,
    cuda::{KernelCache, Toolchain},
};
use warpspec_cuda::nvrtc::Nvrtc;
use warpspec_lir::gpu::Kind;

pub fn installed<C: KernelCache>(cache: Option<C>) -> Toolchain<'static, C> {
    Toolchain {
        nvrtc: &|device| {
            Nvrtc::for_device(device).map_err(|e| Box::new(cpu_blocker(Kind::Device, e)))
        },
        cache,
    }
}
