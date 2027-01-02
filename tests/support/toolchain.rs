//! The CUDA toolchain of a test that runs the device boundary itself: the NVRTC installed on
//! this machine, which nothing here downloads

use crate::device::{
    cpu_blocker,
    toolchain::{KernelCache, Toolchain},
};
use warpspec_cuda::nvrtc::Nvrtc;
use warpspec_lir::gpu::Kind;

pub fn installed<C: KernelCache>(cache: Option<C>) -> Toolchain<'static, C> {
    Toolchain {
        nvrtc: &|arch| {
            Nvrtc::load_for(&[], Some(arch.capability()))
                .map(|loaded| loaded.nvrtc)
                .map_err(|e| Box::new(cpu_blocker(Kind::Device, e)))
        },
        cache,
    }
}
