//! The directories GPU kernels are compiled into, held while a build uses one

use super::{Store, lease::SharedLayout};
use crate::device::{Backend, CudaCompiler, toolchain::KernelCache};
use std::path::Path;
use warpspec_cachefile::CacheDir;

/// The directory under the cache root that holds the kernels of `backend`
pub(super) const fn kernel_place(backend: Backend) -> &'static str {
    match backend {
        Backend::Metal => "v1/metal",
        Backend::Cuda(CudaCompiler::DirectPtx) => "v1/ptx",
        Backend::Cuda(CudaCompiler::Nvrtc) => "v1/cuda",
    }
}

pub(super) fn kernel_dir(root: &Path, backend: Backend) -> CacheDir {
    CacheDir::under(root, kernel_place(backend))
}

pub(crate) struct KernelSession<'a> {
    store: &'a Store,
    dir: CacheDir,
    layout: SharedLayout,
}

impl KernelCache for KernelSession<'_> {
    fn directory(&self) -> &CacheDir {
        &self.dir
    }

    fn written(self) {
        self.store.limits.trim(self.layout.release());
    }
}

impl Store {
    /// Bypass the cache if disabled or if the layout cannot be locked
    pub(crate) fn kernel_session(&self, backend: Backend) -> Option<KernelSession<'_>> {
        if !self.limits.enabled() {
            return None;
        }
        Some(KernelSession {
            store: self,
            dir: kernel_dir(&self.root, backend),
            layout: SharedLayout::hold(&self.root).ok()?,
        })
    }
}
