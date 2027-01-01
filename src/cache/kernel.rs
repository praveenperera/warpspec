//! The directories CUDA kernels are compiled into, held while a build uses one

use super::{Store, lease::SharedLayout};
use crate::device::{CudaCompiler, cuda::KernelCache};
use std::path::Path;
use warpspec_cachefile::CacheDir;

pub(super) fn kernel_dir(root: &Path, compiler: CudaCompiler) -> CacheDir {
    let area = match compiler {
        CudaCompiler::DirectPtx => "v1/ptx",
        CudaCompiler::Nvrtc => "v1/cuda",
    };
    CacheDir::under(root, area)
}

struct CudaSession<'a> {
    store: &'a Store,
    dir: CacheDir,
    layout: SharedLayout,
}

impl KernelCache for CudaSession<'_> {
    fn directory(&self) -> &CacheDir {
        &self.dir
    }

    fn written(self) {
        // the trim needs the layout to itself
        drop(self.layout);
        self.store.limits.trim(&self.store.root);
    }
}

impl Store {
    /// Bypass the cache if disabled or if the layout cannot be locked
    pub(crate) fn cuda_session(&self, compiler: CudaCompiler) -> Option<impl KernelCache + '_> {
        if !self.limits.enabled() {
            return None;
        }
        Some(CudaSession {
            store: self,
            dir: kernel_dir(&self.root, compiler),
            layout: SharedLayout::hold(&self.root).ok()?,
        })
    }
}
