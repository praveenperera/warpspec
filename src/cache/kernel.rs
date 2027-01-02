//! The directories CUDA kernels are compiled into, held while a build uses one

use super::{Store, lease::SharedLayout};
use crate::device::{CudaCompiler, cuda::KernelCache};
use std::path::Path;
use warpspec_cachefile::CacheDir;

/// The directory under the cache root that holds the kernels of `compiler`
pub(super) const fn kernel_place(compiler: CudaCompiler) -> &'static str {
    match compiler {
        CudaCompiler::DirectPtx => "v1/ptx",
        CudaCompiler::Nvrtc => "v1/cuda",
    }
}

pub(super) fn kernel_dir(root: &Path, compiler: CudaCompiler) -> CacheDir {
    CacheDir::under(root, kernel_place(compiler))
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
        self.store.limits.trim(self.layout.release());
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
