//! What a GPU run compiles its kernels with, what it compiles them for and where it keeps them

use std::fmt;
use warpspec_cuda::{
    CacheDir,
    driver::{Device, Driver},
    nvrtc::Nvrtc,
};
use warpspec_lir::Blocker;

use super::DeviceStop;

/// Cache access for one GPU build, held until the compiler has finished writing
pub trait KernelCache {
    /// Directory for the selected compiler
    fn directory(&self) -> &CacheDir;

    /// Release the build's hold and apply the cache policy after a write
    fn written(self);
}

impl KernelCache for &CacheDir {
    fn directory(&self) -> &CacheDir {
        self
    }

    fn written(self) {}
}

/// Gives the NVRTC that compiles for an arch, or says why there is none
pub type FindNvrtc<'a> = dyn Fn(Arch) -> Result<Nvrtc, Box<Blocker>> + 'a;

/// What a GPU run compiles its kernels with and keeps them in
pub struct Toolchain<'a, C> {
    /// Asked only once NVRTC is to compile
    pub nvrtc: &'a FindNvrtc<'a>,
    pub cache: Option<C>,
}

impl<C: KernelCache> Toolchain<'_, C> {
    pub(super) fn directory(&self) -> Option<&CacheDir> {
        self.cache.as_ref().map(KernelCache::directory)
    }

    /// Releases the cache, which a build wrote to when `grew`
    pub(super) fn finish(self, grew: bool) {
        if let Some(cache) = self.cache
            && grew
        {
            cache.written();
        }
    }
}

/// A PTX target by its compute capability, such as 120 for sm_120
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Arch(u32);

impl Arch {
    /// The arch `sm_<digits>` names
    pub fn parse(name: &str) -> Option<Self> {
        let digits = name.strip_prefix("sm_")?;
        digits
            .bytes()
            .all(|b| b.is_ascii_digit())
            .then(|| digits.parse().ok().map(Self))?
    }

    fn of(device: &Device) -> Result<Self, DeviceStop> {
        let name = device.arch();
        Self::parse(&name)
            .ok_or_else(|| DeviceStop::Device(format!("the CUDA driver names the GPU {name}")))
    }

    pub fn capability(self) -> u32 {
        self.0
    }
}

impl fmt::Display for Arch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "sm_{}", self.0)
    }
}

/// What CUDA kernels are compiled for
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildFor {
    /// The GPU the CUDA driver numbers so, which also assembles direct PTX
    Device(usize),
    /// An arch alone, with no GPU or driver needed
    Arch(Arch),
}

/// A [`BuildFor`] found on this machine
pub(super) enum BuildTarget {
    Device(Device, Arch),
    Arch(Arch),
}

impl BuildFor {
    pub(super) fn open(self) -> Result<BuildTarget, DeviceStop> {
        match self {
            Self::Device(index) => {
                let device = Driver::load()
                    .and_then(|driver| driver.device(index))
                    .map_err(|e| DeviceStop::Device(e.to_string()))?;
                let arch = Arch::of(&device)?;
                Ok(BuildTarget::Device(device, arch))
            }
            Self::Arch(arch) => Ok(BuildTarget::Arch(arch)),
        }
    }
}

impl BuildTarget {
    pub(super) fn arch(&self) -> Arch {
        match self {
            Self::Device(_, arch) | Self::Arch(arch) => *arch,
        }
    }
}
