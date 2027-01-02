//! The GPU a check would run on, or why there is none

use super::{Mark, line};
use crate::cache::Installs;
use crate::dispatch::eligibility::{Platform, cuda_device, no_gpu_env, probe_device};
use serde::Serialize;
use warpspec_cuda::{
    driver::DeviceInfo,
    nvrtc::{self, NvrtcError},
};

#[derive(Serialize)]
pub(super) struct Gpu {
    ok: bool,
    backend: Kind,
    device: Option<String>,
    /// The PTX target, such as `sm_120`, for an NVIDIA GPU
    arch: Option<String>,
    /// The CUDA driver's API version, for an NVIDIA GPU
    driver: Option<String>,
    /// NVRTC, which compiles what warpspec's own PTX does not cover. None where there is no
    /// NVIDIA GPU
    nvrtc: Option<Nvrtc>,
    error: Option<String>,
}

/// The GPU backend this platform has: Metal on macOS, CUDA elsewhere
#[derive(Clone, Copy, Debug, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
enum Kind {
    Metal,
    Cuda,
    None,
}

#[derive(Serialize)]
struct Nvrtc {
    ok: bool,
    version: Option<String>,
    path: Option<String>,
    source: Option<&'static str>,
    error: Option<String>,
}

impl Gpu {
    pub(super) fn here(installs: Option<&Installs>, hints: &mut Vec<String>) -> Self {
        if let Some(off) = no_gpu_env() {
            return Self::none(off.reason);
        }
        if cfg!(target_os = "macos") {
            return match probe_device(Platform::Metal, None) {
                Ok(device) => Self {
                    ok: true,
                    backend: Kind::Metal,
                    device: Some(device),
                    arch: None,
                    driver: None,
                    nvrtc: None,
                    error: None,
                },
                Err(why) => Self::none(why.reason),
            };
        }
        let (driver, device) = match cuda_device() {
            Ok(found) => found,
            Err(e) if e.is_no_device() => {
                return Self::none("no NVIDIA GPU found by the CUDA driver".to_owned());
            }
            Err(e) => {
                hints.push(
                    "check the NVIDIA driver: `nvidia-smi` should list the GPU, and its library \
                     should match the loaded kernel module"
                        .to_owned(),
                );
                return Self::none(format!("the CUDA driver cannot use the GPU: {e}"));
            }
        };
        let version = driver.version();
        Self {
            ok: version.is_ok(),
            backend: Kind::Cuda,
            arch: Some(device.arch()),
            nvrtc: Some(Nvrtc::for_device(&device, installs, hints)),
            device: Some(device.name),
            error: version.as_ref().err().map(ToString::to_string),
            driver: version
                .ok()
                .map(|(major, minor)| format!("{major}.{minor}")),
        }
    }

    fn none(error: String) -> Self {
        Self {
            ok: false,
            backend: Kind::None,
            device: None,
            arch: None,
            driver: None,
            nvrtc: None,
            error: Some(error),
        }
    }

    pub(super) fn print(&self) {
        let or = |text: &Option<String>, none: &str| text.clone().unwrap_or(none.to_owned());
        let device = or(&self.device, "unknown device");
        match self.backend {
            Kind::Metal => line(Mark::Ok, &format!("GPU: Metal, {device}")),
            Kind::Cuda => line(
                Mark::optional(self.ok),
                &format!(
                    "GPU: NVIDIA {device} ({}), CUDA driver {}",
                    or(&self.arch, "unknown arch"),
                    or(&self.driver, "not loaded")
                ),
            ),
            Kind::None => line(
                Mark::Without,
                &format!(
                    "GPU: none ({}); checks run on the CPU",
                    or(&self.error, "not found")
                ),
            ),
        }
        let Some(nvrtc) = &self.nvrtc else { return };
        match (&nvrtc.version, &nvrtc.error) {
            (Some(version), None) => line(
                Mark::Ok,
                &format!(
                    "NVRTC {version} ({}, {})",
                    or(&nvrtc.path, "?"),
                    nvrtc.source.unwrap_or("?")
                ),
            ),
            (_, e) => line(Mark::Without, &format!("NVRTC: {}", or(e, "not found"))),
        }
    }
}

impl Nvrtc {
    /// The NVRTC a check on `device` would compile with
    fn for_device(
        device: &DeviceInfo,
        installs: Option<&Installs>,
        hints: &mut Vec<String>,
    ) -> Self {
        let (major, minor) = device.cc;
        let found = match (u32::try_from(major * 10 + minor), installs) {
            (Ok(capability), Some(installs)) => crate::nvrtc::here(installs, capability),
            (capability, _) => nvrtc::Nvrtc::load_for(&[], capability.ok()),
        };
        let found = Self::of(found, &device.arch());
        let asked = std::env::var_os("WARPSPEC_CUDA_BACKEND").is_some_and(|v| v == "nvrtc");
        if asked && !found.ok {
            hints.push(
                "WARPSPEC_CUDA_BACKEND=nvrtc needs an NVRTC that compiles for this GPU: install a \
                 CUDA toolkit that has one, set WARPSPEC_NVRTC to its library or pass \
                 --install-nvrtc to a check, or unset \
                 WARPSPEC_CUDA_BACKEND, as warpspec writes the kernels itself by default"
                    .to_owned(),
            );
        }
        found
    }

    fn of(loaded: Result<nvrtc::Loaded, NvrtcError>, arch: &str) -> Self {
        match loaded {
            Ok(nvrtc::Loaded { nvrtc, fits }) => {
                let version = format!("{}.{}", nvrtc.version.0, nvrtc.version.1);
                Self {
                    ok: fits,
                    error: (!fits).then(|| format!("NVRTC {version} does not compile for {arch}")),
                    version: Some(version),
                    source: Some(nvrtc.source.name()),
                    path: Some(nvrtc.path),
                }
            }
            Err(e) => Self {
                ok: false,
                version: None,
                path: None,
                source: None,
                error: Some(e.to_string()),
            },
        }
    }
}
