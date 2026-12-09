//! What to tell someone whose NVIDIA check needs an NVRTC it does not have. Every hint that
//! names a way to get NVRTC (the check's blockers, a compile that refuses the GPU, `doctor`)
//! comes from [`Situation::advice`], so none offers a download or a compiler the check would
//! not then use

use crate::nvrtc_install::NvrtcRelease;

/// Whether the CUDA backend setting lets a check compile with NVRTC at all
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Route {
    /// The default, which takes NVRTC for what direct PTX refuses, or
    /// `WARPSPEC_CUDA_BACKEND=nvrtc`
    Nvrtc,
    /// `WARPSPEC_CUDA_BACKEND=ptx` or `oxide`, neither of which compiles with NVRTC, or a value
    /// naming no backend
    NvrtcOff,
    /// A check whose liveness pass CUDA runs only with the direct PTX backend's kernels, so no
    /// NVRTC can run it whatever the backend
    LivenessNeedsPtx,
}

/// Who picks the NVRTC a check loads
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Picker {
    /// Discovery, which a download can add to
    Discovery,
    /// `WARPSPEC_NVRTC`, the only NVRTC tried, which nothing is downloaded in place of
    Override,
}

impl Picker {
    /// `WARPSPEC_NVRTC` set and not empty overrides discovery, as `nvrtc::candidates` reads it
    pub fn from_env() -> Self {
        if std::env::var_os("WARPSPEC_NVRTC").is_some_and(|v| !v.is_empty()) {
            Self::Override
        } else {
            Self::Discovery
        }
    }
}

/// Everything the advice depends on
#[derive(Clone, Copy, Debug)]
pub struct Situation<'a> {
    pub route: Route,
    pub picker: Picker,
    /// The release a check would download for this GPU and driver, when one compiles for it
    pub download: Option<&'a NvrtcRelease>,
}

impl Situation<'static> {
    /// The situation of a check on the GPU of compute capability `capability` (None when
    /// unknown), on this machine's driver, with `WARPSPEC_NVRTC` as set now
    pub fn here(route: Route, capability: Option<u32>) -> Self {
        Self {
            route,
            picker: Picker::from_env(),
            download: crate::nvrtc_install::offered(capability),
        }
    }
}

impl Situation<'_> {
    /// How to get an NVRTC that compiles for the GPU, as one clause
    pub fn advice(&self) -> String {
        if self.route == Route::LivenessNeedsPtx {
            return "check on the CPU, as CUDA runs the liveness pass only with the direct PTX backend's kernels, which no NVRTC replaces".to_string();
        }
        let get = match (self.picker, self.download) {
            (Picker::Override, Some(_)) => {
                "point WARPSPEC_NVRTC at an NVRTC that compiles for this GPU, or unset it so the check can find one or download it with --install-nvrtc".to_string()
            }
            (Picker::Override, None) => {
                "point WARPSPEC_NVRTC at an NVRTC that compiles for this GPU, or unset it so the check can find one".to_string()
            }
            (Picker::Discovery, Some(release)) => format!(
                "pass --install-nvrtc (or set WARPSPEC_INSTALL_NVRTC=1) to download NVIDIA's NVRTC {} ({} MB) into warpspec's cache; or install the CUDA toolkit (12 or later), or set WARPSPEC_NVRTC to its NVRTC library",
                release.version,
                release.megabytes()
            ),
            (Picker::Discovery, None) => {
                "install a CUDA toolkit whose NVRTC compiles for this GPU, or set WARPSPEC_NVRTC to its NVRTC library".to_string()
            }
        };
        match self.route {
            Route::Nvrtc | Route::LivenessNeedsPtx => get,
            Route::NvrtcOff => format!(
                "unset WARPSPEC_CUDA_BACKEND (or set it to nvrtc) so the check can compile with NVRTC, and {get}"
            ),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Picker, Route, Situation};
    use crate::nvrtc_install::RELEASES;

    /// Each situation gets advice the check would follow: no download where it would not
    /// make one, and no NVRTC step where the backend never compiles with it
    #[test]
    fn the_advice_names_only_what_the_check_would_do() {
        let release = &RELEASES[0];
        let advice = |route, picker, download| {
            Situation {
                route,
                picker,
                download,
            }
            .advice()
        };

        // the normal fallback: a pinned release fits, so the download is named with its size
        let normal = advice(Route::Nvrtc, Picker::Discovery, Some(release));
        assert!(normal.starts_with("pass --install-nvrtc"), "{normal}");
        assert!(normal.contains(release.version), "{normal}");
        assert!(normal.contains("WARPSPEC_INSTALL_NVRTC=1"), "{normal}");
        assert!(!normal.contains("WARPSPEC_CUDA_BACKEND"), "{normal}");

        // sm_37: no pinned release compiles for it, so only a toolkit helps
        let kepler = advice(Route::Nvrtc, Picker::Discovery, None);
        assert_eq!(
            kepler,
            "install a CUDA toolkit whose NVRTC compiles for this GPU, or set WARPSPEC_NVRTC to its NVRTC library"
        );

        // WARPSPEC_NVRTC: never replaced by a download, so the override comes first
        let overridden = advice(Route::Nvrtc, Picker::Override, Some(release));
        assert!(
            overridden.starts_with("point WARPSPEC_NVRTC"),
            "{overridden}"
        );
        assert!(
            !overridden.contains("WARPSPEC_INSTALL_NVRTC"),
            "{overridden}"
        );
        let overridden = advice(Route::Nvrtc, Picker::Override, None);
        assert!(!overridden.contains("--install-nvrtc"), "{overridden}");

        // sm_61 under WARPSPEC_CUDA_BACKEND=ptx: NVRTC helps only once the backend allows it
        let ptx = advice(Route::NvrtcOff, Picker::Discovery, Some(release));
        assert!(
            ptx.starts_with("unset WARPSPEC_CUDA_BACKEND (or set it to nvrtc)"),
            "{ptx}"
        );
        assert!(ptx.ends_with(&normal), "{ptx}");
        let ptx_kepler = advice(Route::NvrtcOff, Picker::Discovery, None);
        assert!(ptx_kepler.ends_with(&kepler), "{ptx_kepler}");
        assert!(!ptx_kepler.contains("--install-nvrtc"), "{ptx_kepler}");

        // a liveness check: NVRTC cannot run its pass, so neither a download nor a backend
        // change is offered
        for picker in [Picker::Discovery, Picker::Override] {
            let live = advice(Route::LivenessNeedsPtx, picker, Some(release));
            assert_eq!(
                live,
                "check on the CPU, as CUDA runs the liveness pass only with the direct PTX backend's kernels, which no NVRTC replaces"
            );
        }
    }
}
