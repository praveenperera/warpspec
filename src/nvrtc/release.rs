//! The NVRTC archives of NVIDIA's download server a check may install, each pinned by its
//! SHA-256

use crate::download::{Archive, Digest, Fetch};
use std::path::{Path, PathBuf};
use warpspec_cuda::nvrtc::NAMES;

/// NVIDIA's CUDA Toolkit license, which covers the redistributable NVRTC
pub(super) const EULA: &str = "https://docs.nvidia.com/cuda/eula/index.html";

/// Where NVIDIA serves its redistributable CUDA components
const REDIST: &str = "https://developer.download.nvidia.com/compute/cuda/redist";

/// A platform NVIDIA's NVRTC is pinned for
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Platform {
    LinuxX64,
    /// Server Arm, such as Grace. Jetson boards ship a toolkit of their own
    LinuxArm64,
    WindowsX64,
}

impl Platform {
    /// The platform of `arch` and `os`, which `std::env::consts` name
    fn of(arch: &str, os: &str) -> Option<Self> {
        match (arch, os) {
            ("x86_64", "linux") => Some(Self::LinuxX64),
            ("aarch64", "linux") => Some(Self::LinuxArm64),
            ("x86_64", "windows") => Some(Self::WindowsX64),
            _ => None,
        }
    }

    pub(super) fn current() -> Option<Self> {
        Self::of(std::env::consts::ARCH, std::env::consts::OS)
    }

    /// NVIDIA's name for the platform
    pub(super) fn name(self) -> &'static str {
        match self {
            Self::LinuxX64 => "linux-x86_64",
            Self::LinuxArm64 => "linux-sbsa",
            Self::WindowsX64 => "windows-x86_64",
        }
    }

    fn extension(self) -> &'static str {
        match self {
            Self::LinuxX64 | Self::LinuxArm64 => "tar.xz",
            Self::WindowsX64 => "zip",
        }
    }
}

/// One platform's pinned NVRTC archive
#[derive(Clone, Copy, Debug)]
pub(super) struct Release {
    /// NVRTC's own version, such as `12.9.86`
    pub(super) version: &'static str,
    /// The CUDA release whose manifest, `redistrib_<cuda>.json`, lists the archive
    pub(super) cuda: &'static str,
    pub(super) platform: Platform,
    /// The archive's SHA-256, from the manifest
    pub(super) sha256: Digest,
    /// The archive's bytes
    pub(super) size: u64,
    /// The compute capabilities this NVRTC compiles for, as `nvrtcGetSupportedArchs` lists
    /// them, such as 75 for sm_75
    pub(super) archs: &'static [u32],
    /// The CUDA major version a driver must run to load what this NVRTC compiles
    pub(super) driver_major: i32,
}

const ARCHS_13_5: &[u32] = &[75, 80, 86, 87, 88, 89, 90, 100, 103, 107, 110, 120, 121];
const ARCHS_12_9: &[u32] = &[
    50, 52, 53, 60, 61, 62, 70, 72, 75, 80, 86, 87, 89, 90, 100, 101, 103, 120, 121,
];

const fn nvrtc_13_5(platform: Platform, sha256: &str, size: u64) -> Release {
    Release {
        version: "13.5.37",
        cuda: "13.5.0",
        platform,
        sha256: pinned(sha256),
        size,
        archs: ARCHS_13_5,
        driver_major: 13,
    }
}

const fn nvrtc_12_9(platform: Platform, sha256: &str, size: u64) -> Release {
    Release {
        version: "12.9.86",
        cuda: "12.9.1",
        platform,
        sha256: pinned(sha256),
        size,
        archs: ARCHS_12_9,
        driver_major: 12,
    }
}

const fn pinned(sha256: &str) -> Digest {
    match Digest::parse_hex(sha256) {
        Some(digest) => digest,
        None => panic!("a pinned SHA-256 is 64 hex digits"),
    }
}

/// The pinned archives, newest NVRTC first, from NVIDIA's `redistrib_13.5.0.json` and
/// `redistrib_12.9.1.json`
pub(super) const RELEASES: [Release; 6] = [
    nvrtc_13_5(
        Platform::LinuxX64,
        "aa4df05e6d97304a1443af87690f20a7a38b0fef4169d34cf30c860ba5ee28fa",
        76_824_476,
    ),
    nvrtc_13_5(
        Platform::LinuxArm64,
        "588d2d429bb96ad86826ba4237fafa81d2611568229f8f0d0cb5b738df02f9b8",
        71_796_728,
    ),
    nvrtc_13_5(
        Platform::WindowsX64,
        "45d0e8df96de8c78e4d6bbc7dbed3f025b11e551a72595959daaabdb879278da",
        345_771_129,
    ),
    nvrtc_12_9(
        Platform::LinuxX64,
        "82913658363892dbc0f2638b070476234476e06e084fed60db861cb7e161a6af",
        114_231_976,
    ),
    nvrtc_12_9(
        Platform::LinuxArm64,
        "fb2d50c791465f333fc2236d2419170cf7a7886f48dd9b967a10f8233c686029",
        53_265_740,
    ),
    nvrtc_12_9(
        Platform::WindowsX64,
        "1aa0644fa53c8ca34cdc73db17bcc73530557bdd3f582c7bfdbd7916c8b48f65",
        314_608_748,
    ),
];

/// The newest release for `platform` that compiles for compute capability `capability` and whose
/// kernels a driver running CUDA `driver` (major, minor) loads. With a driver too old for every
/// such release, or of unknown version, the one that needs the oldest driver
pub(super) fn pick(
    platform: Platform,
    driver: Option<(i32, i32)>,
    capability: u32,
) -> Option<Release> {
    let mut fitting = RELEASES
        .into_iter()
        .filter(|r| r.platform == platform && r.archs.contains(&capability));
    let loads = |r: &Release| driver.is_some_and(|(major, _)| major >= r.driver_major);
    fitting.clone().find(loads).or_else(|| fitting.next_back())
}

impl Release {
    /// The directory the archive holds everything under
    fn top(&self) -> String {
        format!(
            "cuda_nvrtc-{}-{}-archive",
            self.platform.name(),
            self.version
        )
    }

    pub(super) fn url(&self) -> String {
        let (platform, extension) = (self.platform.name(), self.platform.extension());
        format!("{REDIST}/cuda_nvrtc/{platform}/{}.{extension}", self.top())
    }

    /// The archive's size, rounded up to whole megabytes
    pub(super) fn megabytes(&self) -> u64 {
        self.size.div_ceil(1 << 20)
    }

    /// The name of its install, which keeps the platforms that share a cache apart
    pub(super) fn install_name(&self) -> String {
        format!("{}-{}", self.version, self.platform.name())
    }

    /// Downloads the archive into `scratch`, checks it against the pin and only then unpacks
    /// NVRTC, its builtins and the license. Returns the directory that holds them
    pub(super) fn fetch(&self, scratch: &Path, fetch: &dyn Fetch) -> Result<PathBuf, String> {
        let url = self.url();
        let path = scratch.join(format!("nvrtc.{}", self.platform.extension()));
        fetch.fetch(&url, &path)?;
        let got = Digest::of_file(&path)?;
        if got != self.sha256 {
            return Err(format!(
                "{url} has SHA-256 {got}, not the pinned {}; nothing was installed",
                self.sha256
            ));
        }

        let archive = Archive(&path);
        let top = self.top();
        let entries = archive.entries()?;
        let kept: Vec<&str> = entries
            .iter()
            .map(|entry| entry.trim_end())
            .filter(|entry| is_kept(entry, &top))
            .collect();
        let names = || kept.iter().filter_map(|entry| entry.rsplit('/').next());
        if !names().any(|n| NAMES.contains(&n)) || !names().any(|n| n.contains("builtins")) {
            return Err(format!(
                "{url} holds no NVRTC library and builtins under {top}/"
            ));
        }
        let unpacked = scratch.join("unpacked");
        std::fs::create_dir(&unpacked)
            .map_err(|e| format!("create {}: {e}", unpacked.display()))?;
        archive.unpack_only(&kept, &unpacked)?;
        Ok(unpacked.join(top))
    }
}

/// Whether the archive entry `entry` is unpacked: NVRTC or its builtins, with their links, from
/// the library directory, or NVIDIA's license. Headers, static and import libraries, stubs and
/// the `.alt` builds stay in the archive
fn is_kept(entry: &str, top: &str) -> bool {
    let Some(rest) = entry.strip_prefix(top).and_then(|r| r.strip_prefix('/')) else {
        return false;
    };
    if rest == "LICENSE" {
        return true;
    }
    let Some(name) = ["lib/", "bin/x64/", "bin/"]
        .iter()
        .find_map(|dir| rest.strip_prefix(dir))
        .filter(|name| !name.contains('/'))
    else {
        return false;
    };
    let linux = name.starts_with("libnvrtc.so") || name.starts_with("libnvrtc-builtins.so");
    let windows = (name.starts_with("nvrtc64_") || name.starts_with("nvrtc-builtins64_"))
        && name.ends_with(".dll")
        && !name.contains(".alt.");
    linux || windows
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pinned_releases_are_nvidia_s_for_each_shipped_platform() {
        for (platform, extension) in [
            ("linux-x86_64", "tar.xz"),
            ("linux-sbsa", "tar.xz"),
            ("windows-x86_64", "zip"),
        ] {
            let on: Vec<_> = RELEASES
                .iter()
                .filter(|r| r.platform.name() == platform)
                .collect();
            let versions: Vec<_> = on.iter().map(|r| r.version).collect();
            assert_eq!(versions, ["13.5.37", "12.9.86"], "{platform}");
            for r in on {
                assert_eq!(
                    r.url(),
                    format!(
                        "https://developer.download.nvidia.com/compute/cuda/redist/cuda_nvrtc/\
                         {platform}/cuda_nvrtc-{platform}-{}-archive.{extension}",
                        r.version
                    )
                );
                let minor = &r.version[..r.version.rfind('.').unwrap()];
                assert!(r.cuda.starts_with(minor), "{} {}", r.cuda, r.version);
            }
        }
        for (i, a) in RELEASES.iter().enumerate() {
            for b in &RELEASES[i + 1..] {
                assert!(a.url() != b.url() && a.sha256 != b.sha256);
            }
        }
        let named = |arch, os| Platform::of(arch, os).map(Platform::name);
        assert_eq!(named("x86_64", "linux"), Some("linux-x86_64"));
        assert_eq!(named("aarch64", "linux"), Some("linux-sbsa"));
        assert_eq!(named("x86_64", "windows"), Some("windows-x86_64"));
        assert_eq!(named("aarch64", "macos"), None);
        assert_eq!(named("aarch64", "windows"), None);
    }

    #[test]
    fn the_driver_and_gpu_pick_the_release() {
        let v = |driver, cap| pick(Platform::LinuxX64, driver, cap).map(|r| r.version);
        assert_eq!(v(Some((13, 0)), 120), Some("13.5.37"));
        assert_eq!(v(Some((13, 2)), 75), Some("13.5.37"));
        // CUDA 13 dropped Pascal and Volta
        assert_eq!(v(Some((13, 0)), 61), Some("12.9.86"));
        assert_eq!(v(Some((13, 0)), 70), Some("12.9.86"));
        // a CUDA 12 driver cannot load CUDA 13's kernels
        assert_eq!(v(Some((12, 4)), 120), Some("12.9.86"));
        assert_eq!(v(None, 120), Some("12.9.86"));
        assert_eq!(v(Some((11, 8)), 86), Some("12.9.86"));
        // CUDA 13 renamed sm_101 to sm_110
        assert_eq!(v(Some((13, 0)), 101), Some("12.9.86"));
        assert_eq!(v(Some((13, 0)), 110), Some("13.5.37"));
        for capability in [85, 37] {
            assert_eq!(v(Some((13, 0)), capability), None);
            assert_eq!(v(None, capability), None);
        }
        let windows = pick(Platform::WindowsX64, Some((13, 1)), 120).unwrap();
        assert_eq!(windows.platform, Platform::WindowsX64);
    }

    #[test]
    fn only_nvrtc_its_builtins_and_the_license_are_unpacked() {
        let top = "cuda_nvrtc-linux-x86_64-12.9.86-archive";
        let keep = [
            "LICENSE",
            "lib/libnvrtc.so",
            "lib/libnvrtc.so.12",
            "lib/libnvrtc.so.12.9.86",
            "lib/libnvrtc-builtins.so",
            "lib/libnvrtc-builtins.so.12.9",
            "lib/libnvrtc-builtins.so.12.9.86",
            "bin/nvrtc64_120_0.dll",
            "bin/nvrtc-builtins64_129.dll",
            "bin/x64/nvrtc64_130_0.dll",
            "bin/x64/nvrtc-builtins64_135.dll",
        ];
        let skip = [
            "",
            "lib/",
            "lib/../libnvrtc.so",
            "lib/stubs/libnvrtc.so",
            "lib/libnvrtc.alt.so.12",
            "lib/libnvrtc-builtins.alt.so.12.9.86",
            "lib/libnvrtc_static.a",
            "lib/libnvrtc-builtins_static.a",
            "lib/x64/nvrtc.lib",
            "bin/nvrtc64_120_0.alt.dll",
            "include/nvrtc.h",
            "pkg-config/nvrtc-12.9.pc",
        ];
        for entry in keep {
            assert!(is_kept(&format!("{top}/{entry}"), top), "{entry}");
        }
        for entry in skip {
            assert!(!is_kept(&format!("{top}/{entry}"), top), "{entry}");
        }
        assert!(!is_kept("elsewhere/lib/libnvrtc.so.12", top));
        assert!(!is_kept(&format!("{top}x/lib/libnvrtc.so.12"), top));
    }
}
