//! The NVRTC a CUDA check compiles with: one found on this machine or, with the user's consent,
//! NVIDIA's own downloaded into the cache
//!
//! Warpspec ships nothing of NVIDIA's. [`find`] tries what `warpspec_cuda::nvrtc` discovers,
//! with the copies already in the cache among it, and offers the download only when none of it
//! compiles for the GPU. The archive is one of those pinned in [`release`], checked against its
//! SHA-256 before anything reads it, and is installed by [`crate::cache::Installs`]. A library
//! `WARPSPEC_NVRTC` names is the user's choice, which no download replaces

mod release;

use crate::cache::Installs;
use crate::device::Arch;
use crate::download::{self, Consent, Curl, Fetch, Prompt};
use release::{EULA, Platform, Release};
use std::path::{Path, PathBuf};
use warpspec_cuda::driver::Driver;
use warpspec_cuda::nvrtc::{Loaded, Nvrtc, NvrtcError, Source};
use warpspec_lir::Blocker;
use warpspec_lir::gpu::{Kind, SubjectKind};

/// How a check may come by an NVRTC this machine lacks
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub(crate) struct Policy {
    pub(crate) consent: Consent,
    /// Whether a download is announced on stderr
    pub(crate) announce: bool,
}

impl Policy {
    /// The policy of a command line that grants the download or not, and that `talks` to a
    /// person, whom it may ask, or not
    pub(crate) fn of(granted: bool, talks: bool) -> Self {
        Self {
            consent: match (granted, talks) {
                (true, _) => Consent::Granted,
                (false, true) => Consent::Ask,
                (false, false) => Consent::Refused,
            },
            announce: talks,
        }
    }
}

/// The NVRTC that compiles for `arch`, or why there is none and how to get one
pub(crate) fn find(installs: &Installs, arch: Arch, policy: Policy) -> Result<Nvrtc, Box<Blocker>> {
    let capability = arch.capability();
    let driver = Driver::load().and_then(|driver| driver.version()).ok();
    let consent = match policy.consent {
        Consent::Ask if !download::interactive() => Consent::Refused,
        consent @ (Consent::Refused | Consent::Ask | Consent::Granted) => consent,
    };
    Setup {
        installs,
        capability,
        offer: Offer::of(Platform::current(), driver, capability),
        consent,
        locate: &|managed| Nvrtc::load_for(managed, Some(capability)),
        fetch: &Curl::Https,
        prompt: &mut download::Terminal,
        announce: policy.announce,
    }
    .run()
    .map_err(Box::new)
}

/// The NVRTC a check finds for `capability` before it offers a download
pub(crate) fn here(installs: &Installs, capability: u32) -> Result<Loaded, NvrtcError> {
    let driver = Driver::load().and_then(|driver| driver.version()).ok();
    let managed = Offer::of(Platform::current(), driver, capability).library_dirs(installs);
    Nvrtc::load_for(&managed, Some(capability))
}

/// How to get an NVRTC without warpspec's help
const TOOLKIT: &str = "install a CUDA toolkit whose NVRTC compiles for this GPU, or set \
                       WARPSPEC_NVRTC to its NVRTC library";

/// What a check can download for its GPU and driver
#[derive(Clone, Copy)]
enum Offer {
    Release(Release),
    /// No release for this platform compiles for the GPU
    NoTarget(Platform),
    /// Nothing is pinned for this platform
    NoPlatform,
}

impl Offer {
    fn of(platform: Option<Platform>, driver: Option<(i32, i32)>, capability: u32) -> Self {
        match platform {
            None => Self::NoPlatform,
            Some(platform) => release::pick(platform, driver, capability)
                .map_or(Self::NoTarget(platform), Self::Release),
        }
    }

    fn library_dirs(&self, installs: &Installs) -> Vec<PathBuf> {
        match self {
            Self::Release(release) => {
                installs.library_dirs(release.platform.name(), Some(&release.install_name()))
            }
            Self::NoTarget(platform) => installs.library_dirs(platform.name(), None),
            Self::NoPlatform => Vec::new(),
        }
    }

    /// How to get an NVRTC that discovery finds
    fn advice(&self, capability: u32) -> String {
        match self {
            Self::Release(release) => format!(
                "pass --install-nvrtc (or set WARPSPEC_INSTALL_NVRTC=1) to download NVIDIA's \
                 NVRTC {} ({} MB) into warpspec's cache; or install the CUDA toolkit (12 or \
                 later), or set WARPSPEC_NVRTC to its NVRTC library",
                release.version,
                release.megabytes()
            ),
            Self::NoTarget(_) => format!(
                "{TOOLKIT}; warpspec downloads no NVRTC that compiles for sm_{capability} here"
            ),
            Self::NoPlatform => {
                format!("{TOOLKIT}; warpspec pins no NVRTC download for this platform")
            }
        }
    }
}

/// How NVRTC is found and installed, apart from the machine it is found on
struct Setup<'a> {
    installs: &'a Installs,
    /// The GPU's compute capability, such as 120 for sm_120
    capability: u32,
    offer: Offer,
    consent: Consent,
    /// Discovery, given the library directories of the cache's installs
    locate: &'a dyn Fn(&[PathBuf]) -> Result<Loaded, NvrtcError>,
    fetch: &'a dyn Fetch,
    prompt: &'a mut dyn Prompt,
    announce: bool,
}

/// What discovery found in place of an NVRTC for the GPU
struct Lacking {
    why: String,
    /// Whether the library `WARPSPEC_NVRTC` names is the one that will not do
    chosen: bool,
}

impl Setup<'_> {
    fn run(&mut self) -> Result<Nvrtc, Blocker> {
        let lacking = match self.discover() {
            Ok(nvrtc) => return Ok(nvrtc),
            Err(lacking) => lacking,
        };
        if lacking.chosen {
            let download = match self.offer {
                Offer::Release(_) => " or download it with --install-nvrtc",
                Offer::NoTarget(_) | Offer::NoPlatform => "",
            };
            let hint = format!(
                "point WARPSPEC_NVRTC at an NVRTC that compiles for this GPU, or unset it so the \
                 check can find one{download}"
            );
            return Err(Blocker::new(Kind::Device, lacking.why, hint)
                .about(SubjectKind::Env, "WARPSPEC_NVRTC"));
        }
        let advice = self.offer.advice(self.capability);
        let blocker = |why: String, hint: String| {
            Blocker::new(Kind::Device, why, hint).about(SubjectKind::Flag, "--install-nvrtc")
        };
        let Offer::Release(release) = self.offer else {
            return Err(blocker(lacking.why, advice));
        };
        let allowed = match self.consent {
            Consent::Granted => true,
            Consent::Refused => false,
            Consent::Ask => self.prompt.confirm(&question(
                &lacking,
                &release,
                &self.installs.path(&release.install_name()),
            )),
        };
        if !allowed {
            return Err(blocker(lacking.why, advice));
        }
        self.install(&release).map_err(|why| {
            let why = format!("could not install NVRTC {}: {why}", release.version);
            blocker(why, TOOLKIT.into())
        })
    }

    /// An NVRTC on this machine that compiles for the GPU
    fn discover(&self) -> Result<Nvrtc, Lacking> {
        match (self.locate)(&self.offer.library_dirs(self.installs)) {
            Ok(Loaded { nvrtc, fits: true }) => Ok(nvrtc),
            Ok(Loaded { nvrtc, fits: false }) => Err(Lacking {
                why: format!(
                    "found {}, which does not compile for sm_{}",
                    named(&nvrtc),
                    self.capability
                ),
                chosen: nvrtc.source == Source::Override,
            }),
            Err(error) => Err(Lacking {
                why: match &error {
                    NvrtcError::Override { .. } => error.to_string(),
                    NvrtcError::Missing { .. }
                    | NvrtcError::Symbol(_)
                    | NvrtcError::Call { .. }
                    | NvrtcError::Compile { .. }
                    | NvrtcError::NoOutput => {
                        format!("no NVRTC, CUDA's runtime compiler: {error}")
                    }
                },
                chosen: matches!(error, NvrtcError::Override { .. }),
            }),
        }
    }

    fn install(&self, release: &Release) -> Result<Nvrtc, String> {
        let permit = self.installs.permit()?;
        // another check may have installed it while this one waited
        if let Ok(nvrtc) = self.discover() {
            return Ok(nvrtc);
        }
        if self.announce {
            eprintln!(
                "warpspec: downloading NVRTC {} ({} MB) from {}",
                release.version,
                release.megabytes(),
                release.url()
            );
        }
        let staged = permit.stage()?;
        let tree = release.fetch(staged.path(), self.fetch)?;
        let dir = staged.publish(&tree, &release.install_name())?;
        if self.announce {
            eprintln!(
                "warpspec: installed NVRTC {} into {}",
                release.version,
                dir.display()
            );
        }
        self.discover()
            .map_err(|lacking| format!("it is in {}, but {}", dir.display(), lacking.why))
    }
}

fn named(nvrtc: &Nvrtc) -> String {
    let (major, minor) = nvrtc.version;
    format!("NVRTC {major}.{minor} ({})", nvrtc.path)
}

/// What a person is asked before `release` is downloaded into `dir`
fn question(lacking: &Lacking, release: &Release, dir: &Path) -> String {
    format!(
        "warpspec compiles this model for the NVIDIA GPU with NVRTC, CUDA's runtime compiler: \
         {}.\nDownload NVRTC {} (CUDA {}, {} MB) from NVIDIA:\n  {}\nchecked against its pinned \
         SHA-256 {}, into {}? NVIDIA licenses it under the CUDA Toolkit EULA: {EULA}",
        lacking.why,
        release.version,
        release.cuda,
        release.megabytes(),
        release.url(),
        release.sha256,
        dir.display()
    )
}

#[cfg(all(test, unix))]
mod tests;
