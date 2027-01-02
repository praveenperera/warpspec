use super::*;
use crate::download::Digest;
use std::cell::{Cell, RefCell};
use std::process::Command;
use warpspec_cuda::nvrtc::{Candidate, NAMES, load_first};

/// The NVRTC of a mock archive, which compiles for whatever it is asked to
const MOCK: &str = "int nvrtcVersion(int *a, int *b) { *a = 77; *b = 3; return 0; }\n";

/// An NVRTC 66.9 that compiles for sm_50 and sm_70 alone
const OLD: &str = "static const int A[] = {50, 70};\n\
    int nvrtcVersion(int *a, int *b) { *a = 66; *b = 9; return 0; }\n\
    int nvrtcGetNumSupportedArchs(int *n) { *n = 2; return 0; }\n\
    int nvrtcGetSupportedArchs(int *o) { o[0] = A[0]; o[1] = A[1]; return 0; }\n";

const BUILTINS: &str = "int builtins_stand_in(void) { return 1; }\n";

/// Copies a local file in place of a download, counting the calls
struct LocalFetch {
    file: PathBuf,
    calls: Cell<u32>,
}

impl Fetch for LocalFetch {
    fn fetch(&self, _url: &str, dest: &Path) -> Result<(), String> {
        self.calls.set(self.calls.get() + 1);
        std::fs::copy(&self.file, dest)
            .map(drop)
            .map_err(|e| e.to_string())
    }
}

/// Answers every prompt with a fixed reply, keeping each question
struct Answer<'a>(bool, &'a RefCell<Vec<String>>);

impl Prompt for Answer<'_> {
    fn confirm(&mut self, message: &str) -> bool {
        self.1.borrow_mut().push(message.to_owned());
        self.0
    }
}

fn build_lib(src: &str, out: &Path) {
    let c = out.with_extension("c");
    std::fs::write(&c, src).unwrap();
    let status = Command::new("cc")
        .args(["-shared", "-fPIC", "-o"])
        .arg(out)
        .arg(&c)
        .status()
        .expect("the tests need a cc on PATH");
    assert!(status.success());
    std::fs::remove_file(c).unwrap();
}

/// Everything in an archive of NVIDIA's, with this machine's stand-ins for the libraries
fn mock_archive(dir: &Path, builtins: bool) -> (Release, LocalFetch) {
    let top = "cuda_nvrtc-linux-x86_64-77.3.1-archive";
    let pack = dir.join(format!("pack-{builtins}"));
    let lib = pack.join(top).join("lib");
    std::fs::create_dir_all(lib.join("stubs")).unwrap();
    std::fs::create_dir_all(pack.join(top).join("include")).unwrap();
    let link = |target: &str, name: &str| {
        std::os::unix::fs::symlink(target, lib.join(name)).unwrap();
    };
    build_lib(MOCK, &lib.join("libnvrtc.so.77.3.1"));
    link("libnvrtc.so.77.3.1", "libnvrtc.so.13");
    if builtins {
        build_lib(BUILTINS, &lib.join("libnvrtc-builtins.so.77.3.1"));
        link("libnvrtc-builtins.so.77.3.1", "libnvrtc-builtins.so.77.3");
    }
    for (file, body) in [
        ("LICENSE", "NVIDIA"),
        ("include/nvrtc.h", "header"),
        ("lib/libnvrtc_static.a", "static"),
        ("lib/stubs/libnvrtc.so", "stub"),
    ] {
        std::fs::write(pack.join(top).join(file), body).unwrap();
    }
    let file = dir.join(format!("mock-{builtins}.tar.gz"));
    let status = Command::new("tar")
        .arg("-czf")
        .arg(&file)
        .arg("-C")
        .args([&pack, Path::new(top)])
        .status()
        .unwrap();
    assert!(status.success());
    let release = Release {
        version: "77.3.1",
        cuda: "77.3.0",
        platform: Platform::LinuxX64,
        sha256: Digest::of_file(&file).unwrap(),
        size: std::fs::metadata(&file).unwrap().len(),
        archs: &[70, 120],
        driver_major: 0,
    };
    let calls = Cell::new(0);
    (release, LocalFetch { file, calls })
}

/// The paths under `dir`, sorted
fn tree(dir: &Path) -> Vec<String> {
    let mut out = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    while let Some(at) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(at) else {
            continue;
        };
        for entry in entries {
            let path = entry.unwrap().path();
            out.push(path.strip_prefix(dir).unwrap().display().to_string());
            if path.is_dir() && !path.is_symlink() {
                stack.push(path);
            }
        }
    }
    out.sort();
    out
}

/// A machine with a cache, a mock download and the libraries `found` before the cache's
struct Machine {
    dir: tempfile::TempDir,
    release: Release,
    fetch: LocalFetch,
    found: Vec<Candidate>,
    asked: RefCell<Vec<String>>,
}

impl Machine {
    fn new() -> Self {
        let dir = tempfile::tempdir().unwrap();
        let (release, fetch) = mock_archive(dir.path(), true);
        Self {
            dir,
            release,
            fetch,
            found: Vec::new(),
            asked: RefCell::default(),
        }
    }

    fn cache(&self) -> PathBuf {
        self.dir.path().join("cache")
    }

    fn check(&self, capability: u32, consent: Consent, answer: bool) -> Result<Nvrtc, Blocker> {
        self.offered(Offer::Release(self.release), capability, consent, answer)
    }

    fn offered(
        &self,
        offer: Offer,
        capability: u32,
        consent: Consent,
        answer: bool,
    ) -> Result<Nvrtc, Blocker> {
        let locate = |managed: &[PathBuf]| {
            let installed = managed.iter().flat_map(|dir| {
                NAMES.iter().map(|name| Candidate {
                    path: dir.join(name),
                    source: Source::Managed,
                })
            });
            load_first(
                self.found.iter().cloned().chain(installed),
                Some(capability),
            )
        };
        Setup {
            installs: &Installs::under(self.cache()),
            capability,
            offer,
            consent,
            locate: &locate,
            fetch: &self.fetch,
            prompt: &mut Answer(answer, &self.asked),
            announce: false,
        }
        .run()
    }

    /// The questions asked and the downloads made so far
    fn counts(&self) -> (usize, u32) {
        (self.asked.borrow().len(), self.fetch.calls.get())
    }
}

/// What `nvrtc/` holds once the mock archive is installed
const INSTALLED: [&str; 9] = [
    "install.lock",
    "77.3.1-linux-x86_64",
    "77.3.1-linux-x86_64/.warpspec-nvrtc",
    "77.3.1-linux-x86_64/LICENSE",
    "77.3.1-linux-x86_64/lib",
    "77.3.1-linux-x86_64/lib/libnvrtc-builtins.so.77.3",
    "77.3.1-linux-x86_64/lib/libnvrtc-builtins.so.77.3.1",
    "77.3.1-linux-x86_64/lib/libnvrtc.so.13",
    "77.3.1-linux-x86_64/lib/libnvrtc.so.77.3.1",
];

fn installed() -> Vec<String> {
    let mut paths: Vec<String> = INSTALLED.iter().map(ToString::to_string).collect();
    paths.sort();
    paths
}

/// The archive is hashed before it is read: a wrong one leaves nothing of itself behind, and the
/// right one leaves NVRTC, its builtins and the license
#[test]
fn install_checks_sha256_and_unpacks_nvrtc_beside_its_builtins() {
    let mut machine = Machine::new();
    let right = machine.release;
    machine.release.sha256 = Digest::parse_hex(&"0".repeat(64)).unwrap();
    let b = machine.check(120, Consent::Granted, true).unwrap_err();
    assert!(b.reason.contains("not the pinned"), "{b}");
    assert!(b.reason.contains("nothing was installed"), "{b}");
    assert_eq!(machine.counts(), (0, 1));
    let nvrtc = machine.cache().join("nvrtc");
    assert_eq!(tree(&nvrtc), ["install.lock"]);

    machine.release = right;
    let found = machine.check(120, Consent::Granted, true).unwrap();
    assert_eq!((found.version, found.source), ((77, 3), Source::Managed));
    assert_eq!(tree(&nvrtc), installed());
    let builtins = nvrtc.join(INSTALLED[5]);
    assert_eq!(found.builtins, builtins.display().to_string());

    // a copy that no longer loads is replaced whole
    std::fs::remove_file(nvrtc.join(INSTALLED[5])).unwrap();
    machine.check(120, Consent::Granted, true).unwrap();
    assert_eq!(tree(&nvrtc), installed());

    // an archive without the builtins is refused before anything is unpacked
    let other = Machine::new();
    let (release, fetch) = mock_archive(other.dir.path(), false);
    let bare = Machine {
        release,
        fetch,
        ..other
    };
    let b = bare.check(120, Consent::Granted, true).unwrap_err();
    assert!(
        b.reason.contains("holds no NVRTC library and builtins"),
        "{b}"
    );
    assert_eq!(tree(&bare.cache().join("nvrtc")), ["install.lock"]);
}

#[test]
fn nothing_downloads_without_consent() {
    let mut machine = Machine::new();
    let b = machine.check(120, Consent::Refused, true).unwrap_err();
    assert_eq!(machine.counts(), (0, 0));
    assert_eq!(b.kind, Kind::Device);
    assert!(b.reason.starts_with("no NVRTC"), "{b}");
    for want in [
        "--install-nvrtc",
        "WARPSPEC_INSTALL_NVRTC=1",
        "WARPSPEC_NVRTC",
        "77.3.1",
    ] {
        assert!(b.hint.contains(want), "{want}: {b}");
    }
    assert_eq!(b.subject.as_ref().unwrap().name, "--install-nvrtc");

    machine.check(120, Consent::Ask, false).unwrap_err();
    assert_eq!(machine.counts(), (1, 0));
    let sha256 = machine.release.sha256.to_string();
    let url = machine.release.url();
    for want in [&url, "77.3.1", "MB", EULA, "SHA-256", &sha256] {
        let asked = &machine.asked.borrow()[0];
        assert!(asked.contains(want), "{want}: {asked}");
    }
    assert!(!machine.cache().exists());

    // a yes installs it, and the next check finds it without asking or downloading
    let found = machine.check(120, Consent::Ask, true).unwrap();
    assert_eq!(found.version, (77, 3));
    assert_eq!(machine.counts(), (2, 1));
    machine.check(120, Consent::Refused, false).unwrap();
    assert_eq!(machine.counts(), (2, 1));

    // a broken WARPSPEC_NVRTC is the user's to fix, even with the download granted
    machine.found = vec![Candidate {
        path: "/nowhere/libnvrtc.so.13".into(),
        source: Source::Override,
    }];
    let b = machine.check(120, Consent::Granted, true).unwrap_err();
    assert!(
        b.hint.starts_with("point WARPSPEC_NVRTC at an NVRTC"),
        "{b}"
    );
    assert!(!b.hint.contains("WARPSPEC_INSTALL_NVRTC"), "{b}");
    assert!(
        b.reason
            .starts_with("WARPSPEC_NVRTC=/nowhere/libnvrtc.so.13 does not load"),
        "{b}"
    );
    assert_eq!(b.subject.unwrap().name, "WARPSPEC_NVRTC");
    assert_eq!(machine.counts(), (2, 1));
}

/// Where nothing can be downloaded, the refusal says so and nobody is asked
#[test]
fn a_download_is_offered_only_where_one_is_pinned() {
    let machine = Machine::new();
    for (offer, capability, why) in [
        (Offer::of(None, Some((13, 0)), 120), 120, "pins no NVRTC"),
        (
            Offer::of(Some(Platform::LinuxX64), Some((13, 0)), 37),
            37,
            "no NVRTC that compiles for sm_37",
        ),
    ] {
        for consent in [Consent::Ask, Consent::Granted] {
            let b = machine
                .offered(offer, capability, consent, true)
                .unwrap_err();
            assert!(b.hint.contains(why), "{b}");
            assert!(!b.hint.contains("--install-nvrtc"), "{b}");
        }
    }
    assert_eq!(machine.counts(), (0, 0));
    assert!(!machine.cache().exists());
}

/// An NVRTC found before warpspec's installs that does not compile for the GPU gives way to the
/// download when it is allowed, and is named with the GPU when it is not
#[test]
fn an_nvrtc_that_cannot_compile_for_the_gpu_gives_way_to_the_download() {
    let mut machine = Machine::new();
    let system = machine.dir.path().join("system");
    std::fs::create_dir(&system).unwrap();
    build_lib(OLD, &system.join("libnvrtc.so.13"));
    build_lib(BUILTINS, &system.join("libnvrtc-builtins.so.66.9"));
    machine.found = vec![Candidate {
        path: system.join("libnvrtc.so.13"),
        source: Source::System,
    }];

    let fits = machine.check(70, Consent::Ask, true).unwrap();
    assert_eq!((fits.version, fits.source), ((66, 9), Source::System));
    assert_eq!(machine.counts(), (0, 0));

    let why = |b: &Blocker| {
        assert!(b.reason.starts_with("found NVRTC 66.9 ("), "{b}");
        assert!(b.reason.ends_with("does not compile for sm_120"), "{b}");
        assert!(b.hint.starts_with("pass --install-nvrtc"), "{b}");
    };
    why(&machine.check(120, Consent::Refused, true).unwrap_err());
    assert_eq!(machine.counts(), (0, 0));
    why(&machine.check(120, Consent::Ask, false).unwrap_err());
    let asked = machine.asked.borrow()[0].clone();
    assert!(
        asked.contains("found NVRTC 66.9") && asked.contains("does not compile for sm_120"),
        "{asked}"
    );
    assert_eq!(machine.counts(), (1, 0));

    for consent in [Consent::Granted, Consent::Refused] {
        let found = machine.check(120, consent, true).unwrap();
        assert_eq!((found.version, found.source), ((77, 3), Source::Managed));
        assert_eq!(machine.counts(), (1, 1));
    }
}
