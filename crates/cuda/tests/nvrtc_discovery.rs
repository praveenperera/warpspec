//! Loading NVRTC with the builtins library it opens when it compiles: a stand-in NVRTC built
//! with this machine's C compiler shows the builtins must sit beside it (or on the loader's
//! path), and a real NVRTC, when one is installed, compiles after being loaded from a
//! directory of its own with its builtins beside it

#![cfg(unix)]

use std::path::{Path, PathBuf};
use std::process::Command;

use warpspec_cuda::compile::options;
use warpspec_cuda::nvrtc::{Candidate, Nvrtc, NvrtcError, Source, builtins_name, load_first};

/// Builds `src` into the shared library `out` with `cc`, or None when there is no `cc`
fn build(src: &str, dir: &Path, out: &Path) -> Option<()> {
    let c = dir.join("src.c");
    std::fs::write(&c, src).unwrap();
    let st = Command::new("cc")
        .args(["-shared", "-fPIC", "-o"])
        .arg(out)
        .arg(&c)
        .status()
        .ok()?;
    assert!(st.success(), "cc failed");
    Some(())
}

/// A stand-in NVRTC whose `nvrtcVersion` reports 77.3, a version no real NVRTC has, so no
/// real builtins library can answer for it
const FAKE: &str =
    "int nvrtcVersion(int *major, int *minor) { *major = 77; *minor = 3; return 0; }\n";

#[test]
fn a_library_needs_its_builtins_beside_it() {
    let dir = tempfile::tempdir().unwrap();
    let lib = dir.path().join("libnvrtc.so.13");
    if build(FAKE, dir.path(), &lib).is_none() {
        eprintln!("skipped: no cc on this machine");
        return;
    }
    let name = builtins_name(77, 3);
    assert_eq!(name, "libnvrtc-builtins.so.77.3");

    let why = Nvrtc::open(&lib, Source::Managed).expect_err("no builtins yet");
    assert!(
        why.contains("NVRTC 77.3 loaded, but not its builtins libnvrtc-builtins.so.77.3"),
        "{why}"
    );

    build(
        "int builtins_stand_in(void) { return 1; }\n",
        dir.path(),
        &dir.path().join(&name),
    )
    .unwrap();
    let n = Nvrtc::open(&lib, Source::Managed).expect("the builtins are beside it now");
    assert_eq!(n.version, (77, 3));
    assert_eq!(n.source, Source::Managed);
    assert_eq!(n.path, lib.display().to_string());
    assert_eq!(n.builtins, dir.path().join(&name).display().to_string());

    // a library without nvrtcVersion is not an NVRTC
    let other = dir.path().join("libother.so");
    build(
        "int something_else(void) { return 0; }\n",
        dir.path(),
        &other,
    )
    .unwrap();
    let why = Nvrtc::open(&other, Source::Python).expect_err("not an NVRTC");
    assert!(
        why.contains("not an NVRTC") && why.contains("nvrtcVersion"),
        "{why}"
    );
}

/// A stand-in NVRTC `major.minor` in a directory of its own, with its builtins, compiling for
/// the compute capabilities `archs`
fn stand_in(root: &Path, major: i32, minor: i32, archs: &[u32]) -> Option<PathBuf> {
    let dir = root.join(format!("nvrtc-{major}.{minor}"));
    std::fs::create_dir_all(&dir).unwrap();
    let list: Vec<String> = archs.iter().map(u32::to_string).collect();
    let src = format!(
        "static const int A[] = {{{}}};\n\
         int nvrtcVersion(int *a, int *b) {{ *a = {major}; *b = {minor}; return 0; }}\n\
         int nvrtcGetNumSupportedArchs(int *n) {{ *n = {}; return 0; }}\n\
         int nvrtcGetSupportedArchs(int *out) {{ for (int i = 0; i < {}; i++) out[i] = A[i]; return 0; }}\n",
        list.join(", "),
        archs.len(),
        archs.len()
    );
    let lib = dir.join("libnvrtc.so.13");
    build(&src, &dir, &lib)?;
    build(
        "int builtins_stand_in(void) { return 1; }\n",
        &dir,
        &dir.join(builtins_name(major, minor)),
    )?;
    Some(lib)
}

/// Discovery takes the first library that compiles for the GPU, passing over one that loads
/// but has dropped its architecture, and over one that is no NVRTC at all; with none that
/// compiles for it, the first that loads, marked as not fitting
#[test]
fn discovery_passes_over_an_nvrtc_that_cannot_compile_for_the_gpu() {
    let root = tempfile::tempdir().unwrap();
    let Some(new) = stand_in(root.path(), 77, 5, &[75, 120]) else {
        eprintln!("skipped: no cc on this machine");
        return;
    };
    let old = stand_in(root.path(), 66, 9, &[50, 70, 120]).unwrap();
    let junk = root.path().join("libnvrtc.so.12");
    build("int x(void) { return 0; }\n", root.path(), &junk).unwrap();
    let missing = root.path().join("absent/libnvrtc.so.13");
    let cands = |paths: &[&Path]| -> Vec<Candidate> {
        paths
            .iter()
            .map(|p| Candidate {
                path: p.to_path_buf(),
                source: Source::Managed,
            })
            .collect()
    };

    let l = load_first(cands(&[&missing, &junk, &new, &old]), Some(70)).unwrap();
    assert!(l.fits);
    assert_eq!(l.nvrtc.version, (66, 9));
    let l = load_first(cands(&[&new, &old]), Some(120)).unwrap();
    assert_eq!((l.nvrtc.version, l.fits), ((77, 5), true));
    let l = load_first(cands(&[&new, &old]), None).unwrap();
    assert_eq!((l.nvrtc.version, l.fits), ((77, 5), true));
    // none compiles for sm_10: the first that loads, which the compile then refuses by name
    let l = load_first(cands(&[&junk, &new, &old]), Some(10)).unwrap();
    assert_eq!((l.nvrtc.version, l.fits), ((77, 5), false));

    match load_first(cands(&[&missing, &junk]), Some(70)) {
        Err(NvrtcError::Missing { tried, searched }) => {
            assert_eq!(searched, [root.path().join("absent")]);
            assert_eq!(tried.len(), 1, "{tried:?}");
            assert!(tried[0].contains("not an NVRTC"), "{tried:?}");
        }
        r => panic!("{r:?}"),
    }
}

/// The NVRTC installed on this machine, loaded through links in a directory of its own, takes
/// the builtins linked beside it and compiles a kernel; skipped without an NVRTC at a path
#[test]
fn an_installed_nvrtc_compiles_from_a_directory_of_its_own() {
    let found = match Nvrtc::load() {
        Ok(n) => n,
        Err(e @ NvrtcError::Missing { .. }) => {
            eprintln!("skipped: {e}");
            return;
        }
        Err(e) => panic!("{e}"),
    };
    let lib = PathBuf::from(&found.path);
    let name = builtins_name(found.version.0, found.version.1);
    let Some(builtins) = lib.parent().map(|d| d.join(&name)).filter(|p| p.is_file()) else {
        eprintln!("skipped: NVRTC {} has no {name} beside it", found.path);
        return;
    };
    let dir = tempfile::tempdir().unwrap();
    let file = lib.file_name().unwrap();
    std::os::unix::fs::symlink(&lib, dir.path().join(file)).unwrap();
    std::os::unix::fs::symlink(&builtins, dir.path().join(&name)).unwrap();

    let n = Nvrtc::open(&dir.path().join(file), Source::Managed).unwrap();
    assert_eq!(n.version, found.version);
    assert_eq!(n.builtins, dir.path().join(&name).display().to_string());
    let archs = n.supported_archs().unwrap();
    let arch = format!("sm_{}", archs.last().unwrap());
    let out = n
        .compile(
            "extern \"C\" __global__ void bump(unsigned *x) { x[threadIdx.x] += 1; }\n",
            "bump.cu",
            &options(&arch),
        )
        .unwrap();
    assert!(out.cubin.is_some_and(|c| c.starts_with(b"\x7fELF")));
}
