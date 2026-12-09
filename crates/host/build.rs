//! Reports this package's source directory to the crates that depend on it directly, as
//! `DEP_WARPSPEC_HOST_ROOT`: the warpspec CLI embeds these sources from there for the runners
//! it builds.
//!
//! This crate builds alone, as crates.io has it, and inside a warpspec tree: the repository,
//! or the copy `warpspec check` writes. A tree may hold two siblings this script reads only
//! when they are there ([package.metadata.warpspec] in Cargo.toml lists them):
//! - the repository's generated models (`../../model/gen`), which a build without the `sweep`
//!   feature lists, under `cfg(warpspec_repo_models)`; with neither it lists no models
//! - the cuda-oxide kernels' PTX (`../kernels/ptx`), which the `gpu` feature embeds through
//!   `WARPSPEC_KERNELS_PTX`; crates.io has no kernel crate, so a `gpu` build stops here
//!   without it

use std::path::PathBuf;

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rustc-check-cfg=cfg(warpspec_repo_models)");
    let root = PathBuf::from(
        std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR"),
    );
    println!("cargo::metadata=root={}", root.display());

    let feature = |name: &str| std::env::var_os(format!("CARGO_FEATURE_{name}")).is_some();
    if !feature("SWEEP") {
        let models = root.join("../../model/gen");
        if models.is_dir() {
            println!("cargo::rerun-if-changed={}", models.display());
            println!("cargo::rustc-cfg=warpspec_repo_models");
        }
    }
    if feature("GPU") {
        let ptx = root.join("../kernels/ptx/tla_gpu.sm_120.ptx");
        if !ptx.is_file() {
            println!(
                "cargo::error=the gpu feature embeds the cuda-oxide kernels' PTX, {}, which only the warpspec repository and the GPU tree `warpspec check` writes hold",
                ptx.display()
            );
            return;
        }
        println!("cargo::rerun-if-changed={}", ptx.display());
        println!("cargo::rustc-env=WARPSPEC_KERNELS_PTX={}", ptx.display());
    }
}
