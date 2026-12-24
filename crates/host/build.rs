//! Reports this package's source directory to the crates that depend on it directly, as
//! `DEP_WARPSPEC_HOST_ROOT`: the warpspec CLI embeds these sources from there for the runners
//! it builds.
//!
//! This crate builds alone, as crates.io has it, and inside a warpspec tree: the repository,
//! or the copy `warpspec check` writes. The repository holds a sibling this script reads only
//! when it is there ([package.metadata.warpspec] in Cargo.toml lists it): the generated models
//! (`../../model/gen`), which a build without the `sweep` feature lists, under
//! `cfg(warpspec_repo_models)`; with neither it lists no models

use std::path::PathBuf;

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rustc-check-cfg=cfg(warpspec_repo_models)");
    let root = PathBuf::from(
        std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR"),
    );
    println!("cargo::metadata=root={}", root.display());

    if std::env::var_os("CARGO_FEATURE_SWEEP").is_none() {
        let models = root.join("../../model/gen");
        if models.is_dir() {
            println!("cargo::rerun-if-changed={}", models.display());
            println!("cargo::rustc-cfg=warpspec_repo_models");
        }
    }
}
