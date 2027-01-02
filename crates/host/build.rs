//! This crate builds alone, as crates.io has it, and inside the warpspec repository, which
//! holds a sibling this script reads only when it is there ([package.metadata.warpspec] in Cargo.toml lists it): the generated models
//! (`../../model/gen`), which a build without the `sweep` feature lists, under
//! `cfg(warpspec_repo_models)`; with neither it lists no models

use std::path::PathBuf;

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    println!("cargo::rustc-check-cfg=cfg(warpspec_repo_models)");
    let root = PathBuf::from(
        std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR"),
    );

    if std::env::var_os("CARGO_FEATURE_SWEEP").is_none() {
        let models = root.join("../../model/gen");
        if models.is_dir() {
            println!("cargo::rerun-if-changed={}", models.display());
            println!("cargo::rustc-cfg=warpspec_repo_models");
        }
    }
}
