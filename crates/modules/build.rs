//! Reports this package's source directory to the crates that depend on it directly, as
//! `DEP_WARPSPEC_MODULES_ROOT`: the warpspec CLI embeds the bundled modules the generator
//! reads from disk from there

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    let root = std::env::var("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR");
    println!("cargo::metadata=root={root}");
}
