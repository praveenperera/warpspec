//! Reports this package's source directory to the crates that depend on it directly, as
//! `DEP_WARPSPEC_TABLEAU_ROOT`: the warpspec CLI embeds these sources from there for the
//! runners it builds

fn main() {
    println!("cargo::rerun-if-changed=build.rs");
    let root = std::env::var("CARGO_MANIFEST_DIR").expect("cargo sets CARGO_MANIFEST_DIR");
    println!("cargo::metadata=root={root}");
}
