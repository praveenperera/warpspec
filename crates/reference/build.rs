//! Names this build as the product's own build script does, since it compiles the same sources,
//! and the sources its runners are built from

#[path = "../../build.rs"]
mod product;
#[path = "src/sources.rs"]
mod sources;

use std::path::Path;

fn main() {
    product::main();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for file in sources::files(&root).expect("list the runner's sources") {
        println!("cargo::rerun-if-changed={}", root.join(file).display());
    }
    let digest = sources::digest(&root).expect("read the runner's sources");
    println!("cargo::rustc-env=WARPSPEC_RUNNER_SOURCES={digest}");
}
