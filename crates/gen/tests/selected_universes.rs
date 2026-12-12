//! An operator applied to each value a runtime set may hold gives one result for each, which
//! the generator selects among by the set's code. A long run of those results is gathered into
//! one universe rather than rebuilt at each member, which grew with the square of the members

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

fn regress(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../specs/regress")
        .join(name)
}

/// EnumChain concatenates an ordering of each of the 128 values one set may hold with one of
/// the other's. The release generator takes about 0.15 s on it, and took 0.9 s when it rebuilt
/// the union at each member, and 3.6 s with an eighth element in the first set. The time limit only
/// stops a runaway run, with room for a slow debug build
#[test]
fn a_selection_over_every_member_generates_once() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("selected_universes");
    std::fs::create_dir_all(&dir).unwrap();
    let out = dir.join("enumchain.rs");
    let start = Instant::now();
    let g = Command::new(env!("CARGO_BIN_EXE_warpspec-gen"))
        .arg(regress("EnumChain.tla"))
        .arg(regress("EnumChain.cfg"))
        .arg(&out)
        .current_dir(regress(""))
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&g.stderr);
    assert!(g.status.success(), "{stderr}");
    let took = start.elapsed();
    assert!(took < Duration::from_secs(120), "took {took:?}");
    assert!(
        stderr.contains("a: type inferred from Init and widened from Next (subset of 7 values)"),
        "{stderr}"
    );
    assert!(
        stderr.contains("b: type inferred from Init and widened from Next (subset of 7 values)"),
        "{stderr}"
    );
    let src = std::fs::read_to_string(&out).unwrap();
    assert!(src.contains("fn successors"), "no successors in the model");
}
