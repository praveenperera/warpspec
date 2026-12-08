//! End-to-end tests for `cargo xtask package-check` over real temporary Cargo crates

use std::path::{Path, PathBuf};

use xtask::package_check::{Blocker, CRATES_IO_LIMIT, CrateReport, check_workspace};

fn write_file(path: &Path, bytes: &[u8]) {
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).expect("create parent dirs");
    }
    std::fs::write(path, bytes).expect("write fixture file");
}

fn make_crate(root: &Path, name: &str, extra_manifest: &str, lib_rs: &str) -> PathBuf {
    let crate_dir = root.join(name);
    let manifest = format!(
        "[package]\nname = \"{name}\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\
         description = \"package-check test fixture\"\nlicense = \"MIT\"\n\
         repository = \"https://example.com/p\"\n{extra_manifest}\n[workspace]\n"
    );
    write_file(&crate_dir.join("Cargo.toml"), manifest.as_bytes());
    write_file(&crate_dir.join("src/lib.rs"), lib_rs.as_bytes());
    crate_dir
}

/// The report on the crate at `dir`, which the reports on its path dependencies come beside
fn check_single(dir: &Path) -> CrateReport {
    let name = dir
        .file_name()
        .and_then(|n| n.to_str())
        .expect("a crate dir");
    let reports = check_workspace(dir).expect("check_workspace");
    reports
        .into_iter()
        .find(|r| r.name == name)
        .expect("a report on the crate")
}

#[test]
fn catches_all_include_delimiters_and_decodes_rust_escapes() {
    let tmp = tempfile::tempdir().expect("temp dir");
    write_file(&tmp.path().join("shared.txt"), b"fixture\n");
    write_file(&tmp.path().join("shared.rs"), b"pub const V: i32 = 1;\n");

    let delims = make_crate(
        tmp.path(),
        "p-delims",
        "",
        r#"
pub const TEXT: &str = include_str!{ "../../shared.txt" };
pub const BYTES: &[u8] = include_bytes!["../../shared.txt"];
include!{"../../shared.rs"}
"#,
    );
    let report = check_single(&delims);
    assert_eq!(
        report.blockers,
        vec![
            Blocker::OutsideCrate {
                file: PathBuf::from("src/lib.rs"),
                line: 2,
                target: "../../shared.txt".to_owned(),
            },
            Blocker::OutsideCrate {
                file: PathBuf::from("src/lib.rs"),
                line: 3,
                target: "../../shared.txt".to_owned(),
            },
            Blocker::OutsideCrate {
                file: PathBuf::from("src/lib.rs"),
                line: 4,
                target: "../../shared.rs".to_owned(),
            },
        ]
    );

    let escaped = make_crate(
        tmp.path(),
        "p-escaped",
        "",
        "pub const TEXT: &str = include_str!(\"\\x70ayload.txt\");\n",
    );
    write_file(&escaped.join("src/payload.txt"), b"packaged\n");
    let report = check_single(&escaped);
    assert_eq!(report.blockers, Vec::new());
}

#[test]
fn resolves_inline_module_path_dirs_and_cfg_attr_paths() {
    let tmp = tempfile::tempdir().expect("temp dir");
    write_file(&tmp.path().join("shared.rs"), b"pub const V: i32 = 1;\n");

    let inline = make_crate(
        tmp.path(),
        "p-inline",
        "",
        r#"
pub mod outer {
    #[path = "kept.rs"]
    pub mod kept;
}
"#,
    );
    write_file(
        &inline.join("src/outer/kept.rs"),
        b"pub const V: i32 = 1;\n",
    );
    assert_eq!(check_single(&inline).blockers, Vec::new());

    let cfg_attr = make_crate(
        tmp.path(),
        "p-cfg-attr",
        "",
        r#"
#[cfg_attr(all(), path = "../../shared.rs")]
pub mod data;
"#,
    );
    assert_eq!(
        check_single(&cfg_attr).blockers,
        vec![Blocker::OutsideCrate {
            file: PathBuf::from("src/lib.rs"),
            line: 2,
            target: "../../shared.rs".to_owned(),
        }]
    );
}

#[test]
fn classifies_production_tests_rs_compound_cfg_tuple_commas_and_omitted_test_files() {
    let tmp = tempfile::tempdir().expect("temp dir");
    write_file(&tmp.path().join("shared.txt"), b"shared\n");

    let prod_tests = make_crate(tmp.path(), "p-prod-tests", "", "pub mod tests;\n");
    write_file(
        &prod_tests.join("src/tests.rs"),
        b"pub const TEXT: &str = include_str!(\"../../shared.txt\");\n",
    );
    assert_eq!(
        check_single(&prod_tests).blockers,
        vec![Blocker::OutsideCrate {
            file: PathBuf::from("src/tests.rs"),
            line: 1,
            target: "../../shared.txt".to_owned(),
        }]
    );

    let test_cfg = make_crate(
        tmp.path(),
        "p-test-cfg",
        "",
        r#"
#[cfg(all(test, unix))]
const TEST_TEXT: &str = include_str!("../../shared.txt");

#[cfg(test)]
const TEST_PAIR: (&str, &str) = ("a", include_str!("../../shared.txt"));
"#,
    );
    assert_eq!(
        check_single(&test_cfg).blockers,
        vec![
            Blocker::TestOnly {
                file: PathBuf::from("src/lib.rs"),
                line: 3,
                target: "../../shared.txt".to_owned(),
            },
            Blocker::TestOnly {
                file: PathBuf::from("src/lib.rs"),
                line: 6,
                target: "../../shared.txt".to_owned(),
            },
        ]
    );

    let test_omitted = make_crate(
        tmp.path(),
        "p-test-omitted",
        "exclude = [\"src/payload.txt\"]\n",
        r#"
#[cfg(test)]
const TEST_TEXT: &str = include_str!("payload.txt");
"#,
    );
    write_file(&test_omitted.join("src/payload.txt"), b"test input\n");
    assert_eq!(
        check_single(&test_omitted).blockers,
        vec![Blocker::TestOnly {
            file: PathBuf::from("src/lib.rs"),
            line: 3,
            target: "payload.txt".to_owned(),
        }]
    );
}

#[test]
fn catches_manifest_concat_omitted_asset_and_build_rs_var_join() {
    let tmp = tempfile::tempdir().expect("temp dir");
    write_file(&tmp.path().join("shared.txt"), b"shared\n");

    let concat_crate = make_crate(
        tmp.path(),
        "p-concat",
        "exclude = [\"payload.txt\"]\n",
        r#"
pub const TEXT: &str = include_str!(concat!(env!("CARGO_MANIFEST_DIR"), "/payload.txt"));
"#,
    );
    write_file(&concat_crate.join("payload.txt"), b"omitted\n");
    assert_eq!(
        check_single(&concat_crate).blockers,
        vec![Blocker::NotPackaged {
            file: PathBuf::from("src/lib.rs"),
            line: 2,
            target: "/payload.txt".to_owned(),
        }]
    );

    let join_crate = make_crate(tmp.path(), "p-join", "", "pub const V: i32 = 1;\n");
    write_file(
        &join_crate.join("build.rs"),
        br#"use std::path::PathBuf;

fn main() {
    let root = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap());
    let root = root.join("sub").parent().unwrap().to_path_buf();
    std::fs::read(root.join("../shared.txt")).expect("read build input");
}
"#,
    );
    assert_eq!(
        check_single(&join_crate).blockers,
        vec![Blocker::OutsideCrate {
            file: PathBuf::from("build.rs"),
            line: 6,
            target: "../shared.txt".to_owned(),
        }]
    );
}

#[test]
fn catches_production_includes_hidden_by_test_macros_cfg_paths_and_excluded_modules() {
    let tmp = tempfile::tempdir().expect("temp dir");
    let outside = tmp.path().join("outside.txt");
    write_file(&outside, b"fixture data\n");

    // a braced item macro needs no `;`, so its `#[cfg(test)]` ends with it
    let cfg_item = make_crate(
        tmp.path(),
        "p-cfg-item",
        "",
        r#"#[cfg(test)]
include! { "test_code.rs" }

pub const VALUE: &str = include_str!("../../outside.txt");
"#,
    );
    write_file(
        &cfg_item.join("src/test_code.rs"),
        b"const _TEST: bool = true;\n",
    );
    assert_eq!(
        check_single(&cfg_item).blockers,
        vec![Blocker::OutsideCrate {
            file: PathBuf::from("src/lib.rs"),
            line: 4,
            target: "../../outside.txt".to_owned(),
        }]
    );

    // production builds load `src/backend/data.rs`, which the package leaves out
    let cfg_path = make_crate(
        tmp.path(),
        "p-cfg-path",
        "exclude = [\"src/backend/data.rs\"]\n",
        r#"#[cfg_attr(test, path = "test_impl")]
mod backend {
    #[path = "data.rs"]
    pub mod data;
}

pub use backend::data::VALUE;
"#,
    );
    write_file(
        &cfg_path.join("src/backend/data.rs"),
        b"pub const VALUE: &str = \"production\";\n",
    );
    write_file(
        &cfg_path.join("src/test_impl/data.rs"),
        b"pub const VALUE: &str = \"testing\";\n",
    );
    assert_eq!(
        check_single(&cfg_path).blockers,
        vec![Blocker::NotPackaged {
            file: PathBuf::from("src/lib.rs"),
            line: 3,
            target: "data.rs".to_owned(),
        }]
    );

    // a plain `mod data;` whose file exists on disk but not in the package
    let plain_mod = make_crate(
        tmp.path(),
        "p-plain-mod",
        "exclude = [\"src/data.rs\"]\n",
        "mod data;\npub use data::VALUE;\n",
    );
    write_file(
        &plain_mod.join("src/data.rs"),
        b"pub const VALUE: bool = true;\n",
    );
    assert_eq!(
        check_single(&plain_mod).blockers,
        vec![Blocker::NotPackaged {
            file: PathBuf::from("src/lib.rs"),
            line: 1,
            target: "data.rs".to_owned(),
        }]
    );

    // `PathBuf::push` with an absolute path replaces the manifest directory
    let absolute_push = make_crate(tmp.path(), "p-absolute-push", "", "pub const V: i32 = 1;\n");
    let outside_literal = outside.display().to_string();
    write_file(
        &absolute_push.join("build.rs"),
        format!(
            "use std::path::PathBuf;\nfn main() {{\n    let mut path = PathBuf::from(env!(\"CARGO_MANIFEST_DIR\"));\n    path.push({outside_literal:?});\n    std::fs::read_to_string(path).unwrap();\n}}\n"
        )
        .as_bytes(),
    );
    assert_eq!(
        check_single(&absolute_push).blockers,
        vec![Blocker::OutsideCrate {
            file: PathBuf::from("build.rs"),
            line: 4,
            target: outside_literal,
        }]
    );
}

#[test]
fn distinguishes_wildcard_path_dependency_from_missing_version() {
    let tmp = tempfile::tempdir().expect("temp dir");
    let _dep = make_crate(tmp.path(), "p-dep", "", "pub const D: i32 = 1;\n");

    let wildcard = make_crate(
        tmp.path(),
        "p-wildcard",
        "[dependencies]\np-dep = { path = \"../p-dep\", version = \"*\" }\n",
        "pub const X: i32 = p_dep::D;\n",
    );
    assert_eq!(
        check_single(&wildcard).blockers,
        vec![Blocker::WildcardVersion {
            dependency: "p-dep".to_owned(),
            req: "*".to_owned(),
        }]
    );

    let unversioned = make_crate(
        tmp.path(),
        "p-unversioned",
        "[dependencies]\np-dep = { path = \"../p-dep\" }\n",
        "pub const X: i32 = p_dep::D;\n",
    );
    assert_eq!(
        check_single(&unversioned).blockers,
        vec![Blocker::Unversioned {
            dependency: "p-dep".to_owned(),
        }]
    );
}

#[test]
fn uses_exact_cargo_archive_size_at_ten_mib_threshold() {
    let tmp = tempfile::tempdir().expect("temp dir");
    let sized = make_crate(tmp.path(), "p-size", "", "pub const VALUE: i32 = 1;\n");

    // incompressible bytes just below 10 MiB raw push the real `.crate` tarball slightly over
    // crates.io's 10,485,760-byte limit once gzip framing and tar headers are added
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let payload: Vec<u8> = (0..(CRATES_IO_LIMIT as usize - 3500))
        .map(|_| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as u8
        })
        .collect();
    write_file(&sized.join("data.bin"), &payload);

    let report = check_single(&sized);
    assert!(
        report.bytes > CRATES_IO_LIMIT,
        "expected archive over limit, got {} bytes",
        report.bytes
    );
    assert_eq!(
        report.blockers,
        vec![Blocker::TooLarge {
            bytes: report.bytes,
        }]
    );
}

/// A crate published beside its siblings must be publishable, carry the fields crates.io
/// shows, and pin each sibling it depends on by path to that sibling's exact version
#[test]
fn reports_unpublishable_crates_missing_fields_and_inexact_pins() {
    let tmp = tempfile::tempdir().expect("temp dir");
    let _dep = make_crate(tmp.path(), "p-sibling", "", "pub const D: i32 = 1;\n");
    let caret = make_crate(
        tmp.path(),
        "p-caret",
        "[dependencies]\np-sibling = { path = \"../p-sibling\", version = \"0.1.0\" }\n",
        "pub const X: i32 = p_sibling::D;\n",
    );
    assert_eq!(
        check_single(&caret).blockers,
        vec![Blocker::InexactPin {
            dependency: "p-sibling".to_owned(),
            req: "^0.1.0".to_owned(),
            version: "0.1.0".to_owned(),
        }]
    );
    let exact = make_crate(
        tmp.path(),
        "p-exact",
        "[dependencies]\np-sibling = { path = \"../p-sibling\", version = \"=0.1.0\" }\n",
        "pub const X: i32 = p_sibling::D;\n",
    );
    assert_eq!(check_single(&exact).blockers, vec![]);

    let bare = tmp.path().join("p-bare");
    write_file(
        &bare.join("Cargo.toml"),
        b"[package]\nname = \"p-bare\"\nversion = \"0.1.0\"\nedition = \"2024\"\nlicense = \"MIT\"\npublish = false\n[workspace]\n",
    );
    write_file(&bare.join("src/lib.rs"), b"pub const V: i32 = 1;\n");
    assert_eq!(
        check_single(&bare).blockers,
        vec![
            Blocker::NotPublishable,
            Blocker::MissingField {
                field: "description"
            },
            Blocker::MissingField {
                field: "repository"
            },
        ]
    );
}

/// The build script may read a sibling the manifest declares, which it uses only when it is
/// there; any other read outside the crate, or a declared sibling read from library code,
/// stays a blocker
#[test]
fn a_declared_sibling_is_no_blocker_for_the_build_script_only() {
    let tmp = tempfile::tempdir().expect("temp dir");
    let probe = |rel: &str| {
        format!(
            "fn main() {{\n    let root = std::path::PathBuf::from(env!(\"CARGO_MANIFEST_DIR\"));\n    let _ = root.join({rel:?}).is_dir();\n}}\n"
        )
    };
    let dir = make_crate(
        tmp.path(),
        "p-tree",
        "build = \"build.rs\"\n[package.metadata.warpspec]\nsiblings = [\"../models\"]\n",
        "pub const V: &str = include_str!(\"../../models/shared.txt\");\n",
    );
    write_file(&tmp.path().join("models/shared.txt"), b"shared\n");
    write_file(&dir.join("build.rs"), probe("../models/gen").as_bytes());
    let blockers = check_single(&dir).blockers;
    assert!(
        blockers.contains(&Blocker::Sibling {
            file: "build.rs".into(),
            line: 3,
            target: "../models/gen".to_owned(),
        }),
        "{blockers:?}"
    );
    assert!(
        blockers.contains(&Blocker::OutsideCrate {
            file: "src/lib.rs".into(),
            line: 1,
            target: "../../models/shared.txt".to_owned(),
        }),
        "{blockers:?}"
    );

    write_file(&dir.join("build.rs"), probe("../elsewhere").as_bytes());
    let blockers = check_single(&dir).blockers;
    assert!(
        blockers.contains(&Blocker::OutsideCrate {
            file: "build.rs".into(),
            line: 3,
            target: "../elsewhere".to_owned(),
        }),
        "{blockers:?}"
    );
}
