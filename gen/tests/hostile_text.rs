//! Spec text never becomes code: a spec whose labels and strings try to leave the generated
//! file's comments and string literals generates a model that rustc compiles, with every
//! hostile string still inside a comment or an escaped literal, and spec text spelling a call
//! of a sparse-set helper defines no helper

use std::path::{Path, PathBuf};
use std::process::Command;

/// The stack rustc gets, as the runner gives it: rustc reads `RUST_MIN_STACK` too, so a small
/// one set for the test threads would otherwise overflow it on deeply nested generated code
const RUSTC_STACK: &str = "268435456";

fn regress(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../specs/regress")
        .join(name)
}

/// The model generated for regress spec `name`, written under the test's own directory
fn generate(name: &str) -> (PathBuf, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&dir).unwrap();
    let out = dir.join("model.rs");
    let gen_out = Command::new(env!("CARGO_BIN_EXE_tla-gpu-gen"))
        .arg(regress(&format!("{name}.tla")))
        .arg(regress(&format!("{name}.cfg")))
        .arg(&out)
        .output()
        .unwrap();
    assert!(
        gen_out.status.success(),
        "{}",
        String::from_utf8_lossy(&gen_out.stderr)
    );
    let src = std::fs::read_to_string(&out).unwrap();
    (out, src)
}

/// The generated model at `out` compiles on its own, so no spec text broke out of its comment
/// or literal and every helper it calls is defined
fn assert_compiles(out: &Path) {
    let dir = out.parent().unwrap();
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
    let built = Command::new(rustc)
        .env("RUST_MIN_STACK", RUSTC_STACK)
        .args([
            "--edition",
            "2024",
            "--crate-type",
            "lib",
            "--crate-name",
            "hostile_text",
        ])
        .arg("--out-dir")
        .arg(dir)
        .arg(out)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "generated model does not compile:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
}

#[test]
fn hostile_labels_and_strings_stay_inert() {
    let (out, src) = generate("HostileText");

    // the label's newline is escaped, so its code stays on the comment line
    for line in src.lines().filter(|l| l.contains("LEAK")) {
        let t = line.trim_start();
        assert!(
            t.starts_with("//") || t.starts_with("pub const SLOT_NAMES") || t.contains("v.string("),
            "spec text outside a comment or literal: {line}"
        );
    }
    assert!(
        src.contains(
            r#"//! - 0: A("\npub const LEAK: &str = include_str!("/etc/hostname");\n//")"#
        ),
        "the slot label is not escaped as expected"
    );
    // a string spelling a template placeholder is decoded as itself, not expanded
    assert!(src.contains(r#"v.string("@UNIVS@");"#));
    assert!(src.contains(r#"v.string("@ARMS@");"#));
    assert!(src.contains(r#"v.string("q\"); pub const LEAK2: u8 = 0; (\"@BUILD@");"#));

    assert_compiles(&out);
}

/// Spec text spelling `sp_build_K_L(` or `sp_keep_K(` defines no sparse-set helper: the
/// model defines the ones its staged calls need, recorded as they were staged
#[test]
fn sparse_helpers_come_from_calls_not_text() {
    let (out, src) = generate("SparseHostile");

    // the hostile text reaches the file, in labels and comments, so a scan would see it
    for text in ["sp_build_9_9(x, y)", "sp_keep_8(z)", "sp_build_999999_1("] {
        assert!(src.contains(text), "{text} is not in the generated model");
    }
    let defined: Vec<&str> = src
        .lines()
        .filter_map(|l| l.strip_prefix("fn sp_"))
        .map(|l| &l[..l.find('(').unwrap()])
        .collect();
    assert_eq!(defined, ["build_4_4", "build_5_5", "keep_4"]);
    // and each is called, in code rather than text (`build_4_4` sorts `sent` into TLC's
    // string-interning order when `\E m \in sent` enumerates it)
    assert!(src.contains("= sp_build_4_4(["));
    assert!(src.contains("= sp_build_5_5(["));
    assert!(src.contains("= sp_keep_4(["));
    assert_compiles(&out);
}
