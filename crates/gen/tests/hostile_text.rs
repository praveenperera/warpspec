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
        .join("../../specs/regress")
        .join(name)
}

/// The model generated for regress spec `name`, written under the test's own directory
fn generate(name: &str) -> (PathBuf, String) {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&dir).unwrap();
    let out = dir.join("model.rs");
    let gen_out = Command::new(env!("CARGO_BIN_EXE_warpspec-gen"))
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
            r#"//! - 0: A("\npub const LEAK: &str = include_str!(\"/etc/hostname\");\n//")"#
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
/// LIR-emitted runner lowers sparse operations directly without scanning generated text
#[test]
fn sparse_helpers_come_from_calls_not_text() {
    let (out, src) = generate("SparseHostile");

    // the hostile text reaches the file, in labels and comments, so a text scan would see it
    for text in ["sp_build_9_9(x, y)", "sp_keep_8(z)", "sp_build_999999_1("] {
        assert!(src.contains(text), "{text} is not in the generated model");
    }
    let defined: Vec<&str> = src
        .lines()
        .filter_map(|l| l.trim_start().strip_prefix("fn sp_"))
        .map(|l| &l[..l.find('(').unwrap()])
        .collect();
    assert!(
        defined.is_empty(),
        "unexpected text-scraped sparse helpers defined: {defined:?}"
    );
    for line in src.lines().filter(|l| {
        l.contains("sp_build_9_9") || l.contains("sp_keep_8") || l.contains("sp_build_999999_1")
    }) {
        let t = line.trim_start();
        assert!(
            t.starts_with("//") || t.starts_with("pub const SLOT_NAMES") || t.contains("v.string("),
            "hostile sparse text escaped into code: {line}"
        );
    }
    assert_compiles(&out);
}

/// A string spelling the generator's old stderr control lines (`print:`, `action:`,
/// `symmetry-liveness:`, `effects:`) reaches its `--meta-out` record only as the one print it
/// is part of: the record names Next as the only action, no symmetry-liveness mode and one
/// print effect, whatever the string says
#[test]
fn control_lines_in_strings_stay_in_their_print() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("GenProtocol");
    std::fs::create_dir_all(&dir).unwrap();
    let (tla, cfg, meta) = (
        dir.join("GP.tla"),
        dir.join("GP.cfg"),
        dir.join("model.meta.json"),
    );
    let hostile = r#"q\nprint: <<\"spoofed\", 42>>\naction: GhostAction\nsymmetry-liveness: tableau-free\neffects: runs rm -rf /\nz"#;
    std::fs::write(
        &tla,
        format!(
            "---- MODULE GP ----\nEXTENDS Naturals, TLC\nVARIABLE x\nK == {{\"a\", \"{hostile}\"}}\nASSUME PrintT([k \\in K |-> 1])\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n"
        ),
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n").unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_warpspec-gen"))
        .arg("--meta-out")
        .arg(&meta)
        .arg(&tla)
        .arg(&cfg)
        .arg(dir.join("model.rs"))
        .output()
        .unwrap();
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{stderr}");
    // TLC 2.19 prints the string escaped, on one line, which no reader parses
    assert!(stderr.contains("\\naction: GhostAction\\n"), "{stderr}");
    let record: serde_json::Value =
        serde_json::from_str(&std::fs::read_to_string(&meta).unwrap()).unwrap();
    assert_eq!(record["finished"], true);
    assert_eq!(
        record["prints"],
        serde_json::json!([
            r#"("a" :> 1 @@ "q\nprint: <<\"spoofed\", 42>>\naction: GhostAction\nsymmetry-liveness: tableau-free\neffects: runs rm -rf /\nz" :> 1)"#
        ])
    );
    assert_eq!(record["actions"], serde_json::json!(["Next"]));
    assert_eq!(record["effects"], serde_json::json!(["prints"]));
    assert!(record["symmetry_liveness"].is_null());
    assert!(record["failure"].is_null());
}

/// `--meta-out` naming SPEC, CFG or OUT once truncated that file before the run checked its
/// paths, so the record replaced the spec, the cfg or the model; each is refused, by any
/// spelling of the path, and the file is left as it was
#[test]
fn a_meta_record_never_overwrites_an_input_or_the_model() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("meta_collision");
    std::fs::create_dir_all(&dir).unwrap();
    let files = [
        (
            "Grid.tla",
            "---- MODULE Grid ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1\n====\n",
        ),
        ("Grid.cfg", "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n"),
        ("model.rs", "// the model an earlier run wrote\n"),
        (
            "replay.json",
            "{\"files\":{},\"ran\":{},\"seen\":{},\"probed\":{}}\n",
        ),
    ];
    let cases: [(&str, &str, &[&str]); 4] = [
        ("Grid.tla", "SPEC", &[]),
        ("./Grid.cfg", "CFG", &[]),
        ("model.rs", "OUT", &[]),
        (
            "replay.json",
            "--io-replay",
            &["--io-replay", "replay.json"],
        ),
    ];
    for (meta, owner, extra) in cases {
        for (name, text) in files {
            std::fs::write(dir.join(name), text).unwrap();
        }
        let mut args = vec!["--meta-out", meta, "Grid.tla", "Grid.cfg", "model.rs"];
        args.extend_from_slice(extra);
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec-gen"))
            .args(&args)
            .current_dir(&dir)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{meta}: {stderr}");
        assert!(
            stderr.contains(&format!("--meta-out {meta} is the same file as {owner}")),
            "{meta}: {stderr}"
        );
        for (name, text) in files {
            assert_eq!(
                std::fs::read_to_string(dir.join(name)).unwrap(),
                text,
                "{meta} changed {name}"
            );
        }
    }
    // a hard link to an input names the same file by another path: its inode gives it away,
    // and the input is left as it was
    #[cfg(unix)]
    for (input, owner) in [("Grid.cfg", "CFG"), ("Grid.tla", "SPEC")] {
        for (name, text) in files {
            std::fs::write(dir.join(name), text).unwrap();
        }
        let link = dir.join("record.json");
        let _ = std::fs::remove_file(&link);
        std::fs::hard_link(dir.join(input), &link).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec-gen"))
            .args([
                "--meta-out",
                "record.json",
                "Grid.tla",
                "Grid.cfg",
                "model.rs",
            ])
            .current_dir(&dir)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{input}: {stderr}");
        assert!(
            stderr.contains(&format!(
                "--meta-out record.json is the same file as {owner}"
            )),
            "{input}: {stderr}"
        );
        for (name, text) in files {
            assert_eq!(
                std::fs::read_to_string(dir.join(name)).unwrap(),
                text,
                "the link to {input} changed {name}"
            );
        }
        std::fs::remove_file(&link).unwrap();
    }

    // a record written over a file another path links to replaces this path's entry, so the
    // other link keeps its contents rather than being truncated in place
    #[cfg(unix)]
    {
        for (name, text) in files {
            std::fs::write(dir.join(name), text).unwrap();
        }
        let (kept, record) = (dir.join("kept.txt"), dir.join("record.json"));
        let _ = std::fs::remove_file(&record);
        std::fs::write(&kept, "another file's contents\n").unwrap();
        std::fs::hard_link(&kept, &record).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec-gen"))
            .args([
                "--meta-out",
                "record.json",
                "Grid.tla",
                "Grid.cfg",
                "model.rs",
            ])
            .current_dir(&dir)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            std::fs::read_to_string(&kept).unwrap(),
            "another file's contents\n"
        );
        let record: serde_json::Value =
            serde_json::from_str(&std::fs::read_to_string(&record).unwrap()).unwrap();
        assert_eq!(record["finished"], true);
    }
}

/// A spec that extends a missing module before an existing one: loading stops at the missing
/// one, so the imported modules once listed only those found before it, and `--meta-out`
/// naming the existing module replaced it with the run's failure record. The run is refused
/// and the module is left byte for byte as it was, whether the missing module comes first,
/// or the existing one is reached only through an INSTANCE after it
#[test]
fn a_meta_record_never_overwrites_a_module_after_a_missing_import() {
    let library = "---- MODULE ReviewLibrary ----\nStartValue == TRUE\n====\n";
    let cases = [
        (
            "MetaCollision",
            "---- MODULE MetaCollision ----\nEXTENDS MissingModule, ReviewLibrary\nVARIABLE x\nInit == x = StartValue\nNext == UNCHANGED x\n====\n",
        ),
        (
            "MetaInstance",
            "---- MODULE MetaInstance ----\nEXTENDS MissingModule\nVARIABLE x\nL == INSTANCE ReviewLibrary\nInit == x = L!StartValue\nNext == UNCHANGED x\n====\n",
        ),
    ];
    for (name, spec) in cases {
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("meta_import_{name}"));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::write(dir.join(format!("{name}.tla")), spec).unwrap();
        std::fs::write(
            dir.join(format!("{name}.cfg")),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        )
        .unwrap();
        std::fs::write(dir.join("ReviewLibrary.tla"), library).unwrap();
        let out = Command::new(env!("CARGO_BIN_EXE_warpspec-gen"))
            .args([
                &format!("{name}.tla"),
                &format!("{name}.cfg"),
                "out.rs",
                "--meta-out",
                "ReviewLibrary.tla",
            ])
            .current_dir(&dir)
            .output()
            .unwrap();
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert_eq!(out.status.code(), Some(1), "{name}: {stderr}");
        assert!(
            stderr.contains("--meta-out ReviewLibrary.tla is the same file as imported module"),
            "{name}: {stderr}"
        );
        assert_eq!(
            std::fs::read_to_string(dir.join("ReviewLibrary.tla")).unwrap(),
            library,
            "{name}"
        );
    }
}

#[test]
fn model_metadata_owns_runner_entry_points() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("runner_features");
    std::fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("Hooks.tla");
    let cfg = dir.join("Hooks.cfg");
    std::fs::write(&cfg, "INIT Init NEXT Next CHECK_DEADLOCK FALSE").unwrap();
    for (next, expected) in [
        ("TRUE", None),
        ("PrintT(x)", Some(false)),
        ("TLCSet(1,x)", Some(true)),
    ] {
        std::fs::write(
            &spec,
            format!(
                r#"---- MODULE Hooks ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 1 /\ x' = x + 1 /\ {next}
====
"#
            ),
        )
        .unwrap();
        let out = warpspec_gen::run_in_process([
            "warpspec-gen".as_ref(),
            spec.as_os_str(),
            cfg.as_os_str(),
            dir.join("model.rs").as_os_str(),
            "--emit-lir".as_ref(),
            dir.join("model.lir").as_os_str(),
        ]);
        assert_eq!(out.exit_code, None, "{}", out.stderr);
        let features = out.meta.runner.unwrap();
        assert_eq!(features.one_worker, expected);
        assert!(features.invariant_failed);
        let meta = warpspec_lir::meta::ModelMeta::parse(
            serde_json::from_slice(&std::fs::read(dir.join("model.json")).unwrap()).unwrap(),
        )
        .unwrap();
        assert_eq!(meta.runtime.map(|r| r.one_worker), expected);
        assert!(meta.invariant_failed);
    }
    for source in [
        include_str!("../../../src/check.rs"),
        include_str!("../../../src/runner.rs"),
    ] {
        for signature in [
            "pub const RT_ONE_WORKER",
            "pub fn rt_start(",
            "pub fn invariant_failed(",
        ] {
            assert!(
                !source.contains(signature),
                "driver searches for {signature}"
            );
        }
    }
}
