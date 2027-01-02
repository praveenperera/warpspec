//! No output option replaces a file the command reads, hides a module of it or shares a file
//! with another output
//!
//! Each case runs the binary on fresh inputs, then compares every input byte for byte

use std::{
    fs,
    path::Path,
    process::{Command, Output},
};

const LIB: &str = "---- MODULE Lib ----\nStart == TRUE\n====\n";
/// Violates `Inv` in its second state, so every trace file is written
const SPEC: &str = "---- MODULE M ----\nEXTENDS Lib\nVARIABLE x\nInit == x = Start\nNext == x' = ~x\nInv == x\n====\n";
const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
/// Loading stops at `Missing`, before it reaches `Lib`
const UNLOADED: &str = "---- MODULE Unloaded ----\nEXTENDS Missing, Lib\nVARIABLE x\nInit == x = Start\nNext == UNCHANGED x\n====\n";
const UNLOADED_INSTANCE: &str = "---- MODULE UnloadedInstance ----\nEXTENDS Missing\nVARIABLE x\nL == INSTANCE Lib\nInit == x = L!Start\nNext == UNCHANGED x\n====\n";

const INPUTS: [(&str, &str); 7] = [
    ("Lib.tla", LIB),
    ("M.tla", SPEC),
    ("M.cfg", CFG),
    ("Unloaded.tla", UNLOADED),
    ("Unloaded.cfg", "INIT Init\nNEXT Next\n"),
    ("UnloadedInstance.tla", UNLOADED_INSTANCE),
    ("UnloadedInstance.cfg", "INIT Init\nNEXT Next\n"),
];

fn inputs() -> tempfile::TempDir {
    let dir = tempfile::tempdir().unwrap();
    for (name, text) in INPUTS {
        fs::write(dir.path().join(name), text).unwrap();
    }
    fs::create_dir(dir.path().join("sub")).unwrap();
    dir
}

fn run(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .current_dir(dir)
        .env("WARPSPEC_CACHE_DIR", dir.join("sub/cache"))
        .args(args)
        .output()
        .unwrap()
}

fn said(out: &Output) -> String {
    let text = |bytes| String::from_utf8_lossy(bytes).into_owned();
    text(&out.stdout) + &text(&out.stderr)
}

/// Refused with exit 1, naming each of `names`, with every input intact and nothing new
fn refused(dir: &Path, args: &[&str], names: &[&str]) {
    let listing = |dir: &Path| {
        let names = fs::read_dir(dir).unwrap().map(|e| e.unwrap().file_name());
        let mut names: Vec<_> = names.collect();
        names.sort();
        names
    };
    let before = listing(dir);
    let out = run(dir, args);
    let said = said(&out);
    assert_eq!(out.status.code(), Some(1), "{args:?}: {said}");
    for name in names {
        assert!(said.contains(name), "{args:?} does not name {name}: {said}");
    }
    for (name, text) in INPUTS {
        let now = fs::read_to_string(dir.join(name)).unwrap();
        assert_eq!(now, text, "{args:?} changed {name}");
    }
    assert_eq!(listing(dir), before, "{args:?} left a file");
}

/// The arguments of each command on spec `M` that end in an output's path, with its option
fn outputs() -> Vec<(Vec<&'static str>, &'static str)> {
    let generate = ["--manifest", "--emit-wscode", "--emit-msl", "--emit-cuda"];
    let check = [
        "--dump-dot",
        "--dump-states",
        "--dump-trace-json",
        "--dump-trace-tla",
    ];
    let mut all = vec![
        (vec!["gen", "M.tla", "M.cfg"], "OUT"),
        (
            vec!["tlc", "M.tla", "-dumpTrace", "json"],
            "-dumpTrace json",
        ),
        (vec!["tlc", "M.tla", "-dumpTrace", "tla"], "-dumpTrace tla"),
        (vec!["tlc", "M.tla", "-userFile"], "-userFile"),
    ];
    all.extend(generate.map(|o| (vec!["gen", "M.tla", "M.cfg", "out.rs", o], o)));
    all.extend(check.map(|o| (vec!["check", "M.tla", o], o)));
    all
}

/// Whether the writer behind `option` makes missing directories, without which a path through
/// one names no file
fn makes_directories(option: &str) -> bool {
    option != "-userFile" && !option.starts_with("--dump-")
}

#[test]
fn no_output_replaces_the_spec_the_cfg_or_an_imported_module() {
    let dir = inputs();
    for (args, option) in outputs() {
        for (input, role) in [
            ("M.tla", "the spec"),
            ("M.cfg", "the cfg"),
            ("Lib.tla", "the imported module"),
        ] {
            let args = [&args[..], &[input]].concat();
            refused(dir.path(), &args, &[option, role, input]);
        }
    }
}

#[test]
fn an_input_is_found_behind_every_other_name_for_it() {
    let dir = inputs();
    let root = dir.path();
    let mut names = vec!["sub/../M.tla".to_owned(), "new/../M.tla".to_owned()];
    names.push(root.join("M.tla").display().to_string());
    // a dump that is a `.lir` or a `.rs` by name is a link to the spec all the same
    fs::hard_link(root.join("M.tla"), root.join("hard.lir")).unwrap();
    names.push("hard.lir".into());
    #[cfg(unix)]
    {
        std::os::unix::fs::symlink("M.tla", root.join("link.rs")).unwrap();
        std::os::unix::fs::symlink(".", root.join("here")).unwrap();
        names.extend(["link.rs".into(), "here/M.tla".into()]);
    }
    for name in &names {
        for (args, option) in outputs() {
            if name.starts_with("new/") && !makes_directories(option) {
                continue;
            }
            let args = [&args[..], &[name.as_str()]].concat();
            refused(root, &args, &[option, "the spec"]);
        }
    }
    let lir = ["gen", "M.tla", "M.cfg", "out.rs", "--emit-lir", "hard.lir"];
    refused(root, &lir, &["--emit-lir", "the spec"]);
}

/// What `gen` writes beside `OUT` is an output too
#[test]
fn a_file_written_beside_an_output_replaces_no_input() {
    let dir = inputs();
    let root = dir.path();
    fs::hard_link(root.join("M.cfg"), root.join("model.manifest.json")).unwrap();
    let args = ["gen", "M.tla", "M.cfg", "model.rs"];
    refused(root, &args, &["OUT's manifest", "the cfg"]);
    fs::hard_link(root.join("Lib.tla"), root.join("other.cu")).unwrap();
    let args = ["gen", "M.tla", "M.cfg", "other.rs", "--target", "cuda"];
    refused(root, &args, &["OUT's CUDA source", "the imported module"]);
    fs::hard_link(root.join("M.tla"), root.join("raw.rs")).unwrap();
    let args = [
        "gen",
        "M.tla",
        "M.cfg",
        "/dev/null",
        "--emit-lir",
        "raw.lir",
    ];
    refused(root, &args, &["--emit-lir's Rust source", "the spec"]);
}

/// Loading stops at the first module it cannot find, and the files the spec names after it
/// are its modules all the same
#[test]
fn a_module_after_a_missing_import_is_not_replaced() {
    let dir = inputs();
    for spec in ["Unloaded", "UnloadedInstance"] {
        let (tla, cfg) = (format!("{spec}.tla"), format!("{spec}.cfg"));
        for args in [
            &["gen", &tla, &cfg, "out.rs", "--manifest", "Lib.tla"][..],
            &["gen", &tla, &cfg, "Lib.tla"],
            &["check", &tla, "--dump-states", "Lib.tla"],
            &["check", &tla, "--dump-trace-tla", "Lib.tla"],
            &["tlc", &tla, "-userFile", "Lib.tla"],
        ] {
            refused(dir.path(), args, &["the imported module", "Lib.tla"]);
        }
    }
}

/// The next run of the spec would load such a file in place of the module it loads now
#[test]
fn a_new_file_hides_no_module() {
    let dir = inputs();
    let root = dir.path();
    let text = SPEC.replace("EXTENDS Lib", "EXTENDS Lib, Naturals");
    fs::write(root.join("N.tla"), text.replace("MODULE M", "MODULE N")).unwrap();
    fs::write(root.join("N.cfg"), CFG).unwrap();
    for name in ["Naturals.tla", "_TLCTrace.tla"] {
        for args in [
            &["gen", "N.tla", "N.cfg", "out.rs", "--manifest", name][..],
            &["gen", "N.tla", "N.cfg", "out.rs", "--emit-msl", name],
            &["check", "N.tla", "--dump-trace-tla", name],
            &["check", "N.tla", "--dump-dot", name],
            &["tlc", "N.tla", "-dumpTrace", "tla", name],
        ] {
            refused(root, args, &[name, "would hide the module"]);
        }
        // the log is there, empty, before the spec is loaded, which would read it
        refused(
            root,
            &["tlc", "N.tla", "-userFile", name],
            &["-userFile", name],
        );
    }
    let out = run(root, &["check", "N.tla", "--dump-trace-tla", "Trace.tla"]);
    assert_eq!(out.status.code(), Some(12), "{}", said(&out));
    assert!(root.join("Trace.tla").is_file());
}

#[test]
fn two_outputs_never_share_a_file() {
    let dir = inputs();
    let root = dir.path();
    let shared = "sub/../both";
    for (args, options) in [
        (
            &[
                "check",
                "M.tla",
                "--dump-dot",
                "both",
                "--dump-trace-json",
                shared,
            ][..],
            ["--dump-dot", "--dump-trace-json"],
        ),
        (
            &[
                "tlc",
                "M.tla",
                "-dumpTrace",
                "json",
                "both",
                "-userFile",
                shared,
            ],
            ["-dumpTrace json", "-userFile"],
        ),
        (
            &[
                "gen",
                "M.tla",
                "M.cfg",
                "o.rs",
                "--manifest",
                "both",
                "--emit-msl",
                shared,
            ],
            ["--manifest", "--emit-msl"],
        ),
        (
            &[
                "gen",
                "M.tla",
                "M.cfg",
                "o.rs",
                "--emit-cuda",
                "sub/../o.rs",
            ],
            ["OUT", "--emit-cuda"],
        ),
    ] {
        let [first, second] = options;
        refused(root, args, &[first, second, "would both be written to"]);
    }
}

/// `-simulate file=walk` names its files `walk_<worker>_<behavior>`
#[test]
fn a_simulated_behavior_replaces_no_input() {
    let dir = inputs();
    let root = dir.path();
    fs::hard_link(root.join("M.cfg"), root.join("walk_0_0")).unwrap();
    let args = ["tlc", "M.tla", "-simulate", "num=1,file=walk"];
    refused(root, &args, &["-simulate file=", "the cfg", "walk_0_0"]);
}

#[test]
fn an_earlier_output_is_written_again() {
    let dir = inputs();
    let root = dir.path();
    fs::write(root.join("kept"), "another file's contents\n").unwrap();
    for (args, option) in outputs() {
        let code = if args[0] == "gen" { 0 } else { 12 };
        let args = [&args[..], &["old.out"]].concat();
        fs::write(root.join("old.out"), "an earlier run's output\n").unwrap();
        for _ in 0..2 {
            let out = run(root, &args);
            assert_eq!(out.status.code(), Some(code), "{option}: {}", said(&out));
            let now = fs::read(root.join("old.out")).unwrap();
            assert_ne!(now, b"an earlier run's output\n", "{option}");
        }
        if option == "-userFile" {
            continue;
        }
        // the new file takes this name alone, so another link keeps what it held
        fs::remove_file(root.join("old.out")).unwrap();
        fs::hard_link(root.join("kept"), root.join("old.out")).unwrap();
        let out = run(root, &args);
        assert_eq!(out.status.code(), Some(code), "{option}: {}", said(&out));
        let kept = fs::read_to_string(root.join("kept")).unwrap();
        assert_eq!(kept, "another file's contents\n", "{option}");
        assert_ne!(fs::read(root.join("old.out")).unwrap(), kept.as_bytes());
        fs::remove_file(root.join("old.out")).unwrap();
    }
}

/// `OUT` that is already a file is the Rust model's file, whatever its name
#[test]
fn an_existing_plain_out_is_replaced() {
    let dir = inputs();
    let root = dir.path();
    for out in ["plain", "plain.rs"] {
        fs::write(root.join(out), "// an earlier model\n").unwrap();
        let ran = run(root, &["gen", "M.tla", "M.cfg", out]);
        assert_eq!(ran.status.code(), Some(0), "{}", said(&ran));
        let model = fs::read_to_string(root.join(out)).unwrap();
        assert!(model.starts_with("//! Generated by warpspec"), "{model}");
        let manifest = fs::read(root.join("plain.manifest.json")).unwrap();
        let manifest: serde_json::Value = serde_json::from_slice(&manifest).unwrap();
        assert_eq!(manifest["files"][0]["file"], out);
    }
}

/// A reader of the intermediate code finds it by this extension
#[test]
fn emit_lir_requires_the_lir_extension() {
    let dir = inputs();
    for bad in ["cpu.ir", "cpu", "cpu.lir.json"] {
        let args = ["gen", "M.tla", "M.cfg", "out.rs", "--emit-lir", bad];
        refused(
            dir.path(),
            &args,
            &["--emit-lir", bad, "does not end in .lir"],
        );
    }
    let args = ["gen", "M.tla", "M.cfg", "out.rs", "--emit-lir", "cpu.lir"];
    let out = run(dir.path(), &args);
    assert_eq!(out.status.code(), Some(0), "{}", said(&out));
    assert!(dir.path().join("cpu.lir").is_file());
}
