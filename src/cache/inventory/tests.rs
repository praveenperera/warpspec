use super::{super::entry::*, *};
use std::path::PathBuf;

/// Writes each of `files`, with the directories it needs
fn put(dir: &Path, files: &[&str]) {
    for name in files {
        let path = dir.join(name);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, "x").unwrap();
    }
}

/// A marked tree of this kind in a cache at `root`, with `files` in it
fn tree(root: &Path, kind: EntryTree, name: &str, files: &[&str]) -> PathBuf {
    let entry = kind.entry(root, name);
    let dir = entry.dir.path();
    put(&dir, files);
    let listed: String = files
        .iter()
        .map(|path| format!("{:x} 1 {path}\n", Sha256::digest("x")))
        .collect();
    let listed = match kind {
        EntryTree::Runner | EntryTree::Target => String::new(),
        EntryTree::Nvrtc | EntryTree::Runtime | EntryTree::Bundled => listed,
    };
    fs::create_dir_all(&dir).unwrap();
    fs::write(dir.join(entry.marker.file), entry.marker.text + &listed).unwrap();
    dir
}

/// Whether `dir` is this kind of tree, and is none once it holds something else anywhere:
/// `strays` are paths warpspec gives no file
fn owned_until(kind: EntryTree, name: &str, dir: &Path, strays: &[&str]) {
    let owned = || kind.owns(name, dir, Layout::Current);
    assert!(owned(), "{kind:?}");
    for stray in strays {
        let path = dir.join(stray);
        // the outermost directory the stray brings with it
        let made = path.ancestors().skip(1).take_while(|p| !p.exists()).last();
        let made = made.map(Path::to_path_buf);
        put(dir, &[stray]);
        assert!(!owned(), "{kind:?} with {stray}");
        fs::remove_file(&path).unwrap();
        #[cfg(unix)]
        {
            std::os::unix::fs::symlink("/dev/null", &path).unwrap();
            assert!(!owned(), "{kind:?} with a symlink at {stray}");
            fs::remove_file(&path).unwrap();
        }
        if let Some(made) = made {
            fs::remove_dir_all(made).unwrap();
        }
        assert!(owned(), "{kind:?} without {stray}");
    }
}

const ARCHIVE: &str = "0123456789abcdef-0123456789abcdef01234567.metalarchive";

#[test]
fn a_model_directory_holds_only_what_a_check_writes() {
    let t = tempfile::tempdir().unwrap();
    let (new, old) = ("a".repeat(64), "b".repeat(20));
    let runner = ["runner", ".warpspec-runner", ".warpspec-lease"];
    let dir = tree(t.path(), EntryTree::Runner, &new, &runner);
    let strays = ["notes.txt", "runner.bak", "sub/runner", "zero/notes"];
    owned_until(EntryTree::Runner, &new, &dir, &strays);

    // an older release's also holds its sources, lowered forms and Metal archives
    let files = [
        "runner",
        "model.rs",
        "models.rs",
        "source.txt",
        "model.rs.partial-12-3",
        "zero/0123abcd/model.lir",
        "zero/0123abcd/model.so",
        "zero/0123abcd/model.json.partial-1-0",
        ARCHIVE,
    ];
    let dir = tree(t.path(), EntryTree::Runner, &old, &files);
    fs::create_dir(dir.join("ptx-out")).unwrap();
    fs::write(
        dir.join("ptx-out/model.ptx"),
        "//\n.version 8.0\n.target sm_90\n",
    )
    .unwrap();
    let strays = [
        "zero/0123abcd/notes.txt",
        "zero/notes/model.lir",
        "ptx-out/foreign.ptx",
        "ptx-out/notes.txt",
        "gpu-src/host/src/lib.rs",
    ];
    owned_until(EntryTree::Runner, &old, &dir, &strays);
}

#[test]
fn a_directory_under_another_key_or_without_its_marker_is_foreign() {
    let t = tempfile::tempdir().unwrap();
    let (key, other) = ("a".repeat(64), "b".repeat(64));
    let dir = tree(t.path(), EntryTree::Runner, &key, &["runner"]);
    assert!(EntryTree::Runner.owns(&key, &dir, Layout::Current));
    // a copy of it by another name still has the first one's marker
    assert!(!EntryTree::Runner.owns(&other, &dir, Layout::Current));
    assert!(!EntryTree::Target.owns(&key, &dir, Layout::Current));
    fs::remove_file(dir.join(".warpspec-model")).unwrap();
    assert!(!EntryTree::Runner.owns(&key, &dir, Layout::Current));
}

#[test]
fn a_build_directory_holds_only_what_cargo_and_rustc_write() {
    let t = tempfile::tempdir().unwrap();
    let name = "0123456789abcdef";
    let files = [
        "models/1234-5/model.rs",
        "models/1234-5/models.rs",
        "runtime/ab/host/Cargo.toml",
        "runtime/ab/host/src/lib.rs",
        "runtime/ab/gen/Model.tla",
        "target/CACHEDIR.TAG",
        "target/.rustc_info.json",
        "target/.warpspec-runner.lock",
        "target/release/.cargo-lock",
        "target/release/warpspec-host",
        "target/release/warpspec-host.d",
        "target/release/.fingerprint/serde-1a2b/invoked.timestamp",
        "target/release/.fingerprint/serde-1a2b/lib-serde.json",
        "target/release/deps/libserde-1a2b.rlib",
        "target/release/deps/warpspec_host-1a2b.warpspec_host.cgu.0.rcgu.o",
        "target/release/deps/rmetaAbC123/full.rmeta",
        "target/release/build/serde-1a2b/out/private.rs",
        "target/release/build/serde-1a2b/output",
        "target/release/incremental/host-1a2b/s-x-y/query-cache.bin",
    ];
    let dir = tree(t.path(), EntryTree::Target, name, &files);
    let strays = [
        "notes.txt",
        "models/1234-5/notes.txt",
        "runtime/ab/host/src/notes.txt",
        "target/notes.txt",
        "target/release/thesis.pdf",
        "target/release/deps/notes.txt",
        "target/release/build/serde-1a2b/out/Mine.tla",
        "target/release/.fingerprint/serde-1a2b/notes.txt",
        "target/release/incremental/host-1a2b/notes.txt",
        "target/debug/warpspec-host",
    ];
    owned_until(EntryTree::Target, name, &dir, &strays);

    // older releases marked the cargo target directory itself
    let older = "fedcba9876543210";
    let files = ["CACHEDIR.TAG", "release/warpspec-host"];
    let dir = tree(t.path(), EntryTree::Target, older, &files);
    fs::create_dir(dir.join("tmp")).unwrap();
    owned_until(
        EntryTree::Target,
        older,
        &dir,
        &["tmp/notes", "release/notes.txt"],
    );
}

/// Cargo 1.100 nests each unit of `build/<crate>/` in a directory of its own
#[test]
fn nested_build_units_are_the_runners() {
    let t = tempfile::tempdir().unwrap();
    let name = "0123456789abcdef";
    // a library's unit, a build script's, and the unit running it
    let (lib, script, run) = ("53990ab79f2239db", "1f556a046c37a163", "0f394088023f3e87");
    let files: Vec<String> = [
        format!("{lib}/out/libserde_core-{lib}.rlib"),
        format!("{lib}/out/libserde_core-{lib}.rmeta"),
        format!("{lib}/out/serde_core-{lib}.d"),
        format!("{lib}/fingerprint/invoked.timestamp"),
        format!("{lib}/fingerprint/dep-lib-serde_core"),
        format!("{lib}/fingerprint/lib-serde_core"),
        format!("{lib}/fingerprint/lib-serde_core.json"),
        format!("{lib}/fingerprint/output-lib-serde_core"),
        format!("{script}/out/build_script_build"),
        format!("{script}/out/build_script_build.d"),
        format!("{script}/fingerprint/build-script-build-script-build"),
        format!("{script}/fingerprint/dep-build-script-build-script-build"),
        format!("{run}/out/private.rs"),
        format!("{run}/fingerprint/run-build-script-build-script-build.json"),
        format!("{run}/run/invoked.timestamp"),
        format!("{run}/run/root-output"),
        format!("{run}/run/stderr"),
        format!("{run}/run/stdout"),
    ]
    .map(|unit| format!("target/release/build/serde_core/{unit}"))
    .into();
    let files: Vec<_> = files.iter().map(String::as_str).collect();
    let dir = tree(t.path(), EntryTree::Target, name, &files);
    let stray = format!("target/release/build/serde_core/{lib}/out/notes.txt");
    owned_until(EntryTree::Target, name, &dir, &[&stray]);
}

/// A manifest lists every file of its tree with its length and hash, so an added, edited or
/// missing one makes the tree foreign
#[test]
fn a_listed_tree_holds_exactly_what_its_manifest_says() {
    let t = tempfile::tempdir().unwrap();
    for (kind, name) in [
        (EntryTree::Runtime, "0123456789abcdef"),
        (EntryTree::Bundled, "0123456789abcdef"),
        (EntryTree::Nvrtc, "12.9.86-linux-x86_64"),
    ] {
        let files = ["host/src/lib.rs", "host/Cargo.toml"];
        let dir = tree(t.path(), kind, name, &files);
        let strays = ["notes.txt", "host/src/mine.rs", "extra/lib.rs"];
        owned_until(kind, name, &dir, &strays);

        let file = dir.join("host/Cargo.toml");
        let owned = || kind.owns(name, &dir, Layout::Current);
        fs::write(&file, "y").unwrap();
        assert!(!owned(), "{kind:?} with an edit of the same length");
        fs::remove_file(&file).unwrap();
        assert!(!owned(), "{kind:?} without a listed file");
        fs::write(&file, "x").unwrap();
        assert!(owned());
        fs::create_dir(dir.join("empty")).unwrap();
        assert!(!owned(), "{kind:?} with an unlisted directory");
    }
}

#[cfg(unix)]
#[test]
fn a_listed_link_is_owned_only_with_its_target() {
    use std::os::unix::fs::symlink;
    let t = tempfile::tempdir().unwrap();
    let name = "12.9.86-linux-x86_64";
    let dir = tree(t.path(), EntryTree::Nvrtc, name, &["lib/libnvrtc.so.12"]);
    let manifest = dir.join(EntryTree::Nvrtc.entry(t.path(), name).marker.file);
    let text = fs::read_to_string(&manifest).unwrap();
    fs::write(&manifest, text + "link libnvrtc.so.12 lib/libnvrtc.so\n").unwrap();
    let owned = || EntryTree::Nvrtc.owns(name, &dir, Layout::Current);
    assert!(!owned(), "the listed link is missing");
    let link = dir.join("lib/libnvrtc.so");
    symlink("libnvrtc.so.12", &link).unwrap();
    assert!(owned());
    fs::remove_file(&link).unwrap();
    symlink("/etc/passwd", &link).unwrap();
    assert!(!owned(), "the link points elsewhere");
}

/// Manifest lines that would have a file outside the tree vouched for list nothing
#[test]
fn a_manifest_names_only_plain_paths_in_its_tree() {
    let t = tempfile::tempdir().unwrap();
    let name = "0123456789abcdef";
    let hash = format!("{:x}", Sha256::digest("x"));
    for line in [
        format!("{hash} 1 ../outside"),
        format!("{hash} 1 /etc/passwd"),
        format!("{hash} 1 a\\b"),
        format!("{hash} x file"),
        "nothash 1 file".to_owned(),
        "link ../up file".to_owned(),
        "garbage".to_owned(),
    ] {
        let dir = tree(t.path(), EntryTree::Runtime, name, &[]);
        assert!(EntryTree::Runtime.owns(name, &dir, Layout::Current));
        let manifest = dir.join(EntryTree::Runtime.entry(t.path(), name).marker.file);
        let text = fs::read_to_string(&manifest).unwrap();
        fs::write(&manifest, format!("{text}{line}\n")).unwrap();
        assert!(
            !EntryTree::Runtime.owns(name, &dir, Layout::Current),
            "{line}"
        );
    }
}
