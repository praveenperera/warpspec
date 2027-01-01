//! The live TLC that tests compare WarpSpec with
//!
//! A test that runs TLC beside WarpSpec gets its jars here. Without them it leaves the comparison
//! out and says so, unless [`REQUIRE_TLC`] is set: then it fails, so a run that stands for a
//! release cannot pass on a comparison nobody made
#![allow(dead_code)]

use std::{
    env,
    ffi::OsString,
    io::{self, Write as _},
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::OnceLock,
};

/// Set to 1 by a run that must compare with TLC
const REQUIRE_TLC: &str = "WARPSPEC_REQUIRE_TLC";

/// Names TLC's jar, which must then be one that runs
const NAMED_JAR: &str = "TLA2TOOLS_JAR";

const TLC: &str = "tla2tools.jar";
const COMMUNITY: &str = "CommunityModules-deps.jar";

/// TLC's jar, which `java` runs here, none where the comparison is left out. It is
/// `TLA2TOOLS_JAR`, or the one in `tools/` of this checkout or of the main checkout its
/// worktree belongs to
pub fn jar() -> Option<&'static Path> {
    static JAR: OnceLock<Option<PathBuf>> = OnceLock::new();
    JAR.get_or_init(|| found(tlc())).as_deref()
}

/// The CommunityModules jar beside [`jar`], or in the same `tools/` as it is looked for in
pub fn community() -> Option<&'static Path> {
    static JAR: OnceLock<Option<PathBuf>> = OnceLock::new();
    JAR.get_or_init(|| {
        let beside = jar()?.with_file_name(COMMUNITY);
        found(if beside.is_file() {
            Ok(beside)
        } else {
            in_tools(COMMUNITY)
        })
    })
    .as_deref()
}

/// The classpath that runs TLC with CommunityModules
pub fn with_community() -> Option<OsString> {
    let jars = [jar()?, community()?];
    Some(env::join_paths(jars).expect("jar paths a classpath can hold"))
}

/// What `looked_for` gave. Without it the comparisons are left out, or fail where the run
/// requires them
fn found(looked_for: Result<PathBuf, String>) -> Option<PathBuf> {
    let missing = match looked_for {
        Ok(jar) => return Some(jar),
        Err(missing) => missing,
    };
    let required = match env::var(REQUIRE_TLC) {
        Ok(value) if value == "1" => true,
        Ok(value) => panic!("{REQUIRE_TLC} is {value:?}, which is not 1"),
        Err(env::VarError::NotPresent) => false,
        Err(error) => panic!("{REQUIRE_TLC}: {error}"),
    };
    assert!(!required, "{missing}, and {REQUIRE_TLC}=1 asks for TLC");
    // libtest hides what the print macros of a passing test wrote
    writeln!(io::stderr(), "skipped TLC's side: {missing}").expect("write to stderr");
    None
}

/// TLC's jar where `java` can run it, or what is missing. A jar named by hand must be there
fn tlc() -> Result<PathBuf, String> {
    let named = env::var_os(NAMED_JAR).map(PathBuf::from);
    let jar = match &named {
        Some(jar) => present(jar.clone()),
        None => in_tools(TLC),
    };
    let usable = jar.and_then(|jar| java().map(|()| jar));
    if let (Some(named), Err(missing)) = (&named, &usable) {
        panic!("{NAMED_JAR} is {}, but {missing}", named.display());
    }
    usable
}

fn java() -> Result<(), String> {
    let ran = Command::new("java")
        .arg("-version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status();
    match ran {
        Ok(status) if status.success() => Ok(()),
        Ok(status) => Err(format!("`java -version` gives {status}")),
        Err(error) => Err(format!("no java runs here: {error}")),
    }
}

fn present(path: PathBuf) -> Result<PathBuf, String> {
    if path.is_file() {
        Ok(std::path::absolute(path).expect("a working directory"))
    } else {
        Err(format!("there is no {}", path.display()))
    }
}

fn in_tools(name: &str) -> Result<PathBuf, String> {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let root = here
        .ancestors()
        .find(|dir| dir.join("tests/support/live_tlc.rs").is_file())
        .expect("the repository");
    let local = root.join("tools").join(name);
    if local.is_file() {
        return Ok(local);
    }
    present(main_checkout(root).join("tools").join(name))
}

/// The main checkout whose worktree `root` is, itself where it is one
fn main_checkout(root: &Path) -> PathBuf {
    let common = Command::new("git")
        .args(["rev-parse", "--path-format=absolute", "--git-common-dir"])
        .current_dir(root)
        .output()
        .ok()
        .filter(|out| out.status.success())
        .and_then(|out| String::from_utf8(out.stdout).ok());
    common
        .as_deref()
        .and_then(|dir| Path::new(dir.trim()).parent())
        .unwrap_or(root)
        .to_owned()
}
