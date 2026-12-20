//! `cargo xtask fuzz setup`: the pinned JDK, Maven and FuzzTLA, each downloaded into its own
//! directory, checked against its published digest, and FuzzTLA built with Maven; also the
//! two JARs TLC's command line needs beside the TLC FuzzTLA builds against

use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;

use color_eyre::eyre::{Result, WrapErr, bail, ensure};
use zip::ZipArchive;

use super::Tools;
use crate::util;
use crate::verify::{suites, tlc_suite::TLAPLUS_REV};

/// Resolve the same TLC revision and Java overrides for search and trace replay
pub(super) fn differential_jars(
    root: &Path,
    explicit: Option<&Path>,
) -> Result<(PathBuf, PathBuf)> {
    let jar = match explicit {
        Some(path) => util::absolute(path)?,
        None => crate::verify::trace_validate::tools_dir(root, None)?.join("tla2tools.jar"),
    };
    let file = fs::File::open(&jar)
        .wrap_err_with(|| format!("open {} (use --tla2tools or TLA2TOOLS_JAR)", jar.display()))?;
    let mut manifest = String::new();
    ZipArchive::new(file)?
        .by_name("META-INF/MANIFEST.MF")?
        .read_to_string(&mut manifest)?;
    let manifest = manifest.replace("\r\n ", "").replace("\n ", "");
    let rev = manifest
        .lines()
        .take_while(|l| !l.is_empty())
        .find_map(|l| l.strip_prefix("X-Git-Revision:"))
        .map(str::trim);
    ensure!(
        rev == Some(TLAPLUS_REV),
        "{} has TLC revision {}, expected {TLAPLUS_REV} (use --tla2tools or TLA2TOOLS_JAR)",
        jar.display(),
        rev.unwrap_or("unknown")
    );
    let community = suites::community_jar(root)?;
    // the JVM searches the manifest's siblings before the next explicit classpath entry
    for name in ["CommunityModules-deps.jar", "CommunityModules.jar"] {
        let sibling = jar.with_file_name(name);
        if sibling.try_exists()? && fs::read(&sibling)? != fs::read(&community)? {
            bail!(
                "{} shadows the pinned {}",
                sibling.display(),
                community.display()
            );
        }
    }
    Ok((jar, community))
}

/// FuzzTLA's repository and the pinned stock commit
pub const FUZZTLA_REPO: &str = "https://github.com/tlaplus/model-checker-hardening";
pub const FUZZTLA_REV: &str = "fba710857834a9edade03bfcbb5a37ab117d78fe";

/// A release archive and the digest its publisher lists for it
struct Archive {
    name: &'static str,
    url: &'static str,
    /// `sha256sum` or `sha512sum`
    tool: &'static str,
    digest: &'static str,
    /// A file the unpacked archive holds, which marks it as installed
    marker: &'static str,
}

/// Temurin's JDK 25 (FuzzTLA compiles for release 25; the system Java is a runtime only)
const JDK: Archive = Archive {
    name: "jdk",
    url: "https://github.com/adoptium/temurin25-binaries/releases/download/jdk-25.0.5.1%2B2/OpenJDK25U-jdk_x64_linux_hotspot_25.0.5.1_2.tar.gz",
    tool: "sha256sum",
    digest: "760f91b22c3efc9bd1b64ff950598231be82928cc807e30691a0e7a2995a62c0",
    marker: "bin/javac",
};

/// Maven 3.9.11; FuzzTLA needs 3.9.10 or newer
const MAVEN: Archive = Archive {
    name: "maven",
    url: "https://archive.apache.org/dist/maven/maven-3/3.9.11/binaries/apache-maven-3.9.11-bin.tar.gz",
    tool: "sha512sum",
    digest: "bcfe4fe305c962ace56ac7b5fc7a08b87d5abd8b7e89027ab251069faebee516b0ded8961445d6d91ec1985dfe30f8153268843c89aa392733d1a3ec956c9978",
    marker: "bin/mvn",
};

/// A JAR from Maven Central, with the SHA-256 of the file whose SHA-1 Central lists
pub struct Jar {
    pub file: &'static str,
    url: &'static str,
    sha256: &'static str,
}

/// What TLC's command line needs on the classpath beside the tla2tools snapshot FuzzTLA
/// builds against, which bundles neither: its POM lists mailapi, which `tlc2.TLC` loads at
/// startup, and it uses Gson without listing it (FuzzTLA pins 2.14.0 for that reason)
pub const TLC_DEPS: [Jar; 2] = [
    Jar {
        file: "mailapi-1.6.8.jar",
        url: "https://repo1.maven.org/maven2/com/sun/mail/mailapi/1.6.8/mailapi-1.6.8.jar",
        sha256: "7e48062979926440efc304514035bff83199d9fbb34470fbc6355f0827755914",
    },
    Jar {
        file: "gson-2.14.0.jar",
        url: "https://repo1.maven.org/maven2/com/google/code/gson/gson/2.14.0/gson-2.14.0.jar",
        sha256: "2cbd119bf1961c28788310963dc80ba65f58cdeec1dd139c8bdb1240faa2c36f",
    },
];

/// Installs whatever `dir` lacks and builds FuzzTLA at [`FUZZTLA_REV`]
pub fn setup(dir: &Path) -> Result<()> {
    setup_ref(dir, FUZZTLA_REV)
}

/// Installs whatever `dir` lacks and builds FuzzTLA at `rev`
pub fn setup_ref(dir: &Path, rev: &str) -> Result<()> {
    let tools = Tools {
        dir: dir.to_path_buf(),
    };
    fs::create_dir_all(dir)?;
    for archive in [&JDK, &MAVEN] {
        install(dir, archive)?;
    }
    for jar in &TLC_DEPS {
        fetch(&tools.tlc_deps(), jar)?;
    }

    let src = tools.source();
    if !src.join(".git").is_dir() {
        util::run_checked(
            Command::new("git")
                .args(["clone", "--quiet", FUZZTLA_REPO])
                .arg(&src),
        )?;
    }
    let head = util::capture_now(
        Command::new("git")
            .arg("-C")
            .arg(&src)
            .args(["rev-parse", "HEAD"]),
    )?;
    if head.stdout.trim() != rev {
        util::run_checked(
            Command::new("git")
                .arg("-C")
                .arg(&src)
                .args(["fetch", "--quiet", "origin", rev]),
        )?;
        util::run_checked(
            Command::new("git")
                .arg("-C")
                .arg(&src)
                .args(["checkout", "--quiet", "--detach", rev]),
        )?;
    }

    // the tests take long and need tools of their own; the campaign needs only the JAR
    let mut mvn = Command::new(tools.maven());
    mvn.args(["-B", "-q", "-DskipTests", "package"])
        .current_dir(&src);
    tools.java_env(&mut mvn);
    util::run_checked(&mut mvn)?;
    Tools::installed(dir.to_path_buf())?;
    util::say(&format!("FuzzTLA {rev} built in {}", src.display()));
    Ok(())
}

/// Downloads `jar` into `dir` unless it is there, checking its digest before it takes the
/// file's name
fn fetch(dir: &Path, jar: &Jar) -> Result<()> {
    let target = dir.join(jar.file);
    if target.is_file() {
        return Ok(());
    }
    fs::create_dir_all(dir)?;
    let partial = dir.join(format!("{}.part", jar.file));
    util::run_checked(
        Command::new("curl")
            .args(["-fsSL", "-o"])
            .arg(&partial)
            .arg(jar.url),
    )?;
    let sum = util::capture_now(Command::new("sha256sum").arg(&partial))?;
    let got = sum.stdout.split_whitespace().next().unwrap_or_default();
    if got != jar.sha256 {
        fs::remove_file(&partial)?;
        bail!(
            "{} digest {got} differs from the pinned {}",
            jar.url,
            jar.sha256
        );
    }
    fs::rename(&partial, &target)?;
    Ok(())
}

/// Downloads `a` into `<dir>/downloads/<name>`, checks its digest and unpacks it into a new
/// `<dir>/<name>`
fn install(dir: &Path, a: &Archive) -> Result<()> {
    let target = dir.join(a.name);
    if target.join(a.marker).is_file() {
        return Ok(());
    }
    let downloads = dir.join("downloads").join(a.name);
    fs::create_dir_all(&downloads)?;
    let file = downloads.join("archive.tar.gz");
    util::run_checked(
        Command::new("curl")
            .args(["-fsSL", "-o"])
            .arg(&file)
            .arg(a.url),
    )?;
    let sum = util::capture_now(Command::new(a.tool).arg(&file))?;
    let got = sum.stdout.split_whitespace().next().unwrap_or_default();
    if got != a.digest {
        bail!(
            "{} digest {got} differs from the pinned {}",
            a.url,
            a.digest
        );
    }
    if target.exists() {
        fs::remove_dir_all(&target)?;
    }
    fs::create_dir_all(&target)?;
    util::run_checked(
        Command::new("tar")
            .arg("-xzf")
            .arg(&file)
            .arg("-C")
            .arg(&target)
            .arg("--strip-components=1"),
    )?;
    if !target.join(a.marker).is_file() {
        bail!("{} holds no {}", target.display(), a.marker);
    }
    Ok(())
}
