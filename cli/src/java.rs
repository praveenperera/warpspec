//! `warpspec java`: a stand-in for `java` under the scripts, editors and agents that run the
//! TLA+ tools as `java -XX:+UseParallelGC -cp tla2tools.jar tlc2.TLC ...` or
//! `java ... tla2sany.SANY ...`. It skips the JVM's own options, keeps the module search path
//! and the system properties (`-Dname=value`, which `TLCGet("-Dname")` reads) the Java tools
//! would read from the command line, and runs the main class's warpspec
//! counterpart: `tlc2.TLC` as `warpspec tlc`, `tla2sany.SANY` as `warpspec sany` and
//! `pcal.trans` as `warpspec pcal`. Any other main class, and any JVM option it does not know,
//! is refused with an error, so a script never takes a tool that did not run for one that
//! passed
//!
//! The Java tools look for a module in their working directory, then (TLC only) in the root
//! spec's directory, then in each directory of the `TLA-Library` system property, then under
//! `tla2sany/StandardModules` on the classpath, and look up a root spec that is not where its
//! path points the same way. [`ModulePath`] holds the part the command line gives

use std::ffi::OsString;
use std::fmt;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use clap::Parser;

use crate::generator::JvmProperties;
use crate::{pcal, sany, tlc};

/// The Java system property SANY and TLC read their module search path from
const TLA_LIBRARY_NAME: &str = "TLA-Library";

/// Where the TLA+ tools keep their standard modules, as a classpath resource
const STANDARD_MODULES: &str = "tla2sany/StandardModules";

/// The jar the TLA+ tools ship in, whose manifest names `tlc2.TLC`
const TLA2TOOLS_JAR: &str = "tla2tools.jar";

const USAGE: &str = "Usage: warpspec java [JVM_OPTIONS] MAIN_CLASS [ARGS]...";

const HELP: &str = "\
warpspec java: run the TLA+ tools' Java command lines with warpspec

Usage: warpspec java [JVM_OPTIONS] MAIN_CLASS [ARGS]...

Takes the command line a script or editor gives `java` and runs the main class's warpspec
counterpart, with the same arguments and exit codes:

  tlc2.TLC        warpspec tlc   (also `-jar tla2tools.jar`, whose main class it is)
  tla2sany.SANY   warpspec sany
  pcal.trans      warpspec pcal

Modules are looked up as the Java tools look them up: in the working directory, then (TLC
only) the spec's directory, then the directories of the last -DTLA-Library=DIRS, then
tla2sany/StandardModules under each classpath directory, then the CommunityModules, TLC and
TLAPS modules built into warpspec, then SANY's standard modules. A spec not found where its
path points is looked up the same way.

System properties (-Dname=value) are kept for TLCGet(\"-Dname\") to read, as TLC reads them,
from JAVA_TOOL_OPTIONS, JDK_JAVA_OPTIONS, the command line and _JAVA_OPTIONS in that order,
the last value of a name winning. Only the properties given are set, as in plain java:
TLCGet(\"-Dtlc2.tool.impl.Tool.cdot\") reads the key itself unless one sets it, and a spec
that reaches action composition (\\cdot) without -Dtlc2.tool.impl.Tool.cdot=true exits 1
with an error, as TLC evaluates it only with that property. A property the JVM owns, such
as java.version, always exits 1 with an error when TLCGet reads it, even when -D sets it,
as the JVM sets or overrides its value itself; another property TLC sets itself exits 1
with an error unless -D sets it.
Other JVM options (-X..., -XX:..., -ea, -server, --add-opens, ...) are skipped. An argument
file (@FILE), options file (-XX:VMOptionsFile=, -XX:Flags=, -Xoptionsfile=), or startup
agent (-javaagent:, -agentlib:, -agentpath:, -Xrun), on the command line or in those
variables, exits 1 with an error, as it may set or mutate properties warpspec cannot read. An
unknown option, or any other main class, such as tlc2.REPL, exits 1 with an error.";

/// The main classes warpspec runs
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tool {
    /// `tlc2.TLC`, run as `warpspec tlc`
    Tlc,
    /// `tla2sany.SANY`, run as `warpspec sany`
    Sany,
    /// `pcal.trans`, run as `warpspec pcal`
    Pcal,
}

impl Tool {
    fn of(class: &str) -> Option<Self> {
        match class {
            "tlc2.TLC" => Some(Self::Tlc),
            "tla2sany.SANY" => Some(Self::Sany),
            "pcal.trans" => Some(Self::Pcal),
            _ => None,
        }
    }
}

/// The module search path a `java` command line gives the TLA+ tools, after the working
/// directory (and, for TLC, the spec's own directory)
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ModulePath {
    /// The directories of the `TLA-Library` property, in order
    pub library: Vec<PathBuf>,
    /// `tla2sany/StandardModules` under each classpath directory, in classpath order
    pub classpath: Vec<PathBuf>,
}

impl ModulePath {
    /// The directories searched, in order
    pub fn dirs(&self) -> impl Iterator<Item = PathBuf> + '_ {
        self.library.iter().chain(&self.classpath).cloned()
    }

    /// Where the tools read the root spec `spec` from: where its path points when there is a
    /// file there, as the working directory comes first, else the first of the search path's
    /// directories holding it; else `spec`, which then fails to load
    pub fn find(&self, spec: &Path) -> PathBuf {
        if spec.is_file() || spec.is_absolute() {
            return spec.to_path_buf();
        }
        self.dirs()
            .map(|dir| dir.join(spec))
            .find(|p| p.is_file())
            .unwrap_or_else(|| spec.to_path_buf())
    }
}

/// A `java` command line, parsed
#[derive(Debug, PartialEq)]
pub struct Invocation {
    pub tool: Tool,
    pub path: ModulePath,
    /// The system properties the command line sets, the last value of each winning
    pub properties: JvmProperties,
    /// The arguments after the main class, the tool's own
    pub args: Vec<OsString>,
}

/// What a `java` command line asks for, when it is not a tool to run
#[derive(Debug, PartialEq)]
pub enum ArgError {
    /// `-help`, `-h`, `-?` or `--help`
    Help,
    /// `-version` or `--version`
    Version,
    /// A JVM option this shim does not know, which a real `java` might read otherwise
    Unknown(String),
    MissingValue(String),
    NoMainClass,
    /// `-jar` with a jar other than tla2tools.jar, whose main class is unknown
    UnknownJar(String),
    /// A main class warpspec has no counterpart for
    UnsupportedClass(String),
    /// A JVM option whose system properties warpspec cannot read: an argument file, an
    /// options file, a startup agent (`-javaagent:`, `-agentlib:`, `-agentpath:`, `-Xrun`),
    /// or quoting in an environment variable
    Unreadable {
        source: OptionSource,
        option: String,
    },
    /// An environment variable the JVM reads options from whose value is not UTF-8 text, so
    /// the system properties its options set cannot be told; `option` is the first option
    /// holding such bytes, with each replaced by U+FFFD
    NotUtf8 {
        source: OptionSource,
        option: String,
    },
}

/// Where the JVM read an option from
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OptionSource {
    /// The `java` command line, before the main class
    CommandLine,
    /// An environment variable the JVM reads options from, such as `JDK_JAVA_OPTIONS`
    Env(&'static str),
}

impl fmt::Display for OptionSource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CommandLine => f.write_str("the command line"),
            Self::Env(var) => f.write_str(var),
        }
    }
}

/// What a JVM option means for the system properties
#[derive(Debug, PartialEq, Eq)]
enum JvmOption<'a> {
    /// `-Dname=value`, or `-Dname`, which Java sets to the empty string
    Property { name: &'a str, value: &'a str },
    /// An option that reads more options from a file or loads a JVM startup agent, either of
    /// which may set or mutate system properties before TLC starts: an `@` argument file,
    /// HotSpot's `-XX:Flags=` and `-XX:VMOptionsFile=`, OpenJ9's `-Xoptionsfile=`, or a
    /// startup agent (`-javaagent:`, `-agentlib:`, `-agentpath:`, `-Xrun`)
    Unreadable,
    /// Any other option, which sets no system property
    Other,
}

impl<'a> JvmOption<'a> {
    /// Options that read further options from a file or load a JVM startup agent, by prefix
    const UNREADABLE: &'static [&'static str] = &[
        "@",
        "-XX:Flags=",
        "-XX:VMOptionsFile=",
        "-Xoptionsfile=",
        "-javaagent:",
        "-agentlib:",
        "-agentpath:",
        "-Xrun",
    ];

    fn of(option: &'a str) -> Self {
        if let Some(p) = option.strip_prefix("-D") {
            let (name, value) = p.split_once('=').unwrap_or((p, ""));
            Self::Property { name, value }
        } else if Self::UNREADABLE.iter().any(|f| option.starts_with(f)) {
            Self::Unreadable
        } else {
            Self::Other
        }
    }

    /// Sets this option's system property, or refuses an unreadable option read from `source`
    fn apply(
        option: &'a str,
        source: OptionSource,
        properties: &mut JvmProperties,
    ) -> Result<Self, ArgError> {
        let kind = Self::of(option);
        match kind {
            Self::Property { name, value } => properties.set(name, value),
            Self::Unreadable => {
                return Err(ArgError::Unreadable {
                    source,
                    option: option.to_string(),
                });
            }
            Self::Other => {}
        }
        Ok(kind)
    }
}

impl fmt::Display for ArgError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Help => f.write_str("-help"),
            Self::Version => f.write_str("-version"),
            Self::Unknown(flag) => write!(f, "unrecognized java option: {flag}"),
            Self::MissingValue(flag) => write!(f, "the java option {flag} needs a value"),
            Self::NoMainClass => f.write_str("missing the main class, such as tlc2.TLC"),
            Self::UnknownJar(jar) => write!(
                f,
                "cannot tell the main class of {jar}: warpspec java runs -jar only for {TLA2TOOLS_JAR} (tlc2.TLC); name the main class instead"
            ),
            Self::UnsupportedClass(class) => write!(
                f,
                "warpspec java runs only tlc2.TLC (warpspec tlc), tla2sany.SANY (warpspec sany) and pcal.trans (warpspec pcal), not {class}; run {class} with Java and the TLA+ tools"
            ),
            Self::Unreadable { source, option } => write!(
                f,
                "{source} holds {option}, which may set or mutate Java system properties warpspec java cannot read; give the options without quotes, argument files, options files or JVM startup agents"
            ),
            Self::NotUtf8 { source, option } => write!(
                f,
                "{source} holds {option}, whose bytes are not UTF-8, so warpspec java cannot read the Java system properties it sets; give the options as UTF-8 text"
            ),
        }
    }
}

/// The classpath options, whose value is the next argument or follows `=` for the long one
const CLASSPATH: &[&str] = &["-cp", "-classpath", "--class-path"];

/// Other JVM options whose value is the next argument, or follows `=`
const WITH_VALUE: &[&str] = &[
    "-p",
    "--module-path",
    "--upgrade-module-path",
    "--add-modules",
    "--add-opens",
    "--add-exports",
    "--add-reads",
    "--limit-modules",
    "--patch-module",
    "--enable-native-access",
];

/// JVM options that tune the JVM alone, by prefix
const SKIPPED_PREFIXES: &[&str] = &[
    "-X",
    "-ea",
    "-da",
    "-enableassertions",
    "-disableassertions",
    "-esa",
    "-dsa",
    "-enablesystemassertions",
    "-disablesystemassertions",
    "-verbose",
    "-splash:",
];

/// JVM options that tune the JVM alone, whole
const SKIPPED: &[&str] = &["-server", "-client", "-showversion", "--enable-preview"];

/// The environment variables the JVM reads options from before the command line's own, in the
/// order it reads them (`java` puts `JDK_JAVA_OPTIONS` before the command line's options)
const ENV_BEFORE: &[&str] = &["JAVA_TOOL_OPTIONS", "JDK_JAVA_OPTIONS"];

/// The environment variable the JVM reads options from after the command line's own, so its
/// system properties override the command line's
const ENV_AFTER: &str = "_JAVA_OPTIONS";

/// Whether `c` is an ASCII whitespace separator in OpenJDK's `isspace()` option-env splitter
/// (`JAVA_TOOL_OPTIONS`, `JDK_JAVA_OPTIONS`, `_JAVA_OPTIONS`); Rust's `split_ascii_whitespace`
/// omits `\x0b` (vertical tab), which OpenJDK treats as an option separator
fn is_jvm_env_whitespace(c: char) -> bool {
    matches!(c, ' ' | '\t' | '\n' | '\r' | '\x0b' | '\x0c')
}

/// Sets the system properties the options of environment variable `var` set, as the JVM
/// splits them at white space; an option whose properties that split cannot tell (quoting, an
/// options file, or a startup agent, see [`JvmOption::Unreadable`]) is refused, as is a value
/// that is not UTF-8, whose properties the JVM decodes in a charset warpspec does not know
fn env_properties(
    var: &'static str,
    env: &dyn Fn(&str) -> Option<OsString>,
    properties: &mut JvmProperties,
) -> Result<(), ArgError> {
    let Some(value) = env(var) else {
        return Ok(());
    };
    let source = OptionSource::Env(var);
    let value = value.into_string().map_err(|raw| {
        let lossy = raw.to_string_lossy();
        let option = lossy
            .split(is_jvm_env_whitespace)
            .find(|o| o.contains(char::REPLACEMENT_CHARACTER))
            .unwrap_or(&lossy)
            .to_string();
        ArgError::NotUtf8 { source, option }
    })?;
    for option in value.split(is_jvm_env_whitespace).filter(|s| !s.is_empty()) {
        if option.contains(['"', '\'']) {
            return Err(ArgError::Unreadable {
                source,
                option: option.to_string(),
            });
        }
        JvmOption::apply(option, source, properties)?;
    }
    Ok(())
}

/// The paths of a path-separated list, as Java splits a classpath or `TLA-Library`
fn split(list: &str) -> impl Iterator<Item = PathBuf> + '_ {
    std::env::split_paths(list).filter(|d| !d.as_os_str().is_empty())
}

/// The tool and its arguments a `java` command line runs, with the JVM options of the
/// environment variables `env` gives (`JAVA_TOOL_OPTIONS`, `JDK_JAVA_OPTIONS` and
/// `_JAVA_OPTIONS`)
pub fn parse(
    args: &[OsString],
    env: &dyn Fn(&str) -> Option<OsString>,
) -> Result<Invocation, ArgError> {
    // like any system property, and like the classpath, the last one given wins
    let mut classpath: Option<String> = None;
    let mut properties = JvmProperties::java();
    for var in ENV_BEFORE {
        env_properties(var, env, &mut properties)?;
    }
    let mut args = args.iter();
    while let Some(arg) = args.next() {
        let text = arg.to_string_lossy();
        let mut value = |flag: &str| {
            args.next()
                .map(|v| v.to_string_lossy().into_owned())
                .ok_or_else(|| ArgError::MissingValue(flag.into()))
        };
        // a property sets, and an options file or startup agent is refused, before the JVM's
        // other options are skipped: `-XX:VMOptionsFile=`, `-Xoptionsfile=` and `-Xrun` look
        // like `-X` options to skip
        if let JvmOption::Property { .. } =
            JvmOption::apply(&text, OptionSource::CommandLine, &mut properties)?
        {
            continue;
        }
        let class = match &*text {
            "-help" | "-h" | "-?" | "--help" => return Err(ArgError::Help),
            "-version" | "--version" | "-fullversion" => return Err(ArgError::Version),
            "-jar" => {
                let jar = value("-jar")?;
                if Path::new(&jar)
                    .file_name()
                    .is_none_or(|n| n != TLA2TOOLS_JAR)
                {
                    return Err(ArgError::UnknownJar(jar));
                }
                classpath = Some(jar);
                "tlc2.TLC"
            }
            flag if CLASSPATH.contains(&flag) => {
                classpath = Some(value(flag)?);
                continue;
            }
            flag if WITH_VALUE.contains(&flag) => {
                value(flag)?;
                continue;
            }
            flag if SKIPPED.contains(&flag)
                || SKIPPED_PREFIXES.iter().any(|p| flag.starts_with(p)) =>
            {
                continue;
            }
            // the long options' `--name=value` form
            flag if flag.starts_with("--") && flag.contains('=') => {
                let (name, v) = flag.split_once('=').expect("contains =");
                if name == "--class-path" {
                    classpath = Some(v.to_string());
                } else if !WITH_VALUE.contains(&name) {
                    return Err(ArgError::Unknown(flag.into()));
                }
                continue;
            }
            flag if flag.starts_with('-') => return Err(ArgError::Unknown(flag.into())),
            class => class,
        };
        let tool = Tool::of(class).ok_or_else(|| ArgError::UnsupportedClass(class.into()))?;
        env_properties(ENV_AFTER, env, &mut properties)?;
        let path = ModulePath {
            library: properties
                .get(TLA_LIBRARY_NAME)
                .map(split)
                .into_iter()
                .flatten()
                .collect(),
            classpath: classpath
                .as_deref()
                .map(split)
                .into_iter()
                .flatten()
                .map(|entry| entry.join(STANDARD_MODULES))
                .filter(|dir| dir.is_dir())
                .collect(),
        };
        return Ok(Invocation {
            tool,
            path,
            properties,
            args: args.cloned().collect(),
        });
    }
    Err(ArgError::NoMainClass)
}

/// `warpspec java`: runs the tool the `java` command line `args` names, exiting with its exit
/// code, or 1 when there is none to run
pub fn main(args: &[OsString]) -> ExitCode {
    match parse(args, &|var| std::env::var_os(var)) {
        Ok(Invocation {
            tool: Tool::Tlc,
            path,
            properties,
            args,
        }) => tlc::main(&args, &path, &properties),
        Ok(Invocation {
            tool: Tool::Sany,
            path,
            args,
            ..
        }) => sany::main(&args, sany::Search::Java(path)),
        // pcal.trans reads only the file it translates, so the search path does not matter
        Ok(Invocation {
            tool: Tool::Pcal,
            args,
            ..
        }) => pcal_trans(args),
        Err(ArgError::Help) => {
            println!("{HELP}");
            ExitCode::SUCCESS
        }
        // java prints its version on stderr, where a script that probes it looks
        Err(ArgError::Version) => {
            eprintln!(
                "warpspec {}: runs tlc2.TLC, tla2sany.SANY and pcal.trans without Java",
                env!("CARGO_PKG_VERSION")
            );
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("warpspec java: {e}\n{USAGE}");
            ExitCode::from(1)
        }
    }
}

/// pcal.trans's command line, read as `warpspec pcal` reads its own
#[derive(Parser)]
#[command(name = "pcal.trans", disable_version_flag = true)]
struct PcalTrans {
    #[command(flatten)]
    args: pcal::PcalArgs,
}

fn pcal_trans(args: Vec<OsString>) -> ExitCode {
    // the rewrite reads options after a `pcal` word that follows the program name
    let mut argv = pcal::rewrite_java_options(
        ["pcal.trans".into(), "pcal".into()]
            .into_iter()
            .chain(args)
            .collect(),
    );
    argv.remove(1);
    match PcalTrans::try_parse_from(argv) {
        Ok(trans) => pcal::run(&trans.args),
        Err(e) => {
            let _ = e.print();
            if e.use_stderr() {
                ExitCode::from(1)
            } else {
                ExitCode::SUCCESS
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(a: &[&str]) -> Vec<OsString> {
        a.iter().map(OsString::from).collect()
    }

    /// `super::parse` with no JVM options in the environment
    fn parse(a: &[OsString]) -> Result<Invocation, ArgError> {
        super::parse(a, &|_| None)
    }

    fn library(dirs: &[&str]) -> String {
        let joined = std::env::join_paths(dirs).expect("joins");
        format!("-D{TLA_LIBRARY_NAME}={}", joined.to_string_lossy())
    }

    #[test]
    fn skips_jvm_options_and_keeps_the_library() {
        let inv = parse(&args(&[
            "-XX:+UseParallelGC",
            "-Xmx4g",
            "-cp",
            "/x/tla2tools.jar",
            "-Dtlc2.TLC.stopAfter=10",
            &library(&["a", "b"]),
            "-ea",
            "-server",
            "--add-opens=java.base/java.lang=ALL-UNNAMED",
            "--add-opens",
            "java.base/java.util=ALL-UNNAMED",
            "tlc2.TLC",
            "-workers",
            "4",
            "-cp",
            "Spec",
        ]))
        .expect("the arguments parse");
        assert_eq!(
            inv,
            Invocation {
                tool: Tool::Tlc,
                path: ModulePath {
                    library: vec!["a".into(), "b".into()],
                    // a jar holds no directory of modules
                    classpath: Vec::new(),
                },
                properties: {
                    let mut p = JvmProperties::java();
                    p.set("tlc2.TLC.stopAfter", "10");
                    p.set(
                        "TLA-Library",
                        &std::env::join_paths(["a", "b"])
                            .expect("joins")
                            .to_string_lossy(),
                    );
                    p
                },
                // the tool's own arguments are passed on whole, JVM-like or not
                args: args(&["-workers", "4", "-cp", "Spec"]),
            }
        );
        let inv = parse(&args(&["-classpath", "t.jar", "tla2sany.SANY", "S.tla"]))
            .expect("the arguments parse");
        assert_eq!((inv.tool, inv.args), (Tool::Sany, args(&["S.tla"])));
        let inv = parse(&args(&["-jar", "/opt/tla2tools.jar", "S"])).expect("parses");
        assert_eq!(inv.tool, Tool::Tlc);
    }

    /// A system property given twice takes its last value, as a classpath does
    #[test]
    fn the_last_library_and_classpath_win() {
        let dir = tempfile::tempdir().expect("a temporary directory");
        let (first, last) = (dir.path().join("first"), dir.path().join("last"));
        for d in [&first, &last] {
            std::fs::create_dir_all(d.join(STANDARD_MODULES)).expect("create the directory");
        }
        let (first, last) = (first.to_string_lossy(), last.to_string_lossy());
        let inv = parse(&args(&[
            &library(&["a", "b"]),
            "-cp",
            &first,
            &library(&["c"]),
            "--class-path",
            &last,
            "tla2sany.SANY",
            "S",
        ]))
        .expect("the arguments parse");
        assert_eq!(
            inv.path,
            ModulePath {
                library: vec!["c".into()],
                classpath: vec![Path::new(&*last).join(STANDARD_MODULES)],
            }
        );
    }

    /// A system property is kept for TLCGet to read, the last value given winning, and a bare
    /// `-Dname` sets the empty string, as Java sets it
    #[test]
    fn keeps_system_properties() {
        let inv = parse(&args(&[
            "-Dtlc2.tool.impl.Tool.cdot=true",
            "-Dflag",
            "-Dtlc2.tool.impl.Tool.cdot=false",
            "-Dkey=a=b",
            "tlc2.TLC",
            "-Dnot.a.jvm.option=1",
            "S",
        ]))
        .expect("the arguments parse");
        assert_eq!(
            inv.properties.iter().collect::<Vec<_>>(),
            vec![
                ("flag", ""),
                ("key", "a=b"),
                ("tlc2.tool.impl.Tool.cdot", "false"),
            ]
        );
        // the tool's own arguments are not the JVM's
        assert_eq!(inv.args, args(&["-Dnot.a.jvm.option=1", "S"]));
    }

    /// The JVM reads `JAVA_TOOL_OPTIONS`, then `JDK_JAVA_OPTIONS`, then the command line, then
    /// `_JAVA_OPTIONS`, the last value of a property winning; a name may start with `-`
    #[test]
    fn reads_system_properties_from_the_jvm_environment() {
        let env = |var: &str| match var {
            "JAVA_TOOL_OPTIONS" => Some("-Xmx1g -Da=tool -Db=tool -Dc=tool -Dd=tool".into()),
            "JDK_JAVA_OPTIONS" => Some("-Db=jdk -Dc=jdk\t-D-dash=x".into()),
            "_JAVA_OPTIONS" => Some(" -Dd=after ".into()),
            _ => None,
        };
        let inv = super::parse(&args(&["-Dc=line", "-Dd=line", "tlc2.TLC", "S"]), &env)
            .expect("the arguments parse");
        assert_eq!(
            inv.properties.iter().collect::<Vec<_>>(),
            vec![
                ("-dash", "x"),
                ("a", "tool"),
                ("b", "jdk"),
                ("c", "line"),
                ("d", "after"),
            ]
        );
        // a library the environment gives is the module search path too
        let env = |var: &str| (var == "JAVA_TOOL_OPTIONS").then(|| library(&["lib"]).into());
        let inv = super::parse(&args(&["tlc2.TLC", "S"]), &env).expect("the arguments parse");
        assert_eq!(inv.path.library, vec![PathBuf::from("lib")]);
        for option in [
            "-Dx=\"a\"",
            "@args.txt",
            "-XX:VMOptionsFile=o.txt",
            "-XX:Flags=f",
            "-Xoptionsfile=o.txt",
            "-javaagent:agent.jar",
            "-agentlib:jdwp=transport=dt_socket",
            "-agentpath:/tmp/libagent.so",
            "-Xrunhprof",
        ] {
            let env = |var: &str| (var == "_JAVA_OPTIONS").then(|| option.into());
            assert_eq!(
                super::parse(&args(&["tlc2.TLC", "S"]), &env),
                Err(ArgError::Unreadable {
                    source: OptionSource::Env("_JAVA_OPTIONS"),
                    option: option.into()
                })
            );
        }
    }

    /// An options file on the command line may set properties warpspec does not read, so it
    /// is refused, though the JVM's other `-X` options are skipped
    #[test]
    fn refuses_command_line_options_files() {
        for option in [
            "-XX:VMOptionsFile=vmoptions.txt",
            "-XX:Flags=f",
            "-Xoptionsfile=o.txt",
            "@args.txt",
            "-javaagent:agent.jar=opt",
            "-agentlib:jdwp",
            "-agentpath:/tmp/libagent.so",
            "-Xrunhprof",
        ] {
            assert_eq!(
                parse(&args(&[
                    "-Dcli.property=enabled",
                    option,
                    "-cp",
                    "tla2tools.jar",
                    "tlc2.TLC",
                    "S"
                ])),
                Err(ArgError::Unreadable {
                    source: OptionSource::CommandLine,
                    option: option.into()
                })
            );
        }
        // after the main class, the arguments are the tool's own
        let inv = parse(&args(&[
            "tlc2.TLC",
            "@args.txt",
            "-XX:VMOptionsFile=o",
            "-javaagent:a.jar",
            "S",
        ]))
        .expect("the arguments parse");
        assert_eq!(
            inv.args,
            args(&["@args.txt", "-XX:VMOptionsFile=o", "-javaagent:a.jar", "S"])
        );
    }

    #[test]
    fn refuses_what_it_cannot_run() {
        assert_eq!(parse(&args(&["-cp", "t.jar"])), Err(ArgError::NoMainClass));
        assert_eq!(
            parse(&args(&["-cp"])),
            Err(ArgError::MissingValue("-cp".into()))
        );
        assert_eq!(
            parse(&args(&["-cp", "t.jar", "tlc2.REPL"])),
            Err(ArgError::UnsupportedClass("tlc2.REPL".into()))
        );
        assert_eq!(
            parse(&args(&["-cp", "t.jar", "pcal.trans", "-wf", "S"])).map(|i| (i.tool, i.args)),
            Ok((Tool::Pcal, args(&["-wf", "S"])))
        );
        for jar in ["other.jar", "tla2tools-old.jar", "/x/tla2tools.jar.bak"] {
            assert_eq!(
                parse(&args(&["-jar", jar])),
                Err(ArgError::UnknownJar(jar.into()))
            );
        }
        for flag in ["-bogus", "--bogus=x", "--bogus"] {
            assert_eq!(
                parse(&args(&[flag, "tlc2.TLC"])),
                Err(ArgError::Unknown(flag.into()))
            );
        }
        assert_eq!(parse(&args(&["-version"])), Err(ArgError::Version));
    }

    /// JVM-owned properties passed via `-D` on the command line or in JVM environment
    /// variables are not stored as effective CLI overrides
    #[test]
    fn ignores_jvm_owned_property_overrides() {
        let env = |var: &str| match var {
            "JAVA_TOOL_OPTIONS" => Some("-Djava.vendor=env -Dcustom.env=1".into()),
            "_JAVA_OPTIONS" => Some("-Dsun.java.command=env".into()),
            _ => None,
        };
        let inv = super::parse(
            &args(&[
                "-Djava.version=warpspec-sentinel",
                "-Dos.name=sentinel",
                "-Dfoo=bar",
                "-Dtlc2.tool.impl.Tool.cdot=TrUe",
                "tlc2.TLC",
                "S",
            ]),
            &env,
        )
        .expect("parses");
        assert_eq!(
            inv.properties.iter().collect::<Vec<_>>(),
            vec![
                ("custom.env", "1"),
                ("foo", "bar"),
                ("tlc2.tool.impl.Tool.cdot", "TrUe"),
            ]
        );
        assert_eq!(inv.properties.get("java.version"), None);
        assert_eq!(inv.properties.get("java.vendor"), None);
        assert_eq!(inv.properties.get("sun.java.command"), None);
        assert_eq!(inv.properties.get("os.name"), None);
    }

    /// A JVM environment variable holding bytes that are not UTF-8 is refused, naming the
    /// option that holds them, rather than read as absent, which lost the valid `-D` options
    /// beside it and turned TLC's passing check into a false violation
    #[test]
    fn refuses_jvm_env_options_that_are_not_utf8() {
        #[cfg(unix)]
        let raw = {
            use std::os::unix::ffi::OsStringExt;
            OsString::from_vec(b"-Dreview.mode=on -Dreview.other=\xff".to_vec())
        };
        #[cfg(windows)]
        let raw = {
            use std::os::windows::ffi::OsStringExt;
            let mut wide: Vec<u16> = "-Dreview.mode=on -Dreview.other=".encode_utf16().collect();
            wide.push(0xd800);
            OsString::from_wide(&wide)
        };
        for var in ["JAVA_TOOL_OPTIONS", "JDK_JAVA_OPTIONS", "_JAVA_OPTIONS"] {
            let env = |name: &str| (name == var).then(|| raw.clone());
            let err = super::parse(&args(&["tlc2.TLC", "S"]), &env).expect_err("refused");
            assert_eq!(
                err,
                ArgError::NotUtf8 {
                    source: OptionSource::Env(var),
                    option: "-Dreview.other=\u{fffd}".into(),
                },
                "{var}"
            );
            assert!(err.to_string().contains("not UTF-8"), "{var}: {err}");
        }
        // the valid options alone still set their properties
        let env =
            |name: &str| (name == "JAVA_TOOL_OPTIONS").then(|| OsString::from("-Dreview.mode=on"));
        let inv = super::parse(&args(&["tlc2.TLC", "S"]), &env).expect("the arguments parse");
        assert_eq!(inv.properties.get("review.mode"), Some("on"));
    }

    /// OpenJDK's `isspace()` splits `JAVA_TOOL_OPTIONS`, `JDK_JAVA_OPTIONS` and `_JAVA_OPTIONS`
    /// on vertical tab (`\x0b`) and form feed (`\x0c`) in addition to spaces, tabs and newlines
    #[test]
    fn splits_jvm_env_options_on_vertical_tab_and_form_feed() {
        for var in ["JAVA_TOOL_OPTIONS", "JDK_JAVA_OPTIONS", "_JAVA_OPTIONS"] {
            for sep in ['\x0b', '\x0c'] {
                let raw = format!("-Xmx512m{sep}-Dreview.mode=enabled");
                let env = |name: &str| (name == var).then(|| raw.clone().into());
                let inv =
                    super::parse(&args(&["tlc2.TLC", "S"]), &env).expect("the arguments parse");
                assert_eq!(
                    inv.properties.get("review.mode"),
                    Some("enabled"),
                    "{var} with separator {sep:?}"
                );
            }
            for unreadable in ["@args.txt", "-XX:VMOptionsFile=o.txt"] {
                let raw = format!("-Xmx512m\x0b{unreadable}");
                let env = |name: &str| (name == var).then(|| raw.clone().into());
                assert_eq!(
                    super::parse(&args(&["tlc2.TLC", "S"]), &env),
                    Err(ArgError::Unreadable {
                        source: OptionSource::Env(var),
                        option: unreadable.into(),
                    }),
                    "{var} with {unreadable}"
                );
            }
        }
    }
}
