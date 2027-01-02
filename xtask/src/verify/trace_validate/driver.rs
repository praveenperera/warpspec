use std::ffi::OsStr;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};
use serde::Deserialize;
use sha2::{Digest, Sha256};

use super::oracle::{
    Claim, InitialCandidate, Model, ModelTraits, Oracle, ReportedFailure, Search, ToolRun, Trace,
    Walk,
};
use crate::tlc_cache::{Jar, JvmArg, ModelEnv, OracleInvocation, Outcome, TlcArg};
use crate::util::{Waited, capture};
use crate::verify::{
    suites,
    tlc_suite::{self, TLAPLUS_REV},
};

const SOURCE: &[u8] = include_bytes!("driver/TraceValidateDriver.java");
const CLASS: &str = "TraceValidateDriver.class";
const SNAPSHOT_BUILD: &str = "master_2026.12.01.164731;rolling;v1.8.0_faafd17";
const SNAPSHOT_SHA256: &str = "71c10e61d3ffe3b55549a9915142f5e2da106449d83119ee5418524ac719aae7";

#[derive(Debug, PartialEq, Eq)]
enum Compiler {
    Runtime,
    Javac {
        version: String,
        release: Option<u32>,
    },
}

impl Compiler {
    fn javac(runtime: &str, version: String) -> Result<Self> {
        fn feature(version: &str) -> Option<u32> {
            version.split(['.', '-', '+', '"']).next()?.parse().ok()
        }
        let target = runtime
            .lines()
            .find_map(|line| feature(line.split_once(" version \"")?.1))
            .ok_or_else(|| eyre!("cannot determine Java release: {runtime}"))?;
        let compiler = version
            .lines()
            .find_map(|line| feature(line.strip_prefix("javac ")?))
            .ok_or_else(|| eyre!("cannot determine javac release: {version}"))?;
        Ok(Self::Javac {
            version,
            release: (compiler > target).then_some(target),
        })
    }

    fn cache_key(&self, java: &Path, runtime: &str, tlc: [u8; 32], community: [u8; 32]) -> String {
        let mut hash = Sha256::new()
            .chain_update(SOURCE)
            .chain_update(tlc)
            .chain_update(community)
            .chain_update(java.as_os_str().as_encoded_bytes())
            .chain_update([0])
            .chain_update(runtime)
            .chain_update([0]);
        match self {
            Self::Runtime => hash.update(b"jdk.compiler"),
            Self::Javac { version, .. } => hash.update(version.as_bytes()),
        }
        format!("{:x}", hash.finalize())
    }

    fn compile(&self, java: &Path, cp: &OsStr, output: &Path) -> Result<()> {
        let source = output.join("TraceValidateDriver.java");
        fs::write(&source, SOURCE)?;
        let mut command = match self {
            Self::Runtime => {
                let mut cmd = Command::new(java);
                cmd.arg("-cp").arg(cp).arg(&source).arg("--compile");
                cmd
            }
            Self::Javac { release, .. } => {
                let mut cmd = Command::new("javac");
                if let Some(target) = release {
                    cmd.arg("--release").arg(target.to_string());
                }
                cmd
            }
        };
        let run = command
            .arg("-cp")
            .arg(cp)
            .arg("-d")
            .arg(output)
            .arg(source)
            .output()?;
        ensure!(
            run.status.success() && output.join(CLASS).is_file(),
            "compiling TLC driver ({self:?}): {}",
            String::from_utf8_lossy(&run.stderr).trim()
        );
        verify_load(java, cp, output)
    }
}

fn verify_load(java: &Path, cp: &OsStr, output: &Path) -> Result<()> {
    let paths = std::env::split_paths(cp).chain(std::iter::once(output.to_path_buf()));
    let run = Command::new(java)
        .arg("-cp")
        .arg(std::env::join_paths(paths)?)
        .args(["TraceValidateDriver", "--check"])
        .output()?;
    ensure!(
        run.status.success() && run.stdout.trim_ascii() == b"TraceValidateDriver",
        "loading TLC driver with {} ({}): {}",
        java.display(),
        run.status,
        String::from_utf8_lossy(&run.stderr).trim()
    );
    Ok(())
}

/// TLC's jar and the CommunityModules jar, refused unless they are the pinned ones
fn pinned_jars(oracle: &Oracle) -> Result<(Jar, Jar)> {
    let tlc = oracle.cache.jar(&oracle.jar)?;
    ensure!(
        tlc.manifest.revision.as_deref() == Some(TLAPLUS_REV),
        "TLC is not pinned to {TLAPLUS_REV}"
    );
    if tlc.manifest.build.as_deref() == Some(SNAPSHOT_BUILD) {
        ensure!(
            tlc.sha256() == SNAPSHOT_SHA256,
            "TLC snapshot digest mismatch"
        );
    }
    let community = oracle.cache.jar(&oracle.community)?;
    ensure!(
        community.sha256() == suites::COMMUNITY_SHA256,
        "unverified CommunityModules jar"
    );
    for sibling in &tlc.manifest.dependencies {
        if sibling.try_exists()? {
            ensure!(
                oracle.cache.jar(sibling)?.digest == community.digest,
                "{} shadows the pinned CommunityModules jar",
                sibling.display()
            );
        }
    }
    Ok((tlc, community))
}

fn classes(oracle: &Oracle) -> Result<PathBuf> {
    let (tlc, community) = pinned_jars(oracle)?;
    let version = oracle
        .cache
        .java_identity(&oracle.java, &ModelEnv::Inherited)?;
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("target/trace-driver");
    let build = |compiler: Compiler| -> Result<PathBuf> {
        let dir =
            root.join(compiler.cache_key(&oracle.java, &version, tlc.digest, community.digest));
        if !dir.join(CLASS).is_file() {
            fs::create_dir_all(&root)?;
            let temp = tempfile::tempdir_in(&root)?;
            let cp = std::env::join_paths([&oracle.jar, &oracle.community])?;
            compiler.compile(&oracle.java, &cp, temp.path())?;
            if let Err(e) = fs::rename(temp.path(), &dir)
                && !dir.join(CLASS).is_file()
            {
                return Err(e.into());
            }
        }
        Ok(dir)
    };
    select_compiler(
        &version,
        || {
            oracle
                .cache
                .java_identity(Path::new("javac"), &ModelEnv::Inherited)
        },
        build,
    )
}

fn select_compiler(
    runtime: &str,
    javac: impl FnOnce() -> Result<String>,
    build: impl Fn(Compiler) -> Result<PathBuf>,
) -> Result<PathBuf> {
    build(Compiler::Runtime).or_else(|e| {
        javac()
            .and_then(|version| Compiler::javac(runtime, version))
            .and_then(build)
            .wrap_err_with(|| {
                format!("selected Java compiler failed: {e:#}; javac fallback failed")
            })
    })
}

#[derive(Deserialize)]
struct ResultRecord {
    ec: i32,
    exit: i32,
    #[serde(rename = "tlcSuccess")]
    success: bool,
    rejected: bool,
    traits: ModelTraits,
    failure: Option<ReportedFailure>,
    trace: Option<Trace>,
    continued: Vec<ReportedFailure>,
    initialization: Option<InitialCandidate>,
}

impl ResultRecord {
    fn search(self, claim: &Claim) -> Search {
        let Self {
            ec,
            exit,
            success,
            rejected,
            traits,
            failure,
            trace,
            continued,
            initialization,
        } = self;
        let completed = success && ec == 0 && exit == 0;
        if completed && failure.is_none() && continued.is_empty() {
            return Search::NoError {
                dependency: traits.dependency,
            };
        }
        if claim.continued
            && let Some(found) = continued.into_iter().find(|f| *f == claim.failure)
        {
            return Search::Failed {
                failure: found,
                trace: None,
                traits,
            };
        }
        if rejected && ec != 0 {
            return Search::Rejected {
                code: ec,
                detail: format!("TLC rejected the model (exit {exit})"),
                dependency: traits.dependency,
            };
        }
        if let Some(candidate) = initialization {
            return Search::InitializationFailed { candidate, traits };
        }
        if let Some(failure) = failure
            && ((ec != 0 && !success) || (claim.continued && completed))
        {
            return Search::Failed {
                failure,
                trace: (!claim.continued).then_some(trace).flatten(),
                traits,
            };
        }
        Search::Unknown {
            reason: format!("no TLC verdict (EC {ec}, exit {exit})"),
        }
    }
}

/// Whether TLC writes a trace specification beside a model that fails. It then loads `_TLCTrace`
/// and the modules that extends in every run, which can change what a cfg's replacement names and
/// the order of strings
#[derive(Clone, Copy)]
pub(crate) enum TraceSpec {
    /// As on TLC's plain command line, where `-tool` alone writes none
    Written,
    None,
}

impl TraceSpec {
    fn flag(self) -> &'static str {
        match self {
            Self::Written => "-generateSpecTE",
            Self::None => "-noGenerateSpecTE",
        }
    }
}

/// TLC's run of `model` with one worker, from the model's own directory
fn invocation(
    oracle: &Oracle,
    model: &Model<'_>,
    meta: &Path,
    trace_spec: TraceSpec,
) -> Result<OracleInvocation> {
    let spec = std::path::absolute(model.spec)?;
    let cfg = std::path::absolute(model.cfg)?;
    ensure!(
        spec.is_file() && cfg.is_file(),
        "missing model {} or {}",
        spec.display(),
        cfg.display()
    );
    Ok(OracleInvocation {
        java: oracle.java.clone(),
        jvm: ["-XX:+UseParallelGC", "-Xmx1g"]
            .into_iter()
            .map(JvmArg::parse)
            .collect::<Result<_>>()?,
        library: oracle.library.clone(),
        classpath: vec![oracle.jar.clone(), oracle.community.clone()],
        tlc: TlcArg::flags(["-workers", "1", "-cleanup", trace_spec.flag()])
            .chain([TlcArg::Metadir(meta.join("states")), TlcArg::Config(cfg)])
            .collect(),
        dir: spec
            .parent()
            .ok_or_else(|| eyre!("no spec directory"))?
            .to_owned(),
        spec: spec
            .file_name()
            .and_then(|s| s.to_str())
            .ok_or_else(|| eyre!("invalid spec name"))?
            .to_owned(),
        env: ModelEnv::Inherited,
    })
}

/// What the model printed under TLC, with the answer that run gave
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PrintedRun {
    pub(crate) exit: i32,
    pub(crate) distinct: Option<u64>,
    pub(crate) generated: Option<u64>,
    /// The `Print` and `PrintT` output in order, without TLC's own messages
    pub(crate) lines: Vec<String>,
}

/// Runs TLC itself on `model`, always live, since a model may print what it draws or reads.
/// The prints come from standard output: TLC writes a wide `PrintT` value to a `-userFile` on
/// one line, but wraps it on standard output
pub(super) fn printed_run(
    oracle: &Oracle,
    model: &Model<'_>,
    library: &[PathBuf],
) -> Result<PrintedRun> {
    pinned_jars(oracle)?;
    let scratch = tempfile::tempdir()?;
    let mut invocation = invocation(oracle, model, scratch.path(), TraceSpec::None)?;
    invocation
        .jvm
        .push(JvmArg::parse("-Dtlc2.tool.impl.Tool.cdot=true")?);
    invocation.library.extend_from_slice(library);
    invocation
        .tlc
        .extend(TlcArg::flags(["-seed", "0", "-fp", "0", "-tool"]));
    let out =
        match crate::tlc::cached_oracle(&oracle.cache, &invocation, oracle.timeout, |_| false)? {
            Outcome::Exited(out) => out,
            Outcome::Killed { .. } => bail!("TLC killed"),
            Outcome::TimedOut { .. } => bail!("TLC timed out"),
        };
    match tlc_suite::tlc_run(out.exit_code, &out.stdout) {
        tlc_suite::Run::Done {
            exit,
            distinct,
            generated,
            ..
        } => Ok(PrintedRun {
            exit,
            distinct,
            generated,
            lines: model_prints(&out.stdout)?,
        }),
        tlc_suite::Run::Timeout => bail!("TLC timed out"),
        tlc_suite::Run::NoVerdict { exit, detail } => {
            bail!("TLC gave no verdict (exit {exit}): {detail}")
        }
    }
}

/// One of TLC's own messages in `-tool` output
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ToolMessage {
    pub(crate) code: String,
    /// 1 for an error
    pub(crate) severity: u8,
    pub(crate) text: String,
    /// How many lines the model had printed before it
    pub(crate) printed_before: usize,
}

/// `-tool` output: TLC's framed messages, and the lines the model printed between them
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ToolOutput {
    pub(crate) messages: Vec<ToolMessage>,
    pub(crate) printed: Vec<String>,
}

fn model_prints(stdout: &str) -> Result<Vec<String>> {
    Ok(tool_output(stdout)?.printed)
}

/// Separates messages from prints. A print is a line outside TLC's message frames once SANY
/// has finished, as SANY's own lines are unframed. A message TLC writes inside another, as it
/// does for an error it did not expect, is part of the outer one's text, as is one that a state
/// quotes in a string
pub(crate) fn tool_output(stdout: &str) -> Result<ToolOutput> {
    const SANY_FINISHED: &str = "2219";
    const TLC_FINISHED: &str = "2186";
    const START: &str = "@!@!@STARTMSG ";
    let edge = |line: &str, edge: &str| -> Option<String> {
        Some(line.strip_prefix(edge)?.strip_suffix(" @!@!@")?.to_owned())
    };
    let mut open: Vec<(ToolMessage, Vec<String>)> = Vec::new();
    let mut parsed = false;
    let mut output = ToolOutput::default();
    for line in stdout.lines() {
        // the inner message starts on the line that introduces it
        let line = match (open.last_mut(), line.find(START)) {
            (Some((_, text)), Some(at)) if at > 0 && edge(&line[at..], START).is_some() => {
                text.push(line[..at].to_owned());
                &line[at..]
            }
            _ => line,
        };
        if let Some(start) = edge(line, START) {
            let (code, severity) = start
                .split_once(':')
                .ok_or_else(|| eyre!("TLC message {start} has no severity"))?;
            let message = ToolMessage {
                code: code.to_owned(),
                severity: severity.parse()?,
                text: String::new(),
                printed_before: output.printed.len(),
            };
            open.push((message, Vec::new()));
        } else if let Some(end) = edge(line, "@!@!@ENDMSG ") {
            let Some((mut message, text)) = open.pop().filter(|(m, _)| m.code == end) else {
                bail!("TLC message {end} ends without its start");
            };
            parsed |= end == SANY_FINISHED;
            if let Some((_, outer)) = open.last_mut() {
                outer.extend(text);
            } else {
                message.text = text.join("\n");
                output.messages.push(message);
            }
        } else {
            let marked = match open.last() {
                Some(_) => line.starts_with("@!@!@"),
                None => line.contains("@!@!@"),
            };
            ensure!(!marked, "unreadable TLC message: {line}");
            match open.last_mut() {
                Some((_, text)) => text.push(line.to_owned()),
                None if parsed => output.printed.push(line.to_owned()),
                None => {}
            }
        }
    }
    // TLC ends before SANY runs where it cannot read the cfg
    let finished = parsed || output.messages.iter().any(|m| m.code == TLC_FINISHED);
    ensure!(finished && open.is_empty(), "incomplete TLC messages");
    Ok(output)
}

/// Runs TLC on `model` with `flags` and returns its exit code and `-tool` output. The search is the one
/// TLC makes without `-tool`, and may write files beside the model
pub(super) fn tool_run(
    oracle: &Oracle,
    model: &Model<'_>,
    trace_spec: TraceSpec,
    flags: &[String],
) -> Result<ToolRun> {
    pinned_jars(oracle)?;
    let scratch = tempfile::tempdir()?;
    let mut invocation = invocation(oracle, model, scratch.path(), trace_spec)?;
    // a deep recursion must not overflow the stack in one run and answer in the next
    for arg in ["-Dtlc2.tool.impl.Tool.cdot=true", "-Xss64m"] {
        invocation.jvm.push(JvmArg::parse(arg)?);
    }
    invocation
        .tlc
        .extend(TlcArg::flags(flags.iter().map(String::as_str)));
    let ran = crate::tlc::cached_oracle(&oracle.cache, &invocation, oracle.timeout, |_| true)?;
    Ok(match ran {
        Outcome::Exited(out) => ToolRun::Exited {
            exit: out.exit_code,
            stdout: out.stdout,
        },
        Outcome::Killed { .. } => ToolRun::Killed,
        Outcome::TimedOut { .. } => ToolRun::TimedOut,
    })
}

pub(super) fn run_in(oracle: &Oracle, dir: &Path, args: &[String]) -> Result<ToolRun> {
    pinned_jars(oracle)?;
    let classpath = std::env::join_paths([&oracle.jar, &oracle.community])?;
    let mut cmd = Command::new(&oracle.java);
    cmd.current_dir(dir)
        .args(["-XX:+UseParallelGC", "-Xmx1g", "-Xss64m"])
        .arg("-Dtlc2.tool.impl.Tool.cdot=true")
        .arg("-cp")
        .arg(classpath)
        .arg("tlc2.TLC")
        .args(args);
    Ok(match capture(&mut cmd, Some(oracle.timeout))? {
        Waited::TimedOut => ToolRun::TimedOut,
        Waited::Done(out) => match out.status.code() {
            Some(exit) => ToolRun::Exited {
                exit,
                stdout: out.stdout,
            },
            None => ToolRun::Killed,
        },
    })
}

pub(super) struct Driver<'a> {
    oracle: &'a Oracle,
    invocation: OracleInvocation,
    work: PathBuf,
    meta: tempfile::TempDir,
}

impl<'a> Driver<'a> {
    pub(super) fn new(oracle: &'a Oracle, model: &Model<'_>, work: &Path) -> Result<Self> {
        let work = std::path::absolute(work)?;
        fs::create_dir_all(&work)?;
        let meta = tempfile::tempdir_in(&work)?;
        let mut invocation = invocation(oracle, model, meta.path(), TraceSpec::None)?;
        invocation.classpath.push(classes(oracle)?);
        invocation
            .tlc
            .push(TlcArg::TraceDriver(Sha256::digest(SOURCE).into()));
        Ok(Self {
            oracle,
            invocation,
            work,
            meta,
        })
    }

    pub(super) fn search(&self, claim: &Claim) -> Result<Search> {
        let mut invocation = self.invocation.clone();
        if claim.continued {
            invocation.tlc.extend(TlcArg::flags(["-continue"]));
        }
        let outcome = crate::tlc::cached_oracle(
            &self.oracle.cache,
            &invocation,
            self.oracle.timeout,
            |out| {
                serde_json::from_str::<ResultRecord>(&out.stdout).is_ok_and(|r| {
                    r.exit == out.exit_code
                        && r.traits.dependency.repeatable()
                        && (r.rejected
                            || r.success
                            || r.failure.is_some()
                            || r.initialization.is_some())
                })
            },
        )?;
        let out = match outcome {
            Outcome::TimedOut { .. } => return Ok(Search::TimedOut),
            Outcome::Killed { .. } => bail!("TLC search killed"),
            Outcome::Exited(out) => out,
        };
        fs::write(self.work.join("tlc.out"), &out.stderr)?;
        ensure!(
            !out.stdout.trim().is_empty(),
            "TLC driver exited {} without a result: {}",
            out.exit_code,
            out.stderr.trim()
        );
        let record: ResultRecord = serde_json::from_str(&out.stdout)
            .wrap_err_with(|| format!("reading TLC driver result (see {})", self.work.display()))?;
        ensure!(
            out.exit_code == record.exit,
            "TLC exit status does not match the driver result"
        );
        Ok(record.search(claim))
    }

    pub(super) fn walk(&self, claim: &Claim) -> Result<(ModelTraits, Walk)> {
        #[derive(Deserialize)]
        struct Reply {
            traits: Option<ModelTraits>,
            #[serde(flatten)]
            walk: Walk,
        }
        let input = self.meta.path().join("path.json");
        fs::write(&input, serde_json::to_vec(claim)?)?;
        let inv = &self.invocation;
        let mut cmd = inv.java_command()?;
        cmd.args(["-ea:tlc2.tool.liveness...", "TraceValidateDriver", "--walk"])
            .arg(Path::new(&inv.spec).with_extension(""))
            .arg(inv.config()?.with_extension(""))
            .arg(input);
        let Waited::Done(out) = capture(
            &mut cmd,
            Some(self.oracle.timeout.max(Duration::from_secs(10))),
        )?
        else {
            bail!("TLC walk timed out")
        };
        fs::write(self.work.join("walk.out"), &out.stderr)?;
        ensure!(
            out.status.success(),
            "TLC walk exited {}: {}",
            out.status,
            out.stderr.trim()
        );
        let reply: Reply = serde_json::from_str(&out.stdout).wrap_err("reading TLC walk")?;
        let traits = reply
            .traits
            .ok_or_else(|| eyre!("could not load model: {:?}", reply.walk))?;
        Ok((traits, reply.walk))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::trace_validate::report::{Parsed, parse_report};

    #[test]
    fn only_lines_outside_tlcs_messages_are_the_models_prints() {
        let message = |code: u32, text: &str| {
            format!("@!@!@STARTMSG {code}:0 @!@!@\n{text}\n@!@!@ENDMSG {code} @!@!@\n")
        };
        let parsed = format!(
            "{}Parsing file M.tla\n{}",
            message(2220, "Starting SANY..."),
            message(2219, "SANY finished.")
        );
        let run = format!(
            "{parsed}{}<< 1,\n   2 >>\n{}3\n{}",
            message(2185, "Starting..."),
            message(2190, "Finished computing\ninitial states"),
            message(2186, "Finished in 1s")
        );
        assert_eq!(model_prints(&run).unwrap(), ["<< 1,", "   2 >>", "3"]);
        assert_eq!(model_prints(&parsed).unwrap(), Vec::<String>::new());
        let nested = format!(
            "{parsed}@!@!@STARTMSG 1000:1 @!@!@\nunexpected\n: {}@!@!@ENDMSG 1000 @!@!@\n4\n",
            message(2132, "boom")
        );
        let output = tool_output(&nested).unwrap();
        assert_eq!(output.printed, ["4"]);
        let error = output.messages.last().unwrap();
        assert_eq!((error.code.as_str(), error.severity), ("1000", 1));
        assert_eq!(error.text, "unexpected\n: \nboom");
        let quoted = r#"/\ e = "@!@!@STARTMSG 2132:0 @!@!@\nboom\n@!@!@ENDMSG 2132 @!@!@""#;
        let output = tool_output(&format!("{parsed}{}5\n", message(2217, quoted))).unwrap();
        assert_eq!(output.messages.last().unwrap().text, quoted);
        assert_eq!(output.printed, ["5"]);
        let bad_cfg = message(5006, "expected a keyword") + &message(2186, "Finished in 1s");
        let codes: Vec<_> = (tool_output(&bad_cfg).unwrap().messages.into_iter())
            .map(|m| m.code)
            .collect();
        assert_eq!(codes, ["5006", "2186"]);
        for bad in [
            "1\n".to_owned(),
            format!("{parsed}@!@!@STARTMSG 2186:0 @!@!@\n"),
            format!("{parsed}@!@!@ENDMSG 2186 @!@!@\n"),
            format!("{parsed}@!@!@STARTMSG 1:0 @!@!@\n{}", message(2, "x")),
            format!("{parsed}1@!@!@STARTMSG 2186:0 @!@!@\n"),
        ] {
            assert!(model_prints(&bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn selected_runtime_precedes_path_and_caps_the_external_compiler() {
        let java = Path::new("jdk21/bin/java");
        let runtime = r#"openjdk version "21.0.5" 2024-10-15"#;
        let primary = select_compiler(
            runtime,
            || panic!("probed PATH"),
            |compiler| {
                assert_eq!(compiler, Compiler::Runtime);
                Ok("bundled".into())
            },
        )
        .unwrap();
        assert_eq!(primary, Path::new("bundled"));
        let key = |compiler: Compiler, version: &str| {
            PathBuf::from(compiler.cache_key(java, version, [1; 32], [2; 32]))
        };
        let fallback = select_compiler(
            runtime,
            || Ok("javac 25.0.1".into()),
            |compiler| {
                match compiler {
                    Compiler::Runtime => bail!("runtime without jdk.compiler"),
                    Compiler::Javac { release, .. } => assert_eq!(release, Some(21)),
                }
                Ok(key(compiler, runtime))
            },
        )
        .unwrap();
        assert_ne!(fallback, key(Compiler::Runtime, runtime));
        assert_ne!(
            fallback,
            key(
                Compiler::javac(runtime, "javac 25.0.2".into()).unwrap(),
                runtime
            )
        );
        assert_ne!(
            key(Compiler::Runtime, runtime),
            key(Compiler::Runtime, "openjdk version \"25\"")
        );
        assert!(Compiler::javac("unrecognized", "javac 25".into()).is_err());
    }

    #[test]
    fn unreadable_search_values_are_not_trace_mismatches() {
        let record = serde_json::json!({
            "ec":2110, "exit":12, "tlcSuccess":false, "rejected":false,
            "traits":{"dependency":"Pure","reduced_search":false},
            "continued":[], "failure":{"kind":"Invariant","name":"Inv"},
            "trace":{"steps":[{"state":{"x":"SUBSET (1.."},"labels":[]}]}
        });
        let error = serde_json::from_value::<ResultRecord>(record)
            .err()
            .unwrap();
        assert!(
            error
                .to_string()
                .contains("unsupported or incomplete printed TLA+ value")
        );
    }

    #[test]
    fn continued_success_with_another_failure_requires_a_walk() {
        let report = serde_json::json!({
            "result":"violation", "violation":{"property":"InvB"},
            "trace":[{"action":"Initial predicate","tla":{"x":"999"}}],
            "invariants_before_stop":[]
        });
        let Parsed::Counterexamples(cxs) = parse_report(&report).unwrap() else {
            panic!("expected an invariant trace")
        };
        let claim = Claim::try_from(&cxs[0]).unwrap();
        assert!(claim.continued);
        let other = serde_json::json!({"kind":"Invariant","name":"InvA"});
        let mut data = serde_json::json!({
            "ec":0, "exit":0, "tlcSuccess":true, "rejected":false,
            "traits":{"dependency":"Pure","reduced_search":false},
            "continued":[other], "failure":other,
            "trace":{"steps":[{"state":{"x":"0"},"labels":[]}]}
        });
        let search = |value| {
            serde_json::from_value::<ResultRecord>(value)
                .unwrap()
                .search(&claim)
        };
        let Search::Failed {
            failure,
            trace: None,
            ..
        } = search(data.clone())
        else {
            panic!("a continued search must not reuse another violation's trace")
        };
        assert_eq!(
            failure,
            serde_json::from_value::<ReportedFailure>(other).unwrap()
        );
        data["failure"] = serde_json::Value::Null;
        assert!(matches!(search(data.clone()), Search::Unknown { .. }));
        data["continued"] = serde_json::json!([]);
        assert!(matches!(search(data), Search::NoError { .. }));
    }

    #[test]
    fn missing_success_or_unknown_code_cannot_settle_a_search() {
        let report = serde_json::json!({
            "result":"deadlock",
            "trace":[{"action":"Initial predicate","tla":{"x":"0"}}]
        });
        let Parsed::Counterexamples(cxs) = parse_report(&report).unwrap() else {
            panic!("expected a deadlock trace")
        };
        let claim = Claim::try_from(&cxs[0]).unwrap();
        for (ec, exit, success) in [(0, 0, false), (999999, 255, false), (999999, 0, true)] {
            let record: ResultRecord = serde_json::from_value(
                serde_json::json!({"ec":ec,"exit":exit,"tlcSuccess":success,"rejected":false,
                "traits":{"dependency":"Pure","reduced_search":false},"continued":[]}),
            )
            .unwrap();
            assert!(matches!(record.search(&claim), Search::Unknown { .. }));
        }
    }

    #[test]
    #[ignore = "requires pinned TLC and Java"]
    fn continued_action_stops_at_its_own_first_violation() {
        use crate::verify::trace_validate::oracle::PathFault;
        use crate::verify::trace_validate::report::parse_prefix;

        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let tools = crate::verify::trace_validate::tools_dir(root, None).unwrap();
        let oracle = Oracle::in_tools(&tools, Duration::from_secs(30)).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join("Toggle.tla");
        let cfg = spec.with_extension("cfg");
        fs::write(
            &spec,
            "---- MODULE Toggle ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Prop == [][x' = 0]_x
====",
        )
        .unwrap();
        fs::write(&cfg, "INIT Init NEXT Next PROPERTY Prop").unwrap();
        let driver = Driver::new(
            &oracle,
            &Model {
                spec: &spec,
                cfg: &cfg,
            },
            dir.path(),
        )
        .unwrap();
        let mut report = serde_json::json!({
            "violation":{"kind":"action","property":"Prop"},
            "trace":[{"action":"Initial predicate","tla":{"x":"0"}},
                     {"action":"Next","tla":{"x":"1"}},
                     {"action":"Next","tla":{"x":"0"}}]
        });
        let walk = |report: &serde_json::Value| {
            let mut claim = Claim::try_from(&parse_prefix(report).unwrap()).unwrap();
            claim.continued = true;
            driver.walk(&claim).unwrap().1
        };
        assert!(matches!(
            walk(&report),
            Walk::Contradicts {
                fault: PathFault::EarlierFailure,
                ..
            }
        ));
        report["trace"].as_array_mut().unwrap().pop();
        assert!(matches!(walk(&report), Walk::Confirms { .. }));
    }

    #[test]
    #[ignore = "requires pinned TLC and Java"]
    fn both_compilers_produce_a_working_recorder() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
        let tools = crate::verify::trace_validate::tools_dir(root, None).unwrap();
        let jars = [
            tools.join("tla2tools.jar"),
            tools.join("CommunityModules-deps.jar"),
        ];
        let cp = std::env::join_paths(&jars).unwrap();
        let java = Path::new("java");
        let cache = crate::tlc_cache::TlcCache::new(crate::tlc_cache::CacheSettings::LiveOnly);
        let runtime = cache.java_identity(java, &ModelEnv::Inherited).unwrap();
        let mut compilers = vec![Compiler::Runtime];
        if let Ok(version) = cache.java_identity(Path::new("javac"), &ModelEnv::Inherited) {
            compilers.push(Compiler::javac(&runtime, version).unwrap());
        }
        for compiler in compilers {
            let dir = tempfile::tempdir().unwrap();
            compiler.compile(java, &cp, dir.path()).unwrap();
            let classes = std::env::join_paths([dir.path(), &jars[0], &jars[1]]).unwrap();
            let output = Command::new(java)
                .current_dir(root.join("specs/regress"))
                .arg("-cp")
                .arg(classes)
                .args([
                    "TraceValidateDriver",
                    "-workers",
                    "1",
                    "-cleanup",
                    "-noGenerateSpecTE",
                    "-metadir",
                ])
                .arg(dir.path().join("states"))
                .args([
                    "-config",
                    "RuntimeRegisterTrace.cfg",
                    "RuntimeRegisterTrace.tla",
                ])
                .output()
                .unwrap();
            let record: ResultRecord = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(
                (output.status.code(), record.exit, record.ec),
                (Some(12), 12, 2110)
            );
            assert_eq!(
                record.traits.dependency,
                super::super::oracle::Dependency::History
            );
            let class = dir.path().join(CLASS);
            let mut bytes = fs::read(&class).unwrap();
            bytes[6..8].copy_from_slice(&u16::MAX.to_be_bytes());
            fs::write(class, bytes).unwrap();
            let err = verify_load(java, &cp, dir.path()).unwrap_err().to_string();
            assert!(err.contains("UnsupportedClassVersionError"), "{err}");
        }
    }
}
