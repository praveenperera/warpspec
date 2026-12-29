use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};
use serde::Deserialize;
use sha2::{Digest, Sha256};

use super::oracle::{Claim, Model, ModelTraits, Oracle, ReportedFailure, Search, Trace, Walk};
use crate::tlc_cache::{JvmArg, ModelEnv, OracleInvocation, Outcome, TlcArg};
use crate::util::{Waited, capture};
use crate::verify::{suites, tlc_suite::TLAPLUS_REV};

const SOURCE: &[u8] = include_bytes!("driver/TraceValidateDriver.java");
const CLASS: &str = "TraceValidateDriver.class";
const SNAPSHOT_BUILD: &str = "master_2026.12.01.164731;rolling;v1.8.0_faafd17";
const SNAPSHOT_SHA256: &str = "71c10e61d3ffe3b55549a9915142f5e2da106449d83119ee5418524ac719aae7";

fn compile(java: &Path, javac: &Path, cp: &std::ffi::OsStr, output: &Path) -> Result<()> {
    let source = output.join("TraceValidateDriver.java");
    fs::write(&source, SOURCE)?;
    let args = [
        "--release".as_ref(),
        "17".as_ref(),
        "-cp".as_ref(),
        cp,
        "-d".as_ref(),
        output.as_os_str(),
        source.as_os_str(),
    ];
    let run = match Command::new(javac).args(args).output() {
        Ok(run) if run.status.success() => run,
        _ => Command::new(java)
            .arg("-cp")
            .arg(cp)
            .arg(&source)
            .arg("--compile")
            .args(args)
            .output()?,
    };
    ensure!(
        run.status.success() && output.join(CLASS).is_file(),
        "compiling TLC driver: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    Ok(())
}

fn classes(oracle: &Oracle) -> Result<PathBuf> {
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
    let version = oracle
        .cache
        .java_identity(&oracle.java, &ModelEnv::Inherited)?;
    let key = Sha256::new()
        .chain_update(SOURCE)
        .chain_update(tlc.digest)
        .chain_update(community.digest)
        .chain_update(version)
        .finalize();
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("target/trace-driver");
    let dir = root.join(format!("{key:x}"));
    if !dir.join(CLASS).is_file() {
        fs::create_dir_all(&root)?;
        let temp = tempfile::tempdir_in(&root)?;
        let cp = std::env::join_paths([&oracle.jar, &oracle.community])?;
        compile(&oracle.java, Path::new("javac"), &cp, temp.path())?;
        if let Err(e) = fs::rename(temp.path(), &dir)
            && !dir.join(CLASS).is_file()
        {
            return Err(e.into());
        }
    }
    Ok(dir)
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
        } = self;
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
            };
        }
        if success && ec == 0 && exit == 0 && failure.is_none() {
            return Search::NoError;
        }
        if let Some(failure) = failure
            && ec != 0
            && !success
        {
            return Search::Failed {
                failure,
                trace,
                traits,
            };
        }
        Search::Unknown {
            reason: format!("no TLC verdict (EC {ec}, exit {exit})"),
        }
    }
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
        let spec = std::path::absolute(model.spec)?;
        let cfg = std::path::absolute(model.cfg)?;
        ensure!(
            spec.is_file() && cfg.is_file(),
            "missing model {} or {}",
            spec.display(),
            cfg.display()
        );
        let invocation = OracleInvocation {
            java: oracle.java.clone(),
            jvm: ["-XX:+UseParallelGC", "-Xmx1g"]
                .into_iter()
                .map(JvmArg::parse)
                .collect::<Result<_>>()?,
            library: oracle.library.clone(),
            classpath: vec![
                oracle.jar.clone(),
                oracle.community.clone(),
                classes(oracle)?,
            ],
            tlc: TlcArg::flags(["-workers", "1", "-cleanup", "-noGenerateSpecTE"])
                .chain([
                    TlcArg::TraceDriver(Sha256::digest(SOURCE).into()),
                    TlcArg::Metadir(meta.path().join("states")),
                    TlcArg::Config(cfg),
                ])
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
        };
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
                    r.exit == out.exit_code && (r.rejected || r.success || r.failure.is_some())
                })
            },
        )?;
        let out = match outcome {
            Outcome::TimedOut { .. } => return Ok(Search::TimedOut),
            Outcome::Killed { .. } => bail!("TLC search killed"),
            Outcome::Exited(out) => out,
        };
        fs::write(self.work.join("tlc.out"), &out.stderr)?;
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
        fs::write(self.work.join("walk.out"), out.stderr)?;
        ensure!(
            out.status.success(),
            "TLC walk exited {} (see {})",
            out.status,
            self.work.display()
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
    fn missing_success_or_unknown_code_cannot_settle_a_search() {
        let report = serde_json::json!({
            "result":"deadlock",
            "trace":[{"action":"Initial predicate","tla":{"x":"0"}}]
        });
        let Parsed::Counterexamples(cxs) = parse_report(&report).unwrap() else {
            panic!("expected a deadlock trace")
        };
        let claim = Claim::from(&cxs[0]);
        for (ec, exit, success) in [(0, 0, false), (999999, 255, false), (999999, 0, true)] {
            let record: ResultRecord = serde_json::from_value(
                serde_json::json!({"ec":ec,"exit":exit,"tlcSuccess":success,"rejected":false,
                "traits":{"history_dependent":false,"reduced_search":false},"continued":[]}),
            )
            .unwrap();
            assert!(matches!(record.search(&claim), Search::Unknown { .. }));
        }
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
        for javac in [Path::new("javac"), Path::new("missing/javac")] {
            let dir = tempfile::tempdir().unwrap();
            compile(java, javac, &cp, dir.path()).unwrap();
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
            assert!(record.traits.history_dependent);
        }
    }
}
