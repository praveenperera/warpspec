//! The option lists the baseline took: each still gives TLC's answer, and still writes the
//! files it names

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;

use color_eyre::eyre::{Result, bail, ensure};
use serde::{Deserialize, Serialize};

use super::answer::{self, Answer, Aspect, By, Limit, Run, State};
use super::differences::Differences;
use super::judge::{Loss, same_verdict};
use super::record::{Case, CaseId, Flags, Inputs, Mode, Search, Tlc, inputs_naming};
use super::replay::Replay;
use super::run::{TIMEOUT, hermetic, without_dir};
use super::walks::{beside_lasso, beside_one, shows_another_lasso};
use crate::util::{self, Waited};
use crate::verify::release_record::Sha256Digest;
use crate::verify::trace_validate::oracle::Oracle;

/// WarpSpec refuses an option, or any other usage, with this code
const REFUSED: i32 = 1;

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Lists {
    #[serde(rename = "run")]
    pub runs: Vec<List>,
}

/// One command line
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct List {
    pub id: CaseId,
    spec: PathBuf,
    cfg: String,
    ask: Ask,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    env: BTreeMap<String, String>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
enum Ask {
    /// `warpspec tlc` and TLC with the same options
    Tlc(Vec<String>),
    /// `warpspec check`, and the options that ask TLC the same where it has them
    Check {
        args: Vec<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        tlc: Option<Vec<String>>,
    },
}

/// What a command line came to
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Ran {
    pub run: Run,
    /// The files and directories its options name that it wrote
    pub wrote: BTreeSet<String>,
}

/// One list's row
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Row {
    pub list: List,
    pub tlc_revision: String,
    pub inputs: BTreeMap<String, Sha256Digest>,
    /// None where TLC has no such options
    pub tlc: Option<Tlc>,
    pub baseline: String,
    pub was: Ran,
}

impl List {
    /// A command line of `warpspec check`, and the options that ask TLC the same
    pub fn crossing(
        id: CaseId,
        spec: PathBuf,
        cfg: String,
        args: Vec<String>,
        tlc: Vec<String>,
    ) -> Self {
        let ask = Ask::Check {
            args,
            tlc: Some(tlc),
        };
        Self {
            id,
            spec,
            cfg,
            ask,
            env: BTreeMap::new(),
        }
    }

    pub fn case(&self) -> Case {
        Case {
            id: self.id.clone(),
            spec: self.spec.clone(),
            cfg: self.cfg.clone(),
            flags: Flags::default(),
            for_tlc: None,
        }
    }

    /// The model's files, with the modules its options name
    pub fn inputs(&self, root: &Path) -> Result<Inputs> {
        inputs_naming(root, &self.case(), self.args())
    }

    fn args(&self) -> &[String] {
        match &self.ask {
            Ask::Tlc(args) | Ask::Check { args, .. } => args,
        }
    }

    fn tlc_args(&self) -> Option<&[String]> {
        match &self.ask {
            Ask::Tlc(args) => Some(args),
            Ask::Check { tlc, .. } => tlc.as_deref(),
        }
    }

    pub fn search(&self) -> Search {
        let has = |flag| {
            self.tlc_args()
                .is_some_and(|args| args.iter().any(|a| a == flag))
        };
        if has("-dfid") {
            Search::Deepening
        } else if has("-simulate") {
            Search::Simulate
        } else if has("-generate") {
            Search::Generate
        } else if has("-continue") {
            Search::Continue
        } else {
            Search::Breadth
        }
    }

    /// The mode whose exit codes the command has
    pub fn mode(&self) -> Mode {
        match (&self.ask, self.search()) {
            (Ask::Check { .. }, Search::Continue) => Mode::AutoContinue,
            (Ask::Check { .. } | Ask::Tlc(_), _) => Mode::AutoCold,
        }
    }

    fn files(&self) -> Result<[String; 2]> {
        let module = self.case().module()?.to_owned();
        Ok([format!("{module}.tla"), format!("{}.cfg", self.cfg)])
    }

    /// TLC's answer to the same question, where its options can ask it
    pub fn tlc(&self, oracle: &Oracle, inputs: &Inputs) -> Result<Option<Tlc>> {
        let Some(args) = self.tlc_args() else {
            return Ok(None);
        };
        let dir = tempfile::tempdir()?;
        inputs.write(dir.path())?;
        let [spec, cfg] = self.files()?;
        let mut flags = vec!["-tool".to_owned()];
        if let Ask::Check { .. } = self.ask {
            // `check` is held to TLC's plain command line, which loads `_TLCTrace`
            flags.push("-generateSpecTE".to_owned());
        }
        flags.extend_from_slice(args);
        flags.extend(["-config".to_owned(), cfg, spec]);
        answer::of_tool_run(oracle.run_in(dir.path(), &flags)?, self.search()).map(Some)
    }

    /// Runs the command line. `judge` lets TLC replay a trace, given its states
    pub fn run(
        &self,
        bin: &Path,
        inputs: &Inputs,
        judge: impl Fn(&mut Answer, Vec<State>) -> Result<()>,
    ) -> Result<Ran> {
        let dir = tempfile::tempdir()?;
        inputs.write(dir.path())?;
        let [spec, cfg] = self.files()?;
        let mut cmd = Command::new(bin);
        hermetic(&mut cmd, dir.path());
        cmd.env("WARPSPEC_CACHE_DIR", dir.path().join("cache"));
        cmd.envs(&self.env);
        match &self.ask {
            Ask::Tlc(args) => {
                cmd.args(["tlc", "-tool"]);
                cmd.args(args).args(["-config", &cfg, &spec]);
            }
            Ask::Check { args, .. } => {
                cmd.args(["check", &spec, &cfg, "--json"]).args(args);
            }
        }
        let run = match util::capture(&mut cmd, Some(TIMEOUT))? {
            Waited::TimedOut => Run::CutOff(Limit::Time),
            Waited::Done(out) => {
                let [stdout, stderr] =
                    [&out.stdout, &out.stderr].map(|text| without_dir(text, dir.path()));
                let mut run = self
                    .read(out.status.code(), &stdout, &stderr)
                    .unwrap_or_else(|e| Run::NoReport {
                        detail: format!("{e:#}"),
                    });
                if let Run::Answered { answer, .. } = &mut run {
                    let states = match &self.ask {
                        Ask::Check { .. } => answer::variables(&stdout)?,
                        // its output has only what an ALIAS shows
                        Ask::Tlc(_) if inputs.unaliased(&self.cfg).is_some() => Vec::new(),
                        Ask::Tlc(_) => answer.trace.clone(),
                    };
                    judge(answer, states)?;
                }
                run
            }
        };
        let wrote = (self.args().iter())
            .filter(|name| !inputs.holds(name) && Path::new(name).is_relative())
            .filter(|name| name.as_str() != "." && dir.path().join(name).exists())
            .cloned()
            .collect();
        Ok(Ran { run, wrote })
    }

    fn read(&self, exit: Option<i32>, stdout: &str, stderr: &str) -> Result<Run> {
        let Some(exit) = exit else {
            bail!("ended by a signal");
        };
        if let Ask::Check { .. } = self.ask
            && let Ok(run) = answer::of_report(exit, stdout, self.search())
        {
            return Ok(run);
        }
        if exit == REFUSED {
            let lines = || stderr.lines().chain(stdout.lines());
            let message = lines()
                .find(|l| l.to_ascii_lowercase().contains("error"))
                .or_else(|| lines().find(|l| !l.trim().is_empty()));
            return Ok(Run::Stopped {
                kind: "refused".to_owned(),
                message: message.unwrap_or("no message").to_owned(),
            });
        }
        match self.ask {
            Ask::Check { .. } => answer::of_report(exit, stdout, self.search()),
            Ask::Tlc(_) => match answer::of_tlc(exit, stdout, self.search())? {
                Tlc::Answered(answer) => Ok(Run::Answered {
                    answer: Box::new(answer),
                    // TLC's output has no place for it
                    by: By::default(),
                }),
                Tlc::NoAnswer { exit, message } => {
                    bail!("exit {exit}: {message}")
                }
                Tlc::NotCaptured(limit) => Ok(Run::CutOff(limit)),
                Tlc::Walks(_) => bail!("one run gives one answer"),
            },
        }
    }
}

impl Row {
    pub fn check(&self, list: &List, tlc: &str, baseline: &str) -> Result<()> {
        ensure!(self.list == *list, "the row is for another command line");
        ensure!(self.tlc_revision == tlc, "another TLC");
        ensure!(self.baseline == baseline, "another baseline");
        ensure!(
            self.tlc.is_some() == list.tlc_args().is_some(),
            "TLC's answer is missing or was not asked for"
        );
        if let Run::NoReport { detail } = &self.was.run {
            bail!("no readable report: {detail}");
        }
        Ok(())
    }

    fn tlcs_answer(&self) -> Option<&Tlc> {
        (self.tlc.as_ref()).filter(|tlc| match tlc {
            Tlc::Answered(_) | Tlc::Walks(_) => true,
            Tlc::NoAnswer { .. } | Tlc::NotCaptured(_) => false,
        })
    }

    /// Whether TLC should replay the trace of `got`, as the recorded answers do not show it
    pub fn leaves_trace_open(&self, got: &Answer) -> bool {
        let known = match (&self.tlc, &self.was.run) {
            (Some(Tlc::Answered(known)), _) => known,
            (_, Run::Answered { answer, .. }) => answer.as_ref(),
            _ => return false,
        };
        known.trace != got.trace || known.back_to != got.back_to
    }

    /// TLC and the previous release ran once, so what either shows of a drawn search is one draw
    fn not_tlcs(&self, tlc: &Tlc, got: &Answer) -> Option<Vec<Aspect>> {
        match tlc {
            Tlc::Answered(known) => {
                let (search, mode) = (self.list.search(), self.list.mode());
                let shown_before = match &self.was.run {
                    Run::Answered { answer, .. } => known.shows_behavior_of(answer),
                    Run::Stopped { .. } | Run::CutOff(_) | Run::NoReport { .. } => false,
                };
                Some(if shows_another_lasso(known, got) && !shown_before {
                    beside_lasso(known, got, mode)
                } else {
                    beside_one(known, got, search, mode)
                })
            }
            Tlc::Walks(_) | Tlc::NoAnswer { .. } | Tlc::NotCaptured(_) => {
                tlc.differences(got, self.list.mode())
            }
        }
    }

    /// The parts of a build's answer that are not TLC's, where both answered
    pub fn differences(&self, now: &Ran) -> Option<Vec<Aspect>> {
        match &now.run {
            Run::Answered { answer, .. } => self.not_tlcs(self.tlcs_answer()?, answer),
            Run::Stopped { .. } | Run::CutOff(_) | Run::NoReport { .. } => None,
        }
    }

    /// What is wrong with a build's run of this list, if anything
    pub fn loss(&self, now: &Ran, listed: &Differences) -> Option<Loss> {
        let mode = self.list.mode();
        let tlc = self.tlcs_answer();
        match &now.run {
            Run::CutOff(limit) => return Some(Loss::CutOff(*limit)),
            Run::NoReport { detail } => return Some(Loss::NoReport(detail.clone())),
            Run::Stopped { kind, message } => {
                let Run::Answered { answer: was, .. } = &self.was.run else {
                    return None;
                };
                return tlc
                    .is_none_or(|tlc| same_verdict(tlc, was, mode))
                    .then(|| Loss::Stopped {
                        kind: kind.clone(),
                        message: message.clone(),
                    });
            }
            Run::Answered { answer: got, .. } => {
                if let Replay::Illegal(why) = &got.replay {
                    return Some(Loss::IllegalTrace(why.clone()));
                }
                let wrong = match (tlc, &self.was.run) {
                    (Some(tlc), _) => self.not_tlcs(tlc, got).map(Loss::NotTlcs),
                    (None, Run::Answered { answer: was, .. }) => Some(Loss::NotTheBaselines(
                        beside_one(was, got, self.list.search(), mode),
                    )),
                    (None, Run::Stopped { .. } | Run::CutOff(_) | Run::NoReport { .. }) => None,
                };
                let before = match &self.was.run {
                    Run::Answered { answer, .. } => Some(&**answer),
                    Run::Stopped { .. } | Run::CutOff(_) | Run::NoReport { .. } => None,
                };
                if let Some(Loss::NotTlcs(d) | Loss::NotTheBaselines(d)) = &wrong
                    && !d.is_empty()
                    && (listed.cover(&self.list.id, mode, d, before, got)).is_none()
                {
                    return wrong;
                }
            }
        }
        let missing: Vec<_> = self.was.wrote.difference(&now.wrote).cloned().collect();
        (!missing.is_empty()).then_some(Loss::NotWritten(missing))
    }

    /// Where a run of the baseline departs from what the row says it did
    pub fn baseline_drift(&self, now: &Ran) -> Option<String> {
        let same = match (&self.was.run, &now.run) {
            (Run::Stopped { kind: a, .. }, Run::Stopped { kind: b, .. }) => a == b,
            (Run::Answered { answer: a, .. }, Run::Answered { answer: b, .. }) => {
                a.as_run() == b.as_run()
            }
            (was, now) => was == now,
        };
        (!same || self.was.wrote != now.wrote)
            .then(|| format!("recorded {:?}, but it gives {now:?}", self.was))
    }
}
