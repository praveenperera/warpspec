//! Which cases the baseline release accepted on a GPU, and whether a build still does
//!
//! `check --gpu-report` says so without a GPU and without a search. An accepted case proves that
//! the compiler takes the model, and nothing of the answer a GPU would give: the runs on
//! hardware check that

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};

use color_eyre::eyre::{Result, WrapErr, bail, ensure, eyre};
use serde::{Deserialize, Serialize};
use serde_json::Value;

use super::open_losses::Gives;
use super::record::{Baseline, CaseId, DIR};
use crate::verify::release_record::{CommitSha, Sha256Digest};

/// A GPU backend, whose answer `--gpu-report=cuda` and `--gpu-report=metal` give on any system
#[derive(
    Clone,
    Copy,
    Debug,
    PartialEq,
    Eq,
    PartialOrd,
    Ord,
    Serialize,
    Deserialize,
    strum_macros::Display,
)]
#[serde(rename_all = "snake_case")]
#[strum(serialize_all = "kebab-case")]
pub(super) enum GpuBackend {
    GpuCuda,
    GpuMetal,
}

impl GpuBackend {
    /// The one this machine has, which is all that the baseline answers for here
    pub const HOST: Self = if cfg!(target_os = "macos") {
        Self::GpuMetal
    } else {
        Self::GpuCuda
    };

    pub const ALL: [Self; 2] = [Self::GpuCuda, Self::GpuMetal];

    /// The name warpspec has for it
    pub fn name(self) -> &'static str {
        match self {
            Self::GpuCuda => "cuda",
            Self::GpuMetal => "metal",
        }
    }
}

/// What the baseline said of a case
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum Was {
    Eligible,
    Refused,
    /// Startup stopped or settled the check before the compiler saw the model
    Stopped,
}

/// What is known of the baseline on Metal. Only a Mac can ask it, so a new case waits for one
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub(super) enum OnMetal {
    /// A loss would not be seen, so a release refuses it
    NotAsked,
    #[serde(untagged)]
    Said(Was),
}

/// A case the baseline took for a GPU whose search then gave no right answer
///
/// A build that refuses it loses nothing. One that takes it must first be held to TLC's answer
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct FalseYes {
    pub case: CaseId,
    /// The GPUs the baseline was run on, since one says nothing of another
    pub on: BTreeSet<GpuBackend>,
    pub gave: GpuGave,
    pub reason: String,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize, strum_macros::Display)]
#[serde(rename_all = "snake_case")]
pub(super) enum GpuGave {
    #[strum(serialize = "no answer")]
    NoAnswer,
    #[strum(serialize = "a wrong answer")]
    WrongAnswer,
}

/// What a build says of a case
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Said {
    Eligible,
    /// The first blocker, which the report puts before the others for a reason
    Refused {
        kind: String,
        reason: String,
    },
    Stopped {
        kind: String,
        message: String,
    },
    /// Startup answered the whole check with this result, so no model is left to compile
    Settled {
        result: String,
    },
    NoReport {
        detail: String,
    },
}

impl Said {
    /// What the record would say of it, or none where there was nothing to read
    pub fn was(&self) -> Option<Was> {
        match self {
            Self::Eligible => Some(Was::Eligible),
            Self::Refused { .. } => Some(Was::Refused),
            Self::Stopped { .. } | Self::Settled { .. } => Some(Was::Stopped),
            Self::NoReport { .. } => None,
        }
    }
}

impl fmt::Display for Said {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Eligible => f.write_str("eligible"),
            Self::Refused { kind, reason } => write!(f, "refused ({kind}): {reason}"),
            Self::Stopped { kind, message } => write!(f, "stopped ({kind}): {message}"),
            Self::Settled { result } => {
                write!(f, "settled at startup ({result}), so no model is compiled")
            }
            Self::NoReport { detail } => write!(f, "no readable report: {detail}"),
        }
    }
}

/// Reads what `check --gpu-report --json` printed of `backend`: the GPU's report, or
/// the check's own where startup ended the check
pub(super) fn of_report(backend: GpuBackend, exit: i32, stdout: &str) -> Result<Said> {
    let report: Value = serde_json::from_str(stdout).wrap_err("reading the report")?;
    ensure!(report["tool"] == "warpspec", "not a report of warpspec");
    if report["kind"] == "gpu_report" {
        ensure!(exit == 0, "a GPU report with exit {exit}");
        let of = backend.name();
        ensure!(
            report["backend"] == of,
            "a GPU report for {}, not {of}",
            report["backend"]
        );
        let blockers = (report["blockers"].as_array()).ok_or_else(|| eyre!("no blockers"))?;
        return match (report["eligible"].as_bool(), blockers.first()) {
            (Some(true), None) => Ok(Said::Eligible),
            (Some(false), Some(blocker)) => Ok(Said::Refused {
                kind: text(blocker, "kind")?,
                reason: text(blocker, "reason")?,
            }),
            _ => bail!("eligible and blockers disagree"),
        };
    }
    ensure!(
        report["exit_code"] == exit,
        "a report of another run than exit {exit}"
    );
    match report["result"].as_str() {
        Some("stopped") => {
            let error = &report["error"];
            let kind = text(error, "kind")?;
            Ok(Said::Stopped {
                kind: match error["reason"].as_str() {
                    Some(reason) => format!("{kind}:{reason}"),
                    None => kind,
                },
                message: text(error, "message")?,
            })
        }
        Some(result @ ("ok" | "error" | "violation" | "deadlock")) => Ok(Said::Settled {
            result: result.to_owned(),
        }),
        _ => bail!("neither a GPU report nor the end of a check"),
    }
}

fn text(value: &Value, field: &str) -> Result<String> {
    let found = value[field].as_str().ok_or_else(|| eyre!("no {field}"))?;
    Ok(found.to_owned())
}

pub(super) fn path(root: &Path) -> PathBuf {
    root.join(DIR).join("gpu.json")
}

/// `gpu.json`: what the baseline said of every case, as its own report says it
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct GpuRecord {
    pub source: Source,
    cases: BTreeMap<CaseId, Cells>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Source {
    pub version: String,
    pub commit: CommitSha,
    /// The digest of each program asked
    pub binary_sha256: PerBackend<Sha256Digest>,
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PerBackend<T> {
    pub gpu_cuda: T,
    pub gpu_metal: T,
}

impl<T> PerBackend<T> {
    pub fn get(&self, backend: GpuBackend) -> &T {
        match backend {
            GpuBackend::GpuCuda => &self.gpu_cuda,
            GpuBackend::GpuMetal => &self.gpu_metal,
        }
    }
}

/// What the baseline said of one case
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Cells {
    cuda: Was,
    metal: OnMetal,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Written {
    baseline: Source,
    /// A list, since a map would hide a case that is there twice
    cases: Vec<Entry>,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Entry {
    case: CaseId,
    gpu_cuda: Was,
    gpu_metal: OnMetal,
}

impl GpuRecord {
    pub fn load(root: &Path) -> Result<Self> {
        let path = path(root);
        let text =
            fs::read_to_string(&path).wrap_err_with(|| format!("reading {}", path.display()))?;
        Self::parse(&text).wrap_err_with(|| format!("parsing {}", path.display()))
    }

    pub fn parse(text: &str) -> Result<Self> {
        let Written { baseline, cases } = serde_json::from_str(text)?;
        let mut found = BTreeMap::new();
        for Entry {
            case,
            gpu_cuda,
            gpu_metal,
        } in cases
        {
            let row = Cells {
                cuda: gpu_cuda,
                metal: gpu_metal,
            };
            let twice = found.insert(case.clone(), row);
            ensure!(twice.is_none(), "gpu.json has {case} twice");
        }
        Ok(Self {
            source: baseline,
            cases: found,
        })
    }

    /// Fails unless the record is of `baseline` and has each of `cases` and no other
    pub fn check<'a>(
        &self,
        baseline: &Baseline,
        cases: impl Iterator<Item = &'a CaseId>,
    ) -> Result<()> {
        ensure!(
            self.source.version == baseline.version,
            "gpu.json is of v{}, and the panel of v{}",
            self.source.version,
            baseline.version
        );
        let mut extra: BTreeSet<&CaseId> = self.cases.keys().collect();
        for case in cases {
            ensure!(extra.remove(case), "gpu.json has no {case}");
        }
        let extra = extra.first();
        ensure!(
            extra.is_none(),
            "gpu.json has {}, which is no case",
            extra.map(ToString::to_string).unwrap_or_default()
        );
        Ok(())
    }

    /// None where the baseline was not asked about the case on `backend`
    pub fn was(&self, case: &CaseId, backend: GpuBackend) -> Option<Was> {
        let row = self.cases.get(case)?;
        match (backend, row.metal) {
            (GpuBackend::GpuCuda, _) => Some(row.cuda),
            (GpuBackend::GpuMetal, OnMetal::Said(was)) => Some(was),
            (GpuBackend::GpuMetal, OnMetal::NotAsked) => None,
        }
    }

    /// Fails unless each of `listed` is a case the baseline took on the GPUs it names, once
    pub fn check_false_yes(&self, listed: &[FalseYes]) -> Result<()> {
        let mut seen = BTreeSet::new();
        for FalseYes {
            case, on, reason, ..
        } in listed
        {
            ensure!(!reason.trim().is_empty(), "false yes of {case}: no reason");
            ensure!(!on.is_empty(), "false yes of {case}: on no GPU");
            ensure!(seen.insert(case), "false yes of {case}: listed twice");
            for &backend in on {
                ensure!(
                    self.was(case, backend) == Some(Was::Eligible),
                    "false yes of {case}: the baseline did not take it on {backend}"
                );
            }
        }
        Ok(())
    }

    /// The cases the baseline was not asked about on Metal
    pub fn metal_not_asked(&self) -> impl Iterator<Item = &CaseId> {
        (self.cases.iter())
            .filter(|(_, row)| row.metal == OnMetal::NotAsked)
            .map(|(case, _)| case)
    }

    /// Adds what the same release said of some cases. A case it has must say the same
    pub fn add(&mut self, column: Column) -> Result<()> {
        let Column {
            version,
            commit,
            backend,
            binary_sha256,
            was,
        } = column;
        ensure!(
            version == self.source.version
                && commit == self.source.commit
                && binary_sha256 == *self.source.binary_sha256.get(backend),
            "the {backend} answers are of another build than gpu.json's"
        );
        for (case, now) in was {
            match (backend, self.was(&case, backend)) {
                (_, Some(was)) => ensure!(
                    was == now,
                    "gpu.json says {was:?} of {case} on {backend}, not {now:?}"
                ),
                (GpuBackend::GpuCuda, None) => {
                    let row = Cells {
                        cuda: now,
                        metal: OnMetal::NotAsked,
                    };
                    self.cases.insert(case, row);
                }
                (GpuBackend::GpuMetal, None) => {
                    let row = (self.cases.get_mut(&case))
                        .ok_or_else(|| eyre!("gpu.json has no {case} to add a Metal answer to"))?;
                    row.metal = OnMetal::Said(now);
                }
            }
        }
        Ok(())
    }

    /// One line for each case, so that a change shows which
    pub fn text(&self) -> Result<String> {
        let mut text = format!(
            "{{\n\"baseline\": {},\n\"cases\": [\n",
            serde_json::to_string(&self.source)?
        );
        let rows = (self.cases.iter())
            .map(|(case, row)| {
                serde_json::to_string(&Entry {
                    case: case.clone(),
                    gpu_cuda: row.cuda,
                    gpu_metal: row.metal,
                })
            })
            .collect::<Result<Vec<_>, _>>()?;
        text.push_str(&rows.join(",\n"));
        text.push_str("\n]\n}\n");
        Ok(text)
    }
}

impl Said {
    /// What the list of open losses can say where the baseline accepted the case, and why it
    /// happens. None where nothing is lost or nothing could be read
    pub fn open(&self) -> Option<(Gives, &str)> {
        match self {
            Self::Refused { kind, reason } => Some((Gives::Refused(kind.clone()), reason)),
            Self::Stopped { kind, message } => Some((Gives::Stop(kind.clone()), message)),
            Self::Settled { result } => Some((
                Gives::Settled(result.clone()),
                "startup answers the check, so no model is compiled for a GPU",
            )),
            Self::Eligible | Self::NoReport { .. } => None,
        }
    }
}

/// What a build said of some cases on each backend it was asked about
pub(super) type GpuSaid = BTreeMap<GpuBackend, BTreeMap<CaseId, Said>>;

/// What the baseline said on one backend. `capture-gpu` joins two into `gpu.json`
#[derive(Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Column {
    pub version: String,
    pub commit: CommitSha,
    pub backend: GpuBackend,
    pub binary_sha256: Sha256Digest,
    pub was: BTreeMap<CaseId, Was>,
}

impl GpuRecord {
    pub fn of_columns(one: Column, other: Column) -> Result<Self> {
        let (cuda, metal) = match (one.backend, other.backend) {
            (GpuBackend::GpuCuda, GpuBackend::GpuMetal) => (one, other),
            (GpuBackend::GpuMetal, GpuBackend::GpuCuda) => (other, one),
            (one, _) => bail!("both columns are of {one}"),
        };
        ensure!(
            (&cuda.version, &cuda.commit) == (&metal.version, &metal.commit),
            "the columns are of two releases"
        );
        ensure!(
            cuda.was.keys().eq(metal.was.keys()),
            "the columns are of other cases"
        );
        let cases = cuda
            .was
            .into_iter()
            .zip(metal.was.into_values())
            .map(|((case, gpu_cuda), gpu_metal)| {
                let row = Cells {
                    cuda: gpu_cuda,
                    metal: OnMetal::Said(gpu_metal),
                };
                (case, row)
            })
            .collect();
        Ok(Self {
            source: Source {
                version: cuda.version,
                commit: cuda.commit,
                binary_sha256: PerBackend {
                    gpu_cuda: cuda.binary_sha256,
                    gpu_metal: metal.binary_sha256,
                },
            },
            cases,
        })
    }

    /// The cases of `self` that `now` says something else of, or lacks. An answer where there was
    /// none is no change
    pub fn changed(&self, now: &Self) -> Vec<&CaseId> {
        let kept = |was: &Cells, now: &Cells| {
            was.cuda == now.cuda && (was.metal == now.metal || was.metal == OnMetal::NotAsked)
        };
        (self.cases.iter())
            .filter(|(case, was)| !now.cases.get(*case).is_some_and(|now| kept(was, now)))
            .map(|(case, _)| case)
            .collect()
    }
}
