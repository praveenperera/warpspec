use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

use color_eyre::eyre::{Result, bail, ensure, eyre};
use serde::{Deserialize, Serialize};
use xtask::util::{Waited, capture};

use super::panel::{Case, Counts};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Mode {
    Build,
    Auto,
    Jit,
    Interp,
}

impl Mode {
    fn backend(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Build | Self::Jit => "jit",
            Self::Interp => "interp",
        }
    }

    fn args(self, case: &Case) -> Vec<String> {
        let mut args = vec![
            "check",
            "--cpu",
            "--threads",
            "1",
            "--json",
            "--no-trace",
            "--cpu-backend",
            self.backend(),
        ];
        if self == Self::Build {
            args.push("--build-only")
        } else {
            args.push("--no-cache")
        }
        let mut args: Vec<_> = args.into_iter().map(String::from).collect();
        args.extend([
            case.spec.display().to_string(),
            case.cfg.display().to_string(),
        ]);
        args
    }

    pub fn repro(self, case: &Case, bin: &Path) -> String {
        let mut parts = vec![bin.display().to_string()];
        parts.extend(self.args(case));
        let mut command = parts
            .iter()
            .map(|s| format!("'{}'", s.replace('\'', "'\"'\"'")))
            .collect::<Vec<_>>()
            .join(" ");
        if self == Self::Build {
            command.push_str(" --cache-dir \"$(mktemp -d)\"")
        }
        command
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Engine {
    Jit,
    Interp,
    Rustc,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Verdict {
    Ok,
    Violation,
    Deadlock,
    Error,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(tag = "outcome", rename_all = "snake_case")]
pub enum Outcome {
    Built {
        state_words: u64,
        slots: u64,
    },
    Declined {
        reason: String,
    },
    Answer {
        verdict: Verdict,
        exit_code: i32,
        counts: Option<Counts>,
        engine: Option<Engine>,
        search_ms: f64,
    },
    Fault {
        detail: String,
    },
    Timeout,
}

#[derive(Clone, Debug, Deserialize, Serialize)]
pub struct Sample {
    pub wall_ms: f64,
    pub peak_kib: Option<u64>,
    #[serde(flatten)]
    pub outcome: Outcome,
}

impl Sample {
    pub fn check(&self, mode: Mode) -> Result<()> {
        ensure!(self.wall_ms >= 0., "negative wall time");
        ensure!(
            self.peak_kib.is_some() || matches!(self.outcome, Outcome::Timeout),
            "missing peak RSS"
        );
        match self.outcome {
            Outcome::Built { .. } | Outcome::Declined { .. } => {
                ensure!(mode == Mode::Build, "admission in execution probe");
            }
            Outcome::Answer {
                verdict,
                exit_code,
                counts,
                search_ms,
                ..
            } => {
                ensure!(search_ms >= 0., "negative search time");
                ensure!(
                    matches!(
                        (verdict, exit_code, counts),
                        (Verdict::Ok, 0, Some(_))
                            | (Verdict::Violation, 10 | 12 | 13 | 255, _)
                            | (Verdict::Deadlock, 11, _)
                            | (
                                Verdict::Error,
                                1 | 10 | 12 | 13 | 14 | 75 | 76 | 77 | 151 | 255,
                                _
                            )
                    ),
                    "inconsistent verdict, exit or counts"
                );
            }
            Outcome::Fault { .. } | Outcome::Timeout => {}
        }
        Ok(())
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
enum ResultKind {
    Built,
    Stopped,
    #[serde(untagged)]
    Answer(Verdict),
}

#[derive(Deserialize)]
struct Wire {
    schema_version: u32,
    exit_code: i32,
    cpu_backend: Option<Engine>,
    result: ResultKind,
    stats: Option<Counts>,
    compiled_bfs: Option<Counts>,
    stopped_bfs: Option<Counts>,
    model: Option<String>,
    error: Option<Diagnostic>,
    timings: Timings,
}
#[derive(Deserialize)]
struct Diagnostic {
    kind: String,
    message: String,
    reason: Option<String>,
}
#[derive(Deserialize)]
struct Timings {
    search_s: f64,
}

fn decode(line: &str, exit: Option<i32>, mode: Mode) -> Result<Outcome> {
    let w: Wire = serde_json::from_str(line)?;
    ensure!(
        w.schema_version == 1 && Some(w.exit_code) == exit,
        "schema or exit disagreement: process {exit:?}, JSON {}",
        w.exit_code
    );
    let verdict = match w.result {
        ResultKind::Built => {
            ensure!(
                mode == Mode::Build && w.cpu_backend == Some(Engine::Jit) && w.exit_code == 0,
                "unexpected build result"
            );
            let model = w.model.ok_or_else(|| eyre!("missing layout"))?;
            let (words, rest) = model
                .split_once(" words, ")
                .ok_or_else(|| eyre!("invalid layout {model}"))?;
            let (slots, _) = rest
                .split_once(" slots,")
                .ok_or_else(|| eyre!("missing slots {model}"))?;
            return Ok(Outcome::Built {
                state_words: words.parse()?,
                slots: slots.parse()?,
            });
        }
        ResultKind::Stopped => {
            let error = w.error.ok_or_else(|| eyre!("stop without diagnostic"))?;
            if mode == Mode::Build
                && w.exit_code == 1
                && error.reason.as_deref() == Some("unsupported")
            {
                return Ok(Outcome::Declined {
                    reason: error.message,
                });
            }
            return Ok(Outcome::Fault {
                detail: format!("{} {:?}: {}", error.kind, error.reason, error.message),
            });
        }
        ResultKind::Answer(verdict) => verdict,
    };
    if verdict == Verdict::Ok && w.stats.is_none() {
        bail!("missing final counts");
    }
    Ok(Outcome::Answer {
        verdict,
        exit_code: w.exit_code,
        counts: w.stats.or(w.compiled_bfs).or(w.stopped_bfs),
        engine: w.cpu_backend,
        search_ms: w.timings.search_s * 1000.,
    })
}

pub fn run(case: &Case, mode: Mode, bin: &Path, limit: Duration) -> Result<Sample> {
    let temp = tempfile::tempdir()?;
    let rss = temp.path().join("rss");
    let mut cmd = Command::new("/usr/bin/time");
    cmd.args(["-q", "-f", "%M", "-o"])
        .arg(&rss)
        .arg(bin)
        .args(mode.args(case))
        .env("WARPSPEC_NO_GPU", "1")
        .env("CUDA_VISIBLE_DEVICES", "")
        .env_remove("WARPSPEC_TIER0")
        .env_remove("WARPSPEC_COMPILE_MAX_MS");
    if mode == Mode::Build {
        cmd.arg("--cache-dir").arg(temp.path().join("cold"));
    }
    let start = Instant::now();
    let output = capture(&mut cmd, Some(limit))?;
    let wall_ms = start.elapsed().as_secs_f64() * 1000.;
    let Waited::Done(out) = output else {
        return Ok(Sample {
            wall_ms,
            peak_kib: None,
            outcome: Outcome::Timeout,
        });
    };
    let peak_kib = Some(fs::read_to_string(rss)?.trim().parse()?);
    let outcome = decode(
        out.stdout.lines().next_back().unwrap_or_default(),
        out.status.code(),
        mode,
    )
    .unwrap_or_else(|e| Outcome::Fault {
        detail: format!(
            "{}: {e}; {}",
            out.status,
            out.stderr.chars().take(500).collect::<String>()
        ),
    });
    let sample = Sample {
        wall_ms,
        peak_kib,
        outcome,
    };
    sample.check(mode)?;
    Ok(sample)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn build_is_not_a_verdict() {
        let built = r#"{"schema_version":1,"exit_code":0,"cpu_backend":"jit","result":"built","model":"2 words, 3 slots, 1 initial states","timings":{"search_s":0}}"#;
        assert!(matches!(
            decode(built, Some(0), Mode::Build).unwrap(),
            Outcome::Built {
                state_words: 2,
                slots: 3
            }
        ));
        assert!(decode(built, Some(0), Mode::Jit).is_err());
        assert!(decode(built, Some(1), Mode::Build).is_err());
    }
}
