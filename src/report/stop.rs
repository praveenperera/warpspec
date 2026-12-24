//! Stops start with an empty report, never a partially published answer
use super::{Declined, Halt, Output, Stage, Unanswered};
use serde_json::{Value, json};
use std::process::ExitCode;
use warpspec_abi::{
    stop::StopKind,
    wire::{StopDisposition, StopTag},
};
use warpspec_gen::pipeline::types::EncodingLimit;
use warpspec_interp::Stop;

pub(crate) fn usage(message: &str, mode: Option<&'static str>) {
    let _ = publish(
        &Output {
            json: true,
            usage_mode: mode,
            ..Default::default()
        },
        StopTag::Kind(StopKind::Usage),
        message,
        None,
        &[],
        Evidence::None,
    );
}

impl Output {
    /// Reports a model compiled into the cache with no search run, which answers nothing about
    /// the spec
    pub(crate) fn built(self) -> ExitCode {
        if self.json {
            let mut out = self.envelope("built", 0, []);
            out["cache"] = self.cache_entry();
            println!("{out}");
        } else {
            let kept = match &self.cache {
                Some(_) => "",
                None => " and nothing was cached",
            };
            println!("Compiled the model; no search ran{kept} (--build-only).");
        }
        ExitCode::SUCCESS
    }
}

/// A check stopped before it began, on how it was run rather than on its spec
pub(super) fn unstarted(output: &Output, message: &str, hint: Option<&str>) -> ExitCode {
    publish(
        output,
        StopTag::Kind(StopKind::Usage),
        message,
        hint,
        &[],
        Evidence::None,
    )
}

/// A failed check operation never inherits the backend's refusal or any search evidence
pub(super) fn fault(
    output: &Output,
    error: impl std::fmt::Display,
    startup: &[Vec<String>],
) -> ExitCode {
    publish(
        output,
        StopTag::Reason(StopDisposition::Fault),
        &error.to_string(),
        None,
        startup,
        Evidence::None,
    )
}

/// The message of a check the interpreter cannot take over for `reason`, once the compiled
/// pipeline stopped for `why`
pub(crate) fn uncompiled(reason: &str, why: &str) -> String {
    format!("{reason}. Compilation stopped because {why}")
}

/// The stop of a check no engine answered once the compiler declined it
pub(super) fn declined(output: &Output, stop: Declined, startup: &[Vec<String>]) -> ExitCode {
    let Declined { why, interpreter } = stop;
    let (message, evidence) = match &interpreter {
        Some(Unanswered::Refused(reason)) => (uncompiled(reason, &why), Evidence::Unsupported),
        Some(Unanswered::Barred(reason) | Unanswered::Exhausted(reason)) => {
            (uncompiled(reason, &why), Evidence::None)
        }
        None => (why, Evidence::None),
    };
    publish(
        output,
        StopTag::Declined,
        &message,
        output.hint,
        startup,
        evidence,
    )
}

pub(super) fn show(
    output: &Output,
    stop: Stop,
    startup: Vec<Vec<String>>,
    post: Option<Value>,
) -> ExitCode {
    shown(output, stop, startup, &[], post)
}

/// [`show`], once startup printed `startup` and warned of the constant-level INVARIANTs
/// `warned`, which TLC's message stream shows before a stop on the cfg
fn shown(
    output: &Output,
    stop: Stop,
    startup: Vec<Vec<String>>,
    warned: &[String],
    post: Option<Value>,
) -> ExitCode {
    let message = stop.message().into_owned();
    let (mut tag, prints) = match stop {
        Stop::Startup {
            stop,
            prints,
            warned,
        } => return shown(output, *stop, prints, &warned, post),
        Stop::Fault(_) => (StopTag::Reason(StopDisposition::Fault), startup),
        Stop::InvariantLevel { name, .. } => {
            return publish(
                output,
                StopTag::Kind(StopKind::InvariantLevel),
                &message,
                Some("Check temporal formulas with PROPERTY."),
                &startup,
                Evidence::Invariant(name),
            );
        }
        Stop::Unsupported(_) => {
            let tag = match output.stage {
                // no engine was asked yet, so the refusal is of the spec, as a compiler's is
                Stage::Startup => StopTag::Declined,
                Stage::Options | Stage::Search => StopTag::Reason(StopDisposition::Unsupported),
            };
            (tag, startup)
        }
        Stop::MaybeEval(_) => (StopTag::Reason(StopDisposition::Unsettled), startup),
        Stop::Spec(_) => (StopTag::Kind(StopKind::Spec), startup),
        Stop::NumberTooBig { site, numeral } => {
            return super::answer::number_too_big(output, site, &numeral, &message, &startup);
        }
        Stop::ConstantCheck { .. } => {
            if let Some(tlc) = &output.tlc {
                return tlc.configuration(2230, &message, &startup, warned);
            }
            (StopTag::Kind(StopKind::Config), startup)
        }
        Stop::MissingNext => {
            if let Some(tlc) = &output.tlc {
                return tlc.configuration(2232, &message, &startup, warned);
            }
            (StopTag::Kind(StopKind::Config), startup)
        }
        Stop::ConfigFile(kind, _) => {
            if let Some(tlc) = &output.tlc {
                return tlc.config_error(kind, &message);
            }
            (StopTag::Kind(StopKind::Config), startup)
        }
        Stop::Config(_) => {
            if let Some(tlc) = &output.tlc {
                return tlc.configuration(5002, &message, &startup, warned);
            }
            (StopTag::Kind(StopKind::Config), startup)
        }
        Stop::TableFull(p) => (StopTag::Kind(StopKind::Capacity), p.prints),
        Stop::Memory(_) | Stop::Limit(_) => (StopTag::Kind(StopKind::Capacity), startup),
    };
    let mut hint = output.hint;
    if tag.reason() == Some(StopDisposition::Unsupported)
        && let Some(decline) = output.decline.as_ref().filter(|d| d.is_refused())
    {
        tag = decline.stop_tag();
        hint = decline.hint();
    }
    publish(
        output,
        tag,
        &message,
        hint,
        &prints,
        post.map_or(Evidence::None, Evidence::Post),
    )
}

fn publish(
    output: &Output,
    tag: StopTag,
    message: &str,
    hint: Option<&str>,
    prints: &[Vec<String>],
    evidence: Evidence,
) -> ExitCode {
    if let Some(tlc) = &output.tlc {
        return tlc.stop(tag, message, prints);
    }
    let kind = tag.kind();
    if output.json {
        let result = if matches!(evidence, Evidence::Invariant(_)) {
            "error"
        } else {
            "stopped"
        };
        let mut out = output.envelope(result, kind.exit_code(), prints);
        out["error"] = json!({"kind":kind.as_wire(),"message":message,"hint":hint});
        let halt = match evidence {
            Evidence::Unsupported => Halt::Unsupported(message),
            _ => Halt::Other(message),
        };
        if result == "stopped"
            && let Some(tier0) = output.tier0(Some(halt))
        {
            out["tier0"] = tier0;
        }
        if let Some(reason) = tag.reason() {
            out["error"]["reason"] = json!(reason);
        }
        match evidence {
            Evidence::None | Evidence::Unsupported => {}
            Evidence::Invariant(name) => out["error"]["invariant"] = json!(name),
            Evidence::Post(post) => out["postcondition"] = post,
            Evidence::Overflow(overflow) => overflow.write(output, &mut out),
            Evidence::Encoding { name, limit } => {
                let kind = match limit {
                    EncodingLimit::Integer { .. } => "int",
                    EncodingLimit::Sequence { .. } => "seq_len",
                    EncodingLimit::Set { .. } => "set_cap",
                };
                out["error"]["invariant"] = Value::Null;
                out["error"]["cause"] = json!({"kind":kind,"at":name,"detail":limit.to_string()});
            }
        }
        println!("{out}");
    } else {
        for p in prints {
            println!("{}", warpspec_interp::print_text(p));
        }
        eprintln!("{}: {message}", tag.as_wire());
        if let Some(hint) = hint {
            eprintln!("hint: {hint}");
        }
    }
    ExitCode::from(kind.exit_code())
}

enum Evidence {
    Invariant(String),
    None,
    /// The interpreter ran once the compiler declined the spec, and does not support it either
    Unsupported,
    Post(Value),
    Overflow(Overflow),
    Encoding {
        name: String,
        limit: EncodingLimit,
    },
}

pub(super) fn encoding(
    output: &Output,
    startup: &[Vec<String>],
    name: String,
    limit: EncodingLimit,
) -> ExitCode {
    publish(
        output,
        StopTag::Kind(StopKind::EncodingOverflow),
        &format!("Encoding overflow: {name} {limit}"),
        None,
        startup,
        Evidence::Encoding { name, limit },
    )
}

pub(crate) struct Overflow {
    name: String,
    stats: warpspec_interp::Stats,
    path: warpspec_trace::Rendered,
}

/// The path to a state whose invariant left the compiled encoding, as the runner's claim
/// carries it: its states in the compiled layout, the original occurrence of each step, and the pruned
/// successor it ends at when the CONSTRAINT or ACTION_CONSTRAINT pruned that state
pub(crate) struct OverflowPath<'a> {
    pub states: Vec<Vec<u64>>,
    pub steps: Vec<&'a warpspec_abi::wire::claim::Occurrence>,
    pub pruned: Option<(&'a warpspec_abi::wire::claim::Occurrence, Vec<u64>)>,
}

/// The stop of a run whose invariant `which` left the compiled encoding along `path`, with the
/// compiled search's counts at that point, rendered through the package's `layout`
pub(crate) fn overflow(
    package: &warpspec_gen::pipeline::CompiledPackage,
    which: &warpspec_abi::wire::claim::Check,
    path: OverflowPath<'_>,
    mut stats: warpspec_interp::Stats,
) -> Result<super::Completion, Stop> {
    use warpspec_trace::{End, Failure, InvKind, Path, render::render_with};
    let layout = package.layout();
    let resolve = |id| package.resolve_handle(id);
    let undecodable = |e: String| Stop::Fault(format!("decode the overflow trace: {e}"));
    let (end, values) = match path.pruned {
        Some((end, state)) => {
            let values = layout
                .try_decode_with(&state, Some(&resolve))
                .map_err(undecodable)?
                .into_iter()
                .map(|(_, v)| v)
                .collect::<Vec<_>>();
            (
                End::Pruned(warpspec_trace::PrunedEnd::Successor {
                    slot: end.slot,
                    it: end.cursor.clone(),
                }),
                Some(values),
            )
        }
        None => (End::Last, None),
    };
    let path = Path {
        states: path.states,
        slots: path.steps.iter().map(|step| step.slot).collect(),
        end,
    };
    let name = which.name.as_str().to_owned();
    let failure = Failure::Invariant {
        code: warpspec_abi::INV_OVERFLOW | which.index.saturating_add(1),
        kind: InvKind::Overflow,
        name: name.clone(),
    };
    if path.len() == 1 {
        stats.init = None;
    }
    let rendered = render_with(layout, &path, &failure, values.as_deref(), Some(&resolve))
        .map_err(Stop::Fault)?;
    Ok(super::Completion::Overflow(Overflow {
        name,
        stats,
        path: rendered,
    }))
}

impl Overflow {
    pub(super) fn publish(self, output: &Output, startup: Vec<Vec<String>>) -> ExitCode {
        let message = format!("Encoding overflow evaluating invariant {}", self.name);
        if output.tlc.is_none() && !output.json && !output.no_trace {
            for p in startup {
                println!("{}", warpspec_interp::print_text(&p));
            }
            eprint!("{}", self.path.text);
            return ExitCode::from(StopKind::EncodingOverflow.exit_code());
        }
        publish(
            output,
            StopTag::Kind(StopKind::EncodingOverflow),
            &message,
            None,
            &startup,
            Evidence::Overflow(self),
        )
    }

    fn write(self, output: &Output, out: &mut Value) {
        out["error"]["invariant"] = json!(self.name);
        out["error"]["cause"] = Value::Null;
        out["compiled_bfs"] = super::totals::at_stop(&self.stats);
        if !output.no_trace {
            out["trace"] = self.path.json["trace"].clone();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::report::Completion;

    #[test]
    fn json_and_tlc_publish_the_same_stop() {
        const CHILD: &str = "WARPSPEC_TEST_STOP_FORMAT";
        if let Ok(format) = std::env::var(CHILD) {
            let runs = [
                Err(Stop::Fault("broken claim".into())),
                Ok(Completion::RunnerFault("failed runner".into())),
                Ok(Completion::Encoding {
                    name: "x".into(),
                    limit: EncodingLimit::Integer {
                        bits: 9,
                        available: 8,
                    },
                }),
                Ok(Completion::Overflow(Overflow {
                    name: "Inv".into(),
                    stats: Default::default(),
                    path: warpspec_trace::Rendered {
                        text: String::new(),
                        json: json!({"trace":[]}),
                    },
                })),
            ];
            for run in runs {
                let output = Output {
                    json: format == "json",
                    tlc: (format == "tlc")
                        .then(|| std::sync::Arc::new(crate::tlc::tests::printer())),
                    ..Default::default()
                };
                let effects = crate::dispatch::CheckEffects::new().unwrap();
                assert_eq!(output.show(run, vec![], &effects), ExitCode::FAILURE);
            }
            return;
        }
        let run = |format: &str| {
            let out = std::process::Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "report::stop::tests::json_and_tlc_publish_the_same_stop",
                    "--nocapture",
                ])
                .env(CHILD, format)
                .env(warpspec_abi::stop::TLC_STOP_TAG_ENV, "1")
                .output()
                .unwrap();
            assert!(out.status.success(), "{out:?}");
            out
        };
        let json = String::from_utf8(run("json").stdout).unwrap();
        let errors: Vec<_> = json
            .lines()
            .filter_map(|line| serde_json::from_str::<Value>(&line[line.find('{')?..]).ok())
            .map(|v| v["error"].clone())
            .collect();
        assert_eq!(errors.len(), 4, "{json}");
        let stderr = String::from_utf8(run("tlc").stderr).unwrap();
        let lines: Vec<_> = stderr.lines().collect();
        assert_eq!(lines.len(), 4, "{stderr}");
        for (i, (error, line)) in errors.iter().zip(lines).enumerate() {
            let tag = if i < 2 {
                assert_eq!(error["kind"], "runner");
                assert_eq!(error["reason"], "fault");
                "fault"
            } else {
                assert_eq!(error["kind"], "encoding_overflow");
                assert!(error["reason"].is_null());
                "encoding_overflow"
            };
            assert_eq!(
                line,
                format!("{tag}: {}", error["message"].as_str().unwrap())
            );
        }
    }
}
