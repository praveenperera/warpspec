//! Stops start with an empty report, never a partially published answer.
//!
//! A [`StopCause`] holds the evidence its reason allows and no other, so a stop has nowhere to put
//! a verdict, totals or an answer's trace
use super::render::Unread;
use super::transcript::StopTranscript;
use super::{Declined, Output, Stage, TraceDisplay, Unanswered};
use crate::runner::rustc::NoCargo;
use std::process::ExitCode;
use warpspec_abi::{
    stop::StopKind,
    wire::{StopDisposition, StopTag},
};
use warpspec_gen::pipeline::types::EncodingLimit;
use warpspec_interp::{Postconditions, PrintLog, SpecError, Stop};
use warpspec_syntax::cfg::ErrorKind;

/// Why a check stopped
pub(crate) struct StopNotice<'a> {
    pub(crate) tag: StopTag,
    pub(crate) message: &'a str,
    pub(super) hint: Option<&'a str>,
    pub(crate) cause: StopCause<'a>,
}

/// What a stop is about where its tag does not say, with the only evidence a report of it shows
/// beside what startup printed
pub(crate) enum StopCause<'a> {
    Other,
    /// The interpreter ran once the compiler declined the spec, and does not support it either
    NoEngine,
    /// SANY rejects the module TLC generates for the `_POSSIBLE` predicates
    GeneratedModule,
    /// This INVARIANT is a temporal formula
    InvariantLevel(&'a str),
    /// No behavior can violate the PROPERTYs
    Tautology {
        /// The constant-level INVARIANTs TLC warned of before it stopped
        warned: &'a [String],
    },
    Config {
        fault: ConfigFault,
        /// The constant-level INVARIANTs TLC warned of before it stopped
        warned: &'a [String],
    },
    /// The value `name` left the compiled encoding
    Encoding {
        name: &'a str,
        limit: EncodingLimit,
    },
    /// A compiled runner stopped on an encoding limit or encoding-class trap
    RunnerEncoding(Option<warpspec_abi::TrapReason>),
    /// One of the `_POSSIBLE` predicates and POSTCONDITIONs stopped the check
    Checks(FinalChecks<'a>),
    /// How far a compiled search came and the path it reached
    Overflow(&'a Overflow),
    /// The search filled its table, once it had printed these, startup's prints first
    FullTable(&'a PrintLog),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ConfigFault {
    /// A check the cfg names is a constant formula that cannot be checked
    ConstantCheck,
    MissingNext,
    /// What the cfg names is not what TLC can read there
    Spec(warpspec_interp::ConfigFault),
    /// The file itself could not be read as a cfg
    File(ErrorKind),
}

/// What the checks after the search found, and the log that holds what they printed
#[derive(Clone, Copy)]
pub(crate) struct FinalChecks<'a> {
    pub(super) post: &'a Postconditions,
    pub(super) prints: &'a PrintLog,
}

pub(crate) fn usage(message: &str, mode: Option<&'static str>) {
    let output = Output {
        json: true,
        usage_mode: mode,
        ..Default::default()
    };
    let _ = unstarted(&output, message, None);
}

impl Output {
    /// Reports a model compiled into the cache with no search run, which answers nothing about
    /// the spec
    pub(crate) fn built(self) -> ExitCode {
        if self.json {
            println!("{}", super::draft::built(&self));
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

/// Publishes a stop with what startup printed and why it stopped
fn publish(
    output: &Output,
    tag: StopTag,
    message: &str,
    hint: Option<&str>,
    startup: &[Vec<String>],
    cause: StopCause<'_>,
) -> ExitCode {
    let stop = StopNotice {
        tag,
        message,
        hint,
        cause,
    };
    output.renderer().stop(&StopTranscript::new(startup, stop))
}

/// A check stopped before it began, on how it was run rather than on its spec
pub(super) fn unstarted(output: &Output, message: &str, hint: Option<&str>) -> ExitCode {
    let tag = StopTag::Kind(StopKind::Usage);
    publish(output, tag, message, hint, &[], StopCause::Other)
}

/// A failed check operation never inherits the backend's refusal or any search evidence
pub(super) fn fault(
    output: &Output,
    error: impl std::fmt::Display,
    startup: &[Vec<String>],
) -> ExitCode {
    let tag = StopTag::Reason(StopDisposition::Fault);
    let error = error.to_string();
    publish(output, tag, &error, None, startup, StopCause::Other)
}

/// A rustc runner that cannot be compiled for want of cargo
pub(super) fn no_cargo(output: &Output, startup: &[Vec<String>]) -> ExitCode {
    let tag = StopTag::Kind(StopKind::Build);
    let hint = Some(NoCargo::HINT);
    publish(
        output,
        tag,
        &NoCargo.to_string(),
        hint,
        startup,
        StopCause::Other,
    )
}

/// The message of a check the interpreter cannot take over for `reason`, once the compiled
/// pipeline stopped for `why`
fn uncompiled(reason: &str, why: &str) -> String {
    format!("{reason}. Compilation stopped because {why}")
}

/// The stop of a check no engine answered once the compiler declined it
pub(super) fn declined(output: &Output, stop: Declined, startup: &[Vec<String>]) -> ExitCode {
    let Declined { why, interpreter } = stop;
    let (message, cause) = match &interpreter {
        Some(Unanswered::Refused(reason)) => (uncompiled(reason, &why), StopCause::NoEngine),
        Some(Unanswered::Barred(reason)) => (uncompiled(reason, &why), StopCause::Other),
        None => (why, StopCause::Other),
    };
    let tag = StopTag::Declined;
    publish(
        output,
        tag,
        &message,
        output.hint.as_deref(),
        startup,
        cause,
    )
}

pub(super) fn encoding(
    output: &Output,
    startup: &[Vec<String>],
    name: &str,
    limit: EncodingLimit,
) -> ExitCode {
    let tag = StopTag::Kind(StopKind::EncodingOverflow);
    let message = format!("Encoding overflow: {name} {limit}");
    let cause = StopCause::Encoding { name, limit };
    publish(output, tag, &message, None, startup, cause)
}

pub(super) fn runner_encoding(
    output: &Output,
    startup: &[Vec<String>],
    message: &str,
    reason: Option<warpspec_abi::TrapReason>,
) -> ExitCode {
    let tag = StopTag::Kind(StopKind::EncodingOverflow);
    publish(
        output,
        tag,
        message,
        None,
        startup,
        StopCause::RunnerEncoding(reason),
    )
}

pub(super) fn show(output: &Output, stop: &Stop, startup: &[Vec<String>]) -> ExitCode {
    shown(output, stop, startup, &[])
}

/// The stop of a check whose search stands, but whose `checks` after it gave no answer for `why`
pub(super) fn checks(
    output: &Output,
    why: String,
    checks: FinalChecks<'_>,
    startup: &[Vec<String>],
) -> ExitCode {
    let (tag, hint) = unsupported(output);
    let stop = Stop::Unsupported(why);
    let message = stop.message();
    let cause = StopCause::Checks(checks);
    publish(output, tag, &message, hint, startup, cause)
}

/// What to do about a search that ran out of room: `hint`, and how to go on from the checkpoint
/// it leaves as it was
fn short_of_room(output: &Output) -> Option<String> {
    let hint = output.hint.as_deref();
    let kept = (output.saving.as_ref()).and_then(|saving| saving.kept(output.answered_path()));
    let kept = kept.map(|dir| {
        let dir = dir.display();
        format!(
            "The checkpoint in {dir} stays. Use --recover {dir} with more room to go on from it."
        )
    });
    match (hint, kept) {
        (Some(hint), Some(kept)) => {
            let end = if hint.ends_with('.') { "" } else { "." };
            Some(format!("{hint}{end} {kept}"))
        }
        (hint, kept) => kept.or_else(|| hint.map(Into::into)),
    }
}

/// How a refusal is tagged and hinted at, by how far the check got and whether the GPU it was
/// asked to run on refused it
fn unsupported(output: &Output) -> (StopTag, Option<&str>) {
    match output.stage {
        // no engine was asked yet, so the refusal is of the spec, as a compiler's is
        Stage::Startup => (StopTag::Declined, output.hint.as_deref()),
        Stage::Options | Stage::Search => {
            match output.decline.as_ref().filter(|d| d.is_refused()) {
                Some(decline) => (decline.stop_tag(), decline.hint()),
                None => (
                    StopTag::Reason(StopDisposition::Unsupported),
                    output.hint.as_deref(),
                ),
            }
        }
    }
}

/// [`show`], once startup printed `startup` and warned of the constant-level INVARIANTs
/// `warned`, which TLC's message stream shows before a stop on the cfg
fn shown(output: &Output, stop: &Stop, startup: &[Vec<String>], warned: &[String]) -> ExitCode {
    let message = stop.message();
    let config = |fault| {
        (
            StopTag::Kind(StopKind::Config),
            StopCause::Config { fault, warned },
        )
    };
    let room;
    let mut hint = output.hint.as_deref();
    let (tag, cause) = match stop {
        Stop::Startup {
            stop,
            prints,
            warned,
        } => return shown(output, stop, prints, warned),
        Stop::Fault(_) => (StopTag::Reason(StopDisposition::Fault), StopCause::Other),
        Stop::InvariantLevel { name, .. } => {
            hint = Some("Check temporal formulas with PROPERTY.");
            (
                StopTag::Kind(StopKind::InvariantLevel),
                StopCause::InvariantLevel(name),
            )
        }
        Stop::Tautology => (
            StopTag::Kind(StopKind::Tautology),
            StopCause::Tautology { warned },
        ),
        Stop::Unsupported(_) => {
            let (tag, why) = unsupported(output);
            hint = why;
            (tag, StopCause::Other)
        }
        Stop::MaybeEval(_) => (
            StopTag::Reason(StopDisposition::Unsettled),
            StopCause::Other,
        ),
        Stop::Spec(SpecError::Written(_)) => (StopTag::Kind(StopKind::Spec), StopCause::Other),
        Stop::Spec(SpecError::Generated(_)) => {
            (StopTag::Kind(StopKind::Spec), StopCause::GeneratedModule)
        }
        Stop::NumberTooBig { site, numeral } => {
            let what = Unread::Numeral {
                site: *site,
                numeral,
            };
            return output.renderer().unread(what, &message, startup);
        }
        Stop::OversizedCfgSet(_) => {
            return output.renderer().unread(Unread::CfgSet, &message, startup);
        }
        Stop::ConstantCheck { .. } => config(ConfigFault::ConstantCheck),
        Stop::MissingNext => config(ConfigFault::MissingNext),
        Stop::ConfigFile(kind, _) => config(ConfigFault::File(*kind)),
        Stop::Config(e) => config(ConfigFault::Spec(e.fault)),
        Stop::Full(_, printed) => {
            room = short_of_room(output);
            hint = room.as_deref();
            (
                StopTag::Kind(StopKind::Capacity),
                StopCause::FullTable(printed),
            )
        }
        // the check that asked for the pause reports the checkpoint in its place
        Stop::Memory(_) | Stop::Limit(_) | Stop::Paused(_) => {
            room = short_of_room(output);
            hint = room.as_deref();
            (StopTag::Kind(StopKind::Capacity), StopCause::Other)
        }
    };
    publish(output, tag, &message, hint, startup, cause)
}

pub(crate) struct Overflow {
    pub(super) cause: OverflowCause,
    pub(super) path: warpspec_trace::Rendered,
}

pub(super) enum OverflowCause {
    Invariant {
        name: String,
        reason: Option<warpspec_abi::TrapReason>,
        stats: Box<warpspec_interp::Stats>,
    },
    Fork,
}

/// The reached parent path, without a successor or a search result
pub(crate) fn fork_overflow(
    layout: &warpspec_trace::Layout,
    resolve: &dyn Fn(u32) -> Option<warpspec_trace::Val>,
    path: &warpspec_abi::wire::claim::Path,
) -> Result<super::Completion, Stop> {
    use warpspec_trace::{End, Failure, Path, render::render_with};
    let path = Path {
        states: std::iter::once(path.initial.state.clone())
            .chain(path.steps.iter().map(|s| s.state.clone()))
            .collect(),
        slots: path.steps.iter().map(|s| s.occurrence.slot).collect(),
        end: End::Last,
    };
    let path =
        render_with(layout, &path, &Failure::Overflow, None, Some(resolve)).map_err(Stop::Fault)?;
    Ok(super::Completion::Overflow(Overflow {
        cause: OverflowCause::Fork,
        path,
    }))
}

/// The path to a state whose invariant left the compiled encoding, as the runner's claim
/// carries it: its states in the compiled layout, the original occurrence of each step, and where
/// it ends
pub(crate) struct OverflowPath<'a> {
    pub states: Vec<Vec<u64>>,
    pub steps: Vec<&'a warpspec_abi::wire::claim::Occurrence>,
    pub end: OverflowEnd<'a>,
}

/// The state the invariant was evaluated on
pub(crate) enum OverflowEnd<'a> {
    /// The path's last state
    Last,
    /// A successor of the last state that the CONSTRAINT or ACTION_CONSTRAINT pruned
    PrunedSuccessor {
        step: &'a warpspec_abi::wire::claim::Occurrence,
        state: Vec<u64>,
    },
    /// This pruned state of Init, counted among the pruned ones, which no state comes before
    PrunedInitial { index: usize, state: Vec<u64> },
}

/// The stop of a run whose invariant `which` left the compiled encoding along `path`, with the
/// compiled search's counts at that point, rendered through the package's `layout`
pub(crate) fn overflow(
    package: &warpspec_gen::pipeline::CompiledPackage,
    which: &warpspec_abi::wire::claim::Check,
    reason: Option<warpspec_abi::TrapReason>,
    path: OverflowPath<'_>,
    mut stats: warpspec_interp::Stats,
) -> Result<super::Completion, Stop> {
    use warpspec_trace::{End, Failure, InvKind, Path, PrunedEnd, render::render_with};
    let layout = package.layout();
    let resolve = |id| package.resolve_handle(id);
    let undecodable = |e: String| Stop::Fault(format!("decode the overflow trace: {e}"));
    let decoded = |state: &[u64]| {
        let values = layout
            .try_decode_with(state, Some(&resolve))
            .map_err(undecodable)?;
        Ok::<_, Stop>(values.into_iter().map(|(_, v)| v).collect::<Vec<_>>())
    };
    let (end, values) = match path.end {
        OverflowEnd::Last => (End::Last, None),
        OverflowEnd::PrunedSuccessor { step, state } => {
            let end = PrunedEnd::Successor {
                slot: step.slot,
                it: step.cursor.clone(),
            };
            (End::Pruned(end), Some(decoded(&state)?))
        }
        OverflowEnd::PrunedInitial { index, state } => {
            (End::Pruned(PrunedEnd::Init(index)), Some(decoded(&state)?))
        }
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
        cause: OverflowCause::Invariant {
            name,
            reason,
            stats: Box::new(stats),
        },
        path: rendered,
    }))
}

impl Overflow {
    pub(super) fn publish(&self, output: &Output, startup: &[Vec<String>]) -> ExitCode {
        let message = match &self.cause {
            OverflowCause::Fork => "Successor multiplicity exceeds the compiled encoding".into(),
            OverflowCause::Invariant { name, reason, .. } => match reason {
                Some(trap) => format!("Encoding overflow evaluating invariant {name} ({trap})"),
                None => format!("Encoding overflow evaluating invariant {name}"),
            },
        };
        let tag = StopTag::Kind(StopKind::EncodingOverflow);
        let cause = StopCause::Overflow(self);
        publish(output, tag, &message, None, startup, cause)
    }

    /// How the path to the state is shown
    pub(super) fn display(&self, output: &Output) -> TraceDisplay {
        let states = self.path.json["trace"].as_array().map_or(0, Vec::len);
        output.trace_display(states as u64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::report::Completion;
    use serde_json::{Value, json};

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
                        source: warpspec_gen::pipeline::types::LimitSource::Requested,
                        bits: 9,
                        available: 8,
                    },
                }),
                Ok(Completion::RunnerEncoding {
                    message: "a value left the JIT runner's encoding (capacity)".into(),
                    reason: Some(warpspec_abi::TrapReason::Capacity),
                }),
                Ok(Completion::RunnerEncoding {
                    message: "a value left the JIT runner's encoding".into(),
                    reason: None,
                }),
                Ok(Completion::Overflow(Overflow {
                    cause: OverflowCause::Invariant {
                        name: "Inv".into(),
                        reason: Some(warpspec_abi::TrapReason::Capacity),
                        stats: Default::default(),
                    },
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
        assert_eq!(errors.len(), 6, "{json}");
        assert_eq!(errors[3]["cause"]["kind"], "limit");
        assert_eq!(errors[3]["cause"]["at"], "capacity");
        assert_eq!(
            errors[3]["cause"]["detail"],
            warpspec_abi::TrapReason::Capacity.description()
        );
        assert!(errors[4]["cause"].is_null());
        assert_eq!(errors[5]["invariant"], "Inv");
        assert_eq!(errors[5]["cause"]["kind"], "limit");
        assert_eq!(errors[5]["cause"]["at"], "capacity");
        assert_eq!(
            errors[5]["cause"]["detail"],
            warpspec_abi::TrapReason::Capacity.description()
        );
        let stderr = String::from_utf8(run("tlc").stderr).unwrap();
        let lines: Vec<_> = stderr.lines().collect();
        assert_eq!(lines.len(), 6, "{stderr}");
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

    #[test]
    fn an_overflow_path_past_the_trace_limit_is_left_out() {
        const CHILD: &str = "WARPSPEC_TEST_OVERFLOW_TRACE_LIMIT";
        let state = |n: u64| json!({"state":n,"action":null,"vars":{"x":n},"tla":{"x":"0"}});
        if let Ok(limit) = std::env::var(CHILD) {
            let output = Output {
                json: true,
                trace_limit: Some(limit.parse().unwrap()),
                ..Default::default()
            };
            let run = Ok(Completion::Overflow(Overflow {
                cause: OverflowCause::Invariant {
                    name: "Inv".into(),
                    reason: None,
                    stats: Default::default(),
                },
                path: warpspec_trace::Rendered {
                    text: String::new(),
                    json: json!({"trace":[state(1), state(2)]}),
                },
            }));
            let effects = crate::dispatch::CheckEffects::new().unwrap();
            assert_eq!(output.show(run, vec![], &effects), ExitCode::FAILURE);
            return;
        }
        let test = "report::stop::tests::an_overflow_path_past_the_trace_limit_is_left_out";
        let why = "no counterexample trace: trace exceeds --trace-limit";
        for (limit, trace, notes) in [
            ("2", json!([state(1), state(2)]), json!([])),
            ("1", Value::Null, json!([why])),
        ] {
            let out = std::process::Command::new(std::env::current_exe().unwrap())
                .args(["--exact", test, "--nocapture"])
                .env(CHILD, limit)
                .output()
                .unwrap();
            assert!(out.status.success(), "{out:?}");
            let text = String::from_utf8(out.stdout).unwrap();
            let report: Value = text
                .lines()
                .find_map(|line| serde_json::from_str(&line[line.find('{')?..]).ok())
                .unwrap_or_else(|| panic!("{text}"));
            assert_eq!(report["error"]["kind"], "encoding_overflow", "{report}");
            assert_eq!(report["trace"], trace, "{report}");
            assert_eq!(report["notes"], notes, "{report}");
        }
    }
}
