//! Stops start with an empty report, never a partially published answer.
//!
//! A [`StopCause`] holds the evidence its reason allows and no other, so a stop has nowhere to put
//! a verdict, totals or an answer's trace
use super::render::{Unread, text::heading};
use super::transcript::StopTranscript;
<<<<<<< HEAD
use super::{Declined, Hint, Output, Stage, TraceDisplay, Unanswered};
use crate::dispatch::{DeviceWork, Path};
use crate::runner::rustc::NoCargo;
||||||| 3e86a7b80
use super::{Declined, Output, Stage, TraceDisplay, Unanswered};
use crate::runner::rustc::NoCargo;
=======
use super::{Declined, EncodingCause, Output, Stage, TraceDisplay, Unanswered};
use crate::trap::LocatedTrap;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use std::process::ExitCode;
use warpspec_abi::{
    stop::StopKind,
    wire::{StopDisposition, StopTag},
};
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
    /// TLC's recovery of the counterexample may show something else
    Recovery(warpspec_interp::RecoveryGap),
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
    /// A compiled runner stopped on an encoding limit or encoding-class trap
    RunnerEncoding(&'a EncodingCause),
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
    pub(crate) fn built(mut self) -> ExitCode {
        self.end_progress();
        self.warn_of_cache();
        if self.json {
            println!("{}", super::draft::built(&self));
        } else if let Some(what) = self.built_on_device() {
            println!("Compiled the model; no search ran (--build-only).\nnote: {what}");
        } else {
            let kept = match &self.cache {
                Some(_) => "",
                None => " and nothing was cached",
            };
            heading(&self, None);
            println!("Compiled the model; no search ran{kept} (--build-only).");
        }
        ExitCode::SUCCESS
    }

    /// What a build compiled for a GPU, where it did
    fn built_on_device(&self) -> Option<&str> {
        match &self.path.as_ref()?.path {
            Path::Device(run) => match &run.work {
                DeviceWork::Built(what) => Some(what),
                DeviceWork::Ran(_) => None,
            },
            Path::Compiled(_) | Path::Interpreter | Path::Fallback(_) | Path::InitialStates(_) => {
                None
            }
        }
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

<<<<<<< HEAD
/// A rustc runner that cannot be compiled for want of cargo
pub(super) fn no_cargo(output: &Output, startup: &[Vec<String>]) -> ExitCode {
    let tag = StopTag::Kind(StopKind::Build);
    let (message, hint) = (NoCargo.to_string(), Hint::InstallCargo.to_string());
    publish(
        output,
        tag,
        &message,
        Some(&hint),
        startup,
        StopCause::Other,
    )
}

||||||| 3e86a7b80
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

=======
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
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
    let hint = output.hint();
    publish(output, tag, &message, hint.as_deref(), startup, cause)
}

pub(super) fn runner_encoding(
    output: &Output,
    startup: &[Vec<String>],
    message: &str,
    cause: &EncodingCause,
) -> ExitCode {
    let tag = StopTag::Kind(StopKind::EncodingOverflow);
    publish(
        output,
        tag,
        message,
        None,
        startup,
        StopCause::RunnerEncoding(cause),
    )
}

pub(super) fn show(output: &Output, stop: &Stop, startup: &[Vec<String>]) -> ExitCode {
    shown(output, stop, startup, &[])
}

/// The stop of a check whose search stands, but whose `checks` after it gave no answer for `why`
pub(super) fn checks(
    output: &Output,
    why: String,
    hint: Option<Hint>,
    checks: FinalChecks<'_>,
    startup: &[Vec<String>],
) -> ExitCode {
    let (tag, other) = unsupported(output);
    let hint = hint.map(|hint| hint.to_string()).or(other);
    let stop = Stop::Unsupported(why);
    let message = stop.message();
    let cause = StopCause::Checks(checks);
    publish(output, tag, &message, hint.as_deref(), startup, cause)
}

/// How a refusal is tagged and hinted at, by how far the check got and whether the GPU it was
/// asked to run on refused it
fn unsupported(output: &Output) -> (StopTag, Option<String>) {
    match output.stage {
        // no engine was asked yet, so the refusal is of the spec, as a compiler's is
        Stage::Startup => (StopTag::Declined, output.hint()),
        Stage::Options | Stage::Search => {
            match output.decline.as_ref().filter(|d| d.is_refused()) {
                Some(decline) => (decline.stop_tag(), decline.hint().map(Into::into)),
                None => (StopTag::Reason(StopDisposition::Unsupported), output.hint()),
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
    let mut hint = output.hint();
    let (tag, cause) = match stop {
        Stop::Startup {
            stop,
            prints,
            warned,
        } => return shown(output, stop, prints, warned),
        Stop::Fault(_) => (StopTag::Reason(StopDisposition::Fault), StopCause::Other),
        Stop::Output(_) => (StopTag::Kind(StopKind::Usage), StopCause::Other),
        Stop::InvariantLevel { name, .. } => {
            hint = Some(Hint::TemporalProperty.to_string());
            (
                StopTag::Kind(StopKind::InvariantLevel),
                StopCause::InvariantLevel(name),
            )
        }
        Stop::Tautology => (
            StopTag::Kind(StopKind::Tautology),
            StopCause::Tautology { warned },
        ),
        Stop::Unsupported(_) | Stop::NoBehavior => {
            let (tag, why) = unsupported(output);
            hint = why;
            (tag, StopCause::Other)
        }
<<<<<<< HEAD
        Stop::UncountedPossible(by) => {
            hint = Some(Hint::UncountedPossible(*by).to_string());
            (unsupported(output).0, StopCause::Other)
||||||| 3e86a7b80
=======
        Stop::Recovery { gap, .. } => {
            let (tag, why) = unsupported(output);
            hint = why;
            (tag, StopCause::Recovery(*gap))
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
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
        Stop::TableFull(printed) => (
            StopTag::Kind(StopKind::Capacity),
            StopCause::FullTable(printed),
        ),
        Stop::Memory(_) | Stop::Limit(_) => (StopTag::Kind(StopKind::Capacity), StopCause::Other),
    };
    publish(output, tag, &message, hint.as_deref(), startup, cause)
}

pub(crate) struct Overflow {
    pub(super) cause: OverflowCause,
    pub(super) path: warpspec_trace::Rendered,
}

pub(super) enum OverflowCause {
    Invariant {
        name: String,
        trap: Option<LocatedTrap>,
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
    trap: Option<LocatedTrap>,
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
            trap,
            stats: Box::new(stats),
        },
        path: rendered,
    }))
}

/// Says that the invariant `name` left the compiled encoding at `trap`, where the run gave one
pub(crate) fn invariant_overflow(name: &str, trap: Option<&LocatedTrap>) -> String {
    match trap {
        Some(trap) => format!("Encoding overflow evaluating invariant {name} ({trap})"),
        None => format!("Encoding overflow evaluating invariant {name}"),
    }
}

impl Overflow {
    pub(super) fn publish(&self, output: &Output, startup: &[Vec<String>]) -> ExitCode {
        let message = match &self.cause {
            OverflowCause::Fork => "Successor multiplicity exceeds the compiled encoding".into(),
            OverflowCause::Invariant { name, trap, .. } => invariant_overflow(name, trap.as_ref()),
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
                Ok(Completion::RunnerEncoding {
                    message: "a value left the JIT runner's encoding (capacity)".into(),
                    cause: EncodingCause::Trap(warpspec_abi::TrapReason::Capacity),
                }),
                Ok(Completion::RunnerEncoding {
                    message: "a value left the JIT runner's encoding".into(),
                    cause: EncodingCause::Unnamed,
                }),
                Ok(Completion::RunnerEncoding {
                    message: "a value left the JIT runner's encoding: a sequence in q".into(),
                    cause: EncodingCause::Misfit(warpspec_lir::ir::Misfit {
                        kind: warpspec_lir::ir::MisfitKind::SeqLen,
                        at: "q".into(),
                        detail: "at most 92 elements".into(),
                        stored: Some(0),
                    }),
                }),
                Ok(Completion::Overflow(Overflow {
                    cause: OverflowCause::Invariant {
                        name: "Inv".into(),
                        trap: Some(LocatedTrap::of(
                            &[],
                            warpspec_abi::TrapReason::Capacity,
                            None,
                        )),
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
<<<<<<< HEAD
        assert_eq!(errors.len(), 5, "{json}");
||||||| 3e86a7b80
        assert_eq!(errors.len(), 6, "{json}");
        assert_eq!(errors[3]["cause"]["kind"], "limit");
        assert_eq!(errors[3]["cause"]["at"], "capacity");
=======
        assert_eq!(errors.len(), 6, "{json}");
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        assert_eq!(errors[2]["cause"]["kind"], "limit");
        assert_eq!(errors[2]["cause"]["at"], "capacity");
        assert_eq!(
            errors[2]["cause"]["detail"],
            warpspec_abi::TrapReason::Capacity.description()
        );
        assert!(errors[3]["cause"].is_null());
<<<<<<< HEAD
        assert_eq!(errors[4]["invariant"], "Inv");
        assert_eq!(errors[4]["cause"]["kind"], "limit");
        assert_eq!(errors[4]["cause"]["at"], "capacity");
||||||| 3e86a7b80
        assert!(errors[4]["cause"].is_null());
        assert_eq!(errors[5]["invariant"], "Inv");
        assert_eq!(errors[5]["cause"]["kind"], "limit");
        assert_eq!(errors[5]["cause"]["at"], "capacity");
=======
        assert_eq!(
            errors[4]["cause"],
            json!({"kind":"seq_len","at":"q","detail":"at most 92 elements"})
        );
        assert_eq!(errors[5]["invariant"], "Inv");
        assert_eq!(errors[5]["cause"]["kind"], "limit");
        assert_eq!(errors[5]["cause"]["at"], "capacity");
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        assert_eq!(
            errors[4]["cause"]["detail"],
            warpspec_abi::TrapReason::Capacity.description()
        );
        let stderr = String::from_utf8(run("tlc").stderr).unwrap();
        let lines: Vec<_> = stderr.lines().collect();
        assert_eq!(lines.len(), 5, "{stderr}");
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
                    trap: None,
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
