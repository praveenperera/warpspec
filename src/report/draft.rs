//! The JSON report, whose fields `docs/schema/check-v1.json` lists
//!
//! A report starts with no part of an answer. Only [`close_stop`] makes a `"stopped"` one, and it
//! takes a [`StopTranscript`], so whatever a check had found when it stopped cannot reach it
use super::render::{Unread, lines};
use super::stop::{OverflowCause, StopCause, StopExtras};
use super::transcript::StopTranscript;
use super::{Answerer, Halt, Output, Started, TraceDisplay, answer::AnswerKind, totals};
use crate::dispatch::{Engine, Path};
use serde_json::{Value, json};
use warpspec_gen::pipeline::types::EncodingLimit;
use warpspec_interp::{NumeralSite, PrintPhase};

/// What a report says of the check, which alone decides what of the run it may carry
#[derive(Clone, Copy)]
enum Kind<'a> {
    Answer(&'a AnswerKind),
    /// A search saved in a checkpoint before it ended
    Paused,
    /// A model compiled with no search run
    Built,
    /// A spec or cfg TLC rejects before any search
    Rejected,
    /// No answer, for this reason
    Stopped(Halt<'a>),
}

impl<'a> Kind<'a> {
    fn as_wire(self) -> &'static str {
        match self {
            Self::Answer(kind) => kind.as_wire(),
            Self::Paused => "paused",
            Self::Built => "built",
            Self::Rejected => "error",
            Self::Stopped(_) => "stopped",
        }
    }

    fn halt(self) -> Option<Halt<'a>> {
        match self {
            Self::Stopped(halt) => Some(halt),
            Self::Answer(_) | Self::Paused | Self::Built | Self::Rejected => None,
        }
    }

    /// Whether the report names the cache entry its code came from
    fn names_cache(self) -> bool {
        match self {
            Self::Answer(_) | Self::Built => true,
            Self::Paused | Self::Rejected | Self::Stopped(_) => false,
        }
    }
}

/// A report that will hold an answer
pub(super) fn answered<'a>(
    output: &Output,
    kind: &AnswerKind,
    code: u8,
    prints: impl IntoIterator<Item = &'a Vec<String>>,
) -> Value {
    envelope(output, Kind::Answer(kind), code, prints)
}

/// A search saved in a checkpoint before it ended
pub(super) fn paused(output: &Output, code: u8, startup: &[Vec<String>]) -> Value {
    envelope(output, Kind::Paused, code, startup)
}

/// A model compiled into the cache with no search run
pub(super) fn built(output: &Output) -> Value {
    envelope(output, Kind::Built, 0, [])
}

/// What TLC could not read of the spec or cfg, which it reports as the spec's error
pub(super) fn unread(
    output: &Output,
    code: u8,
    startup: &[Vec<String>],
    what: Unread<'_>,
    message: &str,
) -> Value {
    let mut out = envelope(output, Kind::Rejected, code, startup);
    out["error"] = json!({"kind":"spec_evaluation","invariant":null,"message":message,"hint":null});
    if let Unread::Numeral { site, numeral } = what {
        out["error"]["kind"] = json!("number_too_big");
        out["error"]["numeral"] = json!(numeral);
        out["error"]["site"] = json!(match site {
            NumeralSite::Spec => "spec",
            NumeralSite::Cfg => "cfg",
        });
    }
    out
}

/// The report of a check that stopped, with only what `transcript` allows it
pub(super) fn close_stop(output: &Output, transcript: &StopTranscript<'_>) -> Value {
    let stop = &transcript.stop;
    let (kind, message) = (stop.tag.kind(), stop.message);
    let result = match &stop.cause {
        StopCause::InvariantLevel(_) | StopCause::Tautology { .. } => Kind::Rejected,
        StopCause::NoEngine => Kind::Stopped(Halt::Unsupported(message)),
        StopCause::Other
        | StopCause::GeneratedModule
        | StopCause::Config { .. }
        | StopCause::Encoding { .. }
        | StopCause::RunnerEncoding(_) => Kind::Stopped(Halt::Other(message)),
    };
    let mut out = envelope(output, result, kind.exit_code(), transcript.prints());
    out["error"] = json!({"kind":kind.as_wire(),"message":message,"hint":stop.hint});
    if let Some(reason) = stop.tag.reason() {
        out["error"]["reason"] = json!(reason);
    }
    match &stop.cause {
        StopCause::Other
        | StopCause::NoEngine
        | StopCause::GeneratedModule
        | StopCause::Config { .. } => {}
        StopCause::InvariantLevel(name) => out["error"]["invariant"] = json!(name),
        StopCause::Tautology { .. } => out["error"]["invariant"] = Value::Null,
        StopCause::Encoding { name, limit } => {
            let kind = match limit {
                EncodingLimit::Integer { .. } => "int",
                EncodingLimit::Sequence { .. } => "seq_len",
                EncodingLimit::Set { .. } => "set_cap",
            };
            out["error"]["invariant"] = Value::Null;
            out["error"]["cause"] = json!({"kind":kind,"at":name,"detail":limit.to_string()});
        }
        StopCause::RunnerEncoding(reason) => {
            out["error"]["invariant"] = Value::Null;
            out["error"]["cause"] = match reason {
                Some(trap) => json!({
                    "kind": "limit",
                    "at": trap.as_wire(),
                    "detail": trap.description(),
                }),
                None => Value::Null,
            };
        }
    }
    match &transcript.allowed {
        // the prints of a full table are the envelope's
        StopExtras::None | StopExtras::FullTable { .. } => {}
        StopExtras::Checks(checks) => {
            let prints = checks.prints.entries().iter();
            let prints = prints.filter(|entry| entry.phase == PrintPhase::Checks);
            if let Some(post) =
                super::render::json::checks(checks.post, prints.map(|entry| &entry.values))
            {
                out["postcondition"] = post;
            }
        }
        StopExtras::Overflow(overflow) => {
            match &overflow.cause {
                OverflowCause::Fork => {
                    out["error"]["invariant"] = Value::Null;
                    out["error"]["cause"] = json!({"kind":"fork"});
                }
                OverflowCause::Invariant {
                    name,
                    reason,
                    stats,
                } => {
                    out["error"]["invariant"] = json!(name);
                    out["error"]["cause"] = match reason {
                        Some(trap) => json!({
                            "kind": "limit",
                            "at": trap.as_wire(),
                            "detail": trap.description(),
                        }),
                        None => Value::Null,
                    };
                    out["compiled_bfs"] = totals::at_stop(stats);
                }
            }
            let display = overflow.display(output);
            if display == TraceDisplay::Shown {
                out["trace"] = overflow.path.json["trace"].clone();
            }
            omitted(&mut out, display);
        }
    }
    out
}

/// Notes a trace the report leaves out for its length
pub(super) fn omitted(out: &mut Value, display: TraceDisplay) {
    if let Some(why) = display.omitted() {
        note(out, format!("no counterexample trace: {why}"));
    }
}

pub(super) fn note(out: &mut Value, note: impl Into<Value>) {
    if let Some(notes) = out["notes"].as_array_mut() {
        notes.push(note.into());
    }
}

/// The cache entry the check's code came from
fn cache_entry(output: &Output) -> Value {
    output.cache.as_ref().map_or(Value::Null, |c| {
        // the pipeline compiles the model on every check, so only its code is ever cached
        json!({"key":c.key.to_string(),"inputs_hit":false,"hit":c.hit,"dir":c.dir})
    })
}

/// Every field a report must have, with how the check ran and no part of an answer. A stopped
/// report also names no cache entry, checkpoint, visited table or liveness pass, and no probe
/// as its answerer
fn envelope<'a>(
    output: &Output,
    kind: Kind<'_>,
    code: u8,
    prints: impl IntoIterator<Item = &'a Vec<String>>,
) -> Value {
    let mut out = json!({
        "tool":"warpspec","version":env!("CARGO_PKG_VERSION"),"schema_version":1,
        "result":kind.as_wire(),"exit_code":code,"mode":"exhaustive","spec":null,"cfg":null,
        "backend":null,"cpu_backend":null,"threads":null,"device":null,
        "stats":null,"stopped_bfs":null,"compiled_bfs":null,"simulation":null,"violation":null,"trace":null,"lasso_trace":null,
        "error":null,"notes":[],"prints":lines(prints),"gpu_ineligible":output.decline,"model":null,
        "cache":null,"checkpoint":null,"runner_log":[],"runner":null,"auto_widen":null,
        "timings":{"generate_s":0,"build_s":0,"run_s":0,"search_s":0,
        "total_s":output.request.as_ref().map_or(0.,|r|r.started.elapsed().as_secs_f64())}
    });
    out["compile"] = output.compile_summary();
    let halt = kind.halt();
    if let Some(tier0) = output.tier0(halt) {
        out["tier0"] = tier0;
    }
    if kind.names_cache() {
        out["cache"] = cache_entry(output);
    }
    if halt.is_none() {
        out["checkpoint"] = json!(output.checkpoint);
        if let Some(index) = output.index {
            out["runner"] = json!({"index":index});
        }
        if let Some(liveness) = &output.liveness {
            out["runner"]["extra"] = json!({"liveness":liveness});
        }
    }
    if let Some(mode) = output.usage_mode {
        out["mode"] = json!(mode);
    }
    if let Some(r) = &output.request {
        out["spec"] = json!(r.spec);
        out["cfg"] = json!(r.cfg);
        out["mode"] = json!(r.mode);
        out["notes"] = json!([format!("Requested backend: {}", r.requested)]);
        if output.handles {
            note(&mut out, "Interned values are held as handles");
        }
        if let Some(decline) = output.decline.as_ref().filter(|d| d.is_fallback()) {
            note(&mut out, decline.note());
        }
        if let Some(Started { path, at, by }) = &output.path {
            out["timings"]["run_s"] = json!(at.elapsed().as_secs_f64());
            match (by, halt) {
                (Answerer::Tier0Probe, None) => out["speculative"] = json!("tier0"),
                // a stopped report takes no answer, the probe's included
                (Answerer::Tier0Probe, Some(_)) | (Answerer::Check, _) => {}
            }
            if matches!(path, Path::Device(..) | Path::Compiled(_))
                && let Some(model) = &output.model
            {
                out["model"] = json!(model.summary);
                out["timings"]["generate_s"] = json!(model.generate.as_secs_f64());
                out["timings"]["build_s"] = json!(model.build.as_secs_f64());
            }
            let cpu = match path {
                Path::Device(backend, name) => {
                    out["backend"] = json!(match backend {
                        crate::device::Backend::Metal => "metal",
                        crate::device::Backend::Cuda(_) => "gpu",
                    });
                    out["device"] = json!(name);
                    return out;
                }
                Path::Compiled(Engine::Jit) => "jit",
                Path::Compiled(Engine::Rustc) => "rustc",
                Path::Interpreter => "interp",
                Path::Fallback(fallback) => {
                    note(&mut out, fallback.why.as_str());
                    "interp"
                }
            };
            out["backend"] = json!("cpu");
            out["cpu_backend"] = json!(cpu);
            if output.dfid.is_some() {
                out["threads"] = json!(1);
                if r.workers > 1 {
                    note(
                        &mut out,
                        "--threads is ignored for DFID, which uses one worker",
                    );
                }
            } else {
                out["threads"] = json!(r.workers);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cache::{CodeUse, key::Key};
    use crate::report::{Fallback, FallbackKind, Invocation, stop::StopNotice};
    use std::time::Instant;
    use warpspec_abi::wire::{StopDisposition, StopTag};

    /// Every interpreter fallback starts a new path, which drops the entry the JIT recorded,
    /// and a stopped report names no entry even while the compiled path holds one
    #[test]
    fn only_the_answering_path_names_its_cache_entry() {
        let mut output = Output {
            json: true,
            request: Some(Invocation {
                spec: "S.tla".into(),
                cfg: "S.cfg".into(),
                mode: "exhaustive",
                workers: 1,
                requested: "CPU (auto)".into(),
                started: Instant::now(),
            }),
            ..Default::default()
        };
        let key = "a".repeat(64);
        output.start(Path::Compiled(Engine::Jit));
        output.cached(Some(CodeUse {
            key: Key::parse(&key).unwrap(),
            hit: true,
            dir: "/cache/v1/code".into(),
        }));
        let answered = |output: &Output| super::answered(output, &AnswerKind::Passed, 0, []);
        assert_eq!(
            answered(&output)["cache"],
            json!({"key":key,"inputs_hit":false,"hit":true,"dir":"/cache/v1/code"})
        );
        let stop = StopNotice {
            tag: StopTag::Reason(StopDisposition::Fault),
            message: "damaged",
            hint: None,
            cause: StopCause::Other,
        };
        let transcript = StopTranscript::new(&[], StopExtras::None, stop);
        let stopped = close_stop(&output, &transcript);
        assert_eq!(stopped["result"], "stopped");
        assert_eq!(stopped["cpu_backend"], "jit");
        assert!(stopped["cache"].is_null(), "{stopped}");

        output.start(Path::Fallback(Fallback {
            kind: FallbackKind::Unsupported,
            why: "the JIT runner stopped".into(),
        }));
        let answered = answered(&output);
        assert_eq!(answered["cpu_backend"], "interp");
        assert!(answered["cache"].is_null(), "{answered}");
    }

    #[test]
    fn compile_deadline_records_typed_tier0_field_and_gpu_fallback_decline() {
        use crate::dispatch::eligibility;
        use crate::report::{CompileDeadline, Outrun};

        let mut output = Output {
            json: true,
            request: Some(Invocation {
                spec: "S.tla".into(),
                cfg: "S.cfg".into(),
                mode: "exhaustive",
                workers: 1,
                requested: "auto".into(),
                started: Instant::now(),
            }),
            ..Default::default()
        };
        output.outrun(
            Outrun::Promoted("tier-0 limit reached".into()),
            Instant::now(),
        );
        output.compile_deadline(CompileDeadline::Retry);
        output.decline = Some(eligibility::compile_deadline(eligibility::Platform::Metal));
        output.start(Path::Compiled(Engine::Jit));

        let report = super::answered(&output, &AnswerKind::Passed, 0, []);
        assert_eq!(report["tier0"]["outcome"], "promoted", "{report}");
        assert_eq!(report["tier0"]["compile_deadline"], "retry", "{report}");
        assert_eq!(report["gpu_ineligible"]["backend"], "metal", "{report}");
        assert_eq!(
            report["gpu_ineligible"]["outcome"], "cpu_fallback",
            "{report}"
        );
        assert_eq!(
            report["gpu_ineligible"]["blockers"][0]["kind"], "mode",
            "{report}"
        );
        assert_eq!(
            report["gpu_ineligible"]["blockers"][0]["subject"],
            json!({"kind": "env", "name": "WARPSPEC_COMPILE_MAX_MS"}),
            "{report}"
        );

        output.compile_deadline(CompileDeadline::Fallback);
        output.start(Path::Fallback(Fallback {
            kind: FallbackKind::Limit,
            why: "compilation exceeded the automatic time ceiling".into(),
        }));
        let fallback = super::answered(&output, &AnswerKind::Passed, 0, []);
        assert_eq!(fallback["tier0"]["outcome"], "fallback", "{fallback}");
        assert_eq!(
            fallback["tier0"]["compile_deadline"], "fallback",
            "{fallback}"
        );
        assert_eq!(fallback["tier0"]["fallback_kind"], "limit", "{fallback}");
        assert!(report["tier0"]["fallback_kind"].is_null(), "{report}");
    }

    #[test]
    fn a_stop_after_speculation_keeps_the_trap_but_no_answer() {
        use warpspec_abi::{TrapReason, wire::claim::TrapStage};
        for trap in TrapReason::ALL {
            let mut output = Output::default();
            output.adopt_at(
                Path::Fallback(Fallback::new(
                    FallbackKind::Trapped(trap, Some(TrapStage::Property)),
                    "refused operation".into(),
                )),
                Instant::now(),
            );
            let answer = answered(&output, &AnswerKind::Passed, 0, []);
            assert_eq!(answer["tier0"]["fallback_trap"], trap.as_wire());
            let stop = StopNotice {
                tag: StopTag::Reason(StopDisposition::Fault),
                message: "finalizer failed",
                hint: None,
                cause: StopCause::Other,
            };
            let stopped = close_stop(&output, &StopTranscript::new(&[], StopExtras::None, stop));
            assert_eq!(stopped["result"], "stopped");
            assert_eq!(
                stopped["compile"],
                json!({
                    "outcome":"trapped", "reason":trap.as_wire(), "stage":"property", "state":null
                })
            );
            for field in [
                "stats",
                "violation",
                "violations",
                "trace",
                "lasso_trace",
                "simulation",
                "checkpoint",
                "speculative",
                "verdict",
            ] {
                assert!(stopped[field].is_null(), "{field}: {stopped}");
            }
            assert_eq!(stopped["prints"], json!([]));
            assert_ne!(stopped["tier0"]["outcome"], "checked");
            assert!(stopped["tier0"]["fallback_trap"].is_null());
        }
    }

    /// The class of a takeover is part of the interpreter's answer, so a check that stops after
    /// one names none, whichever class it was
    #[test]
    fn only_an_answered_takeover_names_its_class() {
        use warpspec_abi::TrapReason;
        for (kind, wire, trap) in [
            (
                FallbackKind::Declined(crate::report::Decline::Runner),
                "declined",
                None,
            ),
            (FallbackKind::Unsupported, "unsupported", None),
            (FallbackKind::Unsettled, "unsettled", None),
            (FallbackKind::Encoding(None), "encoding", None),
            (
                FallbackKind::Trapped(TrapReason::Capacity, None),
                "encoding",
                Some("capacity"),
            ),
            (FallbackKind::Limit, "limit", None),
        ] {
            let mut output = Output {
                json: true,
                ..Default::default()
            };
            output.start(Path::Fallback(Fallback {
                kind,
                why: "why".into(),
            }));
            let tier0 = &super::answered(&output, &AnswerKind::Passed, 0, [])["tier0"];
            assert_eq!(tier0["outcome"], "fallback", "{tier0}");
            assert_eq!(tier0["reason"], "why", "{tier0}");
            assert_eq!(tier0["fallback_kind"], wire, "{tier0}");
            assert_eq!(tier0.get("fallback_trap"), trap.map(Value::from).as_ref());

            for cause in [StopCause::NoEngine, StopCause::Other] {
                let stop = StopNotice {
                    tag: StopTag::Reason(StopDisposition::Unsupported),
                    message: "stopped",
                    hint: None,
                    cause,
                };
                let transcript = StopTranscript::new(&[], StopExtras::None, stop);
                let stopped = close_stop(&output, &transcript);
                assert_eq!(stopped["result"], "stopped");
                assert!(stopped["tier0"]["fallback_kind"].is_null(), "{stopped}");
                assert!(stopped["tier0"]["fallback_trap"].is_null(), "{stopped}");
            }
        }
    }
}
