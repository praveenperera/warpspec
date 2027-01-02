//! The JSON report, whose fields `docs/schema/check-v1.json` lists
//!
//! A report starts with no part of an answer. Only [`close_stop`] makes a `"stopped"` one, and it
//! takes a [`StopTranscript`], so whatever a check had found when it stopped cannot reach it
use super::ran::Ran;
use super::render::{Unread, lines};
use super::stop::{OverflowCause, StopCause};
use super::transcript::StopTranscript;
use super::{
<<<<<<< HEAD
    Answerer, Halt, Output, Paused, SearchEvidence, Started, TraceDisplay, answer::AnswerKind,
    totals,
||||||| 3e86a7b80
    Answerer, Halt, Output, SearchEvidence, Started, TraceDisplay, answer::AnswerKind, totals,
=======
    Answerer, EncodingCause, Halt, Output, SearchEvidence, Started, TraceDisplay,
    answer::AnswerKind, totals,
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
};
<<<<<<< HEAD
use crate::dispatch::{DeviceWork, Path};
||||||| 3e86a7b80
use crate::dispatch::{Engine, Path};
=======
use crate::dispatch::Path;
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
use serde_json::{Value, json};
use warpspec_interp::{NumeralSite, PrintPhase};
use warpspec_lir::ir::MisfitKind;

/// What a report says of the check, with all of the run it may carry. Only an answer comes with
/// what its search used
#[derive(Clone, Copy)]
enum Kind<'a> {
    Answer(&'a AnswerKind, &'a SearchEvidence),
    /// A search saved in this checkpoint before it ended
    Paused(&'a Paused),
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
            Self::Answer(kind, _) => kind.as_wire(),
            Self::Paused(_) => "paused",
            Self::Built => "built",
            Self::Rejected => "error",
            Self::Stopped(_) => "stopped",
        }
    }

    fn halt(self) -> Option<Halt<'a>> {
        match self {
            Self::Stopped(halt) => Some(halt),
            Self::Answer(..) | Self::Paused(_) | Self::Built | Self::Rejected => None,
        }
    }

    /// Writes what only some reports carry: the cache entry their code came from, the checkpoint
    /// they saved and what their search used
    fn carry(self, output: &Output, out: &mut Value) {
        match self {
            Self::Answer(_, evidence) => {
                out["cache"] = cache_entry(output);
                evidence.write(out);
            }
            Self::Built => out["cache"] = cache_entry(output),
<<<<<<< HEAD
            Self::Paused(Paused { saved, totals }) => {
                out["checkpoint"] = json!(saved);
                out["stats"] = totals::finished(totals);
            }
||||||| 3e86a7b80
            Self::Paused(saved) => out["checkpoint"] = json!(saved),
=======
            Self::Paused(saved) => checkpoint(out, saved),
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
            Self::Rejected | Self::Stopped(_) => {}
        }
    }
}

impl SearchEvidence {
    fn write(&self, out: &mut Value) {
        let Self {
            handles,
            index,
            liveness,
            checkpoint,
        } = self;
        if let Some(saved) = checkpoint {
            self::checkpoint(out, saved);
        }
        if let Some(index) = index {
            out["runner"] = json!({"index":index});
        }
        if let Some(liveness) = liveness {
            out["runner"]["extra"] = json!({"liveness":liveness});
        }
        if *handles {
            note(out, "Interned values are held as handles");
        }
    }
}

fn checkpoint(out: &mut Value, saved: &CheckpointReport) {
    out["checkpoint"] = json!(saved);
    if let Some(why) = super::cannot_resume(saved) {
        note(out, why);
    }
}

/// A report that will hold an answer
pub(super) fn answered<'a>(
    output: &Output,
    kind: &AnswerKind,
    evidence: &SearchEvidence,
    code: u8,
    prints: impl IntoIterator<Item = &'a Vec<String>>,
) -> Value {
    envelope(output, Kind::Answer(kind, evidence), code, prints)
}

<<<<<<< HEAD
/// A search saved in a checkpoint before it ended
pub(super) fn paused(output: &Output, paused: &Paused, code: u8, startup: &[Vec<String>]) -> Value {
    envelope(output, Kind::Paused(paused), code, startup)
||||||| 3e86a7b80
/// A search saved in the checkpoint `saved` before it ended
pub(super) fn paused(
    output: &Output,
    saved: &CheckpointReport,
    code: u8,
    startup: &[Vec<String>],
) -> Value {
    envelope(output, Kind::Paused(saved), code, startup)
=======
/// A search saved in the checkpoint `saved` before it ended, once the check had printed `prints`
pub(super) fn paused(
    output: &Output,
    saved: &CheckpointReport,
    code: u8,
    prints: &[Vec<String>],
) -> Value {
    envelope(output, Kind::Paused(saved), code, prints)
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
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
        | StopCause::Recovery(_)
        | StopCause::GeneratedModule
        | StopCause::Config { .. }
        | StopCause::RunnerEncoding(_)
        | StopCause::Checks(_)
        | StopCause::Overflow(_)
        | StopCause::FullTable(_) => Kind::Stopped(Halt::Other(message)),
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
        | StopCause::Config { .. }
        // the prints of a full table are the envelope's
        | StopCause::FullTable(_) => {}
        StopCause::Recovery(gap) => out["error"]["recovery"] = json!(gap.as_str()),
        StopCause::InvariantLevel(name) => out["error"]["invariant"] = json!(name),
        StopCause::Tautology { .. } => out["error"]["invariant"] = Value::Null,
        StopCause::RunnerEncoding(cause) => {
            out["error"]["invariant"] = Value::Null;
            out["error"]["cause"] = match cause {
                EncodingCause::Unnamed => Value::Null,
                EncodingCause::Trap(reason) => trap_cause(Some(*reason)),
                EncodingCause::Misfit(misfit) => misfit_cause(misfit.kind, &misfit.at, &misfit.detail),
            };
        }
        StopCause::Checks(checks) => {
            let prints = checks.prints.entries().iter();
            let prints = prints.filter(|entry| entry.phase == PrintPhase::Checks);
            if let Some(post) =
                super::render::json::checks(checks.post, prints.map(|entry| &entry.values))
            {
                out["postcondition"] = post;
            }
        }
        StopCause::Overflow(overflow) => {
            match &overflow.cause {
                OverflowCause::Fork => {
                    out["error"]["invariant"] = Value::Null;
                    out["error"]["cause"] = json!({"kind":"fork"});
                }
                OverflowCause::Invariant {
                    name,
                    trap,
                    stats,
                } => {
                    out["error"]["invariant"] = json!(name);
                    out["error"]["cause"] = trap_cause(trap.as_ref().map(|trap| trap.reason));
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

/// The typed cause of a value that left the compiled encoding, where the runner gave one
fn trap_cause(reason: Option<warpspec_abi::TrapReason>) -> Value {
    reason.map_or(
        Value::Null,
        |trap| json!({"kind":"limit","at":trap.as_wire(),"detail":trap.description()}),
    )
}

/// The typed cause of a value of `at` that `detail` has no room for
fn misfit_cause(kind: MisfitKind, at: &str, detail: &str) -> Value {
    json!({"kind": kind, "at": at, "detail": detail})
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

/// Every field a report must have, with how the check ran and no part of an answer but what
/// `kind` carries. A stopped report also names no probe as its answerer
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
    if let Some(mode) = output.usage_mode {
        out["mode"] = json!(mode);
    }
    if let Some(r) = &output.request {
        out["spec"] = json!(r.spec);
        out["cfg"] = json!(r.cfg);
        out["mode"] = json!(r.mode.name());
        out["notes"] = json!([format!("Requested backend: {}", r.requested)]);
    }
    for setting in &output.settings {
        note(&mut out, setting.to_string());
    }
    if let Some(unspilled) = output.unspilled() {
        note(&mut out, unspilled.to_string());
    }
    kind.carry(output, &mut out);
    if let Some(r) = &output.request {
        if let Some(decline) = output.decline.as_ref().filter(|d| d.went_to_cpu()) {
            note(&mut out, decline.note());
        }
        if let Some(Started { path, at, by }) = &output.path {
            out["timings"]["run_s"] = json!(at.elapsed().as_secs_f64());
            match (by, halt) {
                (Answerer::Tier0Probe, None) => out["speculative"] = json!("tier0"),
                // a stopped report takes no answer, the probe's included
                (Answerer::Tier0Probe, Some(_)) | (Answerer::Check, _) => {}
            }
            if matches!(path, Path::Device(..) | Path::Compiled)
                && let Some(model) = &output.model
            {
                out["model"] = json!(model.summary);
                out["timings"]["generate_s"] = json!(model.generate.as_secs_f64());
                out["timings"]["build_s"] = json!(model.build.as_secs_f64());
            }
            if let Path::Fallback(fallback) = path {
                note(&mut out, fallback.why.as_str());
            }
        }
        match Ran::of(output, None) {
            Some(Ran::Device(run)) => {
                match &run.work {
                    DeviceWork::Ran(search) => {
                        if halt.is_none() && !search.is_null() {
                            out["runner"]["extra"] = search.clone();
                        }
                    }
                    DeviceWork::Built(what) => note(&mut out, what.as_str()),
                }
<<<<<<< HEAD
                if let Some(why) = &run.instead_of_ptx {
                    note(
                        &mut out,
                        format!(
                            "compiled with NVRTC: the direct PTX backend cannot run this model \
                             ({why})"
                        ),
                    );
||||||| 3e86a7b80
                Path::Compiled(Engine::Jit) => "jit",
                Path::Compiled(Engine::Rustc) => "rustc",
                Path::Interpreter => "interp",
                Path::Fallback(fallback) => {
                    note(&mut out, fallback.why.as_str());
                    "interp"
=======
                Path::Compiled => crate::engine::NAME,
                Path::Interpreter => "interp",
                Path::Fallback(fallback) => {
                    note(&mut out, fallback.why.as_str());
                    "interp"
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
                }
                out["backend"] = json!(match run.backend {
                    crate::device::Backend::Metal => "metal",
                    crate::device::Backend::Cuda(_) => "gpu",
                });
                out["device"] = json!(run.name);
            }
            Some(Ran::Cpu { engine, threads }) => {
                out["backend"] = json!("cpu");
                out["cpu_backend"] = json!(engine.option());
                out["threads"] = json!(threads);
                if r.frontier {
                    note(
                        &mut out,
                        "--frontier sizes the buffers of a GPU search, so the CPU search ignored it",
                    );
                }
                if output.dfid.is_some() && r.workers > 1 {
                    note(
                        &mut out,
                        "--threads is ignored for DFID, which uses one worker",
                    );
                }
            }
            // no search ran, which the null backends say, so a note names who answered
            Some(Ran::InitialStates(why)) => {
                let why = format!("The interpreter checked the initial states alone: {why}");
                note(&mut out, why);
            }
            None => {}
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cache::{CodeUse, key::Key};
    use crate::dispatch::Engine;
    use crate::report::{
        Decline, Fallback, FallbackKind, Invocation, SearchMode, stop::StopNotice,
    };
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
                mode: SearchMode::Exhaustive,
                workers: 1,
                frontier: false,
                requested: "CPU (auto)".into(),
                started: Instant::now(),
            }),
            ..Default::default()
        };
        let key = "a".repeat(64);
        output.start(Path::Compiled);
        output.cached(Some(CodeUse {
            key: Key::parse(&key).unwrap(),
            hit: true,
            dir: "/cache/v1/code".into(),
        }));
        let answered = |output: &Output| {
            super::answered(
                output,
                &AnswerKind::Passed,
                &SearchEvidence::default(),
                0,
                [],
            )
        };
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
        let transcript = StopTranscript::new(&[], stop);
        let stopped = close_stop(&output, &transcript);
        assert_eq!(stopped["result"], "stopped");
        assert_eq!(stopped["cpu_backend"], "jit");
        assert!(stopped["cache"].is_null(), "{stopped}");

        output.start(Path::Fallback(Fallback::new(
            FallbackKind::Unsupported,
            "the JIT runner stopped".into(),
        )));
        let answered = answered(&output);
        assert_eq!(answered["cpu_backend"], "interp");
        assert!(answered["cache"].is_null(), "{answered}");
    }

    /// What a compiled search used is written from its own answer, so neither a stop nor an
    /// interpreter that took the check over can show it
    #[test]
    fn only_the_answer_of_the_search_that_used_it_carries_evidence() {
        use warpspec_abi::wire::{CheckpointReport, VisitedIndex};
        use warpspec_interp::Stats;
        let note = json!("Interned values are held as handles");
        let saved = CheckpointReport {
            dir: "/saved".to_owned().try_into().unwrap(),
            saves: Some(2),
            save_s: None,
            depth: Some(4),
            resumable: false,
            mode: None,
            recovered_from: None,
            recovered_depth: None,
            seconds_total: None,
        };
        let evidence = SearchEvidence {
            handles: true,
            index: Some(VisitedIndex::Bitmap),
            liveness: None,
            checkpoint: Some(saved.clone()),
        };
        let mut output = Output::default();
        output.start(Path::Compiled);

        let searched = super::answered(&output, &AnswerKind::Passed, &evidence, 0, []);
        assert_eq!(searched["runner"], json!({"index":{"kind":"bitmap"}}));
        assert_eq!(searched["checkpoint"]["saves"], 2);
        assert_eq!(searched["checkpoint"]["depth"], 4);
        let lost = super::super::cannot_resume(&saved).expect("a checkpoint without its registers");
        assert_eq!(searched["notes"], json!([lost, note]));

        let paused = Paused {
            saved,
            totals: Stats {
                generated: 9,
                distinct: 5,
                depth: 4,
                queue: 2,
                ..Stats::default()
            },
        };
        let paused = super::paused(&output, &paused, 3, &[]);
        assert_eq!(paused["result"], "paused");
        assert_eq!(paused["checkpoint"]["dir"], "/saved");
<<<<<<< HEAD
        let counts = ["generated", "distinct", "depth", "queue"].map(|f| &paused["stats"][f]);
        assert_eq!(counts, [9, 5, 4, 2]);
||||||| 3e86a7b80
=======
        assert_eq!(paused["notes"], json!([lost]));
        let whole = CheckpointReport {
            resumable: true,
            ..saved.clone()
        };
        let paused = super::paused(&output, &whole, 3, &[]);
        assert_eq!(paused["notes"], json!([]));
>>>>>>> ffea835fb2d3d17c601699a0ac7a9bea0aba3e9f
        assert!(paused["runner"].is_null(), "{paused}");

        let none = SearchEvidence::default();
        let taken_over = super::answered(&output, &AnswerKind::Passed, &none, 0, []);
        let stop = StopNotice {
            tag: StopTag::Reason(StopDisposition::Fault),
            message: "damaged",
            hint: None,
            cause: StopCause::Other,
        };
        let stopped = close_stop(&output, &StopTranscript::new(&[], stop));
        for report in [taken_over, stopped] {
            assert!(report["runner"].is_null(), "{report}");
            assert!(report["checkpoint"].is_null(), "{report}");
            assert_eq!(report["notes"], json!([]), "{report}");
        }
    }

    /// The backends name the search that ran. Where the interpreter checked only the initial
    /// states none did, and the report says so rather than leave who answered unsaid
    #[test]
    fn an_initial_check_names_no_search_but_says_who_answered() {
        let mut output = Output {
            json: true,
            request: Some(Invocation {
                spec: "S.tla".into(),
                cfg: "S.cfg".into(),
                mode: SearchMode::Exhaustive,
                workers: 1,
                frontier: false,
                requested: "CPU (jit)".into(),
                started: Instant::now(),
            }),
            ..Default::default()
        };
        output.record_fallback(FallbackKind::Declined(Decline::UnboundedSet));
        output.ran(Path::InitialStates("set too large".into()), Instant::now());
        let report = super::answered(
            &output,
            &AnswerKind::Passed,
            &SearchEvidence::default(),
            0,
            [],
        );
        for field in ["backend", "cpu_backend", "threads", "tier0", "model"] {
            assert!(report[field].is_null(), "{field}: {report}");
        }
        assert_eq!(report["compile"]["reason"], "unbounded_set");
        assert_eq!(
            report["notes"],
            json!([
                "Requested backend: CPU (jit)",
                "The interpreter checked the initial states alone: set too large"
            ])
        );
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
                mode: SearchMode::Exhaustive,
                workers: 1,
                frontier: false,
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
        output.start(Path::Compiled);

        let report = super::answered(
            &output,
            &AnswerKind::Passed,
            &SearchEvidence::default(),
            0,
            [],
        );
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
        output.start(Path::Fallback(Fallback::new(
            FallbackKind::Limit,
            "compilation exceeded the automatic time ceiling".into(),
        )));
        let fallback = super::answered(
            &output,
            &AnswerKind::Passed,
            &SearchEvidence::default(),
            0,
            [],
        );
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
            let answer = answered(
                &output,
                &AnswerKind::Passed,
                &SearchEvidence::default(),
                0,
                [],
            );
            assert_eq!(answer["tier0"]["fallback_trap"], trap.as_wire());
            let stop = StopNotice {
                tag: StopTag::Reason(StopDisposition::Fault),
                message: "finalizer failed",
                hint: None,
                cause: StopCause::Other,
            };
            let stopped = close_stop(&output, &StopTranscript::new(&[], stop));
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
            output.start(Path::Fallback(Fallback::new(kind, "why".into())));
            let tier0 = &super::answered(
                &output,
                &AnswerKind::Passed,
                &SearchEvidence::default(),
                0,
                [],
            )["tier0"];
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
                let transcript = StopTranscript::new(&[], stop);
                let stopped = close_stop(&output, &transcript);
                assert_eq!(stopped["result"], "stopped");
                assert!(stopped["tier0"]["fallback_kind"].is_null(), "{stopped}");
                assert!(stopped["tier0"]["fallback_trap"].is_null(), "{stopped}");
            }
        }
    }
}
