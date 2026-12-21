//! Stops start with an empty report, never a partially published answer
use super::Output;
use serde_json::{Value, json};
use std::process::ExitCode;
use warpspec_abi::{stop::StopKind, wire::StopDisposition};
use warpspec_gen::pipeline::types::EncodingLimit;
use warpspec_interp::Stop;

pub(crate) fn usage(message: &str) {
    let _ = publish(
        &Output {
            json: true,
            ..Default::default()
        },
        StopKind::Usage,
        None,
        message,
        None,
        &[],
        Evidence::None,
    );
}

/// A check stopped before it began because its warpspec could not be pinned
pub(super) fn pin(output: &Output, e: &crate::install::PinError) -> ExitCode {
    publish(
        output,
        StopKind::Usage,
        None,
        &e.message(),
        e.hint(),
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
        StopKind::Runner,
        Some(StopDisposition::Fault),
        &error.to_string(),
        None,
        startup,
        Evidence::None,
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
    let (mut kind, mut reason, prints) = match stop {
        Stop::Startup {
            stop,
            prints,
            warned,
        } => return shown(output, *stop, prints, &warned, post),
        Stop::UnsupportedAfterStartup { startup, .. } => (
            StopKind::Runner,
            Some(StopDisposition::Unsupported),
            startup,
        ),
        Stop::Fault(_) => (StopKind::Runner, Some(StopDisposition::Fault), startup),
        Stop::FaultAfterStartup { startup, .. } => {
            (StopKind::Runner, Some(StopDisposition::Fault), startup)
        }
        Stop::Unsupported(_) => (
            StopKind::Runner,
            Some(StopDisposition::Unsupported),
            startup,
        ),
        Stop::MaybeEval(_) => (StopKind::Runner, Some(StopDisposition::Unsettled), startup),
        Stop::Spec(_) => (StopKind::Spec, None, startup),
        Stop::NumberTooBig { site, numeral } => {
            return super::answer::number_too_big(output, site, &numeral, &message, &startup);
        }
        Stop::ConstantCheck { .. } => {
            if let Some(tlc) = &output.tlc {
                return tlc.configuration(2230, &message, &startup, warned);
            }
            (StopKind::Config, None, startup)
        }
        Stop::MissingNext => {
            if let Some(tlc) = &output.tlc {
                return tlc.configuration(2232, &message, &startup, warned);
            }
            (StopKind::Config, None, startup)
        }
        Stop::ConfigFile(kind, _) => {
            if let Some(tlc) = &output.tlc {
                return tlc.config_error(kind, &message);
            }
            (StopKind::Config, None, startup)
        }
        Stop::Config(_) => {
            if let Some(tlc) = &output.tlc {
                return tlc.configuration(5002, &message, &startup, warned);
            }
            (StopKind::Config, None, startup)
        }
        Stop::TableFull(p) => (StopKind::Capacity, None, p.prints),
        Stop::Memory(_) | Stop::Limit(_) => (StopKind::Capacity, None, startup),
    };
    let mut hint = None;
    if reason == Some(StopDisposition::Unsupported)
        && let Some(decline) = output.decline.as_ref().filter(|d| d.is_refused())
    {
        kind = decline.stop_kind();
        if kind != StopKind::Runner {
            reason = None;
        }
        hint = decline.hint();
    }
    publish(
        output,
        kind,
        reason,
        &message,
        hint,
        &prints,
        post.map_or(Evidence::None, Evidence::Post),
    )
}

pub(super) fn runner_fault(output: &Output, startup: &[Vec<String>], message: &str) -> ExitCode {
    publish(
        output,
        StopKind::Runner,
        Some(StopDisposition::Fault),
        message,
        None,
        startup,
        Evidence::None,
    )
}

fn publish(
    output: &Output,
    kind: StopKind,
    reason: Option<StopDisposition>,
    message: &str,
    hint: Option<&str>,
    prints: &[Vec<String>],
    evidence: Evidence,
) -> ExitCode {
    if let Some(tlc) = &output.tlc {
        return tlc.stop(kind, message, prints);
    }
    if output.json {
        let mut out = output.envelope("stopped", kind.exit_code(), prints);
        out["error"] = json!({"kind":kind.as_wire(),"message":message,"hint":hint});
        if let Some(reason) = reason {
            out["error"]["reason"] = json!(reason);
        }
        match evidence {
            Evidence::None => {}
            Evidence::Post(post) => out["postcondition"] = post,
            Evidence::Overflow(overflow) => overflow.write(output, &mut out),
            Evidence::Encoding { name, limit } => {
                let kind = match limit {
                    EncodingLimit::Integer { .. } => "int",
                    EncodingLimit::Sequence { .. } => "seq_len",
                    EncodingLimit::Set { .. } => "set_cap",
                };
                out["error"]["kind"] = json!("encoding_overflow");
                out["error"]["invariant"] = Value::Null;
                out["error"]["cause"] = json!({"kind":kind,"at":name,"detail":limit.to_string()});
            }
        }
        println!("{out}");
    } else {
        output.emit_fallback_note();
        for p in prints {
            println!("{}", warpspec_interp::print_text(p));
        }
        eprintln!(
            "{}: {message}",
            reason.map_or(kind.as_wire(), StopDisposition::as_wire)
        );
        if let Some(hint) = hint {
            eprintln!("hint: {hint}");
        }
    }
    ExitCode::from(kind.exit_code())
}

enum Evidence {
    None,
    Post(Value),
    Overflow(Overflow),
    Encoding { name: String, limit: EncodingLimit },
}

pub(super) fn encoding(
    output: &Output,
    startup: &[Vec<String>],
    name: String,
    limit: EncodingLimit,
) -> ExitCode {
    publish(
        output,
        StopKind::Generation,
        None,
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
    layout: &warpspec_trace::Layout,
    which: &warpspec_abi::wire::claim::Check,
    path: OverflowPath<'_>,
    mut stats: warpspec_interp::Stats,
) -> Result<super::Completion, Stop> {
    use warpspec_trace::{End, Failure, InvKind, Path, render};
    let undecodable = |e: String| Stop::Fault(format!("decode the overflow trace: {e}"));
    let (end, values) = match path.pruned {
        Some((end, state)) => {
            let values = layout
                .try_decode(&state)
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
    let rendered = render(layout, &path, &failure, values.as_deref()).map_err(Stop::Fault)?;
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
            return ExitCode::from(StopKind::Runner.exit_code());
        }
        publish(
            output,
            StopKind::Runner,
            None,
            &message,
            None,
            &startup,
            Evidence::Overflow(self),
        )
    }

    fn write(self, output: &Output, out: &mut Value) {
        let s = self.stats;
        out["error"]["kind"] = json!("encoding_overflow");
        out["error"]["invariant"] = json!(self.name);
        out["error"]["cause"] = Value::Null;
        out["compiled_bfs"] = json!({"generated":s.generated,"distinct":s.distinct,"queue":s.queue,
            "depth":s.depth,"init":null});
        if let Some(init) = s.init {
            out["compiled_bfs"]["init"] = json!(init.distinct);
            out["compiled_bfs"]["init_generated"] = json!(init.generated);
        }
        if !output.no_trace {
            out["trace"] = self.path.json["trace"].clone();
        }
    }
}
