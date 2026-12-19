//! Stops start with an empty report, never a partially published answer
use super::Output;
use serde_json::{Value, json};
use std::process::ExitCode;
use warpspec_abi::stop::StopKind;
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
        &[],
        Evidence::None,
    );
}

pub(super) fn show(
    output: &Output,
    stop: Stop,
    startup: Vec<Vec<String>>,
    post: Option<Value>,
) -> ExitCode {
    let message = stop.message().to_owned();
    let (kind, reason, prints) = match stop {
        Stop::UnsupportedAfterStartup { startup, .. } => {
            (StopKind::Runner, Some("unsupported"), startup)
        }
        Stop::Unsupported(_) => (StopKind::Runner, Some("unsupported"), startup),
        Stop::MaybeEval(_) => (StopKind::Runner, Some("unsettled"), startup),
        Stop::Spec(_) => (StopKind::Spec, None, startup),
        Stop::Config(_) => (StopKind::Config, None, startup),
        Stop::TableFull(p) => (StopKind::Capacity, None, p.prints),
        Stop::Memory(_) | Stop::Limit(_) => (StopKind::Capacity, None, startup),
    };
    publish(
        output,
        kind,
        reason,
        &message,
        &prints,
        post.map_or(Evidence::None, Evidence::Post),
    )
}

fn publish(
    output: &Output,
    kind: StopKind,
    reason: Option<&str>,
    message: &str,
    prints: &[Vec<String>],
    evidence: Evidence,
) -> ExitCode {
    if output.json {
        let mut out = output.envelope("stopped", kind.exit_code(), prints);
        out["error"] = json!({"kind":kind.as_wire(),"message":message,"hint":null});
        if let Some(reason) = reason {
            out["error"]["reason"] = json!(reason);
        }
        match evidence {
            Evidence::None => {}
            Evidence::Post(post) => out["postcondition"] = post,
            Evidence::Overflow(overflow) => overflow.write(output, &mut out),
        }
        println!("{out}");
    } else {
        for p in prints {
            println!("{}", warpspec_interp::print_text(p));
        }
        eprintln!("{}: {message}", reason.unwrap_or(kind.as_wire()));
    }
    ExitCode::from(kind.exit_code())
}

enum Evidence {
    None,
    Post(Value),
    Overflow(Overflow),
}

pub(crate) struct Overflow {
    name: String,
    stats: warpspec_interp::Stats,
    path: warpspec_trace::Rendered,
}

pub(crate) fn overflow(
    found: crate::zero_rustc::Found,
    model: &warpspec_lir::VerifiedModule,
    layout: &warpspec_trace::Layout,
    name: String,
    code: u32,
    pruned: Option<(warpspec_trace::PrunedEnd, Vec<warpspec_trace::Val>)>,
) -> Result<super::Completion, Stop> {
    use warpspec_trace::{End, Failure, InvKind, Path, render};
    let mut slots = Vec::new();
    if found.path.len() > 1 {
        let tracer = warpspec_cranelift::TracedModel::compile(model)
            .map_err(|e| Stop::Unsupported(e.to_string()))?;
        for pair in found.path.windows(2) {
            let mut first = None;
            tracer.traced_successors(&pair[0], &mut |slot, state| {
                if state == pair[1] {
                    first.get_or_insert(slot);
                }
            });
            slots.push(
                first.ok_or_else(|| Stop::Unsupported("broken encoding overflow path".into()))?,
            );
        }
    }
    let (end, values) = match pruned {
        Some((end, values)) => (End::Pruned(end), Some(values)),
        None => (End::Last, None),
    };
    let path = Path {
        states: found.path,
        slots,
        end,
    };
    let failure = Failure::Invariant {
        code,
        kind: InvKind::Overflow,
        name: name.clone(),
    };
    let mut stats = found.stats;
    if path.len() == 1 {
        stats.init = None;
    }
    let rendered = render(layout, &path, &failure, values.as_deref()).map_err(Stop::Unsupported)?;
    Ok(super::Completion::Overflow(Overflow {
        name,
        stats,
        path: rendered,
    }))
}

impl Overflow {
    pub(super) fn publish(self, output: &Output, startup: Vec<Vec<String>>) -> ExitCode {
        let message = format!("Encoding overflow evaluating invariant {}", self.name);
        if !output.json && !output.no_trace {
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
