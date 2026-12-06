//! Counterexample traces found and decoded on a GPU, shared by Metal (`crate::metal`) and
//! CUDA (`crate::cuda`): the trace kernels expand states for `warpspec_trace`'s searches, the
//! layout the generator writes beside the lowered model decodes the states the search keeps,
//! and the interpreter decodes a pruned state a trace ends in from the generated Rust model's
//! decoders, so a trace needs neither rustc nor a CPU rerun

use std::path::Path;

use serde_json::{Value, json};
use warpspec_lir::ir::VisitOp;
use warpspec_lir::meta::{InvFailure, ModelMeta, Stop as KernelStop};
use warpspec_trace::search::Error as SearchError;
use warpspec_trace::{
    End, Expand, Failure, InvKind, Layout, Path as TracePath, PrunedEnd, Rendered, Val,
};

use crate::outcome::{EvalError, OverflowSite, Verdict};

/// How a model's states decode for its counterexample trace on the GPU
pub enum TraceLayout {
    /// As wide as the model's states
    Ready(Layout),
    /// Why the GPU cannot decode the states, which costs the trace but not the search
    Unavailable(String),
}

/// How the model's states decode for a counterexample, from the metadata the generator writes
/// beside the lowered model, parsed apart from the rest so a layout the decoder refuses
/// leaves the search on the GPU
#[derive(serde::Deserialize)]
struct Decode {
    layout: Option<Value>,
    /// Why the generator could not describe the layout, in its place
    layout_error: Option<String>,
}

/// Takes the layout out of the generator's metadata `json`, for `words`-word states; an
/// error for metadata that holds both a layout and why there is none, or neither
pub fn take_layout(json: &mut Value, words: usize) -> Result<TraceLayout, String> {
    let (layout, layout_error) = match json.as_object_mut() {
        Some(o) => (o.remove("layout"), o.remove("layout_error")),
        None => (None, None),
    };
    let decode: Decode =
        serde_json::from_value(json!({"layout": layout, "layout_error": layout_error}))
            .map_err(|e| e.to_string())?;
    Ok(match (decode.layout, decode.layout_error) {
        (Some(l), None) => match serde_json::from_value::<Layout>(l) {
            Ok(l) if l.words() == words => TraceLayout::Ready(l),
            Ok(l) => TraceLayout::Unavailable(format!(
                "a {}-word layout for {words}-word states",
                l.words()
            )),
            Err(e) => TraceLayout::Unavailable(e.to_string()),
        },
        (None, Some(e)) => TraceLayout::Unavailable(e),
        (l, _) => {
            let has = if l.is_some() { "both" } else { "neither" };
            return Err(format!("{has} a layout and a layout_error"));
        }
    })
}

/// The failure a trace leads to for the invariant code `code`, as the kernels report it
pub fn invariant(meta: &ModelMeta, code: u32) -> Option<Failure> {
    let (kind, name) = match meta.inv_failure(code)? {
        InvFailure::Violated(n) => (InvKind::Violated, n),
        InvFailure::EvalError(n) => (InvKind::EvalError, n),
        InvFailure::Overflow(n) => (InvKind::Overflow, n),
    };
    Some(Failure::Invariant { code, kind, name })
}

/// The failure a trace leads to for a simulation's `cause`, which only Metal traces on the GPU
#[cfg(all(feature = "metal", target_os = "macos"))]
pub fn of_cause(meta: &ModelMeta, cause: crate::gpu_sim::Cause) -> Result<Failure, NoTrace> {
    Ok(match cause {
        crate::gpu_sim::Cause::Deadlock => Failure::Deadlock,
        crate::gpu_sim::Cause::Invariant(code) => invariant(meta, code)
            .ok_or_else(|| NoTrace::Gpu(format!("no invariant has code {code}")))?,
        crate::gpu_sim::Cause::Overflow => Failure::Overflow,
    })
}

/// The failure a trace leads to for a search's verdict that has one: a failed invariant names
/// its code, as the kernels reported it in `stop`, a deadlock, or an overflow in Next
pub fn failure(meta: &ModelMeta, verdict: &Verdict, stop: &KernelStop) -> Option<Failure> {
    match verdict {
        Verdict::Violated { .. }
        | Verdict::Error(
            EvalError::Invariant(_)
            | EvalError::InitInvariant(_)
            | EvalError::SimInitInvariant(_)
            | EvalError::EncodingOverflow(OverflowSite::Invariant(_)),
        ) => invariant(meta, stop.inv),
        Verdict::Deadlock => Some(Failure::Deadlock),
        Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next { .. })) => {
            Some(Failure::Overflow)
        }
        _ => None,
    }
}

/// `verdict` with an overflow in Next told apart as the trace `r` tells it: the action that
/// overflowed and the site of its failed check named, or the false Assert or error TLC raises
/// there, as the CPU runner's trace tells it (outcome.rs)
pub fn name_overflow(verdict: &mut Verdict, r: &Rendered) {
    if let Verdict::Error(EvalError::EncodingOverflow(OverflowSite::Next { .. })) = verdict {
        *verdict = Verdict::Error(crate::outcome::next_failure(Some(&r.json)));
    }
}

/// Why the GPU gave no trace
#[derive(Debug, PartialEq, Eq)]
pub enum NoTrace {
    /// The GPU could not trace it, where the CPU runner may: the GPU cannot decode the
    /// model's states, its trace kernels failed, or a bug of the GPU trace
    Gpu(String),
    /// The CPU runner would give none either, with the note that says so
    Final(String),
}

/// The trace search's failure `e` as the reason there is no trace; `run` names what ran,
/// for a bug's note, and `view` whether the model fingerprints its states by the cfg's VIEW
fn no_trace<E: std::fmt::Display>(e: SearchError<E>, run: &str, view: bool) -> NoTrace {
    match e {
        SearchError::Limit(_) => NoTrace::Final(format!(
            "no counterexample trace: {e}; rerun with a higher --trace-limit, which bounds the states the trace search keeps"
        )),
        SearchError::Unreached(_) if view => NoTrace::Final(unreached_under_view()),
        SearchError::Unreached(_) | SearchError::Broken(_) => {
            NoTrace::Gpu(format!("{e}, a bug in the {run}"))
        }
        // the CPU runner, which replays the level in order, settles it
        SearchError::Unordered(_) => NoTrace::Gpu(e.to_string()),
        SearchError::Expand(e) => kernels(e),
    }
}

/// Why a trace search under the cfg's VIEW may not reach the failure the search stopped on:
/// it keeps the first state of each view in Next's order, where the search kept whichever
/// thread's insert won, so it may keep another state for a view, as two runs of TLC with
/// several workers may. The search's failure is still a real behavior's, so it stands, and
/// the CPU runner, in Next's order too, would not reach it either
pub fn unreached_under_view() -> String {
    "no counterexample trace: the trace search, in Next's order, kept another state for one of the cfg's views than the GPU search did, as two runs of TLC with several workers can, and did not reach the failure; the violation stands, and --cpu checks in Next's order".to_string()
}

/// The trace kernels' failure `e`
pub fn kernels(e: impl std::fmt::Display) -> NoTrace {
    NoTrace::Gpu(format!("the GPU trace kernels failed ({e:#})"))
}

/// The layout of a model whose states the GPU decodes
pub fn ready(layout: &TraceLayout) -> Result<&Layout, NoTrace> {
    match layout {
        TraceLayout::Ready(l) => Ok(l),
        TraceLayout::Unavailable(why) => Err(NoTrace::Gpu(format!(
            "the GPU cannot decode this model's states ({why})"
        ))),
    }
}

/// The shortest counterexample to `failure` a search reported, found with `x` within `limit`
/// states and decoded with `layout`, `view` when the model fingerprints by the cfg's VIEW; a
/// pruned state it ends in is decoded with the generated Rust model at `rs`
pub fn search<X: Expand>(
    x: &mut X,
    layout: &Layout,
    failure: &Failure,
    (limit, view): (u64, bool),
    rs: &Path,
) -> Result<Rendered, NoTrace> {
    let path = warpspec_trace::reconstruct(x, failure.target(), limit)
        .map_err(|e| no_trace(e, "GPU trace", view))?;
    finish(layout, &path, failure, rs)
}

/// The counterexample of a random walk through `states` that failed as `failure` says, each
/// step's action named with `x`; only Metal traces a simulation on the GPU, as CUDA's walks
/// run apart from the search's kernels, which hold the trace kernels
#[cfg(all(feature = "metal", target_os = "macos"))]
pub fn walk<X: Expand>(
    x: &mut X,
    layout: &Layout,
    failure: &Failure,
    states: Vec<Vec<u64>>,
    rs: &Path,
) -> Result<Rendered, NoTrace> {
    let path = warpspec_trace::label(x, states, failure.target())
        .map_err(|e| no_trace(e, "GPU simulation", false))?;
    finish(layout, &path, failure, rs)
}

/// `path` rendered, the pruned state it ends in decoded from the generated Rust model at `rs`
pub fn finish(
    layout: &Layout,
    path: &TracePath,
    failure: &Failure,
    rs: &Path,
) -> Result<Rendered, NoTrace> {
    let vals = match &path.end {
        End::Pruned(end) => Some(pruned_vals(layout, path, end, rs)?),
        End::Last | End::Overflow(..) => None,
    };
    // the kernels leave the model's `fault` out, so the CPU tells a false Assert or an error
    // TLC raises from a value outside the encoding; a sequence cut short is always the latter
    let raised = match (failure, &path.end, path.states.last()) {
        (Failure::Overflow, End::Overflow(_, site), Some(last))
            if *site != Some(tla_gpu_host::generated::TRUNCATED_SITE) =>
        {
            let pruning = tla_gpu_host::generated::FAULT_PRUNING;
            match cpu_fault(rs, last).map(|c| (c & !pruning, c & pruning != 0)) {
                // TLC generated the successor whose CONSTRAINT or ACTION_CONSTRAINT check
                // raised the error, and its trace ends there, at a state the GPU trace does not
                // decode
                Some((warpspec_trace::FAULT_ASSERT | warpspec_trace::FAULT_EVAL, true)) => {
                    return Err(NoTrace::Gpu(
                        "the error came from a CONSTRAINT or ACTION_CONSTRAINT check on a successor, which the GPU trace does not show".into(),
                    ));
                }
                Some((warpspec_trace::FAULT_ASSERT, false)) => {
                    Some(Failure::Raised { assert: true })
                }
                Some((warpspec_trace::FAULT_EVAL, false)) => {
                    Some(Failure::Raised { assert: false })
                }
                _ => None,
            }
        }
        _ => None,
    };
    warpspec_trace::render(
        layout,
        path,
        raised.as_ref().unwrap_or(failure),
        vals.as_deref(),
    )
    .map_err(|e| NoTrace::Gpu(format!("{e}, a bug in the GPU trace")))
}

/// The `FAULT_*` code of what stops the first slot that overflows from `s`, from the model's
/// Rust at `src` compiled for the CPU, as the kernels leave the model's `fault` out; `None`
/// when that cannot be had, which leaves the failure an overflow. A build whose pruned
/// successor has a sequence its slot cut short counts, as the kernels count it, so an error
/// a later build raises is never taken for the cut
fn cpu_fault(src: &Path, s: &[u64]) -> Option<u32> {
    let text = std::fs::read_to_string(src).ok()?;
    // with the checks on pruned states, as the kernels ran them, so a cut shows
    let mut module = warpspec_lir::lower(&text).ok()?;
    if module.meta.pruned_checks {
        module = warpspec_lir::rust::lower_checking_pruned(&text).ok()?;
    }
    warpspec_cranelift::TracedModel::compile(&module)
        .ok()?
        .first_failure(s, Some(tla_gpu_host::model_abi::PRUNED_TRUNCATED))
        .and_then(|f| match f {
            warpspec_cranelift::FirstFailure::Overflow { fault, .. } => fault,
            warpspec_cranelift::FirstFailure::Pruned { .. } => None,
        })
}

/// The stack decoding a pruned state runs on: lowering the model recurses as deeply as its
/// expressions nest, as for the direct PTX emitter
const DECODE_STACK: usize = 256 << 20;

/// The values of the pruned state `end` past `path`'s states, one per variable of `layout`,
/// from the generated Rust model at `rs`, whose `trace` module decodes it from its parent
fn pruned_vals(
    layout: &Layout,
    path: &TracePath,
    end: &PrunedEnd,
    rs: &Path,
) -> Result<Vec<Val>, NoTrace> {
    let src = std::fs::read_to_string(rs).map_err(|e| {
        NoTrace::Gpu(format!(
            "the pruned state it ends in cannot be decoded: read the generated model {}: {e}",
            rs.display()
        ))
    })?;
    let names: Vec<&str> = layout.var_names().collect();
    let decoded = std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(DECODE_STACK)
            .spawn_scoped(s, || decode_pruned(&src, &names, path, end))
            .map(|h| h.join())
    });
    match decoded {
        Ok(Ok(r)) => r,
        Ok(Err(_)) => Err(NoTrace::Gpu(
            "the pruned state it ends in cannot be decoded: the decoder panicked".into(),
        )),
        Err(e) => Err(NoTrace::Gpu(format!(
            "the pruned state it ends in cannot be decoded: start the decoder's thread: {e}"
        ))),
    }
}

fn decode_pruned(
    src: &str,
    names: &[&str],
    path: &TracePath,
    end: &PrunedEnd,
) -> Result<Vec<Val>, NoTrace> {
    let undecoded = |why: String| {
        NoTrace::Gpu(format!(
            "the pruned state it ends in cannot be decoded: {why}"
        ))
    };
    let module = warpspec_lir::rust::lower_checking_pruned(src)
        .map_err(|b| undecoded(format!("lower the model: {}", b.reason)))?;
    let decoder = warpspec_lir::pruned::Decoder::new(&module).map_err(undecoded)?;
    names
        .iter()
        .enumerate()
        .map(|(i, name)| {
            let ops = match end {
                PrunedEnd::Successor { slot, it } => {
                    let from = path.states.last().ok_or_else(|| {
                        undecoded("a pruned successor with no state before it".into())
                    })?;
                    decoder
                        .successor_var(from, *slot, it, i)
                        .map_err(undecoded)?
                }
                PrunedEnd::Init(j) => decoder.init_var(*j, i).to_vec(),
            };
            // the generator leaves a value it cannot print undecoded, as the CPU runner's
            // trace reports it
            val_of(&ops).ok_or_else(|| {
                NoTrace::Final(format!(
                    "no counterexample trace: the pruned state's {name} cannot be printed"
                ))
            })
        })
        .collect()
}

/// The value a decoder's visitor calls build, or None for calls that build no one value
fn val_of(ops: &[VisitOp]) -> Option<Val> {
    /// A compound value being built: its kind (0 to 3: set, sequence, record, function),
    /// items and record fields
    struct Frame {
        kind: u32,
        items: Vec<Val>,
        fields: Vec<String>,
    }
    let mut stack: Vec<Frame> = Vec::new();
    let mut done = None;
    let mut push = |stack: &mut Vec<Frame>, v: Val| match stack.last_mut() {
        Some(f) => {
            f.items.push(v);
            true
        }
        None => done.replace(v).is_none(),
    };
    for op in ops {
        let v = match op {
            VisitOp::Int(i) => Val::Int(*i),
            VisitOp::Bool(b) => Val::Bool(*b),
            VisitOp::String(s) => Val::Str(s.clone()),
            VisitOp::ModelValue(s) => Val::Model(s.clone()),
            VisitOp::Open(kind) => {
                stack.push(Frame {
                    kind: *kind,
                    items: Vec::new(),
                    fields: Vec::new(),
                });
                continue;
            }
            VisitOp::Field(name) => {
                stack.last_mut()?.fields.push(name.clone());
                continue;
            }
            VisitOp::Close => {
                let f = stack.pop()?;
                match f.kind {
                    0 => Val::Set(f.items),
                    1 => Val::Seq(f.items),
                    2 => Val::Rec(f.fields.into_iter().zip(f.items).collect()),
                    3 => {
                        let mut it = f.items.into_iter();
                        let mut kv = Vec::new();
                        while let (Some(k), Some(v)) = (it.next(), it.next()) {
                            kv.push((k, v));
                        }
                        Val::Fun(kv)
                    }
                    _ => return None,
                }
            }
        };
        if !push(&mut stack, v) {
            return None;
        }
    }
    if !stack.is_empty() {
        return None;
    }
    done
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Under a VIEW, a trace search that keeps another state for a view and so never reaches
    /// the failure leaves the violation standing with a note, as the CPU, in Next's order
    /// too, would not reach it either; without one it is a bug the CPU runner may trace past
    #[test]
    fn an_unreached_failure_under_a_view_keeps_the_violation() {
        let e = || SearchError::<String>::Unreached(17);
        assert_eq!(
            no_trace(e(), "GPU trace", true),
            NoTrace::Final(unreached_under_view())
        );
        let NoTrace::Gpu(why) = no_trace(e(), "GPU trace", false) else {
            panic!("a bug the CPU runner traces")
        };
        assert!(why.ends_with(", a bug in the GPU trace"), "{why}");
        // the view changes nothing for a trace limit, which the CPU runner would meet too
        assert!(matches!(
            no_trace(SearchError::<String>::Limit(5), "GPU trace", true),
            NoTrace::Final(n) if n.contains("--trace-limit")
        ));
    }

    /// FamilyCut's first copy of Next cuts s short at its CONSTRAINT cap and its second
    /// divides by zero: the fault the CPU finds for a GPU trace is the cut's, which TLC never
    /// raises, not the later error, while TraceOverflow's division by zero from x = 2 is
    /// TLC's error
    #[test]
    fn the_cpu_fault_of_a_cut_is_no_error_tlc_raises() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../model/gen");
        let family = dir.join("trace_familycut.rs");
        let text = std::fs::read_to_string(&family).expect("read the model");
        let m = warpspec_lir::lower(&text).expect("lowers");
        assert!(m.meta.pruned_checks);
        let init = m.meta.init[..m.meta.words as usize].to_vec();
        assert_eq!(cpu_fault(&family, &init), None);
        assert_eq!(
            cpu_fault(&dir.join("trace_overflow.rs"), &[2]),
            Some(warpspec_trace::FAULT_EVAL)
        );
    }

    #[test]
    fn visitor_calls_build_one_value() {
        use VisitOp::*;
        let rec = [
            Open(2),
            Field("a".into()),
            Int(2),
            Field("b".into()),
            String("lo".into()),
            Close,
        ];
        assert_eq!(
            val_of(&rec),
            Some(Val::Rec(vec![
                ("a".into(), Val::Int(2)),
                ("b".into(), Val::Str("lo".into()))
            ]))
        );
        let fun = [
            Open(3),
            Int(1),
            Bool(true),
            Int(2),
            ModelValue("m".into()),
            Close,
        ];
        assert_eq!(
            val_of(&fun).map(|v| v.to_tla()),
            Some("(1 :> TRUE @@ 2 :> m)".into())
        );
        assert_eq!(
            val_of(&[Open(0), Int(0), Int(2), Close]),
            Some(Val::Set(vec![Val::Int(0), Val::Int(2)]))
        );
        // nothing, two values, or a value left open builds none
        assert_eq!(val_of(&[]), None);
        assert_eq!(val_of(&[Int(1), Int(2)]), None);
        assert_eq!(val_of(&[Open(1), Int(1)]), None);
    }

    #[test]
    fn decodes_a_pruned_successor_and_initial_state() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
        let read =
            |n: &str| std::fs::read_to_string(root.join(format!("model/gen/{n}.rs"))).unwrap();
        // Up(2) from x = 0: x' = 2, pair' = {2, 0}, r' = [a |-> 2, b |-> "lo"]
        let words = warpspec_lir::rust::lower_checking_pruned(&read("trace_pruned"))
            .unwrap()
            .meta
            .words as usize;
        let path = TracePath {
            states: vec![vec![0; words]],
            slots: vec![],
            end: End::Pruned(PrunedEnd::Successor {
                slot: 1,
                it: vec![0],
            }),
        };
        let End::Pruned(end) = &path.end else {
            unreachable!()
        };
        let vals = decode_pruned(&read("trace_pruned"), &["x", "pair", "r"], &path, end).unwrap();
        let tla: Vec<String> = vals.iter().map(Val::to_tla).collect();
        assert_eq!(tla, ["2", "{0, 2}", "[a |-> 2, b |-> \"lo\"]"]);
        // the pruned initial state x = 3 of TracePrunedInit
        let init = warpspec_trace::pruned_init(0);
        let End::Pruned(end) = &init.end else {
            unreachable!()
        };
        let vals = decode_pruned(&read("trace_pruned_init"), &["x"], &init, end).unwrap();
        assert_eq!(vals, [Val::Int(3)]);
    }

    #[test]
    fn pruning_fault_triggers_gpu_trace_fallback_for_both_constraint_stages() {
        let rs = Path::new(env!("CARGO_MANIFEST_DIR")).join("../ptx/fixtures/pruning_fault.rs");
        let layout = Layout::new(
            1,
            vec![warpspec_trace::layout::Var {
                name: "x".into(),
                lay: warpspec_trace::layout::Lay::Leaf {
                    at: warpspec_trace::layout::Pos {
                        word: 0,
                        off: 0,
                        width: 5,
                    },
                    ty: warpspec_trace::layout::Ty::Int { lo: 0 },
                },
            }],
            vec!["Next".into(); 4],
            vec![],
        )
        .expect("layout builds");
        // x = 0 hits state CONSTRAINT Assert (FAULT_ASSERT | FAULT_CONSTRAINT = 7), and x = 1
        // hits ACTION_CONSTRAINT div-by-zero (FAULT_EVAL | FAULT_ACTION_CONSTRAINT = 10)
        for (x, slot, want_code) in [
            (
                0u64,
                1u32,
                warpspec_trace::FAULT_ASSERT | tla_gpu_host::generated::FAULT_CONSTRAINT,
            ),
            (
                1u64,
                2u32,
                warpspec_trace::FAULT_EVAL | tla_gpu_host::generated::FAULT_ACTION_CONSTRAINT,
            ),
        ] {
            assert_eq!(cpu_fault(&rs, &[x]), Some(want_code), "x = {x}");
            let path = TracePath {
                states: vec![vec![x]],
                slots: vec![],
                end: End::Overflow(slot, Some(0)),
            };
            let err = finish(&layout, &path, &Failure::Overflow, &rs)
                .expect_err("pruning fault hands off to CPU");
            assert!(matches!(err, NoTrace::Gpu(_)), "x = {x}: {err:?}");
        }
    }
}
