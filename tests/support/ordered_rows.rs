//! The rows a GPU's trace kernels record, from the same verified module compiled for the CPU

use std::ops::ControlFlow;

use warpspec_abi::FaultKind;
use warpspec_cranelift::{CompiledModel, TracedModel};
use warpspec_lir::traced::{Event, Outcome, TraceWalk};
use warpspec_trace::{Build, Candidate, Row};

/// A kept state as the trace kernels record it
pub fn kept(model: &CompiledModel, state: &[u64]) -> Candidate {
    Candidate::Kept {
        key: model.fingerprint(state).into(),
        code: model.invariants_hold(state),
        state: state.to_vec(),
    }
}

/// Every build of `state`, in Next's order
pub fn row(traced: &TracedModel, model: &CompiledModel, state: &[u64]) -> Row {
    let mut row = Vec::new();
    traced.walk(TraceWalk::Ordered, state, &mut |ev| {
        let Event::Build {
            slot,
            copies,
            outcome,
            cursor,
            state,
        } = ev
        else {
            panic!("the ordered walk reports only builds")
        };
        let result = match outcome {
            Outcome::Intermediate => Candidate::Intermediate,
            Outcome::Kept => kept(model, state),
            Outcome::Pruned { code } => Candidate::Pruned {
                state: state.to_vec(),
                code,
            },
            Outcome::Failed { fault, site } => {
                let kind = FaultKind::from_code(fault);
                let state = vec![None; state.len()];
                match kind.and_then(|k| k.raised()) {
                    Some(raised) => Candidate::Fault {
                        state,
                        site,
                        raised,
                    },
                    None => Candidate::Overflow {
                        state,
                        site,
                        reason: kind.and_then(|k| k.trap_reason()),
                    },
                }
            }
            Outcome::Fork => panic!("no fixture forks"),
        };
        row.extend((0..copies).map(|copy| Build {
            slot,
            cursor: cursor.to_vec(),
            copy,
            result: result.clone(),
        }));
        ControlFlow::Continue(())
    });
    row
}
