//! Decode canonical failure claims, including the discarded successor outside the BFS queue
use super::{End, Found, error};
use warpspec_abi::packed::InvFailure;
use warpspec_interp::{CompiledOutcome, CompiledReplayKind, CompiledSafetyKind, Stop};
use warpspec_lir::{
    VerifiedModule,
    interp::{Error, Interp, Sink, Value},
    ir::{Int, VisitOp},
    pruned::Decoder,
    traced::{Event, TraceWalk},
};
use warpspec_trace::Layout;
use warpspec_value::canon::Tree;

#[derive(Default)]
struct Pruned(Option<(u32, u32, Vec<u64>)>);
impl Sink for Pruned {
    fn generated(&mut self) {
        unreachable!("trace walk")
    }
    fn emit(&mut self, _: Value) {
        unreachable!("trace walk")
    }
    fn overflow(&mut self) {
        unreachable!("trace walk")
    }
    fn pruned(&mut self, _: u32) {
        unreachable!("trace walk")
    }
    fn trace(&mut self, ev: Event<'_>) -> Result<bool, Error> {
        if let Event::Pruned { slot, code, cursor } = ev {
            self.0 = Some((slot, code, cursor.to_vec()));
            return Ok(true);
        }
        Ok(false)
    }
}

impl Found {
    pub fn outcome(
        &self,
        m: &VerifiedModule,
        layout: &Layout,
        tree: &Tree,
    ) -> Result<CompiledOutcome, Stop> {
        let mismatch = || error("invalid compiled failure path");
        let mut path = Self::decode(&self.path, layout, tree)?;
        if let End::Pruned(expected) = self.end {
            let parent = self.path.last().ok_or_else(mismatch)?;
            let mut sink = Pruned::default();
            let state = Value::Array(
                parent
                    .iter()
                    .map(|w| Value::int(Int::U64, i128::from(*w)))
                    .collect(),
            );
            Interp::new(m)
                .map_err(error)?
                .call(TraceWalk::Full.name(), &mut [state], Some(&mut sink))
                .map_err(error)?;
            let (slot, code, cursor) = sink.0.ok_or_else(mismatch)?;
            if expected != code {
                return Err(mismatch());
            }
            let decoder = Decoder::new(m).map_err(error)?;
            let mut state = vec![];
            for i in 0..layout.var_names().count() {
                let ops = decoder
                    .successor_var(parent, slot, &cursor, i)
                    .map_err(error)?;
                state.push(match ops.as_slice() {
                    [VisitOp::Int(n)] => tree.int((*n).try_into().map_err(error)?),
                    [VisitOp::Bool(b)] => tree.bool(*b),
                    _ => return Err(mismatch()),
                });
            }
            path.push(state);
        }
        Ok(match self.end {
            End::Passed => CompiledOutcome::Passed,
            End::Deadlock => CompiledOutcome::SafetyViolation {
                kind: CompiledSafetyKind::Deadlock,
                path,
            },
            End::Fault => CompiledOutcome::RuntimeReplay {
                kind: CompiledReplayKind::NextError,
                path,
            },
            End::Invariant(code) | End::Pruned(code) => {
                match InvFailure::decode(code, |i| m.meta.invariant_names.get(i).cloned())
                    .ok_or_else(mismatch)?
                {
                    InvFailure::Violated(name) => CompiledOutcome::SafetyViolation {
                        kind: CompiledSafetyKind::Invariant { name },
                        path,
                    },
                    InvFailure::EvalError(name) => CompiledOutcome::RuntimeReplay {
                        kind: CompiledReplayKind::InvariantError { name },
                        path,
                    },
                    InvFailure::Overflow(_) => return Err(error("invariant encoding overflow")),
                }
            }
        })
    }
}
