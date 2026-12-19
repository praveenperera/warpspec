//! Decode canonical failure claims, including the discarded successor outside the BFS queue
use super::{End, Found, error, val_to_canon};
use warpspec_abi::packed::{InvFailure, KIND_FUN, KIND_REC, KIND_SEQ, KIND_SET};
use warpspec_interp::{CompiledOutcome, CompiledReplayKind, CompiledSafetyKind, Stop};
use warpspec_lir::{
    VerifiedModule,
    interp::{Error, Interp, Sink, Value},
    ir::{Int, VisitOp},
    pruned::Decoder,
    traced::{Event, TraceWalk},
};
use warpspec_trace::{Layout, Val};
use warpspec_value::canon::Tree;

fn decode_visit_ops(ops: &[VisitOp]) -> Option<Val> {
    let mut rest = ops;
    let val = parse_visit_val(&mut rest)?;
    rest.is_empty().then_some(val)
}

fn parse_visit_val(ops: &mut &[VisitOp]) -> Option<Val> {
    let (head, tail) = ops.split_first()?;
    *ops = tail;
    match head {
        VisitOp::Int(n) => Some(Val::Int(*n)),
        VisitOp::Bool(b) => Some(Val::Bool(*b)),
        VisitOp::String(s) => Some(Val::Str(s.clone())),
        VisitOp::ModelValue(s) => Some(Val::Model(s.clone())),
        VisitOp::Open(kind) => match *kind {
            KIND_SET | KIND_SEQ => {
                let mut items = Vec::new();
                while !matches!(ops.first(), Some(VisitOp::Close)) {
                    items.push(parse_visit_val(ops)?);
                }
                *ops = &ops[1..];
                Some(if *kind == KIND_SET {
                    Val::Set(items)
                } else {
                    Val::Seq(items)
                })
            }
            KIND_REC => {
                let mut fields = Vec::new();
                while !matches!(ops.first(), Some(VisitOp::Close)) {
                    let (VisitOp::Field(name), rest) = ops.split_first()? else {
                        return None;
                    };
                    *ops = rest;
                    fields.push((name.clone(), parse_visit_val(ops)?));
                }
                *ops = &ops[1..];
                Some(Val::Rec(fields))
            }
            KIND_FUN => {
                let mut pairs = Vec::new();
                while !matches!(ops.first(), Some(VisitOp::Close)) {
                    let k = parse_visit_val(ops)?;
                    let v = parse_visit_val(ops)?;
                    pairs.push((k, v));
                }
                *ops = &ops[1..];
                Some(Val::Fun(pairs))
            }
            _ => None,
        },
        VisitOp::Field(_) | VisitOp::Close => None,
    }
}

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

pub enum Outcome {
    Resolved(CompiledOutcome),
    EncodingOverflow {
        name: String,
        code: u32,
        pruned: Option<(warpspec_trace::PrunedEnd, Vec<Val>)>,
    },
}

impl Found {
    pub fn outcome(
        &self,
        m: &VerifiedModule,
        layout: &Layout,
        tree: &Tree,
    ) -> Result<Outcome, Stop> {
        let mismatch = || error("invalid compiled failure path");
        let mut path = Self::decode(&self.path, layout, tree)?;
        let mut pruned = None;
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
            let mut values = vec![];
            for i in 0..layout.var_names().count() {
                let ops = decoder
                    .successor_var(parent, slot, &cursor, i)
                    .map_err(error)?;
                let val = decode_visit_ops(&ops).ok_or_else(mismatch)?;
                state.push(val_to_canon(val.clone(), tree)?);
                values.push(val);
            }
            path.push(state);
            pruned = Some((
                warpspec_trace::PrunedEnd::Successor { slot, it: cursor },
                values,
            ));
        }
        Ok(match self.end {
            End::Passed => Outcome::Resolved(CompiledOutcome::Passed),
            End::Deadlock => Outcome::Resolved(CompiledOutcome::SafetyViolation {
                kind: CompiledSafetyKind::Deadlock,
                path,
            }),
            End::Fault => Outcome::Resolved(CompiledOutcome::RuntimeReplay {
                kind: CompiledReplayKind::NextError,
                path,
            }),
            End::Invariant(code) | End::Pruned(code) => {
                match InvFailure::decode(code, |i| m.meta.invariant_names.get(i).cloned())
                    .ok_or_else(mismatch)?
                {
                    InvFailure::Violated(name) => {
                        Outcome::Resolved(CompiledOutcome::SafetyViolation {
                            kind: CompiledSafetyKind::Invariant { name },
                            path,
                        })
                    }
                    InvFailure::EvalError(name) => {
                        Outcome::Resolved(CompiledOutcome::RuntimeReplay {
                            kind: CompiledReplayKind::InvariantError { name },
                            path,
                        })
                    }
                    InvFailure::Overflow(name) => Outcome::EncodingOverflow { name, code, pruned },
                }
            }
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn visit_ops_decode_nested_values_and_reject_malformed_streams() {
        let ops = vec![
            VisitOp::Open(KIND_REC),
            VisitOp::Field("f".into()),
            VisitOp::Open(KIND_FUN),
            VisitOp::ModelValue("m1".into()),
            VisitOp::Open(KIND_SET),
            VisitOp::Int(1),
            VisitOp::Bool(true),
            VisitOp::Close,
            VisitOp::Close,
            VisitOp::Field("q".into()),
            VisitOp::Open(KIND_SEQ),
            VisitOp::String("ok".into()),
            VisitOp::Close,
            VisitOp::Close,
        ];
        assert_eq!(
            decode_visit_ops(&ops),
            Some(Val::Rec(vec![
                (
                    "f".into(),
                    Val::Fun(vec![(
                        Val::Model("m1".into()),
                        Val::Set(vec![Val::Int(1), Val::Bool(true)])
                    )])
                ),
                ("q".into(), Val::Seq(vec![Val::Str("ok".into())])),
            ]))
        );
        // Reject malformed visitor streams
        for bad in [
            vec![],
            vec![VisitOp::Close],
            vec![VisitOp::Field("x".into())],
            vec![VisitOp::Int(1), VisitOp::Int(2)],
            vec![VisitOp::Open(KIND_REC), VisitOp::Int(1), VisitOp::Close],
            vec![VisitOp::Open(KIND_FUN), VisitOp::Int(1), VisitOp::Close],
            vec![VisitOp::Open(99), VisitOp::Close],
        ] {
            assert_eq!(decode_visit_ops(&bad), None, "{bad:?}");
        }
    }
}
