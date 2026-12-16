//! Checks on states that constraints discard, including Init's original order
use super::{BuildError, Model, ModuleBuilder, Pass, R, U32, Val, Values, array, stage};
use crate::univ::Staged;
use crate::{
    InitFail,
    plan::{self, Shape},
    univ::Value,
};
use warpspec_abi as abi;
use warpspec_lir::ir::{PrunedTrace, VisitOp as Op};

fn index(i: usize) -> R<u32> {
    u32::try_from(i)
        .ok()
        .and_then(|n| n.checked_add(1))
        .filter(|&n| n < abi::PRUNED_TRUNCATED)
        .ok_or_else(|| BuildError::InvalidMeta("too many pruned checks".into()))
}

fn initial(f: InitFail) -> R<u32> {
    let (tag, at, error) = match f {
        InitFail::Invariant { at, error } => (0, at, error),
        InitFail::Property { at, error } => (abi::PRUNED_PROPERTY, at, error),
    };
    Ok(tag | index(at)? | if error { abi::INV_EVAL_ERROR } else { 0 })
}

pub(super) fn visit(c: &Value, out: &mut Vec<Op>) {
    match c {
        warpspec_tlc_value::Value::LazyFun(_) => unreachable!("not constructed during staging"),
        Value::Int(x) => out.push(Op::Int(*x)),
        Value::Bool(x) => out.push(Op::Bool(*x)),
        Value::Model(x) => out.push(Op::ModelValue(x.to_string())),
        Value::Str(x) => out.push(Op::String(x.to_string())),
        Value::Set(xs) | Value::Seq(xs, _) => {
            out.push(Op::Open(if matches!(c, Value::Set(_)) {
                abi::KIND_SET
            } else {
                abi::KIND_SEQ
            }));
            for x in xs {
                visit(x, out);
            }
            out.push(Op::Close);
        }
        Value::Fun(_, _) | Value::Rec(_, _) => {
            let kv = c.stage_graph().expect("function graph");
            let shape = if matches!(c, Value::Rec(_, warpspec_tlc_value::RecordForm::Record)) {
                Shape::Rec
            } else {
                Shape::of(&kv.iter().map(|(k, _)| k).collect::<Vec<_>>())
            };
            out.push(Op::Open(match shape {
                Shape::Seq => abi::KIND_SEQ,
                Shape::Rec => abi::KIND_REC,
                Shape::Fun => abi::KIND_FUN,
            }));
            for (k, x) in &kv {
                match (shape, k) {
                    (Shape::Seq, _) => {}
                    (Shape::Rec, Value::Str(n)) => out.push(Op::Field(n.to_string())),
                    _ => visit(k, out),
                }
                visit(x, out);
            }
            out.push(Op::Close);
        }
        Value::Lazy(_) => match plan::listed(c) {
            Some(xs) => visit(&Value::set_entries(xs), out),
            None => out.push(Op::ModelValue(plan::cv_tla(c))),
        },
    }
}

pub(super) fn build(out: &mut ModuleBuilder, m: &Model, words: u64, depth: u64) -> R<()> {
    let meta = out.meta_mut();
    meta.pruned_lowered = true;
    meta.pruned_property = abi::PRUNED_PROPERTY;
    meta.pruned_truncated = abi::PRUNED_TRUNCATED;
    let mut trace = PrunedTrace::default();
    for (j, p) in m.init_pruned.iter().enumerate() {
        meta.init_at.push(p.at);
        meta.init_pruned.push(initial(p.fail)?);
        for (i, c) in p.vals.iter().enumerate() {
            let mut ops = vec![];
            visit(c, &mut ops);
            trace.init.push(((j, i), ops));
        }
    }
    super::decoder::build(m, words, depth, &mut trace)?;
    out.set_pruned_trace(Ok(trace));
    out.func("pruned", U32, false, |f| {
        let s = f.param("s", array(words), Pass::Ref)?;
        let k = f.param("k", U32, Pass::Value)?;
        let cursor = f.param("it", array(depth.max(1)), Pass::Ref)?;
        f.body().switch(k.get(), |sw| {
            for (slot, sl) in m.slots.iter().enumerate() {
                let Some(p) = &sl.pruned else { continue };
                sw.arm(&[slot as i128], |b| {
                    let trunc: Vec<_> = sl
                        .cx
                        .checks
                        .iter()
                        .filter(|(_, k)| matches!(k, stage::Kind::Truncated(_)))
                        .map(|(c, _)| c)
                        .collect();
                    let mut roots: Vec<_> = trunc.iter().map(|c| c.code()).collect();
                    for i in &p.invs {
                        roots.push(i.holds.code());
                        roots.extend(i.errors.iter().chain(&i.overflows).map(stage::Root::as_str));
                    }
                    for (h, checks) in &p.actions {
                        roots.push(h.code());
                        roots.extend(checks.iter().map(|(c, _)| c.code()));
                    }
                    let vars = Values::with_cursor(Some(cursor.get())).extend(
                        b,
                        s.get(),
                        None,
                        &plan::needed(&p.stmts, &roots),
                    )?;
                    for c in trunc {
                        b.guard(vars.check(c)?, |b| b.ret(Val::u32(abi::PRUNED_TRUNCATED)))?;
                    }
                    for (j, i) in p.invs.iter().enumerate() {
                        let code = index(j)?;
                        for (cs, flag) in [
                            (&i.overflows, abi::INV_OVERFLOW),
                            (&i.errors, abi::INV_EVAL_ERROR),
                        ] {
                            for c in cs {
                                b.guard(vars.cond(c)?, |b| b.ret(Val::u32(code | flag)))?;
                            }
                        }
                        b.guard(vars.check(&i.holds)?, |b| b.ret(Val::u32(code)))?;
                    }
                    for (j, (h, checks)) in p.actions.iter().enumerate() {
                        let code = abi::PRUNED_PROPERTY | index(j)?;
                        for (c, kind) in checks {
                            let flag = match kind.stopping() {
                                stage::Kind::Assert => abi::INV_EVAL_ERROR | abi::INV_OVERFLOW,
                                stage::Kind::Overflow(_) | stage::Kind::Incomplete => {
                                    abi::INV_OVERFLOW
                                }
                                _ => abi::INV_EVAL_ERROR,
                            };
                            b.guard(vars.check(c)?, |b| b.ret(Val::u32(code | flag)))?;
                        }
                        b.guard(vars.check(h)?, |b| b.ret(Val::u32(code)))?;
                    }
                    b.ret(Val::u32(0))
                })?;
            }
            sw.default(|b| b.ret(Val::u32(0)))
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_based_index_stops_before_truncation() {
        let sentinel = abi::PRUNED_TRUNCATED;
        assert_eq!(index(sentinel as usize - 2).unwrap(), sentinel - 1);
        assert!(matches!(
            index(sentinel as usize - 1),
            Err(BuildError::InvalidMeta(_))
        ));
        assert!(index(usize::MAX).is_err());
    }
}
