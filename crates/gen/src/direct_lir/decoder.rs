//! Visitor calls for a discarded successor, before packing loses out-of-range values
use super::{ModuleBuilder, Pass, R, U32, U64, Val, Values, array, pruned::visit, stage};
use crate::univ::Staged;
use crate::{
    Model,
    plan::{self, Shape},
    stage::{Cx, Gen, Root, V},
    ty::Ty,
    univ::Value,
};
use warpspec_abi as abi;
use warpspec_lir::ir::BinOp;
use warpspec_lir::{
    build::{BlockBuilder, BuildError},
    ir::{HostFn as Host, Int, PrunedTrace, Ty as IrTy, VisitOp as Op},
};

pub(crate) enum Call {
    Literal(Op),
    Scalar(Host, Root),
    When(Root, Vec<Call>),
}

fn constant(c: &Value, out: &mut Vec<Call>) {
    let mut ops = vec![];
    visit(c, &mut ops);
    out.extend(ops.into_iter().map(Call::Literal));
}

pub(crate) fn stage(g: &Gen, cx: &mut Cx, v: &V, out: &mut Vec<Call>) -> crate::univ::R<()> {
    use Call::{Literal, Scalar, When};
    let open = |k| Literal(Op::Open(k));
    match v {
        V::C(c) => constant(c, out),
        V::I(s) => out.push(Scalar(Host::VisitInt, s.clone())),
        V::B(s) => out.push(Scalar(Host::VisitBool, s.clone())),
        V::H(s) => out.push(Scalar(Host::VisitHandle, s.clone())),
        V::E(u, s) => {
            for (i, x) in u.list.iter().enumerate() {
                let mut body = vec![];
                constant(x, &mut body);
                out.push(When(s.binary(BinOp::Eq, Root::u64(i)), body));
            }
        }
        V::Set(u, ws) => {
            out.push(open(abi::KIND_SET));
            for (i, x) in u.list.iter().enumerate() {
                let mut body = vec![];
                constant(x, &mut body);
                let word = &ws[i / 64].0;
                let mask = 1u64 << (i % 64);
                out.push(When(
                    word.binary(BinOp::BitAnd, Root::u64(mask))
                        .binary(BinOp::Ne, Root::u64(0)),
                    body,
                ));
            }
            out.push(Literal(Op::Close));
        }
        V::Seq(t, s, _) => {
            let Ty::Seq { elem, cap, .. } = t.as_ref() else {
                return Err("invalid sequence type".into());
            };
            let cap =
                u32::try_from(cap.unwrap_or(0)).map_err(|_| "sequence capacity exceeds u32")?;
            let lw = crate::ty::clog2(u128::from(cap) + 1);
            let ew = elem.width()?;
            let word = stage::Word::of(t);
            let packed = s.clone();
            let len = word.low(&packed, lw);
            out.push(open(abi::KIND_SEQ));
            for i in 0..cap {
                let raw = if ew == 0 {
                    Root::u64(0)
                } else {
                    word.field(&packed, lw + ew * i, ew)
                };
                let x = g.decode(cx, elem, &raw)?;
                let mut body = vec![];
                stage(g, cx, &x, &mut body)?;
                out.push(When(len.binary(BinOp::Gt, Root::u64(i)), body));
            }
            out.push(Literal(Op::Close));
        }
        V::Var(u, s, fields) => {
            for (i, shape) in u.list.iter().enumerate() {
                let mut body = vec![];
                if crate::ty::is_atom_shape(shape) {
                    constant(shape, &mut body)
                } else {
                    body.push(open(abi::KIND_REC));
                    for (name, x) in fields {
                        if Value::string(name.clone()).member(shape, &stage::TlcOrder::default())? {
                            body.push(Literal(Op::Field(name.clone())));
                            stage(g, cx, x, &mut body)?;
                        }
                    }
                    body.push(Literal(Op::Close));
                }
                out.push(When(s.binary(BinOp::Eq, Root::u64(i)), body));
            }
        }
        V::Map {
            keys, dom, vals, ..
        } => {
            // only the visitor sees the actual domain and can choose a record or sequence
            out.push(open(abi::KIND_FUN));
            for (i, (key, value)) in keys.list.iter().zip(vals).enumerate() {
                let mut body = vec![];
                constant(key, &mut body);
                stage(g, cx, value, &mut body)?;
                let mask = 1u64 << (i % 64);
                let present = dom[i / 64]
                    .0
                    .binary(BinOp::BitAnd, Root::u64(mask))
                    .binary(BinOp::Ne, Root::u64(0));
                out.push(When(present, body));
            }
            out.push(Literal(Op::Close));
        }
        V::Fun(kv) => {
            let shape = Shape::of(&kv.iter().map(|(k, _)| k).collect::<Vec<_>>());
            out.push(open(match shape {
                Shape::Seq => abi::KIND_SEQ,
                Shape::Rec => abi::KIND_REC,
                Shape::Fun => abi::KIND_FUN,
            }));
            for (k, x) in kv {
                match (shape, k) {
                    (Shape::Seq, _) => {}
                    (Shape::Rec, Value::Str(name)) => {
                        out.push(Literal(Op::Field(name.to_string())))
                    }
                    _ => constant(k, out),
                }
                stage(g, cx, x, out)?;
            }
            out.push(Literal(Op::Close));
        }
        V::Rec(fs) => {
            out.push(open(abi::KIND_REC));
            for (name, x) in fs {
                out.push(Literal(Op::Field(name.clone())));
                stage(g, cx, x, out)?;
            }
            out.push(Literal(Op::Close));
        }
        V::Tup(xs) => {
            out.push(open(abi::KIND_SEQ));
            for x in xs {
                stage(g, cx, x, out)?;
            }
            out.push(Literal(Op::Close));
        }
        _ => return Err("unprintable successor".into()),
    }
    Ok(())
}

fn calls(
    b: &mut BlockBuilder<'_, '_>,
    v: &Values,
    ops: &[Call],
    strings: &mut Vec<String>,
) -> R<()> {
    for op in ops {
        let mut string = |s: &String| -> R<Val> {
            let i = u32::try_from(strings.len())
                .map_err(|_| BuildError::CapacityOverflow("visitor strings"))?;
            strings.push(s.clone());
            Ok(Val::u32(i))
        };
        let (host, arg) = match op {
            Call::When(cond, body) => {
                b.if_then(v.cond(cond)?, |b| calls(b, v, body, strings))?;
                continue;
            }
            Call::Scalar(h, r) => (
                *h,
                v.value(
                    r,
                    match h {
                        Host::VisitInt => IrTy::Int(Int::I64),
                        Host::VisitBool => IrTy::Bool,
                        _ => U32,
                    },
                )?,
            ),
            Call::Literal(o) => match o {
                Op::Int(i) => (Host::VisitInt, Val::i64(*i)),
                Op::Bool(x) => (Host::VisitBool, Val::bool(*x)),
                Op::Open(k) => (Host::VisitOpen, Val::u32(*k)),
                Op::Close => {
                    b.host_stmt(Host::VisitClose, vec![])?;
                    continue;
                }
                Op::Field(s) => (Host::VisitField, string(s)?),
                Op::String(s) => (Host::VisitString, string(s)?),
                Op::ModelValue(s) => (Host::VisitModelValue, string(s)?),
            },
        };
        b.host_stmt(host, vec![arg])?;
    }
    Ok(())
}

fn roots<'a>(ops: &'a [Call], out: &mut Vec<&'a str>) {
    for op in ops {
        match op {
            Call::Scalar(_, r) => out.push(r.as_str()),
            Call::When(r, body) => {
                out.push(r.as_str());
                roots(body, out);
            }
            Call::Literal(_) => {}
        }
    }
}

pub(super) fn build(m: &Model, words: u64, depth: u64, trace: &mut PrunedTrace) -> R<()> {
    let mut out = ModuleBuilder::new();
    out.meta_mut().words = words;
    out.func("pruned_var", IrTy::Unit, false, |f| {
        let s = f.param("s", array(words), Pass::Ref)?;
        let k = f.param("k", U32, Pass::Value)?;
        let it = f.param("it", array(depth.max(1)), Pass::Ref)?;
        let i = f.param("i", U64, Pass::Value)?;
        f.body().switch(k.get(), |sw| {
            for (slot, sl) in m.slots.iter().enumerate() {
                let Some(sh) = &sl.shown else { continue };
                sw.arm(&[slot as i128], |b| {
                    b.switch(i.get(), |vars| {
                        for (index, (name, _)) in m.layout.vars.iter().enumerate() {
                            let Ok(shown) = &sh.vars[name] else { continue };
                            // an empty visit reports an undecodable value only if the trace needs it
                            let Ok(ops) = &shown.calls else { continue };
                            vars.arm(&[index as i128], |b| {
                                let mut refs = vec![];
                                roots(ops, &mut refs);
                                let values = Values::with_cursor(Some(it.get())).extend(
                                    b,
                                    s.get(),
                                    None,
                                    &plan::needed(&sh.stmts, &refs),
                                )?;
                                calls(b, &values, ops, &mut trace.strings)?;
                                b.ret_unit()
                            })?;
                        }
                        vars.default(|b| b.ret_unit())
                    })
                })?;
            }
            sw.default(|b| b.ret_unit())
        })
    })?;
    trace.funcs = out.finish()?.funcs;
    Ok(())
}
