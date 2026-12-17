//! The decoders of the states a CONSTRAINT or ACTION_CONSTRAINT prunes, which a counterexample
//! ending at one prints ([`PrunedTrace`])
//!
//! The walk stores every successor in its packed form before the constraint decides, so a
//! pruned successor is one the layout holds: `pruned_var` rebuilds it from its parent through
//! `pruned_build`, the trace module's own copy of `build`, reads the variable into its register
//! form and visits it in TLC's order. A function visits as a sequence, a record or a plain
//! function by its domain at run time, as TLC prints it. A pruned initial state is known at
//! compile time and visits from its canonical values

use std::collections::HashMap;

use warpspec_lir::build::abi::build_outcome;
use warpspec_lir::build::{BlockBuilder, ModuleBuilder, StagedArg, StagedVal, TypedVal};
use warpspec_lir::ir::{HostFn, Int, Pass, PrunedTrace, Ty, VisitOp};
use warpspec_value::canon::{CanonValue, Node, Read, Reader, to_tlc_string};

use super::rep::{Kind, Rep};
use super::stop::{LR, bug, carry};
use super::walk::{Lowering, Role, u64v};
use super::{U32, slot_fn, words_ty};
use crate::pipeline::core_ir::CoreProgram;

/// The strings the visitor calls name, by index
#[derive(Default)]
struct Strings {
    list: Vec<String>,
    index: HashMap<String, u32>,
}

impl Strings {
    fn add(&mut self, s: String) -> LR<()> {
        if !self.index.contains_key(&s) {
            let i = u32::try_from(self.list.len())
                .or_else(|_| bug("more visitor strings than a u32 holds"))?;
            self.index.insert(s.clone(), i);
            self.list.push(s);
        }
        Ok(())
    }

    fn get(&self, s: &str) -> LR<StagedVal> {
        match self.index.get(s) {
            Some(&i) => Ok(StagedVal::u32(i)),
            None => bug(format!("a visitor string {s:?} not collected")),
        }
    }
}

/// What a visitor call names for the atom `v`: its string, or its model value's name
fn atom_text(v: &CanonValue) -> String {
    match v.node() {
        Node::Str(s) => Reader.str_text(s).to_owned(),
        _ => to_tlc_string(&Reader, v),
    }
}

/// The decoders of the model's pruned states: `init` gives the values of each pruned initial
/// state in `meta.init_pruned`'s order. A model calling the checker's runtime has none, as
/// rebuilding its pruned successor would do its effects again
pub fn pruned_trace(
    l: &Lowering<'_>,
    program: &CoreProgram,
    words: u64,
    runtime: bool,
    init: &[&[CanonValue]],
) -> LR<Result<PrunedTrace, String>> {
    if runtime {
        return Ok(Err(
            "a pruned successor of a model that calls the checker's runtime, which rebuilding \
             it would call again"
                .into(),
        ));
    }
    let mut strings = Strings::default();
    for k in [Kind::Str, Kind::Model] {
        for v in l.u.values(k) {
            strings.add(atom_text(v))?;
        }
    }
    for r in l.var_reps {
        field_names(r, &mut strings)?;
    }
    let mut out = ModuleBuilder::new();
    out.meta_mut().words = words;
    slot_fn(&mut out, l, program, words, Role::Build, "pruned_build")?;
    let visit = Visit {
        l,
        strings: &strings,
    };
    carry(|held| {
        out.func("pruned_var", Ty::Unit, false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let k = f.param("k", U32, Pass::Value)?;
            let it = f.param("it", words_ty(1), Pass::Ref)?;
            let i = f.param("i", Ty::Int(Int::U64), Pass::Value)?;
            let mut b = f.body();
            let t = b.let_val("t", s.get())?;
            let cur = b.let_val("cur", it.get())?;
            let built = b.call(
                "pruned_build",
                vec![
                    StagedArg::local_ref(&s),
                    StagedArg::local_ref(&t),
                    StagedArg::value(k.get()),
                    StagedArg::local_ref(&cur),
                ],
            )?;
            // a rebuild that is not the pruned successor decodes to no value: the visitor
            // call names a string past the table, which the decoder refuses as an error
            let outcome = build_outcome(TypedVal::from_val(built)?).into_val();
            b.guard(
                outcome.eq(StagedVal::u32(warpspec_abi::CONSTRAINED))?,
                |b| {
                    b.host_stmt(HostFn::VisitString, vec![StagedVal::u32(u32::MAX)])?;
                    b.ret_unit()
                },
            )?;
            b.switch(i.get(), |vars| {
                for (j, (field, rep)) in l.fields.iter().zip(l.var_reps).enumerate() {
                    let t = t.clone();
                    vars.arm(&[j as i128], |b| {
                        let x = held.hold(field.read(&t.get(), rep, l.u))?;
                        let x = b.let_val("shown", x)?;
                        held.hold(visit.rep(b, x.get(), rep))?;
                        b.ret_unit()
                    })?;
                }
                vars.default(|b| b.ret_unit())
            })
        })
    })?;
    let mut trace = PrunedTrace {
        funcs: out.finish()?.funcs,
        strings: strings.list,
        init: Vec::new(),
    };
    for (j, vals) in init.iter().enumerate() {
        for (i, v) in vals.iter().enumerate() {
            let mut ops = Vec::new();
            constant_ops(v, &mut ops);
            trace.init.push(((j, i), ops));
        }
    }
    Ok(Ok(trace))
}

/// Collects the record field names form `r` visits
fn field_names(r: &Rep, out: &mut Strings) -> LR<()> {
    match r {
        Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) => Ok(()),
        Rep::Tuple(xs) => xs.iter().try_for_each(|x| field_names(x, out)),
        Rep::Record(fs) => fs.iter().try_for_each(|(n, x)| {
            out.add(n.clone())?;
            field_names(x, out)
        }),
        Rep::Fun(_, x) | Rep::Seq(x, _) => field_names(x, out),
    }
}

/// The visitor calls that decode `v`, as TLC prints it
fn constant_ops(v: &CanonValue, out: &mut Vec<VisitOp>) {
    match v.node() {
        Node::Bool(b) => out.push(VisitOp::Bool(b)),
        Node::Int(i) => out.push(VisitOp::Int(i64::from(i))),
        Node::Str(s) => out.push(VisitOp::String(Reader.str_text(s).to_owned())),
        Node::Model(_) => out.push(VisitOp::ModelValue(to_tlc_string(&Reader, v))),
        Node::Set(xs) | Node::Seq(xs) => {
            let kind = if matches!(v.node(), Node::Set(_)) {
                warpspec_abi::KIND_SET
            } else {
                warpspec_abi::KIND_SEQ
            };
            out.push(VisitOp::Open(kind));
            xs.iter().for_each(|x| constant_ops(x, out));
            out.push(VisitOp::Close);
        }
        Node::Rec(fs) => {
            out.push(VisitOp::Open(warpspec_abi::KIND_REC));
            for (n, x) in fs {
                out.push(VisitOp::Field(Reader.str_text(n).to_owned()));
                constant_ops(x, out);
            }
            out.push(VisitOp::Close);
        }
        Node::Fun(kvs) => {
            out.push(VisitOp::Open(warpspec_abi::KIND_FUN));
            for (k, x) in kvs {
                constant_ops(k, out);
                constant_ops(x, out);
            }
            out.push(VisitOp::Close);
        }
    }
}

/// The visitor calls of a register value
struct Visit<'a> {
    l: &'a Lowering<'a>,
    strings: &'a Strings,
}

impl Visit<'_> {
    fn host(b: &mut BlockBuilder<'_, '_>, f: HostFn, args: Vec<StagedVal>) -> LR<()> {
        Ok(b.host_stmt(f, args)?)
    }

    fn open(b: &mut BlockBuilder<'_, '_>, kind: u32) -> LR<()> {
        Self::host(b, HostFn::VisitOpen, vec![StagedVal::u32(kind)])
    }

    fn close(b: &mut BlockBuilder<'_, '_>) -> LR<()> {
        Self::host(b, HostFn::VisitClose, vec![])
    }

    /// The member at universe position `j` of kind `k`, known at compile time
    fn member(&self, b: &mut BlockBuilder<'_, '_>, k: Kind, j: usize) -> LR<()> {
        let Some(v) = self.l.u.values(k).get(j) else {
            return bug("a member past its universe");
        };
        match (k, v.node()) {
            (Kind::Bool, Node::Bool(x)) => {
                Self::host(b, HostFn::VisitBool, vec![StagedVal::bool(x)])
            }
            (Kind::Int, Node::Int(i)) => {
                Self::host(b, HostFn::VisitInt, vec![StagedVal::i64(i64::from(i))])
            }
            (Kind::Str, _) => {
                let s = self.strings.get(&atom_text(v))?;
                Self::host(b, HostFn::VisitString, vec![s])
            }
            (Kind::Model, _) => {
                let s = self.strings.get(&atom_text(v))?;
                Self::host(b, HostFn::VisitModelValue, vec![s])
            }
            _ => bug("a universe member of another kind"),
        }
    }

    /// Whether bit `j` of `mask` is set
    fn bit(mask: &StagedVal, j: usize) -> LR<StagedVal> {
        Ok(mask
            .clone()
            .shift_right(u64v(j as u64))?
            .bit_and(u64v(1))?
            .ne(u64v(0))?)
    }

    /// Visits `x`, in the register form `rep`
    fn rep(&self, b: &mut BlockBuilder<'_, '_>, x: StagedVal, rep: &Rep) -> LR<()> {
        let u = self.l.u;
        match rep {
            Rep::Bool => Self::host(b, HostFn::VisitBool, vec![x]),
            Rep::Int => Self::host(b, HostFn::VisitInt, vec![x]),
            Rep::Atom(k) => {
                let host = if *k == Kind::Str {
                    HostFn::VisitString
                } else {
                    HostFn::VisitModelValue
                };
                let names = u
                    .values(*k)
                    .iter()
                    .map(|v| self.strings.get(&atom_text(v)))
                    .collect::<LR<Vec<_>>>()?;
                if names.is_empty() {
                    return bug("an atom of an empty universe");
                }
                let table = StagedVal::array(Ty::Int(Int::U32), names)?;
                let name = table.index(x.cast(Int::U64)?)?;
                Self::host(b, host, vec![name])
            }
            Rep::Set(k) => {
                Self::open(b, warpspec_abi::KIND_SET)?;
                for j in 0..u.values(*k).len() {
                    let on = Self::bit(&x, j)?;
                    carry(|held| b.if_then(on, |b| held.hold(self.member(b, *k, j))))?;
                }
                Self::close(b)
            }
            Rep::Tuple(rs) => {
                Self::open(b, warpspec_abi::KIND_SEQ)?;
                for (i, r) in rs.iter().enumerate() {
                    self.rep(b, x.clone().field(i as u32)?, r)?;
                }
                Self::close(b)
            }
            Rep::Record(fs) => {
                let order = self.l.record_order(fs)?;
                Self::open(b, warpspec_abi::KIND_REC)?;
                for j in order {
                    let (n, r) = &fs[j];
                    let name = self.strings.get(n)?;
                    Self::host(b, HostFn::VisitField, vec![name])?;
                    self.rep(b, x.clone().field(j as u32)?, r)?;
                }
                Self::close(b)
            }
            Rep::Seq(e, cap) => {
                Self::open(b, warpspec_abi::KIND_SEQ)?;
                let n = b.let_val("len", x.clone().field(0)?)?;
                let elems = x.field(1)?;
                for j in 0..u64::from(*cap) {
                    let elem = elems.clone().index(u64v(j))?;
                    let shown = u64v(j).lt(n.get())?;
                    carry(|held| b.if_then(shown, |b| held.hold(self.rep(b, elem, e))))?;
                }
                Self::close(b)
            }
            Rep::Fun(k, r) => self.function(b, x, *k, r),
        }
    }

    /// Visits the function `x` on keys of kind `k` as TLC prints it: a sequence when its
    /// domain is `1..n` (the empty function too), a record when it is a nonempty set of
    /// strings, and a function otherwise
    fn function(&self, b: &mut BlockBuilder<'_, '_>, x: StagedVal, k: Kind, r: &Rep) -> LR<()> {
        let u = self.l.u;
        let keys = u.values(k);
        let mask = b.let_val("keys", x.clone().field(0)?)?;
        let range = b.let_val("range", x.field(1)?)?;
        let elem = |j: usize| -> LR<StagedVal> { Ok(range.get().index(u64v(j as u64))?) };
        // the universe positions of 1, 2, ... while each is in the universe
        let ones: Vec<usize> = match k {
            Kind::Int => (1i32..)
                .map_while(|i| u.index(&self.l.tree.int(i)))
                .collect(),
            Kind::Bool | Kind::Str | Kind::Model => Vec::new(),
        };
        let mut seq = mask.get().eq(u64v(0))?;
        let mut prefix = 0u64;
        for &g in &ones {
            prefix |= 1 << g;
            seq = seq.or(mask.get().eq(u64v(prefix))?)?;
        }
        let as_seq = |b: &mut BlockBuilder<'_, '_>| -> LR<()> {
            Self::open(b, warpspec_abi::KIND_SEQ)?;
            for &g in &ones {
                let on = Self::bit(&mask.get(), g)?;
                let v = elem(g)?;
                carry(|held| b.if_then(on, |b| held.hold(self.rep(b, v, r))))?;
            }
            Self::close(b)
        };
        let as_keyed = |b: &mut BlockBuilder<'_, '_>| -> LR<()> {
            let record = k == Kind::Str;
            Self::open(
                b,
                if record {
                    warpspec_abi::KIND_REC
                } else {
                    warpspec_abi::KIND_FUN
                },
            )?;
            for (j, key) in keys.iter().enumerate() {
                let on = Self::bit(&mask.get(), j)?;
                let v = elem(j)?;
                carry(|held| {
                    b.if_then(on, |b| {
                        if record {
                            let name = held.hold(self.strings.get(&atom_text(key)))?;
                            b.host_stmt(HostFn::VisitField, vec![name])?;
                        } else {
                            held.hold(self.member(b, k, j))?;
                        }
                        held.hold(self.rep(b, v, r))
                    })
                })?;
            }
            Self::close(b)
        };
        carry(|held| b.if_else(seq, |b| held.hold(as_seq(b)), |b| held.hold(as_keyed(b))))
    }
}
