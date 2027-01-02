//! Decoders for packed states and for states a CONSTRAINT or ACTION_CONSTRAINT prunes
//! ([`PrunedTrace`])
//!
//! The walk stores every successor in its packed form before the constraint decides, so a
//! pruned successor is one the layout holds: `pruned_var` rebuilds it from its parent through
//! `build`, reads the variable into its register form and visits it in TLC's order.
//! A function visits as a sequence, a record or a plain
//! function by its domain at run time, as TLC prints it. A pruned initial state is known at
//! compile time and visits from its canonical values

use std::collections::HashMap;

use warpspec_lir::build::abi::build_outcome;
use warpspec_lir::build::state::Leaf;
use warpspec_lir::build::{
    BlockBuilder, INVALID_VISIT, ModuleBuilder, StagedArg, StagedVal, TypedVal,
};
use warpspec_lir::ir::{HostFn, Int, Pass, PrunedTrace, Ty, VisitOp};
use warpspec_sema::startup::ActionArgs;
use warpspec_trace::{
    Layout, Val,
    layout::{Dom, Lay, Map, Pos, Ty as Packed, Var},
};
use warpspec_value::canon::{CanonValue, Node, Read, Reader, to_tlc_string};
use warpspec_value::text::is_name;

use super::mask;
use super::rep::{Keys, Kind, Rep, index};
use super::state::{Field, Length};
use super::stop::{LR, bug, carry};
use super::walk::{Lowering, u64v};
use super::{ExecutableSlot, U32, words_ty};
use crate::pipeline::{DeclineReason, StateSchema};

/// Build the decoder from the exact leaves checked by [Field::of]
pub(super) fn layout(
    l: &Lowering<'_>,
    schema: &StateSchema,
    slots: &[ExecutableSlot<'_>],
) -> LR<Layout> {
    if schema.vars.len() != l.fields.len() || l.fields.len() != l.var_reps.len() {
        return bug("decoder variable count disagrees with the packed layout");
    }
    let mut decoder = Decoder {
        univs: Vec::new(),
        l,
    };
    let vars = schema
        .vars
        .iter()
        .zip(l.fields)
        .zip(l.var_reps)
        .map(|((var, field), rep)| {
            Ok(Var {
                name: var.name.clone(),
                lay: decoder.field(field, rep)?,
            })
        })
        .collect::<LR<_>>()?;
    let slots = slots
        .iter()
        .map(|slot| {
            let name = &slot.source.name;
            let args = match &slot.source.args {
                ActionArgs::None => return Ok(name.clone()),
                ActionArgs::Operator(s) => s.clone(),
                ActionArgs::Values(xs) => xs
                    .iter()
                    .map(|x| {
                        x.as_ref()
                            .map(|v| to_tlc_string(&Reader, v))
                            .map_err(|err| DeclineReason::StartupAdmission {
                                slot: name.clone(),
                                err: err.clone(),
                            })
                    })
                    .collect::<Result<Vec<_>, _>>()?
                    .join(", "),
            };
            Ok(format!("{name}({args})"))
        })
        .collect::<LR<_>>()?;
    let words =
        usize::try_from(schema.state_words).or_else(|_| bug("state too wide for decoder"))?;
    Layout::new(words, vars, slots, decoder.univs).or_else(|e| bug(e.to_string()))
}

fn pos(leaf: Option<Leaf>) -> LR<Pos> {
    // a constant at an exact word boundary need not address the next word
    let Some(p) = leaf else {
        return Ok(Pos {
            word: 0,
            off: 0,
            width: 0,
        });
    };
    Ok(Pos {
        word: usize::try_from(p.word()).or_else(|_| bug("state word past usize"))?,
        off: p.off(),
        width: p.width(),
    })
}

/// An enum index can select a whole value, not just a scalar
fn constant(v: &CanonValue) -> Val {
    match v.node() {
        Node::Int(i) => Val::Int(i64::from(i)),
        Node::Bool(b) => Val::Bool(b),
        Node::Str(_) => Val::Str(atom_text(v)),
        Node::Model(_) => Val::Model(atom_text(v)),
        Node::Set(xs) | Node::Unsorted(xs) => Val::Set(xs.iter().map(constant).collect()),
        Node::Seq(xs) => Val::Seq(xs.iter().map(constant).collect()),
        Node::Rec([]) => Val::Seq(Vec::new()),
        Node::Rec(fs) if fs.iter().all(|(n, _)| is_name(n.as_str())) => Val::Rec(
            fs.iter()
                .map(|(n, x)| (n.as_str().to_owned(), constant(x)))
                .collect(),
        ),
        Node::Rec(fs) => Val::Fun(
            fs.iter()
                .map(|(n, x)| (Val::Str(n.as_str().to_owned()), constant(x)))
                .collect(),
        ),
        Node::Fun(xs) => Val::Fun(xs.iter().map(|(k, x)| (constant(k), constant(x))).collect()),
    }
}

struct Decoder<'a, 'm> {
    univs: Vec<Vec<Val>>,
    l: &'a Lowering<'m>,
}

impl Decoder<'_, '_> {
    fn universe<'v>(&mut self, values: impl Iterator<Item = &'v CanonValue>) -> usize {
        let members = values.map(constant).collect::<Vec<_>>();
        if let Some(i) = self.univs.iter().position(|u| *u == members) {
            return i;
        }
        self.univs.push(members);
        self.univs.len() - 1
    }

    /// The string and model value universes in TLC's order: equal-length record domains
    /// compare by the ranks of their field names, and records on one domain by their values,
    /// model values among them, wherever a set of such records is checked for its order
    fn names(&mut self) {
        if !self.l.u.values(Kind::Str).is_empty() {
            self.universe(self.l.u.values(Kind::Str).iter());
        }
        if !self.l.u.values(Kind::Model).is_empty() {
            self.universe(self.l.u.values(Kind::Model).iter());
        }
    }

    fn field(&mut self, f: &Field, rep: &Rep) -> LR<Lay> {
        let leaf = |p, ty| Ok(Lay::Leaf { at: pos(p)?, ty });
        match (f, rep) {
            (Field::Handle(p), _) => {
                self.names();
                leaf(Some(*p), Packed::Handle)
            }
            (Field::Bool(p), _) => leaf(Some(*p), Packed::Bool),
            (Field::Int { leaf: p, min, max }, _) => leaf(*p, Packed::Range { lo: *min, hi: *max }),
            (Field::Enum { leaf: p, values }, r) => {
                if matches!(r, Rep::Variants(_)) {
                    self.names();
                }
                leaf(
                    *p,
                    Packed::Enum {
                        univ: self.universe(values.all()),
                    },
                )
            }
            (Field::BitSet { leaves, universe }, r) => {
                // a set of record alternatives a sparse set holds is ordered among its
                // neighbours by its members' field names
                let member = match r {
                    Rep::Members(e, _) => Some(&**e),
                    Rep::Mask(id) => Some(self.l.u.universe(*id).rep()),
                    _ => None,
                };
                if matches!(member, Some(Rep::Variants(_))) {
                    self.names();
                }
                let univ = self.universe(universe.iter());
                match leaves.as_slice() {
                    [] | [_] => leaf(
                        leaves.first().copied(),
                        Packed::Set {
                            univ,
                            len: u32::try_from(universe.len()).or_else(|_| bug("set past u32"))?,
                        },
                    ),
                    leaves => Ok(Lay::Set {
                        univ,
                        chunks: leaves.iter().map(|l| pos(Some(*l))).collect::<LR<_>>()?,
                    }),
                }
            }
            (Field::Tuple(fs), Rep::Tuple(rs)) => {
                if fs.len() != rs.len() {
                    return bug("tuple field count mismatch");
                }
                let xs = fs
                    .iter()
                    .zip(rs)
                    .map(|(f, r)| self.field(f, r))
                    .collect::<LR<Vec<_>>>()?;

                Ok(Lay::Map(Map::Seq(xs)))
            }
            (Field::Record(fs), Rep::Record(rs)) => {
                if fs.len() != rs.len() {
                    return bug("record field count mismatch");
                }
                if rs.is_empty() {
                    return Ok(Lay::Map(Map::Seq(Vec::new())));
                }
                let mut out = Vec::new();
                for i in self.l.record_order(rs)? {
                    let (name, r) = &rs[i];
                    let Some((_, field)) = fs.iter().find(|(n, _)| n == name) else {
                        return bug("missing record field");
                    };
                    out.push((name.clone(), self.field(field, r)?));
                }
                if out.iter().all(|(name, _)| is_name(name)) {
                    Ok(Lay::Map(Map::Rec(out)))
                } else {
                    Ok(Lay::Map(Map::Fun(
                        out.into_iter()
                            .map(|(name, lay)| (Val::Str(name), lay))
                            .collect(),
                    )))
                }
            }
            (Field::Fun { keys, range }, Rep::Fun(k, r)) => {
                if keys.len() != range.len() {
                    return bug("function domain and range count mismatch");
                }
                let xs = range
                    .iter()
                    .map(|x| self.field(x, r))
                    .collect::<LR<Vec<_>>>()?;
                let map = if keys.iter().enumerate().all(
                    |(i, key)| matches!(key.node(), Node::Int(n) if usize::try_from(n) == Ok(i + 1)),
                ) {
                    Map::Seq(xs)
                } else if *k == Keys::Scalar(Kind::Str)
                    && !keys.is_empty()
                    && keys.iter().all(|key| is_name(&atom_text(key)))
                {
                    Map::Rec(keys.iter().map(atom_text).zip(xs).collect())
                } else {
                    Map::Fun(
                        keys.iter()
                            .zip(xs)
                            .map(|(k, x)| (constant(k), x))
                            .collect(),
                    )
                };
                Ok(Lay::Map(map))
            }
            (
                Field::Map {
                    present,
                    universe,
                    range,
                },
                Rep::Fun(_, r),
            ) => {
                let mut val = None;
                let mut vals = Vec::with_capacity(range.len());
                for x in range {
                    let Lay::Leaf { at, ty } = self.field(x, r)? else {
                        return bug("a map whose values take more than one leaf");
                    };
                    if val.get_or_insert_with(|| ty.clone()) != &ty {
                        return bug("a map whose values are packed in different forms");
                    }
                    vals.push(at);
                }
                let Some(val) = val else {
                    return bug("a map over no key");
                };
                Ok(Lay::Dom {
                    dom: Dom {
                        univ: self.universe(universe.iter()),
                        names: universe
                            .iter()
                            .map(|k| Kind::of_value(k) == Some(Kind::Str) && is_name(&atom_text(k)))
                            .collect(),
                        val,
                    },
                    chunks: present.iter().map(|l| pos(Some(*l))).collect::<LR<_>>()?,
                    vals,
                })
            }
            (Field::Seq { len, elems }, Rep::Seq(r, _)) => {
                let elems = elems.iter().map(|x| self.field(x, r)).collect::<LR<_>>()?;
                Ok(match len {
                    Length::Stored(leaf) => Lay::Sequence {
                        len: pos(Some(*leaf))?,
                        elems,
                    },
                    Length::Fixed(_) => Lay::Map(Map::Seq(elems)),
                })
            }
            (Field::Sparse { count, elems }, Rep::Members(r, _)) => {
                // the slots are sorted among themselves, and comparing two elements may compare
                // the strings or model values any of them holds, however deep
                self.names();
                Ok(Lay::Members {
                    count: pos(*count)?,
                    elems: elems.iter().map(|x| self.field(x, r)).collect::<LR<_>>()?,
                })
            }
            _ => bug("decoder field disagrees with its representation"),
        }
    }
}

/// The strings the visitor calls name, by index
#[derive(Default)]
struct Strings {
    list: Vec<String>,
    index: HashMap<String, u32>,
}

impl Strings {
    fn add(&mut self, s: String) -> LR<()> {
        if !self.index.contains_key(&s) {
            let Some(i) = u32::try_from(self.list.len())
                .ok()
                .filter(|&i| i != INVALID_VISIT)
            else {
                return bug("more strings than the visitor index holds");
            };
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

/// Why a model has no decoders of its pruned states
#[derive(Clone, Copy, Debug)]
pub(super) enum Withheld {
    /// Rebuilding a pruned successor would do its effects again
    Runtime,
    /// A pruned state may hold a set TLC never built, whose bits say nothing
    Unbuilt,
}

impl std::fmt::Display for Withheld {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Runtime => {
                "a pruned successor of a model that calls the checker's runtime, which rebuilding \
                 it would call again"
            }
            Self::Unbuilt => "a pruned state holding a set TLC has not built",
        })
    }
}

/// The decoders of the model's pruned states: `init` gives the values of each pruned initial
/// state in `PrunedCodes::init`'s order
pub(super) fn pruned_trace(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    words: u64,
    withheld: Option<Withheld>,
    init: &[&[Option<CanonValue>]],
) -> LR<Result<PrunedTrace, String>> {
    let init = init
        .iter()
        .map(|vals| vals.iter().map(Option::as_ref).collect());
    let init: Option<Vec<Vec<&CanonValue>>> = init.collect();
    let (init, why) = match (init, withheld) {
        (Some(init), None) => (init, None),
        (None, _) => (Vec::new(), Some(Withheld::Unbuilt)),
        (Some(_), why) => (Vec::new(), why),
    };
    if let Some(why) = why {
        return Ok(Err(why.to_string()));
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
    for key in l.u.compound_keys().chain(l.u.listed_values()) {
        constant_names(key, &mut strings)?;
    }
    let visit = Visit {
        l,
        strings: &strings,
    };
    let decoder = carry(|held| {
        out.pruned_var(|f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let k = f.param("k", U32, Pass::Value)?;
            let it = f.param("it", words_ty(1), Pass::Ref)?;
            let i = f.param("i", Ty::Int(Int::U64), Pass::Value)?;
            let mut b = f.body();
            let t = b.let_val("t", s.get())?;
            let cur = b.let_val("cur", it.get())?;
            let built = b.call(
                "build",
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
                    b.host_stmt(HostFn::VisitString, vec![StagedVal::u32(INVALID_VISIT)])?;
                    b.ret_unit()
                },
            )?;
            b.switch(i.get(), |vars| {
                for (j, (field, rep)) in l.fields.iter().zip(l.var_reps).enumerate() {
                    let t = t.clone();
                    vars.arm(&[j as i128], |b| {
                        let x = held.hold(field.read(b, &t.get(), rep, l.u))?;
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
        funcs: vec![decoder],
        strings: strings.list,
        init: Vec::new(),
    };
    for (j, vals) in init.iter().enumerate() {
        for (i, v) in vals.iter().enumerate() {
            let mut ops = Vec::new();
            constant_ops(constant(v), &mut ops);
            trace.init.push(((j, i), ops));
        }
    }
    Ok(Ok(trace))
}

/// Collects the record field names form `r` visits
fn field_names(r: &Rep, out: &mut Strings) -> LR<()> {
    match r {
        // a listed member's names are collected with its value
        Rep::Handle | Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) | Rep::Mask(_) => Ok(()),
        Rep::Variants(xs) | Rep::Tuple(xs) => xs.iter().try_for_each(|x| field_names(x, out)),
        Rep::Record(fs) => fs.iter().try_for_each(|(n, x)| {
            out.add(n.clone())?;
            field_names(x, out)
        }),
        Rep::Members(x, _) | Rep::Fun(_, x) | Rep::Graph(_, x, _) | Rep::Seq(x, _) => {
            field_names(x, out)
        }
    }
}

/// Collects the strings and field names visiting the constant `v` names
fn constant_names(v: &CanonValue, out: &mut Strings) -> LR<()> {
    match v.node() {
        Node::Bool(_) | Node::Int(_) => Ok(()),
        Node::Str(_) | Node::Model(_) => out.add(atom_text(v)),
        Node::Set(xs) | Node::Unsorted(xs) | Node::Seq(xs) => {
            xs.iter().try_for_each(|x| constant_names(x, out))
        }
        Node::Rec(fs) => fs.iter().try_for_each(|(n, x)| {
            out.add(n.as_str().to_owned())?;
            constant_names(x, out)
        }),
        Node::Fun(kv) => kv.iter().try_for_each(|(k, x)| {
            constant_names(k, out)?;
            constant_names(x, out)
        }),
    }
}

/// The visitor calls that decode `v`, as TLC prints it
fn constant_ops(v: Val, out: &mut Vec<VisitOp>) {
    let list = |kind, xs: Vec<Val>, out: &mut Vec<VisitOp>| {
        out.push(VisitOp::Open(kind));
        xs.into_iter().for_each(|x| constant_ops(x, out));
        out.push(VisitOp::Close);
    };
    match v {
        Val::Bool(b) => out.push(VisitOp::Bool(b)),
        Val::Int(i) => out.push(VisitOp::Int(i)),
        Val::Str(s) => out.push(VisitOp::String(s)),
        Val::Model(s) => out.push(VisitOp::ModelValue(s)),
        Val::Set(xs) => list(warpspec_abi::KIND_SET, xs, out),
        Val::Seq(xs) => list(warpspec_abi::KIND_SEQ, xs, out),
        Val::Rec(fs) => {
            out.push(VisitOp::Open(warpspec_abi::KIND_REC));
            for (name, x) in fs {
                out.push(VisitOp::Field(name));
                constant_ops(x, out);
            }
            out.push(VisitOp::Close);
        }
        Val::Fun(kvs) => {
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

    /// The function key or set member `v`, known at compile time
    fn key(&self, b: &mut BlockBuilder<'_, '_>, v: &CanonValue) -> LR<()> {
        let mut ops = Vec::new();
        constant_ops(constant(v), &mut ops);
        for op in ops {
            match op {
                VisitOp::Open(kind) => Self::open(b, kind)?,
                VisitOp::Close => Self::close(b)?,
                VisitOp::Bool(x) => Self::host(b, HostFn::VisitBool, vec![StagedVal::bool(x)])?,
                VisitOp::Int(i) => Self::host(b, HostFn::VisitInt, vec![StagedVal::i64(i)])?,
                VisitOp::String(s) => {
                    Self::host(b, HostFn::VisitString, vec![self.strings.get(&s)?])?;
                }
                VisitOp::ModelValue(s) => {
                    Self::host(b, HostFn::VisitModelValue, vec![self.strings.get(&s)?])?;
                }
                VisitOp::Field(s) => {
                    Self::host(b, HostFn::VisitField, vec![self.strings.get(&s)?])?;
                }
            }
        }
        Ok(())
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
        let x = b.share("shown", x)?;
        let u = self.l.u;
        match rep {
            Rep::Handle => Self::host(b, HostFn::VisitHandle, vec![x]),
            Rep::Bool => Self::host(b, HostFn::VisitBool, vec![x]),
            Rep::Int => Self::host(b, HostFn::VisitInt, vec![x]),
            Rep::Atom(k) => {
                let names = u
                    .values(*k)
                    .iter()
                    .map(|v| self.strings.get(&atom_text(v)))
                    .collect::<LR<Vec<_>>>()?;
                if names.is_empty() {
                    return bug("an atom of an empty universe");
                }
                // the Rust visitor takes a static string, not a runtime string index
                b.switch_unit(x, |cases| {
                    for (j, name) in names.into_iter().enumerate() {
                        let host = if matches!(u.values(*k)[j].node(), Node::Str(_)) {
                            HostFn::VisitString
                        } else {
                            HostFn::VisitModelValue
                        };
                        cases.arm(&[j as i128], |b| b.host_stmt(host, vec![name]))?;
                    }
                    cases.default(|b| {
                        b.host_stmt(HostFn::VisitString, vec![StagedVal::u32(INVALID_VISIT)])
                    })
                })?;
                Ok(())
            }
            Rep::Set(k) => {
                Self::open(b, warpspec_abi::KIND_SET)?;
                for j in 0..u.values(*k).len() {
                    let on = Self::bit(&x, j)?;
                    carry(|held| b.if_then(on, |b| held.hold(self.member(b, *k, j))))?;
                }
                Self::close(b)
            }
            Rep::Mask(id) => {
                Self::open(b, warpspec_abi::KIND_SET)?;
                for (j, v) in u.universe(*id).values().iter().enumerate() {
                    let on = mask::has(rep, x.clone(), &u64v(j as u64))?;
                    carry(|held| b.if_then(on, |b| held.hold(self.key(b, v))))?;
                }
                Self::close(b)
            }
            Rep::Members(e, _) => {
                Self::open(b, warpspec_abi::KIND_SET)?;
                carry(|held| {
                    b.for_range_val("j", u64v(0), x.clone().field(0)?, |b, j| {
                        held.hold(self.rep(b, x.field(1)?.index(j)?, e))
                    })
                })?;
                Self::close(b)
            }
            Rep::Tuple(rs) => {
                Self::open(b, warpspec_abi::KIND_SEQ)?;
                for (i, r) in rs.iter().enumerate() {
                    self.rep(b, x.clone().field(index(i)?)?, r)?;
                }
                Self::close(b)
            }
            Rep::Variants(rows) => carry(|held| {
                b.switch_unit(x.clone().field(0)?, |cases| {
                    for (tag, row) in rows.iter().enumerate() {
                        cases.arm(&[tag as i128], |b| {
                            held.hold(self.rep(b, x.clone().field(index(tag + 1)?)?, row))
                        })?;
                    }
                    cases.default(|b| {
                        b.host_stmt(HostFn::VisitString, vec![StagedVal::u32(INVALID_VISIT)])
                    })
                })
            }),
            Rep::Record(fs) => {
                if fs.is_empty() {
                    Self::open(b, warpspec_abi::KIND_SEQ)?;
                    return Self::close(b);
                }
                let order = self.l.record_order(fs)?;
                let as_rec = fs.iter().all(|(n, _)| is_name(n));
                Self::open(
                    b,
                    if as_rec {
                        warpspec_abi::KIND_REC
                    } else {
                        warpspec_abi::KIND_FUN
                    },
                )?;
                for j in order {
                    let (n, r) = &fs[j];
                    let name = self.strings.get(n)?;
                    Self::host(
                        b,
                        if as_rec {
                            HostFn::VisitField
                        } else {
                            HostFn::VisitString
                        },
                        vec![name],
                    )?;
                    self.rep(b, x.clone().field(index(j)?)?, r)?;
                }
                Self::close(b)
            }
            Rep::Seq(e, spec) => {
                Self::open(b, warpspec_abi::KIND_SEQ)?;
                if let Some(id) = spec.pack {
                    let pack = u.seq_pack(id);
                    let n = b.let_val("len", pack.len(&x)?)?;
                    for j in 0..spec.cap as usize {
                        let elem = pack.get_const(b, &x, j)?;
                        let shown = u64v(j as u64).lt(n.get())?;
                        carry(|held| b.if_then(shown, |b| held.hold(self.rep(b, elem, e))))?;
                    }
                } else {
                    let n = b.let_val("len", x.clone().field(0)?)?;
                    let elems = b.share("elements", x.field(1)?)?;
                    for j in 0..u64::from(spec.cap) {
                        let elem = elems.clone().index(u64v(j))?;
                        let shown = u64v(j).lt(n.get())?;
                        carry(|held| b.if_then(shown, |b| held.hold(self.rep(b, elem, e))))?;
                    }
                }
                Self::close(b)
            }
            Rep::Fun(k, r) => self.function(b, x, *k, r),
            // a state keeps a place for each key, so only a computed function is listed
            Rep::Graph(..) => bug("a listed function in a state"),
        }
    }

    /// Visits the function `x` on the keys `k` as TLC prints it: a sequence when its
    /// domain is `1..n` (the empty function too), a record when it is a nonempty set of
    /// strings, and a function otherwise
    fn function(&self, b: &mut BlockBuilder<'_, '_>, x: StagedVal, k: Keys, r: &Rep) -> LR<()> {
        let u = self.l.u;
        let keys = u.keys(k);
        let present = u.present(k);
        let held = b.share("keys", x.clone().field(0)?)?;
        let range = b.let_val("range", x.field(1)?)?;
        let elem = |j: usize| -> LR<StagedVal> { Ok(range.get().index(u64v(j as u64))?) };
        // the universe positions of 1, 2, ... while each is in the universe
        let ones: Vec<usize> = match k {
            Keys::Scalar(Kind::Int) => (1i32..)
                .map_while(|i| u.key_index(k, &self.l.tree.int(i)))
                .collect(),
            Keys::Scalar(Kind::Bool | Kind::Str | Kind::Model | Kind::Symbol)
            | Keys::Compound(_) => Vec::new(),
        };
        // the keys are `1..n` for some `n` where each of them is followed by no gap and no other
        // key is present
        let mut seq = present.within(&held, ones.iter().copied())?;
        for pair in ones.windows(2) {
            let (before, after) = (u64v(pair[0] as u64), u64v(pair[1] as u64));
            let gap = (present.has(held.clone(), &before)?.logical_not()?)
                .and(present.has(held.clone(), &after)?)?;
            seq = b.share("sequence", seq.and(gap.logical_not()?)?)?;
        }
        let as_seq = |b: &mut BlockBuilder<'_, '_>| -> LR<()> {
            Self::open(b, warpspec_abi::KIND_SEQ)?;
            for &g in &ones {
                let on = present.has(held.clone(), &u64v(g as u64))?;
                let v = elem(g)?;
                carry(|held| b.if_then(on, |b| held.hold(self.rep(b, v, r))))?;
            }
            Self::close(b)
        };
        let emit_keyed = |b: &mut BlockBuilder<'_, '_>, record: bool| -> LR<()> {
            Self::open(
                b,
                if record {
                    warpspec_abi::KIND_REC
                } else {
                    warpspec_abi::KIND_FUN
                },
            )?;
            for (j, key) in keys.iter().enumerate() {
                let on = present.has(held.clone(), &u64v(j as u64))?;
                let v = elem(j)?;
                carry(|held| {
                    b.if_then(on, |b| {
                        if record {
                            let name = held.hold(self.strings.get(&atom_text(key)))?;
                            b.host_stmt(HostFn::VisitField, vec![name])?;
                        } else {
                            held.hold(self.key(b, key))?;
                        }
                        held.hold(self.rep(b, v, r))
                    })
                })?;
            }
            Self::close(b)
        };
        let named = k == Keys::Scalar(Kind::Str);
        let names: Vec<usize> = (keys.iter().enumerate())
            .filter(|(_, key)| named && is_name(&atom_text(key)))
            .map(|(j, _)| j)
            .collect();
        let as_keyed = |b: &mut BlockBuilder<'_, '_>| -> LR<()> {
            if !named {
                emit_keyed(b, false)
            } else if names.len() == keys.len() {
                emit_keyed(b, true)
            } else {
                let all_names = present.within(&held, names.iter().copied())?;
                carry(|held| {
                    b.if_else(
                        all_names,
                        |b| held.hold(emit_keyed(b, true)),
                        |b| held.hold(emit_keyed(b, false)),
                    )
                })
            }
        };
        carry(|held| b.if_else(seq, |b| held.hold(as_seq(b)), |b| held.hold(as_keyed(b))))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_value::canon::{NameTable, Tree};

    #[test]
    fn enum_members_keep_nested_values_and_distinguish_model_atoms_from_strings() {
        let tree = Tree::new(NameTable::new(["NULL", "node-1"]));
        let null = tree.names().name("NULL");
        let model = tree.model(null.clone()).unwrap();
        let text = tree.str(null).unwrap();
        let record = tree
            .record(vec![(
                tree.names().name("node-1"),
                tree.seq(vec![tree.set(vec![tree.int(2), tree.int(1)]).unwrap()])
                    .unwrap(),
            )])
            .unwrap();
        let members = [&model, &text, &record].map(constant);
        assert_eq!(
            members,
            [
                Val::Model("NULL".into()),
                Val::Str("NULL".into()),
                Val::Fun(vec![(
                    Val::Str("node-1".into()),
                    Val::Seq(vec![Val::Set(vec![Val::Int(1), Val::Int(2)])])
                )]),
            ]
        );
    }
}
