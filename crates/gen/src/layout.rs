//! The state layout descriptor (`warpspec_trace::Layout`) the generator writes beside its MSL
//! lowering, so a backend that compiles no Rust decodes and prints counterexample states
//! exactly as the generated model's `trace` module does (`emit.rs`, `trace_module`): each
//! choice below mirrors one of that module's decoders. A value held as a handle into the
//! interned arena is a `Ty::Handle`, which the backend decodes from its own arena

use crate::univ::Staged;
use std::rc::Rc;

use warpspec_trace::Val;
use warpspec_trace::layout::{self as desc, Field, Map, VarField};

use crate::Model;
use crate::plan::{Shape, cv_tla, is_field, keys_of, listed};
use crate::stage::TlcOrder;
use crate::ty::{KeySeg, Lay, Pos, Ty, clog2};
use crate::univ::{Univ, Value};

/// The universes enums and sets index into, each listed once
#[derive(Default)]
struct Univs(Vec<Rc<Univ>>, TlcOrder);

impl Univs {
    fn ix(&mut self, u: &Rc<Univ>) -> usize {
        match self.0.iter().position(|x| **x == **u) {
            Some(k) => k,
            None => {
                self.0.push(u.clone());
                self.0.len() - 1
            }
        }
    }
}

/// How `m`'s states decode
pub fn describe(m: &Model) -> Result<desc::Layout, String> {
    let mut us = Univs(Vec::new(), m.names.clone());
    let vars = m
        .layout
        .vars
        .iter()
        .map(|(name, l)| desc::Var {
            name: name.clone(),
            lay: lay(l, &mut us),
        })
        .collect();
    let slots = m
        .slots
        .iter()
        .map(|s| s.cx.act.name.clone().unwrap_or_else(|| "Next".into()))
        .collect();
    let univs =
        us.0.iter()
            .map(|u| u.list.iter().map(value).collect())
            .collect();
    desc::Layout::new(m.layout.words, vars, slots, univs)
}

/// A trace constant in TLC snapshot order, shared by the descriptor and generated decoder
pub(crate) fn value(c: &Value) -> Val {
    match c {
        warpspec_tlc_value::Value::LazyFun(_) => unreachable!("not constructed during staging"),
        Value::Bool(b) => Val::Bool(*b),
        Value::Int(i) => Val::Int(*i),
        Value::Str(s) => Val::Str(s.to_string()),
        Value::Model(s) => Val::Model(s.to_string()),
        Value::Seq(xs, _) => Val::Seq(xs.iter().map(value).collect()),
        Value::Set(xs) => Val::Set(xs.iter().map(value).collect()),
        Value::Rec(fs, warpspec_tlc_value::RecordForm::Record) => Val::Rec(
            fs.snapshot_iter()
                .map(|(n, x)| (n.to_string(), value(x)))
                .collect(),
        ),
        Value::Fun(_, _) | Value::Rec(_, warpspec_tlc_value::RecordForm::Function) => {
            let kv = c
                .print_graph(warpspec_tlc_value::Budget::OUTSIDE_EVAL)
                .expect("a materialized graph")
                .expect("a function");
            match keyed(kv.into_iter().map(|(k, x)| (k, value(&x))).collect()) {
                Map::Seq(xs) => Val::Seq(xs),
                Map::Rec(fs) => Val::Rec(fs),
                Map::Fun(kv) => Val::Fun(kv),
            }
        }
        // a state can hold a described set, such as SUBSET {a}; TLC lists its members
        Value::Lazy(_) => match listed(c) {
            Some(xs) => value(&Value::set_entries(xs)),
            None => Val::Model(cv_tla(c)),
        },
    }
}

/// Members keyed as TLC prints a function with these keys
fn keyed<T>(kids: Vec<(Value, T)>) -> Map<T> {
    let keys: Vec<&Value> = kids.iter().map(|(k, _)| k).collect();
    match Shape::of(&keys) {
        Shape::Seq => Map::Seq(kids.into_iter().map(|(_, x)| x).collect()),
        Shape::Rec => Map::Rec(
            kids.into_iter()
                .map(|(k, x)| match k {
                    Value::Str(n) => (n.to_string(), x),
                    // Shape::of names a record only when every key is a string
                    other => (other.to_string(), x),
                })
                .collect(),
        ),
        Shape::Fun => Map::Fun(kids.into_iter().map(|(k, x)| (value(&k), x)).collect()),
    }
}

fn width(t: &Ty) -> u32 {
    t.width().unwrap_or(0)
}

/// How a value of type `t` decodes from its bits (`emit.rs`, `ty_calls`)
fn ty(t: &Ty, us: &mut Univs) -> desc::Ty {
    match t {
        // the decoder reads the value from the model's arena, as `dyn_visit` does
        Ty::Dyn => desc::Ty::Handle,
        Ty::Int { lo, .. } => desc::Ty::Int {
            lo: lo.unwrap_or(0),
        },
        Ty::Bool => desc::Ty::Bool,
        Ty::Enum(u) => desc::Ty::Enum { univ: us.ix(u) },
        Ty::Set(u) => desc::Ty::Set {
            univ: us.ix(u),
            len: u.len() as u32,
        },
        Ty::Seq { elem, cap, .. } => {
            let cap = cap.unwrap_or(0);
            desc::Ty::Seq {
                elem: Box::new(ty(elem, us)),
                cap: cap as u64,
                len_bits: clog2(cap as u128 + 1),
                elem_bits: width(elem),
            }
        }
        Ty::Var { shapes, fields } => desc::Ty::Var {
            tag_bits: clog2(shapes.len() as u128),
            fields: fields
                .iter()
                .map(|(n, ft)| VarField {
                    name: n.clone(),
                    shapes: shapes
                        .list
                        .iter()
                        .enumerate()
                        .filter(|(_, sh)| sh.has_field_name(n))
                        .map(|(i, _)| i as u64)
                        .collect(),
                    bits: width(ft),
                    ty: ty(ft, us),
                })
                .collect(),
            atoms: shapes
                .list
                .iter()
                .enumerate()
                .filter(|(_, sh)| crate::ty::is_atom_shape(sh))
                .map(|(i, sh)| (i as u64, value(sh)))
                .collect(),
        },
        Ty::Map { keys, val } => desc::Ty::Dom(desc::Dom {
            univ: us.ix(keys),
            names: names(keys),
            val: Box::new(Field {
                bits: width(val),
                ty: ty(val, us),
            }),
        }),
        Ty::Rec(fs) => desc::Ty::Map(Map::Rec(
            fs.iter()
                .map(|(n, ft)| {
                    (
                        n.clone(),
                        Field {
                            bits: width(ft),
                            ty: ty(ft, us),
                        },
                    )
                })
                .collect(),
        )),
        Ty::Fun(_) => desc::Ty::Map(keyed(
            keys_of(t, &us.1)
                .into_iter()
                .map(|(k, ft)| {
                    (
                        k,
                        Field {
                            bits: width(ft),
                            ty: ty(ft, us),
                        },
                    )
                })
                .collect(),
        )),
        Ty::Sparse { .. } => {
            unreachable!("a sparse set spans several leaves, placed by Lay::Sparse")
        }
    }
}

fn pos(p: &Pos) -> desc::Pos {
    desc::Pos {
        word: p.w,
        off: p.off,
        width: p.width,
    }
}

/// How the part of the state `l` places decodes (`emit.rs`, `lay_calls`)
fn lay(l: &Lay, us: &mut Univs) -> desc::Lay {
    match l {
        Lay::Leaf(p, t) => desc::Lay::Leaf {
            at: pos(p),
            ty: ty(t, us),
        },
        Lay::Wide(ps, t) => desc::Lay::Wide {
            parts: ps.iter().map(pos).collect(),
            ty: ty(t, us),
        },
        Lay::Set(u, ps) => desc::Lay::Set {
            univ: us.ix(u),
            chunks: ps.iter().map(pos).collect(),
        },
        Lay::Sparse(t, n, ps) => {
            let Ty::Sparse { elem, .. } = &**t else {
                unreachable!("a sparse layout holds a sparse type")
            };
            let key = elem
                .key_perm()
                .expect("a sparse set's members have an order-preserving packing")
                .into_iter()
                .map(|(seg, key_off)| match seg {
                    KeySeg::Bits { off, w } => desc::KeyPart {
                        key_off,
                        off,
                        width: w,
                        set: false,
                    },
                    KeySeg::Set { off, n } => desc::KeyPart {
                        key_off,
                        off,
                        width: n,
                        set: true,
                    },
                })
                .collect();
            desc::Lay::Sparse {
                count: pos(n),
                slots: ps.iter().map(pos).collect(),
                key,
                ty: ty(elem, us),
            }
        }
        Lay::Rec(fs) => desc::Lay::Map(Map::Rec(
            fs.iter().map(|(n, x)| (n.clone(), lay(x, us))).collect(),
        )),
        Lay::Fun(kv) => desc::Lay::Map(keyed(
            kv.iter().map(|(k, x)| (k.clone(), lay(x, us))).collect(),
        )),
        Lay::Map {
            keys,
            dom,
            vals,
            val,
        } => desc::Lay::Dom {
            dom: desc::Dom {
                univ: us.ix(keys),
                names: names(keys),
                val: ty(val, us),
            },
            chunks: dom.iter().map(pos).collect(),
            vals: vals.iter().map(pos).collect(),
        },
    }
}

/// Which keys of a map over `keys` print as record fields, as the generated decoder decides
/// (`emit.rs`, `map_calls`)
fn names(keys: &Univ) -> Vec<bool> {
    keys.list.iter().map(is_field).collect()
}
