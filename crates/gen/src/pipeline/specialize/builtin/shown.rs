//! What TLC writes a printed operand as
//!
//! A set TLC holds by its description, as `Nat` or `Seq(S)`, has no value here, but TLC prints
//! the description, so an operand that holds one is the text around the values in it

use std::collections::{BTreeMap, BTreeSet};

use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, Name};
use warpspec_value::canon::{Reader, to_tlc_string};
use warpspec_value::is_name;

use super::super::env::{Callable, Env};
use super::super::{Halt, Mode, R, Spec, St, sorts, unsupported};
use crate::pipeline::core_ir::{CoreVal, Shown, ShownPart, Sort};
use crate::pipeline::types::DeclineReason;

/// How many constructors deep an operand is searched for a described set
const DEPTH: u32 = 8;

/// An operand that holds a described set, by what TLC writes around its parts
enum Described<'a> {
    Name(&'static str),
    Sequences(&'a Expr),
    Tuple(&'a [Expr]),
    Single(&'a Expr),
    Record(&'a [(Name, Expr)]),
}

impl<'a> Spec<'a> {
    /// What TLC writes `e` as
    pub(super) fn shown(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<Shown> {
        let Some((described, env)) = self.described(e, env, st, DEPTH) else {
            let v = self.value(e, env, st)?;
            self.printable(&v, (e, env, st))?;
            return Ok(v.into());
        };
        Ok(match described {
            Described::Name(name) => Shown::text(name),
            Described::Sequences(of) => {
                let of = self.shown(of, &env, st)?;
                Shown::list("Seq(", vec![of], ")")
            }
            Described::Tuple(xs) => {
                let xs = (xs.iter()).map(|x| self.shown(x, &env, st));
                Shown::list("<<", xs.collect::<R<_>>()?, ">>")
            }
            Described::Single(x) => Shown::list("{", vec![self.shown(x, &env, st)?], "}"),
            Described::Record(fs) => {
                let mut parts = Vec::with_capacity(fs.len());
                for (n, x) in fs {
                    let name = self.input.program.names.text(*n);
                    let field =
                        Shown::list(&format!("{name} |-> "), vec![self.shown(x, &env, st)?], "");
                    parts.push((self.ranked_name(name)?.rank(), field));
                }
                // TLC keeps a record's fields in the order of its names
                parts.sort_by_key(|(rank, _)| *rank);
                Shown::list(
                    "[",
                    parts.into_iter().map(|(_, field)| field).collect(),
                    "]",
                )
            }
        })
    }

    /// `ToString(e)`, which writes a record in the order TLC holds it, where `Print` normalizes
    /// its operand first
    pub(super) fn string_of(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let shown = match self.orders_known() {
            true => self.shown(e, env, st)?,
            false => self.shown_as_held(e, env, st, DEPTH)?,
        };
        let text = shown.written(|v| match v {
            CoreVal::Static(v) => Some(to_tlc_string(&Reader, v)),
            CoreVal::Dynamic(..) => None,
        });
        if let Some(text) = text {
            return self.made_string(&text).map(CoreVal::Static);
        }
        if let [ShownPart::Value(v)] = shown.parts() {
            return self.text(v.clone(), id);
        }
        if !self.has_arena() {
            return unsupported("ToString of a value built in parts");
        }
        let mut out = CoreVal::Static(self.made_string("")?);
        for part in shown.parts() {
            let part = match part {
                ShownPart::Text(text) => CoreVal::Static(self.made_string(text)?),
                ShownPart::Value(v) => self.text(v.clone(), id)?,
            };
            out = self.extend(false, out, part, id)?;
        }
        Ok(out)
    }

    /// What TLC writes `e` as without normalizing it
    fn shown_as_held(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>, depth: u32) -> R<Shown> {
        if let Some(depth) = depth.checked_sub(1)
            && let Some((built, env)) = self.built(e, env, depth)
        {
            match &built.kind {
                ExprKind::Tuple(xs) => {
                    let xs = (xs.iter()).map(|x| self.shown_as_held(x, &env, st, depth));
                    return Ok(Shown::list("<<", xs.collect::<R<_>>()?, ">>"));
                }
                ExprKind::Record(fs) if self.writes_names(fs) => {
                    let mut parts = Vec::with_capacity(fs.len());
                    for (n, x) in fs {
                        let name = self.input.program.names.text(*n);
                        let x = self.shown_as_held(x, &env, st, depth)?;
                        parts.push(Shown::list(&format!("{name} |-> "), vec![x], ""));
                    }
                    return Ok(Shown::list("[", parts, "]"));
                }
                _ => {}
            }
        }
        let shown = self.shown(e, env, st)?;
        let values = (shown.parts().iter()).filter_map(|p| match p {
            ShownPart::Value(v) => Some(sorts::of(v)),
            ShownPart::Text(_) => None,
        });
        if !self.normalized(e, st) && values.into_iter().any(|s| self.order_unknown(&s)) {
            return Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: Some(e.id()),
                why: "ToString of a record that TLC may hold, and write, as it was built".into(),
            }));
        }
        Ok(shown)
    }

    /// The literal `e` evaluates to a new value of, and its frames. A name's value is none, which
    /// an earlier use may have normalized
    fn built(&mut self, e: &'a Expr, env: &Env<'a>, depth: u32) -> Option<(&'a Expr, Env<'a>)> {
        let depth = depth.checked_sub(1)?;
        match &e.kind {
            ExprKind::Tuple(_) | ExprKind::Record(_) => Some((e, env.clone())),
            ExprKind::Label(x) => self.built(x, env, depth),
            ExprKind::Let(g, body) => {
                let inner = self.let_env(g, env);
                self.built(body, &inner, depth)
            }
            ExprKind::Call(op, args) => {
                let def = &self.input.program.ops[*op];
                let plain = !def.recursive && !def.rec_fn && def.rec_dom_owner.is_none();
                if !plain || self.startup_keeps(e) || self.effects_of(e, env).any() {
                    return None;
                }
                let (body, inner) = self.call_frame(&Callable::Global(*op), args, env).ok()?;
                self.built(body, &inner, depth)
            }
            _ => None,
        }
    }

    /// Whether `e` names a value startup computed, which TLC normalized
    fn startup_keeps(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Const(_) => true,
            ExprKind::Call(op, args) => {
                let memo = self.input.startup.memos.get(op.index());
                args.is_empty() && matches!(memo, Some(Some(Ok(_))))
            }
            _ => false,
        }
    }

    /// Whether TLC holds the value of `e` normalized: a part of a state the search stores or of
    /// a value startup computed
    fn normalized(&self, e: &Expr, st: &St<'a>) -> bool {
        match &e.kind {
            ExprKind::Var(_) => match st.mode {
                Mode::Next | Mode::State | Mode::View | Mode::Atom | Mode::Edge => true,
                Mode::Init
                | Mode::Witness
                | Mode::WitnessPrime
                | Mode::Candidate
                | Mode::Step
                | Mode::Primed
                | Mode::Post => false,
            },
            ExprKind::Label(x) | ExprKind::Field(x, _) | ExprKind::App(x, _) => {
                self.normalized(x, st)
            }
            _ => self.startup_keeps(e),
        }
    }

    /// Whether the search builds every record with its fields in the order of their names
    fn orders_known(&self) -> bool {
        let written = self.facts.written();
        !written.any() && written.literals().all(|fs| self.in_order(fs))
    }

    fn in_order(&self, fields: &[String]) -> bool {
        let rank = |n: &String| self.tree.names().get(n).map(|n| n.rank());
        fields
            .windows(2)
            .all(|w| matches!((rank(&w[0]), rank(&w[1])), (Some(a), Some(b)) if a < b))
    }

    /// Whether the search may build a record with exactly these fields out of the order of their
    /// names
    fn built_out_of_order(&self, fields: &BTreeMap<String, Sort>) -> bool {
        let written = self.facts.written();
        written.any()
            || written.literals().any(|fs| {
                fs.len() == fields.len()
                    && fs.iter().all(|n| fields.contains_key(n))
                    && !self.in_order(fs)
            })
    }

    /// Whether a value of sort `s` may hold a record built out of the order of its names
    fn order_unknown(&self, s: &Sort) -> bool {
        let record = |fs: &BTreeMap<String, Sort>| {
            self.built_out_of_order(fs) || fs.values().any(|x| self.order_unknown(x))
        };
        match s {
            Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Symbol | Sort::Model => false,
            Sort::Dynamic => !self.orders_known(),
            Sort::Set(x) | Sort::Seq(x) => self.order_unknown(x),
            Sort::Tuple(xs) => xs.iter().any(|x| self.order_unknown(x)),
            Sort::Record(fs) => record(fs),
            Sort::Variants(rows) => rows.iter().any(record),
            Sort::Function { dom, range } => {
                let names = matches!(**dom, Sort::Str | Sort::Symbol | Sort::Dynamic);
                names && !self.orders_known()
                    || self.order_unknown(dom)
                    || self.order_unknown(range)
            }
        }
    }

    /// Whether TLC writes each field of `fs` by its name, once
    fn writes_names(&self, fs: &[(Name, Expr)]) -> bool {
        let text = |n: &Name| self.input.program.names.text(*n);
        let distinct: BTreeSet<&str> = fs.iter().map(|(n, _)| text(n)).collect();
        distinct.len() == fs.len() && distinct.iter().all(|n| is_name(n))
    }

    /// `e` and its frames where it holds a described set, none where its value says what TLC
    /// prints
    fn described(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        depth: u32,
    ) -> Option<(Described<'a>, Env<'a>)> {
        let depth = depth.checked_sub(1)?;
        let (e, env) = self.unwrap_set_tracked(st, e, env)?;
        let mut holds = |x: &'a Expr| self.described(x, &env, st, depth).is_some();
        let described = match &e.kind {
            ExprKind::Builtin(BuiltinId::Nat, _) => Described::Name("Nat"),
            ExprKind::Builtin(BuiltinId::IntSet, _) => Described::Name("Int"),
            ExprKind::Builtin(BuiltinId::Strings, _) => Described::Name("STRING"),
            ExprKind::Builtin(BuiltinId::Seq, args) => Described::Sequences(args.first()?),
            ExprKind::Tuple(xs) if xs.iter().any(&mut holds) => Described::Tuple(xs),
            ExprKind::SetEnum(xs) => match xs.as_slice() {
                [x] if holds(x) => Described::Single(x),
                _ => return None,
            },
            ExprKind::Record(fs)
                if fs.iter().any(|(_, x)| holds(x))
                    && (fs.iter()).all(|(n, _)| is_name(self.input.program.names.text(*n))) =>
            {
                Described::Record(fs)
            }
            _ => return None,
        };
        Some((described, env))
    }
}
