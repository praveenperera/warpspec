//! What TLC writes a printed operand as
//!
//! A set TLC holds by its description, as `Nat` or `Seq(S)`, has no value here, but TLC prints
//! the description, so an operand that holds one is the text around the values in it

use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, Name};
use warpspec_value::canon::{Reader, to_tlc_string};
use warpspec_value::is_name;

use super::super::env::Env;
use super::super::{R, Spec, St, unsupported};
use crate::pipeline::core_ir::{CoreVal, Shown, ShownPart};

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

    /// `ToString(e)`
    pub(super) fn string_of(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        st: &St<'a>,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let shown = self.shown(e, env, st)?;
        if let [ShownPart::Value(v)] = shown.parts() {
            return self.text(v.clone(), id);
        }
        let text = shown.written(|v| match v {
            CoreVal::Static(v) => Some(to_tlc_string(&Reader, v)),
            CoreVal::Dynamic(..) => None,
        });
        match text {
            Some(text) => self.made_string(&text).map(CoreVal::Static),
            None => unsupported("ToString of an infinite set known only at run time"),
        }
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
