//! What TLC writes a printed operand as
//!
//! A set TLC holds by its description, as `Nat` or `Seq(S)`, has no value here, but TLC prints
//! the description, so an operand that holds one is the text around the values in it

use std::collections::{BTreeMap, BTreeSet};

use warpspec_abi::FaultCause;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, Literal, Name};
use warpspec_value::canon::{CanonValue, Node, Reader, to_tlc_string};
use warpspec_value::{DEFAULT_MAX_SET_SIZE, is_name};

use super::env::{Callable, Env};
use super::{Halt, Mode, R, Spec, St, sorts, unsupported};
use crate::pipeline::DeclineRule;
use crate::pipeline::analysis::{ProvenShape, Shape, kept};
use crate::pipeline::core_ir::{CoreVal, Shown, ShownPart, Sort};
use crate::pipeline::types::DeclineReason;

/// How many constructors deep an operand is searched for a described set
const DEPTH: u32 = 8;

/// An operand that holds a described set, by what TLC writes around its parts
enum Described<'a> {
    /// A set TLC holds as an interval, or lists though it may not hold it listed
    Set(&'a Expr),
    Name(&'static str),
    Sequences(&'a Expr),
    Tuple(&'a [Expr]),
    Single(&'a Expr),
    Record(&'a [(Name, Expr)]),
}

impl<'a> Spec<'a> {
    /// What TLC writes `e` as
    pub(super) fn shown(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> R<Shown> {
        if self.never_lists(e, env, st, DEPTH) {
            let label = "Attempted to enumerate an infinite set to write it".into();
            return self.fail(FaultCause::EvalError, label, Some(e.id()));
        }
        let Some((described, env)) = self.described(e, env, st, DEPTH) else {
            let v = self.value(e, env, st)?;
            return self.shown_value(v, (e, env, st));
        };
        Ok(match described {
            Described::Set(x) => {
                let v = self.value(x, &env, st)?;
                self.shown_value(v, (x, &env, st))?
            }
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

    /// What TLC writes `v`, the value of `e`, as. TLC writes an interval as `1..2` and a large
    /// product or powerset as an expression, and declines a value that may hold one
    pub(super) fn shown_value(
        &mut self,
        v: CoreVal,
        (e, env, st): (&'a Expr, &Env<'a>, &St<'a>),
    ) -> R<Shown> {
        if let CoreVal::Static(c) = &v
            && let Some((lo, hi)) = ends(c)
            && let Some((x, _)) = self.named_set(st, e, env)
            && self.holds_interval(x)
        {
            return Ok(Shown::text(&format!("{lo}..{hi}")));
        }
        let scope = self.form_scope(st);
        if scope.enumerated(self.input, e, env) {
            return Ok(v.into());
        }
        let limit = self.vector_limit();
        let joined = self.joins(e, env, st);
        let held = if may_hold_interval(&sorts::of(&v)) && !self.lists_members(e, env, st) {
            Some("a print of a set that TLC may hold, and print, as an interval")
        } else {
            let shape = self.shape(&v);
            (self.may_exceed(Listing::new(limit), joined, shape))
                .then_some("a print of a set so large that TLC may write it as an expression")
        };
        match held {
            None => Ok(v.into()),
            Some(why) => Err(Halt::from(DeclineReason::IdentitySensitive {
                op: None,
                expr: Some(e.id()),
                why: why.into(),
            })),
        }
    }

    /// The expression whose value `e` names, and its frames, through names and calls that only
    /// give it
    fn named_set(
        &mut self,
        st: &St<'a>,
        e: &'a Expr,
        env: &Env<'a>,
    ) -> Option<(&'a Expr, Env<'a>)> {
        let mut named = self.unwrap_set_tracked(st, e, env)?;
        for _ in 0..DEPTH {
            let (e, env) = &named;
            let ExprKind::Call(op, args) = &e.kind else {
                return Some(named);
            };
            let def = &self.input.program.ops[*op];
            let plain = !def.recursive && !def.rec_fn && def.rec_dom_owner.is_none();
            if args.is_empty() || !plain || self.effects_of(e, env).any() {
                return Some(named);
            }
            let (body, inner) = self.call_frame(&Callable::Global(*op), args, env).ok()?;
            named = self.unwrap_set_tracked(st, body, &inner)?;
        }
        None
    }

    /// Whether TLC fails to write the set `e`, as it lists or sizes an infinite set, or no set, to
    /// write it. Nothing else `e` evaluates may fail or have an effect
    fn never_lists(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>, depth: u32) -> bool {
        use BuiltinId as B;
        let Some(depth) = depth.checked_sub(1) else {
            return false;
        };
        let Some((e, env)) = self.named_set(st, e, env) else {
            return false;
        };
        let mut fails =
            |x: &'a Expr| self.unlisted(x, &env, st) || self.never_lists(x, &env, st, depth);
        match &e.kind {
            ExprKind::Builtin(B::Union, xs) => match xs.as_slice() {
                [a, b] => (fails(a) && (listed(b) || fails(b))) || (listed(a) && fails(b)),
                _ => false,
            },
            ExprKind::Builtin(B::SetMinus, xs) => match xs.as_slice() {
                [a, b] => fails(a) && (listed(b) || fails(b)),
                _ => false,
            },
            ExprKind::Builtin(B::Subset, xs) => xs.iter().any(fails),
            ExprKind::Builtin(B::TlcEval, xs) => match xs.as_slice() {
                [x] => self.never_lists(x, &env, st, depth),
                _ => false,
            },
            ExprKind::Builtin(B::Seq, xs) => match xs.as_slice() {
                [x] => self.never_lists(x, &env, st, depth),
                _ => false,
            },
            ExprKind::FuncSet(d, r) => {
                let no_set = matches!(d.kind, ExprKind::Lit(_));
                (no_set || fails(d)) && (listed(r) || fails(r)) || has_members(d) && fails(r)
            }
            ExprKind::Product(xs) => first_fails(&mut xs.iter(), fails),
            ExprKind::RecordSet(fs) => first_fails(&mut fs.iter().map(|(_, x)| x), fails),
            _ => false,
        }
    }

    /// Whether `e` is an infinite set TLC writes by its name
    fn unlisted(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> bool {
        use BuiltinId as B;
        self.named_set(st, e, env).is_some_and(|(e, _)| {
            matches!(
                e.kind,
                ExprKind::Builtin(B::Nat | B::IntSet | B::Strings | B::Seq, _)
            )
        })
    }

    /// Whether TLC holds the value of the set expression `e` as an interval, which startup keeps
    fn holds_interval(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Builtin(BuiltinId::Range, _) => true,
            ExprKind::Call(op, args) if args.is_empty() => {
                let def = &self.input.program.ops[*op];
                def.params.is_empty()
                    && matches!(def.body.kind, ExprKind::Builtin(BuiltinId::Range, _))
            }
            _ => false,
        }
    }

    /// Whether TLC writes the set `e` by listing its members, which hold no interval, though it
    /// may not hold `e` listed
    fn lists_members(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> bool {
        let joined = self.joins(e, env, st);
        let Some((e, env)) = self.named_set(st, e, env) else {
            return false;
        };
        let scope = self.form_scope(st);
        let members = |x: &'a Expr| scope.members_enumerated(self.input, x, &env);
        match &e.kind {
            ExprKind::Builtin(BuiltinId::Subset, xs) => xs.iter().all(members),
            ExprKind::Builtin(BuiltinId::Union, xs) => match xs.as_slice() {
                [a, b] => {
                    (joined || scope.enumerated(self.input, b, &env)) && members(a) && members(b)
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// Whether the set `e` is a union TLC lists whatever its size: the union of an empty set and
    /// another is the other
    fn joins(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>) -> bool {
        self.named_set(st, e, env)
            .is_some_and(|(e, env)| match &e.kind {
                ExprKind::Builtin(BuiltinId::Union, xs) => match xs.as_slice() {
                    [a, _] => self.has_member(a, &env, st, DEPTH),
                    _ => false,
                },
                _ => false,
            })
    }

    /// Whether the set `e` has a member, whatever the state
    fn has_member(&mut self, e: &'a Expr, env: &Env<'a>, st: &St<'a>, depth: u32) -> bool {
        use BuiltinId as B;
        let Some(depth) = depth.checked_sub(1) else {
            return false;
        };
        let Some((e, env)) = self.named_set(st, e, env) else {
            return false;
        };
        match &e.kind {
            ExprKind::Builtin(B::Subset | B::Nat | B::IntSet | B::Strings, _) => true,
            ExprKind::Builtin(B::Union, xs) => {
                (xs.iter()).any(|x| self.has_member(x, &env, st, depth))
            }
            ExprKind::Product(xs) => (xs.iter()).all(|x| self.has_member(x, &env, st, depth)),
            _ => has_members(e),
        }
    }

    /// Whether a value of `shape` may hold a set with more members than TLC lists of one it may not
    /// hold listed. TLC lists the value itself to the limit where `joined`
    fn may_exceed(&self, listing: Listing, joined: bool, shape: ProvenShape) -> bool {
        let of = |x: ProvenShape| self.may_exceed(listing, false, x);
        match self.shapes.get(shape) {
            Shape::Bottom | Shape::Int(_) => false,
            Shape::Dynamic => true,
            Shape::Value(v) => match v.node() {
                Node::Set(xs) if joined => {
                    xs.len() as u64 > listing.scalars || xs.iter().any(|x| listing.exceeded_by(x))
                }
                _ => listing.exceeded_by(v),
            },
            Shape::Atoms(vs) => vs.iter().any(|v| listing.exceeded_by(v)),
            Shape::Set { elem, card } => {
                let most = match self.shapes.get(*elem) {
                    _ if joined => listing.scalars,
                    Shape::Bottom | Shape::Int(_) => listing.scalars,
                    Shape::Dynamic | Shape::Set { .. } => listing.subsets,
                    Shape::Value(v) => listing.of(v),
                    Shape::Atoms(vs) => {
                        (vs.iter().map(|v| listing.of(v)).min()).unwrap_or(listing.scalars)
                    }
                    Shape::Seq { .. }
                    | Shape::Tuple(_)
                    | Shape::Records(_)
                    | Shape::Fun { .. }
                    | Shape::Map { .. } => listing.products,
                };
                let past = match card {
                    Some(n) => u64::from(*n) > most,
                    // no search holds a set of as many members as TLC lists by default
                    None => most < DEFAULT_MAX_SET_SIZE,
                };
                past || of(*elem)
            }
            Shape::Seq { elem, .. } => of(*elem),
            Shape::Tuple(xs) => xs.iter().copied().any(of),
            Shape::Records(rows) => (rows.iter()).any(|row| row.0.iter().any(|(_, x)| of(*x))),
            Shape::Fun { keys, range } | Shape::Map { keys, range } => {
                keys.iter().any(|k| listing.exceeded_by(k)) || of(*range)
            }
        }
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
            return unsupported(
                DeclineRule::RuntimeOperand,
                "ToString of a value built in parts",
            );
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
    pub(super) fn built(
        &mut self,
        e: &'a Expr,
        env: &Env<'a>,
        depth: u32,
    ) -> Option<(&'a Expr, Env<'a>)> {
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

    /// Whether `e` names a value TLC computes at startup and normalizes
    fn startup_keeps(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Const(_) => true,
            ExprKind::Call(op, args) if args.is_empty() => {
                let def = &self.input.program.ops[*op];
                // startup fails on a register not set yet, where each use evaluates the definition
                let same = !def.startup_reads_state && !self.facts.effects.op(*op).any();
                kept(self.input, *op) || def.startup.keeps_value() && same
            }
            _ => false,
        }
    }

    /// Whether TLC holds the value of `e` normalized: a part of a state the search stores or of
    /// a value startup computed
    pub(super) fn normalized(&self, e: &Expr, st: &St<'a>) -> bool {
        match &e.kind {
            // the state a composition's first action leads to is never stored
            ExprKind::Var(_) if self.intermediate.is_some() => false,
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
    pub(super) fn order_unknown(&self, s: &Sort) -> bool {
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
    pub(super) fn writes_names(&self, fs: &[(Name, Expr)]) -> bool {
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
        let (e, env) = self.named_set(st, e, env)?;
        if self.holds_interval(e) || self.lists_members(e, &env, st) {
            return Some((Described::Set(e), env));
        }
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

/// How many members TLC lists of a set to write it, by what its members are: past that it may fail
/// or write the expression the set was built as
#[derive(Clone, Copy)]
struct Listing {
    /// Of sets, which a powerset lists for a set of up to 6
    subsets: u64,
    /// Of tuples, records and functions
    products: u64,
    scalars: u64,
}

impl Listing {
    fn new(limit: u64) -> Self {
        Self {
            subsets: 64,
            products: limit.min(1999),
            scalars: limit,
        }
    }

    /// The most TLC lists of a set of members such as `member`
    fn of(self, member: &CanonValue) -> u64 {
        match member.node() {
            Node::Set(_) => self.subsets,
            Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => self.products,
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => self.scalars,
        }
    }

    /// Whether a set in `v` has more members than that
    fn exceeded_by(self, v: &CanonValue) -> bool {
        let of = |x| self.exceeded_by(x);
        match v.node() {
            Node::Bool(_) | Node::Int(_) | Node::Str(_) | Node::Model(_) => false,
            Node::Set(xs) => {
                let most = xs.iter().map(|x| self.of(x)).min();
                most.is_some_and(|most| xs.len() as u64 > most) || xs.iter().any(of)
            }
            Node::Seq(xs) => xs.iter().any(of),
            Node::Rec(fs) => fs.iter().any(|(_, x)| of(x)),
            Node::Fun(kv) => kv.iter().any(|(k, x)| of(k) || of(x)),
        }
    }
}

/// The ends of a set of consecutive integers
fn ends(v: &CanonValue) -> Option<(i32, i32)> {
    let Node::Set(xs) = v.node() else {
        return None;
    };
    let int = |x: &CanonValue| match x.node() {
        Node::Int(i) => Some(i),
        _ => None,
    };
    Some((int(xs.first()?)?, int(xs.last()?)?))
}

/// Whether `e` is a set of literals and variables, which no evaluation fails on
fn listed(e: &Expr) -> bool {
    let plain = |x: &Expr| match &x.kind {
        ExprKind::Lit(_) | ExprKind::Var(_) => true,
        ExprKind::Builtin(BuiltinId::Neg, xs) => {
            matches!(xs.as_slice(), [x] if matches!(x.kind, ExprKind::Lit(Literal::Int(_))))
        }
        _ => false,
    };
    matches!(&e.kind, ExprKind::SetEnum(xs) if xs.iter().all(plain))
}

/// Whether the first factor of a product that is not a set of literals has what `fails` asks
fn first_fails<'a>(
    factors: &mut dyn Iterator<Item = &'a Expr>,
    mut fails: impl FnMut(&'a Expr) -> bool,
) -> bool {
    for x in factors {
        if fails(x) {
            return true;
        }
        if !(listed(x) && has_members(x)) {
            return false;
        }
    }
    false
}

/// Whether the set literal or interval `e` has a member
fn has_members(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::SetEnum(xs) => !xs.is_empty(),
        ExprKind::Builtin(BuiltinId::Range, xs) => match xs.as_slice() {
            [lo, hi] => match (&lo.kind, &hi.kind) {
                (ExprKind::Lit(Literal::Int(lo)), ExprKind::Lit(Literal::Int(hi))) => lo <= hi,
                _ => false,
            },
            _ => false,
        },
        _ => false,
    }
}

/// Whether a value of sort `s` may hold a set of integers
fn may_hold_interval(s: &Sort) -> bool {
    match s {
        Sort::Dynamic => true,
        Sort::Set(e) => matches!(**e, Sort::Int) || may_hold_interval(e),
        Sort::Bottom | Sort::Bool | Sort::Int | Sort::Str | Sort::Symbol | Sort::Model => false,
        Sort::Seq(e) => may_hold_interval(e),
        Sort::Tuple(xs) => xs.iter().any(may_hold_interval),
        Sort::Variants(rows) => rows.iter().any(|fs| fs.values().any(may_hold_interval)),
        Sort::Record(fs) => fs.values().any(may_hold_interval),
        Sort::Function { dom, range } => {
            matches!(**dom, Sort::Set(_)) && may_hold_interval(dom) || may_hold_interval(range)
        }
    }
}
