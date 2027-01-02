//! Whether TLC holds a value as a function or as the tuple or record it equals, told from the
//! expression that made it, for the Java that takes only one of the two

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, JavaNative, PathEl};
use warpspec_tlc_value::RecordForm;

use crate::error::Fault;
use crate::eval::{Binding, Closure, Env, LetFrom, Machine, let_frame, lookup, push};
use crate::value::{Atom, Value};

/// Whether TLC holds a value as a function (`FcnRcdValue`) rather than as the tuple or
/// record it may equal, which some Java takes only as a tuple or record
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum JavaForm {
    Function,
    Plain,
    /// Tier 0 cannot tell
    Unknown,
}

impl JavaForm {
    fn join(self, other: JavaForm) -> JavaForm {
        if self == other {
            self
        } else {
            JavaForm::Unknown
        }
    }
}

/// How far [`Machine::java_form`] follows definitions and arguments
const FORM_DEPTH: u32 = 64;

impl<'p> Machine<'p> {
    /// How TLC holds `v`, the value of `e`. Only a sequence needs `e` to tell it from a function
    /// on 1..n, as records and functions carry their Java class
    pub(super) fn java_form_of(&self, v: &Value, e: &'p Expr, env: &Env<'p>) -> JavaForm {
        match v {
            Value::Seq(..) => self.java_form(e, env, 0),
            Value::Rec(_, RecordForm::Function) | Value::Fun(..) | Value::LazyFun(_) => {
                JavaForm::Function
            }
            _ => JavaForm::Plain,
        }
    }

    /// The expression and environment `e` stands for one step on: the body of the
    /// definition or LET it names, the argument a parameter was passed, or a LET's body
    fn follow(&self, e: &'p Expr, env: &Env<'p>) -> Option<(&'p Expr, Env<'p>)> {
        match &e.kind {
            ExprKind::Local(s) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Arg(x, xenv, _) | Binding::Thunk(x, xenv) => Some((x, xenv.clone())),
                    Binding::Let(d, ..) if d.params.is_empty() => {
                        Some((&d.body, Some(frame.clone())))
                    }
                    _ => None,
                }
            }
            ExprKind::Call(id, args) => {
                let op = &self.prog.hir.ops[*id];
                if op.params.is_empty() {
                    return Some((&op.body, None));
                }
                let slots = self.unevaluated(args, &op.params, env)?;
                Some((&op.body, push(&None, slots)))
            }
            ExprKind::CallLocal(s, args) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Let(d, ..) if !d.params.is_empty() => {
                        let slots = self.unevaluated(args, &d.params, env)?;
                        Some((&d.body, push(&Some(frame.clone()), slots)))
                    }
                    Binding::Op(Closure::Lambda(l, lenv)) => {
                        let slots = self.unevaluated(args, &vec![0; args.len()], env)?;
                        Some((&l.body, push(lenv, slots)))
                    }
                    Binding::Op(Closure::Global(id)) => {
                        let op = &self.prog.hir.ops[*id];
                        let slots = self.unevaluated(args, &op.params, env)?;
                        Some((&op.body, push(&None, slots)))
                    }
                    _ => None,
                }
            }
            ExprKind::Let(g, body) => Some((body, let_frame(g, env, LetFrom::Expression))),
            _ => None,
        }
    }

    /// A frame binding `args` to parameters of arities `params` without evaluating them
    fn unevaluated(
        &self,
        args: &'p [Expr],
        params: &[u32],
        env: &Env<'p>,
    ) -> Option<Vec<Binding<'p>>> {
        if args.len() != params.len() {
            return None;
        }
        args.iter()
            .zip(params)
            .map(|(a, &k)| match k {
                0 => Some(Binding::Arg(a, env.clone(), crate::eval::Memo::default())),
                _ => self.operator_argument(a, env).ok().map(Binding::Op),
            })
            .collect()
    }

    /// Whether TLC holds the value of `e` as a function: a function constructor, `:>` or
    /// `@@`, or an EXCEPT of one, through definitions, LETs and arguments; a tuple, record,
    /// the Sequences operators' results and the Java's own are not, and anything else tier
    /// 0 cannot tell
    fn java_form(&self, e: &'p Expr, env: &Env<'p>, depth: u32) -> JavaForm {
        if depth > FORM_DEPTH {
            return JavaForm::Unknown;
        }
        match &e.kind {
            ExprKind::FuncCons(..) | ExprKind::Builtin(BuiltinId::ColonGt | BuiltinId::AtAt, _) => {
                JavaForm::Function
            }
            ExprKind::Tuple(_) | ExprKind::Record(_) | ExprKind::Lit(_) | ExprKind::Const(_) => {
                JavaForm::Plain
            }
            // these overrides can return a function on 1..n that looks like a tuple
            ExprKind::Builtin(
                BuiltinId::Java(
                    JavaNative::TlcGetOrDefault
                    | JavaNative::IoDeserialize
                    | JavaNative::FromCbor
                    | JavaNative::CborDeserialize,
                ),
                _,
            ) => JavaForm::Unknown,
            ExprKind::Builtin(
                BuiltinId::Append
                | BuiltinId::Tail
                | BuiltinId::SubSeq
                | BuiltinId::Concat
                | BuiltinId::SelectSeq
                | BuiltinId::SortSeq
                | BuiltinId::Java(_),
                _,
            ) => JavaForm::Plain,
            ExprKind::Except(base, _) => self.java_form(base, env, depth + 1),
            ExprKind::If(_, a, b) => {
                self.java_form(a, env, depth + 1)
                    .join(self.java_form(b, env, depth + 1))
            }
            ExprKind::Case(arms, other) => {
                let mut h: Option<JavaForm> = None;
                for x in arms.iter().map(|(_, x)| x).chain(other.as_deref()) {
                    let hx = self.java_form(x, env, depth + 1);
                    h = Some(h.map_or(hx, |h| h.join(hx)));
                }
                h.unwrap_or(JavaForm::Unknown)
            }
            _ => match self.follow(e, env) {
                Some((x, xenv)) => self.java_form(x, &xenv, depth + 1),
                None => JavaForm::Unknown,
            },
        }
    }

    /// `e` followed through definitions, LETs and arguments as far as they go
    pub(super) fn resolve(
        &self,
        e: &'p Expr,
        env: Env<'p>,
        depth: u32,
    ) -> Option<(&'p Expr, Env<'p>)> {
        let (mut e, mut env) = (e, env);
        for _ in depth..=FORM_DEPTH {
            match self.follow(e, &env) {
                Some((x, xenv)) => (e, env) = (x, xenv),
                None => return Some((e, env)),
            }
        }
        None
    }

    /// [`Self::java_form`] of field `field` of the record `e` builds
    pub(super) fn java_form_of_field(
        &self,
        e: &'p Expr,
        env: &Env<'p>,
        field: &Atom,
        depth: u32,
    ) -> JavaForm {
        if depth > FORM_DEPTH {
            return JavaForm::Unknown;
        }
        match &e.kind {
            ExprKind::Record(fs) => fs
                .iter()
                .find(|(n, _)| self.prog.atom(*n) == field)
                .map_or(JavaForm::Unknown, |(_, x)| {
                    self.java_form(x, env, depth + 1)
                }),
            ExprKind::Except(base, ups) => {
                for (path, x) in ups.iter().rev() {
                    match path.as_slice() {
                        [PathEl::Field(f)] if self.prog.atom(*f) == field => {
                            // the new value is in a frame of its own, `@`, which is the old
                            // value, whose form is not followed
                            let at = push(env, vec![Binding::value(Value::TRUE)]);
                            return self.java_form(x, &at, depth + 1);
                        }
                        [PathEl::Field(f), ..] if self.prog.atom(*f) == field => {
                            return JavaForm::Unknown;
                        }
                        [PathEl::Field(_), ..] => {}
                        _ => return JavaForm::Unknown,
                    }
                }
                self.java_form_of_field(base, env, field, depth + 1)
            }
            _ => match self.follow(e, env) {
                Some((x, xenv)) => self.java_form_of_field(x, &xenv, field, depth + 1),
                None => JavaForm::Unknown,
            },
        }
    }
}

/// The refusal of `v` passed to `op`, whose Java takes only a tuple or record, where tier 0
/// cannot tell whether TLC holds it as a function
pub(super) fn unheld(op: JavaNative, v: &Value) -> Fault {
    Fault::unsupported(format!(
        "{} of {v}, which TLC's Java takes only as a tuple or record, where the interpreter cannot tell whether TLC holds it as a function",
        op.name()
    ))
}
