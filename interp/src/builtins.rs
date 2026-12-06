//! The standard modules' operators, evaluated natively as TLC's Java does

use std::rc::Rc;

use crate::error::{Fault, R};
use crate::eval::{Binding, Closure, Ctx, Effects, Env, Machine, Members, lookup};
use crate::ir::{Bi, Expr};
use crate::value::{self, Dom, Lazy, Origin, Value, is_empty_reducible, is_reducible, is_unlisted};

/// TLC's integers are 32-bit, and leaving that range raises TLC's module `EvalException`
fn int(n: i64, what: &str) -> R<Value> {
    if n < i64::from(i32::MIN) || n > i64::from(i32::MAX) {
        return Err(Fault::overflow(format!(
            "Overflow when computing the value of {what}: TLC's integers are 32-bit"
        )));
    }
    Ok(Value::Int(n))
}

/// The integer value of `v` for a standard-module operator, raising TLC's module `EvalException`
fn mod_int(v: &Value) -> R<i64> {
    v.as_int().map_err(|f| match f {
        Fault::Eval(m) => Fault::Module(m),
        other => other,
    })
}

/// The integer value of `v` as an argument of the TLC override `method` of `Integers`, whose
/// Java parameters are `IntValue`s: any other value fails the cast as TLC calls the method,
/// a runtime exception (exit 75 computing a successor) rather than a module `EvalException`
fn cast_int(v: &Value, method: &str) -> R<i64> {
    match v {
        Value::Int(i) => Ok(*i),
        v => Err(Fault::eval(format!(
            "Attempted to apply the operator overridden by the Java method\n{method},\nbut it produced the following error:\nCannot cast the {} {v} to an integer",
            v.describe()
        ))),
    }
}

/// The Java signature of the `Integers` override `name` taking `arity` integers to `ret`
fn int_method(ret: &str, name: &str, arity: usize) -> String {
    let params = vec!["tlc2.value.impl.IntValue"; arity].join(",");
    format!("public static tlc2.value.impl.{ret} tlc2.module.Integers.{name}({params})")
}

/// The size `n` of a set as TLC's 32-bit integer, which TLC fails to compute past `i32::MAX`
/// however large `n` is, `u64::MAX` too
fn count(n: u64, what: &str) -> R<Value> {
    i32::try_from(n).map(|n| Value::Int(n.into())).map_err(|_| {
        Fault::eval(format!(
            "Overflow when computing the value of {what}: TLC's integers are 32-bit"
        ))
    })
}

/// `r`, a step of listing `what`, an intersection or difference: TLC lists one with a
/// `Reducible` operand as it builds it, raising its errors, and keeps any other lazy, listing
/// it only where it must, so an error the interpreter meets listing that one may be one TLC
/// never raises
fn listing<T>(r: R<T>, reducible: bool, what: &str) -> R<T> {
    if reducible {
        return r;
    }
    r.map_err(|f| match f {
        Fault::Eval(why)
        | Fault::Sourced(why)
        | Fault::Module(why)
        | Fault::Overflow(why)
        | Fault::Assert(why) => Fault::maybe_eval(format!(
            "listing {what}, which TLC lists only when it must: {why}"
        )),
        u => u,
    })
}

/// SubSeq's first argument: a string's UTF-16 units, or a sequence's members
enum Chars {
    Str(Vec<u16>),
    Seq(Rc<[Value]>),
}

impl Machine<'_> {
    /// The string of the UTF-16 units `units`, interned when first built, as TLC interns
    /// the strings its operators build, which orders them. TLC keeps a lone surrogate, as
    /// `Tail` or `SubSeq` leave of a character outside the BMP, which no Rust string holds,
    /// so such a string is refused rather than replaced by U+FFFD, which would compare equal
    /// to other such strings and unequal to what TLC compares it with
    fn string(&self, units: &[u16]) -> R<Value> {
        let s = String::from_utf16(units).map_err(|_| {
            Fault::unsupported(
                "a string Tail or SubSeq cuts inside a character outside the BMP, which TLC keeps as a lone UTF-16 surrogate",
            )
        })?;
        Ok(Value::Str(self.prog.interner.atom(&s)))
    }
}

fn seq_of(v: &Value, op: &str) -> R<Rc<[Value]>> {
    match v {
        Value::Seq(xs, _) => Ok(xs.clone()),
        v => Err(Fault::module(format!(
            "Attempted to apply {op} to {} {v}, which is not a sequence",
            v.describe()
        ))),
    }
}

impl<'p> Machine<'p> {
    /// The operator an argument expression passes
    pub(crate) fn closure_of(&self, a: &'p Expr, env: &Env<'p>) -> R<Closure<'p>> {
        match a {
            Expr::Lambda(l) => Ok(Closure::Lambda(l, env.clone())),
            Expr::OpRef(id) => Ok(Closure::Global(*id)),
            Expr::Local(s) => {
                let (b, frame) = lookup(env, *s);
                match b {
                    Binding::Op(c) => Ok(c.clone()),
                    Binding::Let(d, ..) => Ok(Closure::Let(d, frame.clone())),
                    _ => Err(Fault::unsupported("a value passed for an operator")),
                }
            }
            // an operator argument the compiler refused, with its reason
            Expr::Unsupported(why) => Err(Fault::unsupported(why.to_string())),
            _ => Err(Fault::unsupported("an expression passed for an operator")),
        }
    }

    pub(crate) fn builtin(&self, bi: Bi, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        if matches!(
            bi,
            Bi::TlcGet | Bi::TlcSet | Bi::RandomElement | Bi::Print | Bi::PrintT | Bi::JavaTime
        ) {
            match self.effects.get() {
                Effects::Run => {}
                // the label goes without its arguments rather than print, set or draw
                Effects::Label => {
                    return Err(Fault::eval("a trace label's argument with an effect"));
                }
                Effects::Deferred => {
                    return Err(Fault::unsupported(format!(
                        "{bi:?} in the entries of a function built in full, which TLC evaluates only at the entries it applies"
                    )));
                }
            }
        }
        let ev = |i: usize| self.eval(&args[i], env, cx);
        // TLC evaluates every argument of an operator its Java overrides, left to right, before
        // the method checks any: a later argument's error comes before an earlier one's type
        let both = || -> R<(Value, Value)> { Ok((ev(0)?, ev(1)?)) };
        // `<` and its kin take any values and raise a module `EvalException` on others
        let ints = || -> R<(i64, i64)> {
            let (a, b) = both()?;
            Ok((mod_int(&a)?, mod_int(&b)?))
        };
        // the arithmetic and `..` take `IntValue`s, which Java casts
        let cast = |ret: &str, name: &str| -> R<(i64, i64)> {
            let (a, b) = both()?;
            let m = || int_method(ret, name, 2);
            Ok((cast_int(&a, &m())?, cast_int(&b, &m())?))
        };
        match bi {
            Bi::Plus => {
                let (a, b) = cast("IntValue", "Plus")?;
                int(a + b, "+")
            }
            Bi::Minus => {
                let (a, b) = cast("IntValue", "Minus")?;
                int(a - b, "-")
            }
            Bi::Times => {
                let (a, b) = cast("IntValue", "Times")?;
                int(a * b, "*")
            }
            Bi::Div => {
                let (a, b) = cast("IntValue", "Divide")?;
                if b == 0 {
                    return Err(Fault::module("The second argument of \\div is 0."));
                }
                int(floor_div(a, b), "\\div")
            }
            Bi::Mod => {
                let (a, b) = cast("IntValue", "Mod")?;
                if b <= 0 {
                    return Err(Fault::module(format!(
                        "The second argument of % should be a positive number, but instead it is: {b}"
                    )));
                }
                int(a.rem_euclid(b), "%")
            }
            Bi::Pow => {
                let (a, b) = cast("IntValue", "Expt")?;
                if b < 0 {
                    return Err(Fault::module(format!(
                        "Trying to raise a number to the negative power {b}"
                    )));
                }
                if a == 0 && b == 0 {
                    return Err(Fault::module("0 ^ 0 is undefined."));
                }
                let r = u32::try_from(b)
                    .ok()
                    .and_then(|b| a.checked_pow(b))
                    .ok_or_else(|| {
                        Fault::overflow(
                            "Overflow when computing the value of ^: TLC's integers are 32-bit",
                        )
                    })?;
                int(r, "^")
            }
            Bi::Lt => ints().map(|(a, b)| Value::Bool(a < b)),
            Bi::Gt => ints().map(|(a, b)| Value::Bool(a > b)),
            Bi::Le => ints().map(|(a, b)| Value::Bool(a <= b)),
            Bi::Ge => ints().map(|(a, b)| Value::Bool(a >= b)),
            Bi::Range => {
                let (a, b) = cast("IntervalValue", "DotDot")?;
                Ok(Value::Lazy(Rc::new(Lazy::Interval(a, b))))
            }
            Bi::Neg => int(-cast_int(&ev(0)?, &int_method("IntValue", "Neg", 1))?, "-"),
            Bi::Nat => Ok(Value::Lazy(Rc::new(Lazy::Nat))),
            Bi::IntSet => Ok(Value::Lazy(Rc::new(Lazy::Int))),
            // TLC holds Real as a placeholder, which fails as a set in its own words
            Bi::Real => Err(Fault::unsupported(
                "Real, which TLC holds as a placeholder rather than a set",
            )),
            Bi::Strings => Ok(Value::Lazy(Rc::new(Lazy::Strings))),
            Bi::Boolean => Ok(Value::set_sorted(vec![Value::FALSE, Value::TRUE])),
            Bi::Union => {
                let (a, b) = (ev(0)?, ev(1)?);
                // TLC's SetEnumValue.cup lists the other side's members with elements(), which
                // sorts an unsorted enumeration and fails where its members do not compare, and
                // otherwise keeps the enumeration's members in the order written
                if value::unsorted_enum(&a).is_some() || value::unsorted_enum(&b).is_some() {
                    return Err(Fault::unsupported(
                        "a union with a set enumeration whose members do not compare",
                    ));
                }
                // TLC dispatches \cup on the first Reducible operand (SetEnumValue or
                // IntervalValue): an empty Reducible returns the other operand untouched; two
                // Reducibles materialize eagerly; otherwise SetCupValue puts the Reducible
                // side first so `Nat \cup {"hello"}` checks `{"hello"}` before `Nat`
                if is_empty_reducible(&a) {
                    return Ok(b);
                }
                if !is_reducible(&a) && is_empty_reducible(&b) {
                    return Ok(a);
                }
                if is_reducible(&a) && is_reducible(&b) {
                    let budget = self.budget();
                    let ma = Members::of(&a, budget)?;
                    let mb = Members::of(&b, budget)?;
                    // union's distinct count is at least max(|a|, |b|), so reject huge sides early
                    budget.check_set_size(ma.len() as u64)?;
                    budget.check_set_size(mb.len() as u64)?;
                    let mut xs = Vec::with_capacity(ma.len().saturating_add(mb.len()).min(16_384));
                    for i in 0..ma.len() {
                        budget.tick()?;
                        xs.push(ma.get(i));
                    }
                    for i in 0..mb.len() {
                        budget.tick()?;
                        let x = mb.get(i);
                        // TLC's Reducible.cup checks `!this.member(elem)` before adding,
                        // raising cross-kind comparison errors when both sides are nonempty
                        if !value::member(&x, &a, budget).map_err(Fault::demote_module)? {
                            xs.push(x);
                            budget.check_set_size(xs.len() as u64)?;
                        }
                    }
                    return Value::set_unsized(xs, budget, false);
                }
                let (first, second) = if !is_reducible(&a) && is_reducible(&b) {
                    (b, a)
                } else {
                    (a, b)
                };
                Ok(Value::Lazy(Rc::new(Lazy::Cup(first, second))))
            }
            Bi::Intersect => {
                let (a, b) = (ev(0)?, ev(1)?);
                // TLC dispatches \cap on the first Reducible operand, then on the first
                // enumerable set, so `0 \cap {}` iterates `{}` and returns `{}` without
                // rejecting `0`
                let unlisted = |v: &Value| matches!(v, Value::Lazy(l) if is_unlisted(l));
                // an unsorted set enumeration is a SetEnumValue, Reducible like any other
                let red = |v: &Value| is_reducible(v) || value::unsorted_enum(v).is_some();
                // a Reducible operand lists the intersection into a ValueVec, which
                // -maxSetSize bounds; without one TLC keeps a lazy SetCapValue
                let reducible = red(&a) || red(&b);
                let origin = (!reducible).then(|| Origin::Cap(a.clone(), b.clone()));
                let (small, other) = if red(&a) {
                    (a, b)
                } else if red(&b) {
                    (b, a)
                } else if a.is_set() && !unlisted(&a) {
                    (a, b)
                } else if b.is_set() && !unlisted(&b) {
                    (b, a)
                } else {
                    (a, b)
                };
                let budget = self.budget();
                // SetEnumValue.cap walks an unsorted enumeration in the order written and
                // keeps what it picks unsorted
                let written = value::unsorted_enum(&small).cloned();
                let ms = match &written {
                    Some(xs) => Members::Walk(xs.clone()),
                    None => listing(Members::of(&small, budget), reducible, "S \\cap T")?,
                };
                let mut out = Vec::new();
                for i in 0..ms.len() {
                    budget.tick()?;
                    let x = ms.get(i);
                    let r = value::member(&x, &other, budget).map_err(Fault::demote_module);
                    if listing(r, reducible, "S \\cap T")? {
                        out.push(x);
                        if reducible {
                            budget.check_set_size(out.len() as u64)?;
                        }
                    }
                }
                match origin {
                    Some(origin) => Ok(ms.unreduced(out, origin)),
                    None if written.is_some() => Value::enumeration(out, budget),
                    None => ms.subset(out, budget),
                }
            }
            Bi::SetMinus => {
                let (a, b) = (ev(0)?, ev(1)?);
                if matches!(&a, Value::Lazy(l) if is_unlisted(l)) {
                    return Ok(Value::Lazy(Rc::new(Lazy::Diff(a, b))));
                }
                // a Reducible `a` lists the difference into a ValueVec, which -maxSetSize
                // bounds; any other `a` TLC keeps as a lazy SetDiffValue
                let written = value::unsorted_enum(&a).cloned();
                let reducible = is_reducible(&a) || written.is_some();
                let budget = self.budget();
                // SetEnumValue.diff walks an unsorted enumeration in the order written and
                // keeps what it picks unsorted
                let ma = match &written {
                    Some(xs) => Members::Walk(xs.clone()),
                    None => listing(Members::of(&a, budget), reducible, "S \\ T")?,
                };
                let mut out = Vec::new();
                for i in 0..ma.len() {
                    budget.tick()?;
                    let x = ma.get(i);
                    let r = value::member(&x, &b, budget).map_err(Fault::demote_module);
                    if !listing(r, reducible, "S \\ T")? {
                        out.push(x);
                        if reducible {
                            budget.check_set_size(out.len() as u64)?;
                        }
                    }
                }
                if written.is_some() {
                    return Value::enumeration(out, budget);
                }
                if reducible {
                    return ma.subset(out, budget);
                }
                Ok(ma.unreduced(out, Origin::Diff(a, b)))
            }
            Bi::Subseteq => {
                let (a, b) = (ev(0)?, ev(1)?);
                Ok(Value::Bool(value::subseteq(&a, &b, self.budget())?))
            }
            Bi::Subset => subset_of(ev(0)?),
            Bi::BigUnion => {
                let s = ev(0)?;
                let budget = self.budget();
                // TLC's UnionValue.union merges a set enumeration of set enumerations at
                // once, adding each member it does not hold yet to a ValueVec, so
                // -maxSetSize bounds the union without repeats; any other UNION it keeps as
                // a lazy UnionValue
                let combine =
                    matches!(&s, Value::Set(xs) if xs.iter().all(|m| matches!(m, Value::Set(_))));
                let ms = Members::of(&s, budget)?;
                let mut xs = Vec::new();
                let mut nonempty_sets = 0usize;
                for i in 0..ms.len() {
                    budget.tick()?;
                    let m = ms.get(i);
                    let mm = Members::of(&m, budget)?;
                    if mm.len() > 0 {
                        nonempty_sets += 1;
                    }
                    for j in 0..mm.len() {
                        budget.tick()?;
                        xs.push(mm.get(j));
                    }
                }
                if !combine {
                    // a lazy UnionValue walks each member's members in turn, repeats and all,
                    // and lists that walk to normalize it
                    let sorted = value::strictly_sorted(&xs, budget)?;
                    return Ok(Value::unreduced_walk(xs, sorted, Origin::Union(s)));
                }
                let union = Value::set_unsized(xs, budget, nonempty_sets >= 2)?;
                if let Value::Set(u) = &union {
                    budget.check_set_size(u.len() as u64)?;
                }
                Ok(union)
            }
            Bi::Domain => ev(0)?.domain(),
            Bi::Seq => {
                // TLC checks that the base is a set only when an operation inspects it
                Ok(Value::Lazy(Rc::new(Lazy::Seq(ev(0)?))))
            }
            // TLC's Len, Tail and SubSeq take a string as the sequence of its characters, in
            // Java's UTF-16 units, and the others refuse one
            Bi::Len => match ev(0)? {
                Value::Str(a) => Ok(Value::Int(a.as_str().encode_utf16().count() as i64)),
                v => Ok(Value::Int(seq_of(&v, "Len")?.len() as i64)),
            },
            Bi::Concat => match (ev(0)?, ev(1)?) {
                (Value::Str(a), Value::Str(b)) => {
                    let s = format!("{}{}", a.as_str(), b.as_str());
                    Ok(Value::Str(self.prog.interner.atom(&s)))
                }
                (a, b) => {
                    let mut xs = seq_of(&a, "\\o")?.to_vec();
                    xs.extend(seq_of(&b, "\\o")?.iter().cloned());
                    Ok(Value::tuple(xs))
                }
            },
            Bi::Append => {
                let (s, x) = both()?;
                let mut xs = seq_of(&s, "Append")?.to_vec();
                xs.push(x.normalized(self.budget())?);
                Ok(Value::tuple(xs))
            }
            Bi::Head => {
                let xs = seq_of(&ev(0)?, "Head")?;
                xs.first()
                    .cloned()
                    .ok_or_else(|| Fault::module("Attempted to apply Head to the empty sequence."))
            }
            Bi::Tail => {
                let v = ev(0)?;
                if let Value::Str(a) = &v {
                    let units: Vec<u16> = a.as_str().encode_utf16().collect();
                    if units.is_empty() {
                        return Err(Fault::module(
                            "Attempted to apply Tail to the empty sequence.",
                        ));
                    }
                    return self.string(&units[1..]);
                }
                let xs = seq_of(&v, "Tail")?;
                if xs.is_empty() {
                    return Err(Fault::module(
                        "Attempted to apply Tail to the empty sequence.",
                    ));
                }
                Ok(Value::tuple(&xs[1..]))
            }
            Bi::SubSeq => {
                let (v, m, n) = (ev(0)?, ev(1)?, ev(2)?);
                let (m, n) = (mod_int(&m)?, mod_int(&n)?);
                let whole = match &v {
                    Value::Str(a) => Chars::Str(a.as_str().encode_utf16().collect()),
                    v => Chars::Seq(seq_of(v, "SubSeq")?),
                };
                let len = match &whole {
                    Chars::Str(u) => u.len(),
                    Chars::Seq(xs) => xs.len(),
                };
                let out_of = |which: &str, k: i64| {
                    Fault::module(format!(
                        "The {which} argument of SubSeq must be in the domain of its first argument:\n{v}\n, but instead it is\n{k}"
                    ))
                };
                let range = if m > n {
                    0..0
                } else if m < 1 {
                    return Err(out_of("second", m));
                } else if n > len as i64 {
                    return Err(out_of("third", n));
                } else {
                    m as usize - 1..n as usize
                };
                match whole {
                    Chars::Str(u) => self.string(&u[range]),
                    Chars::Seq(xs) => Ok(Value::tuple(&xs[range])),
                }
            }
            Bi::SelectSeq => {
                let xs = seq_of(&ev(0)?, "SelectSeq")?;
                let test = self.closure_of(&args[1], env)?;
                let mut out = Vec::new();
                for x in xs.iter() {
                    if self
                        .apply_closure(&test, vec![x.clone()], cx)?
                        .as_bool()
                        .map_err(|f| match f {
                            Fault::Eval(m) => Fault::Module(m),
                            other => other,
                        })?
                    {
                        out.push(x.clone());
                    }
                }
                Ok(Value::tuple(out))
            }
            Bi::IsFiniteSet => match ev(0)? {
                Value::Lazy(l) => Ok(Value::Bool(value::finite(&l, self.budget())?)),
                Value::Set(_) => Ok(Value::TRUE),
                v => Err(Fault::eval(format!(
                    "Attempted to apply IsFiniteSet to {} {v}, which is not a set",
                    v.describe()
                ))),
            },
            // TLC's Cardinality is its size(), which asks the size of each part of a set
            // of functions, records or tuples, failing on one TLC cannot count even where
            // the cardinality would not need it
            Bi::Cardinality => match ev(0)? {
                Value::Set(xs) => count(xs.len() as u64, "Cardinality"),
                v @ Value::Lazy(_) => count(value::tlc_size(&v, self.budget())?, "Cardinality"),
                v => Err(Fault::module(format!(
                    "Attempted to compute the cardinality of {} {v}, which is not a set",
                    v.describe()
                ))),
            },
            Bi::Print => {
                let (out, v) = (ev(0)?, ev(1)?);
                self.prints
                    .borrow_mut()
                    .push(vec![out.to_string(), v.to_string()]);
                Ok(v)
            }
            Bi::PrintT => {
                let out = ev(0)?;
                self.prints.borrow_mut().push(vec![out.to_string()]);
                Ok(Value::TRUE)
            }
            Bi::Assert => {
                // TLC's Assert is Java's, which gets both arguments evaluated, in order, and
                // holds only on TRUE: any other value, a non-Boolean one included, fails it
                let (holds, msg) = (ev(0)?, ev(1)?);
                if matches!(holds, Value::Bool(true)) {
                    return Ok(Value::TRUE);
                }
                Err(Fault::Assert(format!(
                    "The first argument of Assert evaluated to FALSE; the second argument was:\n{msg}"
                )))
            }
            // TLC raises both errors from its TLCGetEval override, which reach it as a runtime
            // exception (exit 75 in Next) rather than a module EvalException
            Bi::TlcGet => match ev(0)? {
                Value::Int(i) if i < 0 => Err(Fault::eval(format!(
                    "The argument of TLCGet should be a nonnegative integer, but instead it is:\n{i}"
                ))),
                Value::Int(i) => self
                    .regs
                    .borrow()
                    .get(&i)
                    .cloned()
                    .ok_or_else(|| Fault::eval(format!("TLCGet({i}) was undefined."))),
                // primed, it is the level of the successor, one more than the state's, except
                // inside ENABLED where TLC evaluates TLCGet("level")' at the current state's level
                Value::Str(s) if s.as_str() == "level" => int(
                    (self.level.get() + u64::from(cx.primed && !cx.enabled)) as i64,
                    "TLCGet(\"level\")",
                ),
                v => Err(Fault::unsupported(format!("TLCGet({v})"))),
            },
            Bi::TlcSet => {
                // TLC evaluates both arguments left-to-right before validating the register key
                let k = ev(0)?;
                let v = ev(1)?;
                match k {
                    Value::Int(i) if i < 0 => Err(Fault::module(format!(
                        "The first argument of TLCSet should be a nonnegative integer, but instead it is {i}"
                    ))),
                    Value::Int(i) => {
                        let v = v.normalized(self.budget())?;
                        self.regs.borrow_mut().insert(i, v);
                        Ok(Value::TRUE)
                    }
                    v => Err(Fault::unsupported(format!("TLCSet({v}, ...)"))),
                }
            }
            // TLC builds `:>` and `@@` on their keys listed, whatever the operands were built on
            Bi::ColonGt => {
                let (k, v) = (ev(0)?, ev(1)?);
                Value::fun(vec![(k, v)], Dom::Listed, self.budget())
            }
            Bi::AtAt => {
                let (f, g) = (ev(0)?, ev(1)?);
                let (Some(mut kv), Some(gv)) = (f.graph(), g.graph()) else {
                    return Err(Fault::module(format!(
                        "Attempted to apply @@ to {f} and {g}, which are not both functions"
                    )));
                };
                // TLC's CombineFcn asks each key of g whether it equals a key of f, in turn,
                // which compares sets as built rather than by their listings
                let budget = self.budget();
                let n = kv.len();
                for (k, v) in gv {
                    let mut found = false;
                    for (fk, _) in &kv[..n] {
                        budget.tick()?;
                        if value::eq(&k, fk, budget)? {
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        kv.push((k, v));
                    }
                }
                Value::fun(kv, Dom::Listed, self.budget())
            }
            Bi::Permutations => {
                let s = ev(0)?.members(self.budget()).map_err(|f| match f {
                    Fault::Eval(m) => Fault::Module(m),
                    other => other,
                })?;
                let n = s.len();
                if n > 9 {
                    return Err(Fault::unsupported(format!(
                        "Permutations of a set of {n} members"
                    )));
                }
                let mut out = Vec::new();
                let mut idx: Vec<usize> = (0..n).collect();
                // up to 9! functions, so the deadline is checked as each is built
                let budget = self.budget();
                permute(&mut idx, 0, &mut |p| {
                    budget.tick()?;
                    out.push(value::fun_sorted(
                        s.iter()
                            .zip(p)
                            .map(|(k, &j)| (k.clone(), s[j].clone()))
                            .collect(),
                        Dom::Listed,
                    ));
                    Ok(())
                })?;
                // TLC's Permutations pre-sizes `new ValueVec(n!)`, which -maxSetSize never
                // bounds
                Value::set_unsized(out, budget, false)
            }
            Bi::SortSeq => {
                let xs = seq_of(&ev(0)?, "SortSeq")?;
                let lt = self.closure_of(&args[1], env)?;
                let mut v = xs.to_vec();
                // an insertion sort: stable, and asks the order only of neighbours
                for i in 1..v.len() {
                    let mut j = i;
                    while j > 0
                        && self
                            .apply_closure(&lt, vec![v[j].clone(), v[j - 1].clone()], cx)?
                            .as_bool()
                            .map_err(|f| match f {
                                Fault::Eval(m) => Fault::Module(m),
                                other => other,
                            })?
                    {
                        v.swap(j, j - 1);
                        j -= 1;
                    }
                }
                Ok(Value::tuple(v))
            }
            Bi::ToString => {
                let v = ev(0)?;
                Ok(Value::Str(
                    self.prog.interner.atom(&v.to_tla_string(self.budget())?),
                ))
            }
            Bi::TlcEval => tlc_eval(ev(0)?, self.budget()),
            Bi::JavaTime | Bi::RandomElement | Bi::Any => Err(Fault::unsupported(format!(
                "{bi:?}, which TLC computes from the clock or randomness"
            ))),
            Bi::MapThenFoldSet => {
                let op = self.closure_of(&args[0], env)?;
                let base = ev(1)?;
                let f = self.closure_of(&args[2], env)?;
                let choose = self.closure_of(&args[3], env)?;
                let mut rest = ev(4)?.members(self.budget())?.to_vec();
                let mut order = Vec::with_capacity(rest.len());
                while !rest.is_empty() {
                    let s = Value::set_sorted(rest.clone());
                    let x = self.apply_closure(&choose, vec![s], cx)?;
                    let at = rest
                        .iter()
                        .position(|y| value::eq(y, &x, self.budget()).unwrap_or(false))
                        .ok_or_else(|| {
                            Fault::eval(format!(
                                "MapThenFoldSet's choose picked {x}, which is not in the set"
                            ))
                        })?;
                    order.push(rest.remove(at));
                }
                let mut acc = base;
                for x in order.into_iter().rev() {
                    let fx = self.apply_closure(&f, vec![x], cx)?;
                    acc = self.apply_closure(&op, vec![fx, acc], cx)?;
                }
                Ok(acc)
            }
        }
    }
}

/// `a \div b`, rounding toward negative infinity
fn floor_div(a: i64, b: i64) -> i64 {
    let q = a / b;
    if (a % b != 0) && ((a < 0) != (b < 0)) {
        q - 1
    } else {
        q
    }
}

fn permute(idx: &mut Vec<usize>, k: usize, f: &mut dyn FnMut(&[usize]) -> R<()>) -> R<()> {
    if k == idx.len() {
        return f(idx);
    }
    for i in k..idx.len() {
        idx.swap(k, i);
        let r = permute(idx, k + 1, f);
        idx.swap(k, i);
        r?;
    }
    Ok(())
}

/// `TLCEval(v)` as TLC forces it: a set it holds lazily is listed, an interval too, and `Nat`,
/// `Int`, `STRING` and `Seq(S)`, which TLC never lists, stay as they are. Listing any other
/// infinite set is TLC's error
fn tlc_eval(v: Value, budget: value::Budget<'_>) -> R<Value> {
    let Value::Lazy(l) = &v else {
        return Ok(v);
    };
    match &**l {
        Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Seq(_) => Ok(v),
        l if is_unlisted(l) => Err(Fault::eval(format!(
            "Attempted to enumerate the non-enumerable set {v} computing TLCEval"
        ))),
        l => value::materialize(l, budget),
    }
}

/// `SUBSET s`, held unlisted
pub(crate) fn subset_of(s: Value) -> R<Value> {
    if !s.is_set() {
        return Err(Fault::eval(format!(
            "Attempted to compute SUBSET of {} {s}, which is not a set",
            s.describe()
        )));
    }
    Ok(Value::Lazy(Rc::new(Lazy::Subset(s))))
}
