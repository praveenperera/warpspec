//! Scalar operands of staged roots and bindings
//!
//! The stager still stores compound scalar operations in Raw nodes. Decode only its
//! closed operator vocabulary over literals and Temp tokens. There is no identifier
//! resolution, helper lookup, item syntax or access to a rendered model here.

use crate::stage::{
    Stmt,
    expr::ExprKind,
    temp::{self, Temp},
};
use std::collections::HashMap;
use warpspec_lir::{
    build::{BlockBuilder, BuildError, BuildResult as R, StagedVal as Val, state},
    ir::{BinOp, Int, Intrinsic, Ty},
};

#[derive(Clone, Default)]
pub(super) struct Values(HashMap<Temp, Val>);

fn unsupported(s: &str) -> BuildError {
    BuildError::InvalidMeta(format!("unsupported staged scalar: {s:?}"))
}

impl Values {
    pub fn bind(b: &mut BlockBuilder<'_, '_>, state: Val, stmts: &[Stmt]) -> R<Self> {
        Self::transition(b, state, None, stmts)
    }
    pub fn transition(
        b: &mut BlockBuilder<'_, '_>,
        state: Val,
        next: Option<Val>,
        stmts: &[Stmt],
    ) -> R<Self> {
        Self::default().extend(b, state, next, stmts)
    }
    fn extend(
        mut self,
        b: &mut BlockBuilder<'_, '_>,
        state: Val,
        next: Option<Val>,
        stmts: &[Stmt],
    ) -> R<Self> {
        let vars = &mut self;
        for st in stmts {
            if let ExprKind::Runtime(op, _) = st.expr().kind() {
                let v = vars.runtime(b, op, state.clone(), next.clone())?;
                vars.0
                    .insert(st.name(), b.let_val(&format!("v{}", st.name().0), v)?.get());
                continue;
            }
            let ty = match st.ty() {
                "bool" => Ty::Bool,
                t => Ty::Int(Int::from_rust(t).ok_or_else(|| unsupported(t))?),
            };
            let v = match st.expr().kind() {
                ExprKind::Runtime(..) => unreachable!(),
                ExprKind::Temp(t) => vars.get(*t)?,
                ExprKind::Read {
                    source,
                    word,
                    off,
                    width,
                } => {
                    let state = match source {
                        crate::stage::expr::StateSource::Current => &state,
                        crate::stage::expr::StateSource::Next => {
                            next.as_ref().ok_or_else(|| unsupported("next state"))?
                        }
                    };
                    let (_, words) = state.ty().array().ok_or_else(|| unsupported("state"))?;
                    state::read(
                        state.clone(),
                        state::Leaf::new(words, *word as u64, *off, *width)?,
                    )?
                }
                ExprKind::Raw(raw) => vars.value(raw, ty.clone())?,
            };
            if *v.ty() != ty {
                return Err(unsupported(st.ty()));
            }
            vars.0
                .insert(st.name(), b.let_val(&format!("v{}", st.name().0), v)?.get());
        }
        Ok(self)
    }
    fn get(&self, t: Temp) -> R<Val> {
        self.0
            .get(&t)
            .cloned()
            .ok_or_else(|| unsupported("unbound temp"))
    }
    pub fn cond(&self, s: &str) -> R<Val> {
        self.value(s, Ty::Bool)
    }
    pub fn word(&self, s: &str) -> R<Val> {
        self.value(s, Ty::Int(Int::U64))
    }
    fn value(&self, s: &str, ty: Ty) -> R<Val> {
        let mut input = Operands {
            rest: s,
            vars: self,
        };
        let v = input.expr(0, 0)?.resolve(ty.int())?;
        if !input.rest.trim().is_empty() || *v.ty() != ty {
            return Err(unsupported(s));
        }
        Ok(v)
    }
}

// an unsuffixed literal takes its width from the other operand or its binding
enum Operand {
    Literal(i128),
    Value(Val),
}
impl Operand {
    fn width(&self) -> Option<Int> {
        match self {
            Self::Literal(_) => None,
            Self::Value(v) => v.ty().int(),
        }
    }
    fn resolve(self, hint: Option<Int>) -> R<Val> {
        match self {
            Self::Literal(n) => {
                Val::try_int(hint.ok_or_else(|| unsupported("ambiguous integer"))?, n)
            }
            Self::Value(v) => Ok(v),
        }
    }
    fn pair(self, right: Self) -> R<(Val, Val)> {
        let hint = self.width().or(right.width());
        Ok((self.resolve(hint)?, right.resolve(hint)?))
    }
}

struct Operands<'a> {
    rest: &'a str,
    vars: &'a Values,
}
impl Operands<'_> {
    fn take(&mut self, token: &str) -> bool {
        if let Some(rest) = self.rest.trim_start().strip_prefix(token) {
            self.rest = rest;
            true
        } else {
            false
        }
    }
    fn expect(&mut self, token: &str) -> R<()> {
        if self.take(token) {
            Ok(())
        } else {
            Err(unsupported(self.rest))
        }
    }
    fn int(&mut self) -> Option<Int> {
        let s = self.rest.trim_start();
        let end = s
            .find(|c: char| !c.is_ascii_alphanumeric())
            .unwrap_or(s.len());
        let i = Int::from_rust(&s[..end])?;
        self.rest = &s[end..];
        Some(i)
    }
    fn atom(&mut self, depth: usize) -> R<Operand> {
        use Operand::{Literal, Value};
        self.rest = self.rest.trim_start();
        if self.take("(") {
            let x = self.expr(0, depth)?;
            self.expect(")")?;
            return Ok(x);
        }
        if self.take("if ") {
            let cond = self.expr(0, depth)?.resolve(None)?;
            self.expect("{")?;
            let yes = self.expr(0, depth)?;
            self.expect("}")?;
            self.expect("else")?;
            self.expect("{")?;
            let no = self.expr(0, depth)?;
            self.expect("}")?;
            let (yes, no) = yes.pair(no)?;
            return Ok(Value(Val::select(cond, yes, no)?));
        }
        if self.take("true") {
            return Ok(Value(Val::bool(true)));
        }
        if self.take("false") {
            return Ok(Value(Val::bool(false)));
        }
        if self.take("!") {
            let v = self.expr(12, depth)?.resolve(None)?;
            return Ok(Value(if v.ty() == &Ty::Bool {
                v.logical_not()?
            } else {
                v.bit_not()?
            }));
        }
        if self.take("-") {
            return Ok(match self.expr(12, depth)? {
                Literal(n) => Literal(
                    n.checked_neg()
                        .ok_or_else(|| unsupported("negative literal"))?,
                ),
                Value(v) => Value(v.wrapping_neg()?),
            });
        }
        if let Some((range, t)) = temp::refs(self.rest).next().filter(|(r, _)| r.start == 0) {
            self.rest = &self.rest[range.end..];
            return Ok(Value(self.vars.get(t)?));
        }
        let radix = if self.take("0x") { 16 } else { 10 };
        let end = self
            .rest
            .find(|c: char| !c.is_digit(radix) && c != '_')
            .unwrap_or(self.rest.len());
        let n = i128::from_str_radix(&self.rest[..end].replace('_', ""), radix)
            .map_err(|_| unsupported(self.rest))?;
        self.rest = &self.rest[end..];
        Ok(if let Some(i) = self.int() {
            Value(Val::try_int(i, n)?)
        } else {
            Literal(n)
        })
    }
    fn expr(&mut self, min: u8, depth: usize) -> R<Operand> {
        use BinOp::*;
        use Operand::Value;
        if depth > 96 {
            return Err(unsupported("scalar nesting"));
        }
        let mut left = self.atom(depth + 1)?;
        loop {
            self.rest = self.rest.trim_start();
            if min <= 11 && self.take("as ") {
                let ty = self.int().ok_or_else(|| unsupported(self.rest))?;
                left = Value(left.resolve(Some(Int::I32))?.cast(ty)?);
                continue;
            }
            if self.take("[") {
                let i = self.expr(0, depth + 1)?.resolve(Some(Int::U64))?;
                self.expect("]")?;
                left = Value(left.resolve(None)?.index(i)?);
                continue;
            }
            if self.take(".") {
                let x = left.resolve(None)?;
                if self.rest.starts_with(|c: char| c.is_ascii_digit()) {
                    let end = self
                        .rest
                        .find(|c: char| !c.is_ascii_digit())
                        .unwrap_or(self.rest.len());
                    let k = self.rest[..end]
                        .parse()
                        .map_err(|_| unsupported(self.rest))?;
                    self.rest = &self.rest[end..];
                    left = Value(x.field(k)?);
                    continue;
                }
                if let Some((token, op)) = [
                    ("wrapping_add(", Add),
                    ("wrapping_sub(", Sub),
                    ("wrapping_mul(", Mul),
                ]
                .into_iter()
                .find(|(t, _)| self.rest.starts_with(t))
                {
                    self.expect(token)?;
                    let y = self.expr(0, depth + 1)?.resolve(x.ty().int())?;
                    self.expect(")")?;
                    left = Value(x.binary(op, y)?);
                    continue;
                }
                let op = if self.take("count_ones()") {
                    Intrinsic::CountOnes
                } else if self.take("trailing_zeros()") {
                    Intrinsic::TrailingZeros
                } else if self.take("leading_zeros()") {
                    Intrinsic::LeadingZeros
                } else if self.take("reverse_bits()") {
                    Intrinsic::ReverseBits
                } else {
                    let (name, op) = [
                        ("rem_euclid(", Intrinsic::RemEuclid),
                        ("div_euclid(", Intrinsic::DivEuclid),
                        ("wrapping_shl(", Intrinsic::WrappingShl),
                        ("wrapping_shr(", Intrinsic::WrappingShr),
                        ("min(", Intrinsic::Min),
                        ("max(", Intrinsic::Max),
                    ]
                    .into_iter()
                    .find(|(name, _)| self.rest.starts_with(name))
                    .ok_or_else(|| unsupported(self.rest))?;
                    self.expect(name)?;
                    let ty = if matches!(op, Intrinsic::WrappingShl | Intrinsic::WrappingShr) {
                        Some(Int::U32)
                    } else {
                        x.ty().int()
                    };
                    let y = self.expr(0, depth + 1)?.resolve(ty)?;
                    self.expect(")")?;
                    left = Value(Val::intrinsic(op, vec![x, y])?);
                    continue;
                };
                left = Value(Val::intrinsic(op, vec![x])?);
                continue;
            }
            let Some((token, prec, op)) = [
                ("||", 1, Or),
                ("&&", 2, And),
                ("==", 3, Eq),
                ("!=", 3, Ne),
                ("<=", 3, Le),
                (">=", 3, Ge),
                ("<<", 7, Shl),
                (">>", 7, Shr),
                ("<", 3, Lt),
                (">", 3, Gt),
                ("|", 4, BitOr),
                ("^", 5, BitXor),
                ("&", 6, BitAnd),
                ("+", 8, Add),
                ("-", 8, Sub),
                ("*", 9, Mul),
                ("/", 9, Div),
                ("%", 9, Rem),
            ]
            .into_iter()
            .find(|(s, _, _)| self.rest.starts_with(s)) else {
                break;
            };
            if prec < min {
                break;
            }
            self.rest = &self.rest[token.len()..];
            let right = self.expr(prec + 1, depth + 1)?;
            let (x, y) = if matches!(op, Shl | Shr) {
                (left.resolve(None)?, right.resolve(Some(Int::I32))?)
            } else {
                left.pair(right)?
            };
            left = Value(x.binary(op, y)?);
        }
        Ok(left)
    }
}

impl Values {
    fn runtime(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        op: &crate::stage::expr::RuntimeOp,
        state: Val,
        next: Option<Val>,
    ) -> R<Val> {
        use crate::stage::expr::RuntimeOp;
        use warpspec_lir::ir::ArenaFn;
        match op {
            RuntimeOp::BitMember { index, words } => {
                let index = b.once("index", self.word(index)?)?;
                let word = b.switch_val(
                    Ty::Int(Int::U64),
                    index.clone().shift_right(Val::u32(6))?,
                    |sw| {
                        for (i, (x, mask)) in words.iter().enumerate() {
                            sw.arm(&[i as i128], |_| self.word(x)?.bit_and(Val::u64(*mask)))?;
                        }
                        sw.default(|_| Ok(Val::u64(0)))
                    },
                )?;
                word.shift_right(index.bit_and(Val::u64(63))?)?
                    .bit_and(Val::u64(1))?
                    .ne(Val::u64(0))
            }
            RuntimeOp::SparseBuild { cap, keys, guards } => {
                self.sparse(b, Some(*cap), keys, guards)
            }
            RuntimeOp::SparseKeep { keys, guards } => self.sparse(b, None, keys, guards),
            RuntimeOp::Call { op, args, guard } => {
                let (inputs, output) = op.sig();
                if inputs.len() != args.len() {
                    return Err(unsupported("arena operands"));
                }
                let args = args
                    .iter()
                    .zip(inputs)
                    .map(|(s, ty)| self.value(s, ty))
                    .collect::<R<_>>()?;
                let call = Val::arena(*op, args)?;
                let Some(guard) = guard else { return Ok(call) };
                let unused = match output.tuple().and_then(|xs| xs.first()) {
                    Some(Ty::Bool) => Val::bool(false),
                    Some(Ty::Int(Int::I64)) => Val::i64(0),
                    Some(Ty::Int(Int::U32)) => {
                        Val::arena(ArenaFn::Boolean, vec![Val::bool(false)])?
                    }
                    _ => return Err(unsupported("arena guard result")),
                };
                b.if_val(
                    output,
                    self.cond(guard)?,
                    |_| Ok(call),
                    |_| Ok(Val::tuple(vec![unused, Val::bool(true)])),
                )
            }
            RuntimeOp::Quantify {
                all,
                domain,
                elem,
                body,
                checks,
                flags,
                predicate,
            } => {
                let members = Val::arena(
                    ArenaFn::Members,
                    vec![self.value(domain, Ty::Int(Int::U32))?],
                )?;
                let members = b.let_val("members", members)?;
                let slice = members.get().field(0)?;
                let acc = b.let_val("acc", Val::bool(*all))?;
                let oks = (0..*flags)
                    .map(|k| b.let_val(&format!("ok{k}"), Val::bool(true)))
                    .collect::<R<Vec<_>>>()?;
                b.for_range_val("member", Val::u64(0), slice.clone().field(1)?, |b, i| {
                    let item = Val::arena(ArenaFn::At, vec![slice.field(0)?, i])?;
                    let mut vars = self.clone();
                    vars.0.insert(*elem, b.let_val("elem", item)?.get());
                    let vars = vars.extend(b, state, next, body)?;
                    for (check, k) in checks {
                        b.guard(vars.cond(check.code())?, |b| {
                            b.assign_local(&oks[*k], Val::bool(false))?;
                            b.break_loop()
                        })?;
                    }
                    let value = vars.cond(predicate)?;
                    b.if_then(value.ne(Val::bool(*all))?, |b| {
                        b.assign_local(&acc, Val::bool(!all))?;
                        b.break_loop()
                    })
                })?;
                let mut result = vec![acc.get(), members.get().field(1)?, Val::bool(true)];
                result.extend(oks.iter().map(|x| x.get()));
                Ok(Val::tuple(result))
            }
        }
    }
}

impl Values {
    // keep preserves input order; build inserts new keys in order, dropping duplicates
    fn sparse(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        build: Option<usize>,
        keys: &[String],
        guards: &[String],
    ) -> R<Val> {
        let cap = build.unwrap_or(keys.len()) as u64;
        if keys.len() != guards.len() || cap == 0 {
            return Err(unsupported("sparse shape"));
        }
        let keys = Val::array(
            Ty::Int(Int::U64),
            keys.iter().map(|x| self.word(x)).collect::<R<_>>()?,
        )?;
        let len = guards.len() as u64;
        let guards = Val::array(
            Ty::Bool,
            guards.iter().map(|x| self.cond(x)).collect::<R<_>>()?,
        )?;
        let keys = b.let_val("keys", keys)?;
        let enabled = b.let_val("keep", guards)?;
        let result = b.let_val("sorted", Val::fill(Val::u64(0), cap))?;
        let n = b.let_val("size", Val::u64(0))?;
        let over = b.let_val("over", Val::bool(false))?;
        b.for_range_val("candidate", Val::u64(0), Val::u64(len), |b, j| {
            b.guard(enabled.get().index(j.clone())?, |b| b.continue_loop())?;
            let x = b.once("key", keys.get().index(j)?)?;
            if build.is_some() {
                let found = b.let_val("found", Val::bool(false))?;
                b.for_range_val("i", Val::u64(0), n.get(), |b, i| {
                    b.if_then(result.get().index(i)?.eq(x.clone())?, |b| {
                        b.assign_local(&found, Val::bool(true))?;
                        b.break_loop()
                    })
                })?;
                b.if_then(found.get(), |b| b.continue_loop())?;
                b.if_then(n.get().eq(Val::u64(cap))?, |b| {
                    b.assign_local(&over, Val::bool(true))?;
                    b.continue_loop()
                })?;
                let pos = b.let_val("pos", n.get())?;
                b.while_loop(pos.get().gt(Val::u64(0))?, |b| {
                    let prev = pos.get().wrapping_sub(Val::u64(1))?;
                    let key = result.get().index(prev.clone())?;
                    b.if_then(key.clone().lt(x.clone())?, |b| b.break_loop())?;
                    b.assign(result.place().index(pos.get())?, key)?;
                    b.assign_local(&pos, prev)
                })?;
                b.assign(result.place().index(pos.get())?, x)?;
            } else {
                b.assign(result.place().index(n.get())?, x)?;
            }
            b.assign_local(&n, n.get().wrapping_add(Val::u64(1))?)
        })?;
        let mut fields = vec![result.get(), n.get()];
        if build.is_some() {
            fields.push(over.get())
        }
        Ok(Val::tuple(fields))
    }
}

impl Values {
    pub fn count(&self, b: &mut BlockBuilder<'_, '_>, mult: crate::stage::Mult) -> R<Val> {
        use crate::stage::Mult;
        match mult {
            Mult::Const(n) => Ok(Val::u32(n)),
            Mult::Runtime(c, factors) => {
                // two capped factors fit in a u64; zero is the packed overflow sentinel
                let cap = Val::u64(warpspec_abi::MULT_CAP_I64 as u64);
                let clamp = |x| Val::intrinsic(Intrinsic::Min, vec![x, cap.clone()]);
                let product = b.let_val("product", Val::u64(c))?;
                for factor in factors {
                    let x = self.value(&factor, Ty::Int(Int::I64))?.cast(Int::U64)?;
                    b.assign_local(&product, clamp(product.get().wrapping_mul(clamp(x)?)?)?)?;
                }
                Val::select(
                    product.get().ge(cap)?,
                    Val::u32(0),
                    product.get().cast(Int::U32)?,
                )
            }
        }
    }
}
