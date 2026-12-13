//! Scalar operands of staged roots and bindings
use crate::stage::{
    Stmt,
    expr::{ExprKind, StageExpr},
    scalar::{Op, Root},
    temp::Temp,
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
            let ty = annotation(st.ty())?;
            let v = match st.expr().kind() {
                ExprKind::Runtime(op, _) => vars.runtime(b, op, state.clone(), next.clone())?,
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
                _ => vars.operand(st.expr(), ty.clone())?,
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
    pub fn check(&self, c: &crate::stage::Cond) -> R<Val> {
        match c {
            crate::stage::Cond::Const(x) => Ok(Val::bool(*x)),
            crate::stage::Cond::Rt(root) => self.cond(root),
        }
    }
    pub fn cond(&self, s: &Root) -> R<Val> {
        self.value(s, Ty::Bool)
    }
    pub fn word(&self, s: &Root) -> R<Val> {
        self.value(s, Ty::Int(Int::U64))
    }
    fn value(&self, s: &Root, ty: Ty) -> R<Val> {
        self.eval(s.ops().ok_or_else(|| unsupported(s))?, ty)
    }
    fn operand(&self, e: &StageExpr, ty: Ty) -> R<Val> {
        match e.kind() {
            ExprKind::Temp(t) => {
                let v = self.get(*t)?;
                if *v.ty() != ty {
                    return Err(unsupported("temp type"));
                }
                Ok(v)
            }
            ExprKind::Scalar(_, ops) => self.eval(ops, ty),
            _ => Err(unsupported(&e.to_string())),
        }
    }
    fn eval(&self, ops: &[Op], ty: Ty) -> R<Val> {
        let mut stack = Vec::new();
        let pop = |s: &mut Vec<Operand>| s.pop().ok_or_else(|| unsupported("scalar arity"));
        for &op in ops {
            let v = match op {
                Op::Temp(t) => self.get(t)?,
                Op::Bool(x) => Val::bool(x),
                Op::Number(n, None) => {
                    stack.push(Operand::Literal(n));
                    continue;
                }
                Op::Number(n, Some(i)) => Val::try_int(i, n)?,
                Op::Cast(i) => pop(&mut stack)?.resolve(Some(Int::I32))?.cast(i)?,
                Op::Select => {
                    let no = pop(&mut stack)?;
                    let (yes, no) = pop(&mut stack)?.pair(no)?;
                    Val::select(pop(&mut stack)?.resolve(None)?, yes, no)?
                }
                Op::Not => {
                    let x = pop(&mut stack)?.resolve(None)?;
                    if *x.ty() == Ty::Bool {
                        x.logical_not()?
                    } else {
                        x.bit_not()?
                    }
                }
                Op::Neg => match pop(&mut stack)? {
                    Operand::Literal(n) => {
                        stack.push(Operand::Literal(
                            n.checked_neg()
                                .ok_or_else(|| unsupported("negative literal"))?,
                        ));
                        continue;
                    }
                    Operand::Value(x) => x.wrapping_neg()?,
                },
                Op::Field(k) => pop(&mut stack)?.resolve(None)?.field(k)?,
                Op::Index => {
                    let i = pop(&mut stack)?.resolve(Some(Int::U64))?;
                    pop(&mut stack)?.resolve(None)?.index(i)?
                }
                Op::Binary(op) => {
                    let right = pop(&mut stack)?;
                    let left = pop(&mut stack)?;
                    let (x, y) = if matches!(op, BinOp::Shl | BinOp::Shr) {
                        (left.resolve(None)?, right.resolve(Some(Int::I32))?)
                    } else {
                        left.pair(right)?
                    };
                    x.binary(op, y)?
                }
                Op::Unary(op) => Val::intrinsic(op, vec![pop(&mut stack)?.resolve(None)?])?,
                Op::Method(op) => {
                    let y = pop(&mut stack)?;
                    let x = pop(&mut stack)?.resolve(None)?;
                    let ty = if matches!(op, Intrinsic::WrappingShl | Intrinsic::WrappingShr) {
                        Some(Int::U32)
                    } else {
                        x.ty().int()
                    };
                    Val::intrinsic(op, vec![x, y.resolve(ty)?])?
                }
            };
            stack.push(Operand::Value(v));
        }
        let v = pop(&mut stack)?.resolve(ty.int())?;
        if !stack.is_empty() || *v.ty() != ty {
            return Err(unsupported("scalar type"));
        }
        Ok(v)
    }
}

fn annotation(s: &str) -> R<Ty> {
    if s == "bool" {
        return Ok(Ty::Bool);
    }
    if let Some(xs) = s.strip_prefix('(').and_then(|x| x.strip_suffix(')')) {
        return Ok(Ty::Tuple(xs.split(", ").map(annotation).collect::<R<_>>()?));
    }
    if let Some(n) = s.strip_prefix("[u64; ").and_then(|x| x.strip_suffix(']')) {
        return Ok(Ty::Array(
            Box::new(super::U64),
            n.parse().map_err(|_| unsupported(s))?,
        ));
    }
    Ok(Ty::Int(Int::from_rust(s).ok_or_else(|| unsupported(s))?))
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
            RuntimeOp::Match { index, ranges } => {
                let index = b.once("code", self.operand(index, super::U64)?)?;
                let found = b.let_val("found", Val::bool(false))?;
                for &(lo, hi) in ranges {
                    let first = Val::u64(lo as u64);
                    let hit = if lo == hi {
                        index.clone().eq(first)?
                    } else {
                        index
                            .clone()
                            .ge(first)?
                            .and(index.clone().le(Val::u64(hi as u64))?)?
                    };
                    b.assign_local(&found, found.get().or(hit)?)?;
                }
                Ok(found.get())
            }
            RuntimeOp::BitMember { index, words } => {
                let index = b.once("index", self.operand(index, super::U64)?)?;
                let word = if let [(x, mask)] = words.as_slice() {
                    self.operand(x, super::U64)?.bit_and(Val::u64(*mask))?
                } else {
                    b.switch_val(
                        Ty::Int(Int::U64),
                        index.clone().shift_right(Val::u32(6))?,
                        |sw| {
                            for (i, (x, mask)) in words.iter().enumerate() {
                                sw.arm(&[i as i128], |_| {
                                    self.operand(x, super::U64)?.bit_and(Val::u64(*mask))
                                })?;
                            }
                            sw.default(|_| Ok(Val::u64(0)))
                        },
                    )?
                };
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
                    .map(|(s, ty)| self.operand(s, ty))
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
                    self.operand(guard, Ty::Bool)?,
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
                    vec![self.operand(domain, Ty::Int(Int::U32))?],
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
                        b.guard(vars.operand(check, Ty::Bool)?, |b| {
                            b.assign_local(&oks[*k], Val::bool(false))?;
                            b.break_loop()
                        })?;
                    }
                    let value = vars.operand(predicate, Ty::Bool)?;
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
        keys: &[StageExpr],
        guards: &[StageExpr],
    ) -> R<Val> {
        let cap = build.unwrap_or(keys.len()) as u64;
        if keys.len() != guards.len() || cap == 0 {
            return Err(unsupported("sparse shape"));
        }
        let keys = Val::array(
            Ty::Int(Int::U64),
            keys.iter()
                .map(|x| self.operand(x, super::U64))
                .collect::<R<_>>()?,
        )?;
        let len = guards.len() as u64;
        let guards = Val::array(
            Ty::Bool,
            guards
                .iter()
                .map(|x| self.operand(x, Ty::Bool))
                .collect::<R<_>>()?,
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
    pub fn count(&self, b: &mut BlockBuilder<'_, '_>, mult: &crate::stage::Mult) -> R<Val> {
        use crate::stage::Mult;
        match mult {
            Mult::Const(n) => Ok(Val::u32(*n)),
            Mult::Runtime(c, factors) => {
                // two capped factors fit in a u64; zero is the packed overflow sentinel
                let cap = Val::u64(warpspec_abi::MULT_CAP_I64 as u64);
                let clamp = |x| Val::intrinsic(Intrinsic::Min, vec![x, cap.clone()]);
                let product = b.let_val("product", Val::u64(*c))?;
                for factor in factors {
                    let x = self.value(factor, Ty::Int(Int::I64))?.cast(Int::U64)?;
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
