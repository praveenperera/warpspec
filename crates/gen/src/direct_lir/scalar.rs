//! Scalar operands of staged roots and bindings
mod arena;
mod loops;
use crate::stage::{
    Stmt,
    expr::{ExprKind, StageExpr},
    operand::{Binding, Op, Root, Wide},
    temp::Temp,
};
use std::collections::HashMap;
use warpspec_lir::{
    build::{BlockBuilder, BuildError, BuildResult as R, StagedVal as Val, state},
    ir::{BinOp, Int, Intrinsic, Ty},
};

#[derive(Clone, Default)]
pub(super) struct Values {
    temps: HashMap<Temp, Val>,
    bindings: HashMap<Binding, Val>,
    iterations: HashMap<usize, Val>,
    reached: Vec<Val>,
}

fn unsupported(s: &str) -> BuildError {
    BuildError::UnsupportedExpression(format!("{s:.160}"))
}

/// The handle an arena operation that failed, or a guarded one that did not run, leaves in
/// place of a value (`gm::FAILED`): an id no value has, which any operation on it fails, so it
/// never passes for FALSE
fn failed_handle() -> Val {
    Val::u32(warpspec_intern::gm::FAILED)
}

impl Values {
    pub(super) fn shared(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        s: Val,
        block: &mut crate::plan::Block,
        stmts: &[Stmt],
    ) -> R<usize> {
        let mut n = 0;
        for st in stmts {
            if let Some(expr) = block.bind(st) {
                let def = Stmt::pure(st.name(), st.ty().clone(), expr);
                *self = std::mem::take(self).extend(b, s.clone(), None, &[def])?;
                n += 1;
            } else if let Some(alias) = block.alias(st.name()) {
                self.temps.insert(st.name(), self.get(alias)?);
            }
        }
        Ok(n)
    }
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
    pub(super) fn extend(
        mut self,
        b: &mut BlockBuilder<'_, '_>,
        state: Val,
        next: Option<Val>,
        stmts: &[Stmt],
    ) -> R<Self> {
        let vars = &mut self;
        for st in stmts {
            if vars.temps.contains_key(&st.name()) {
                continue;
            }
            let ty = st.ty().lir();
            let v = match st.expr().kind() {
                ExprKind::Loop { search, .. } => {
                    vars.quantifier(b, search, state.clone(), next.clone())?
                }
                ExprKind::Runtime(op, _) => vars.runtime(b, op, state.clone(), next.clone())?,
                ExprKind::Temp(t) => vars.get(*t)?,
                ExprKind::Scalar(ops) => vars.eval(ops, ty.clone(), Some(b))?,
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
            };
            if *v.ty() != ty {
                return Err(unsupported(&st.ty().to_string()));
            }
            vars.temps
                .insert(st.name(), b.let_val(&format!("v{}", st.name().0), v)?.get());
        }
        Ok(self)
    }
    fn get(&self, t: Temp) -> R<Val> {
        self.temps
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
    pub(super) fn value(&self, s: &Root, ty: Ty) -> R<Val> {
        self.eval(s, ty, None)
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
            ExprKind::Runtime(op, _) => match **op {
                crate::stage::expr::RuntimeOp::Lazy(k) => Ok(Val::u32(k)),
                _ => Err(unsupported("nested runtime")),
            },
            ExprKind::Scalar(ops) => self.eval(ops, ty, None),
            _ => Err(unsupported(&e.to_string())),
        }
    }
    fn eval(&self, root: &Root, ty: Ty, mut block: Option<&mut BlockBuilder<'_, '_>>) -> R<Val> {
        let mut ops = Vec::new();
        root.walk(&mut |op| ops.push(op));
        let mut stack = Vec::new();
        let pop = |s: &mut Vec<Operand>| s.pop().ok_or_else(|| unsupported("scalar arity"));
        for (index, &op) in ops.iter().enumerate() {
            let default = matches!(ops.get(index + 1), Some(Op::Cast(_))).then_some(Int::I32);
            let v = match op {
                Op::Temp(t) => self.get(t)?,
                Op::Array(n) => {
                    let start = stack
                        .len()
                        .checked_sub(n)
                        .ok_or_else(|| unsupported("array arity"))?;
                    Val::array(
                        super::U64,
                        stack
                            .drain(start..)
                            .map(|x: Operand| x.resolve(Some(Int::U64)))
                            .collect::<R<_>>()?,
                    )?
                }
                Op::Fill(n) => Val::fill(pop(&mut stack)?.resolve(Some(Int::U64))?, n),
                Op::Wide(n, op) => {
                    use warpspec_lir::build::words::Carrier;
                    let b = block
                        .as_deref_mut()
                        .ok_or_else(|| unsupported("wide root without binding"))?;
                    let w = Carrier::new(n)?;
                    let output = match op {
                        Wide::Convert(to) => Carrier::new(to)?,
                        _ => w,
                    };
                    b.block_val(output.ty(), |b| {
                        let rhs = pop(&mut stack)?;
                        Ok(match op {
                            Wide::Not => w.not(b, rhs.resolve(None)?)?,
                            Wide::Convert(to) => {
                                Carrier::conv(w, Carrier::new(to)?, b, rhs.resolve(None)?)?
                            }
                            Wide::And => {
                                w.and(b, pop(&mut stack)?.resolve(None)?, rhs.resolve(None)?)?
                            }
                            Wide::Or => {
                                w.or(b, pop(&mut stack)?.resolve(None)?, rhs.resolve(None)?)?
                            }
                            Wide::Shl => w.shl_dyn(
                                b,
                                pop(&mut stack)?.resolve(None)?,
                                rhs.resolve(Some(Int::U32))?,
                            )?,
                            Wide::Shr => w.shr_dyn(
                                b,
                                pop(&mut stack)?.resolve(None)?,
                                rhs.resolve(Some(Int::U32))?,
                            )?,
                        })
                    })?
                }

                Op::Local(id) => self
                    .bindings
                    .get(&id)
                    .cloned()
                    .ok_or_else(|| unsupported("unbound loop state"))?,
                Op::Reached(k) => self
                    .reached
                    .get(k)
                    .cloned()
                    .ok_or_else(|| unsupported("loop level"))?,
                Op::Bool(x) => Val::bool(x),
                Op::Number(n, None) => {
                    stack.push(Operand::Literal(n));
                    continue;
                }
                Op::Number(n, Some(i)) => Val::try_int(i, n)?,
                Op::Cast(i) => match pop(&mut stack)? {
                    Operand::Literal(n) if n < 0 && !i.signed() => {
                        Val::try_int(Int::I32, n)?.cast(i)?
                    }
                    operand => operand.resolve(Some(i))?.cast(i)?,
                },
                Op::Select => {
                    let no = pop(&mut stack)?;
                    let (yes, no) = pop(&mut stack)?.pair(no, default)?;
                    Val::select(pop(&mut stack)?.resolve(None)?, yes, no)?
                }
                Op::Not => {
                    let arg = pop(&mut stack)?;
                    if let Operand::Literal(n) = arg {
                        stack.push(Operand::Complement(n));
                        continue;
                    }
                    let x = arg.resolve(None)?;
                    if *x.ty() == Ty::Bool {
                        x.logical_not()?
                    } else {
                        x.bit_not()?
                    }
                }
                Op::Field(k) => pop(&mut stack)?.resolve(None)?.field(k)?,
                Op::Index => {
                    let i = pop(&mut stack)?.resolve(Some(Int::U64))?;
                    pop(&mut stack)?.resolve(None)?.index(i)?
                }
                Op::Binary(op) => {
                    let right = pop(&mut stack)?;
                    let left = pop(&mut stack)?;
                    let (x, y) = if matches!(op, BinOp::Shl | BinOp::Shr) {
                        (left.resolve(default)?, right.resolve(Some(Int::I32))?)
                    } else {
                        left.pair(right, default)?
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

// an unsuffixed literal takes its width from the other operand or its binding
enum Operand {
    Literal(i128),
    Complement(i128),
    Value(Val),
}
impl Operand {
    fn width(&self) -> Option<Int> {
        match self {
            Self::Literal(_) | Self::Complement(_) => None,
            Self::Value(v) => v.ty().int(),
        }
    }
    fn resolve(self, hint: Option<Int>) -> R<Val> {
        match self {
            Self::Literal(n) => {
                Val::try_int(hint.ok_or_else(|| unsupported("ambiguous integer"))?, n)
            }
            Self::Complement(n) => Self::Literal(n).resolve(hint)?.bit_not(),
            Self::Value(v) => Ok(v),
        }
    }
    fn pair(self, right: Self, default: Option<Int>) -> R<(Val, Val)> {
        let hint = self.width().or(right.width()).or(default);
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
            RuntimeOp::QuantRange { .. } | RuntimeOp::Recur { .. } | RuntimeOp::Witness { .. } => {
                self.loop_value(b, op, state, next)
            }
            // the branch selected by a literal zero returns zero; its independent check
            // decides whether TLC actually evaluates the invalid operation
            RuntimeOp::ZeroQuotient(..) | RuntimeOp::ZeroRemainder(..) => Ok(Val::i64(0)),
            RuntimeOp::NegQuotient(x) => {
                let x = self.operand(x, Ty::Int(Int::I64))?;
                Val::select(
                    x.clone().eq(Val::i64(i64::MIN))?,
                    Val::i64(0),
                    x.wrapping_neg()?,
                )
            }
            RuntimeOp::Elements(h) => {
                Val::arena(ArenaFn::Elems, vec![self.operand(h, super::U32)?])
            }
            // past the end no value is there: the failed handle, which no operation passes
            // for a real one
            RuntimeOp::ElementAt(ms, k) => {
                let slice = self.operand(ms, ArenaFn::Elems.sig().1)?.field(0)?;
                let at = Val::u64(*k as u64);
                b.if_val(
                    super::U32,
                    at.clone().lt(slice.clone().field(1)?)?,
                    |_| Val::arena(ArenaFn::At, vec![slice.field(0)?, at]),
                    |_| Ok(failed_handle()),
                )
            }
            RuntimeOp::Members(h) => {
                Val::arena(ArenaFn::Members, vec![self.operand(h, super::U32)?])
            }
            RuntimeOp::MemberCount(ms) => self
                .operand(ms, ArenaFn::Members.sig().1)?
                .field(0)?
                .field(1),
            RuntimeOp::MemberAt(ms, at) => {
                let slice = self.operand(ms, ArenaFn::Members.sig().1)?.field(0)?;
                let at = self.operand(at, super::U64)?;
                b.if_val(
                    super::U32,
                    at.clone().lt(slice.clone().field(1)?)?,
                    |_| Val::arena(ArenaFn::At, vec![slice.field(0)?, at]),
                    |_| Ok(failed_handle()),
                )
            }
            RuntimeOp::Gcd(x, y) => {
                let abs = |e| -> R<Val> {
                    let x = self.operand(e, Ty::Int(Int::I64))?;
                    Val::select(x.clone().lt(Val::i64(0))?, x.clone().wrapping_neg()?, x)
                };
                let a = b.let_val("a", abs(x)?)?;
                let d = b.let_val("d", abs(y)?)?;
                b.while_loop(d.get().ne(Val::i64(0))?, |b| {
                    let t = b.let_val("rem", a.get().rem_trunc(d.get())?)?;
                    b.assign_local(&a, d.get())?;
                    b.assign_local(&d, t.get())
                })?;
                Ok(a.get())
            }
            RuntimeOp::NextSubset(x, y) => subset(
                b,
                self.operand(x, super::U64)?,
                self.operand(y, super::U64)?,
            ),
            RuntimeOp::Wide { source, parts } => {
                let s = match source {
                    crate::stage::expr::StateSource::Current => state,
                    crate::stage::expr::StateSource::Next => {
                        next.ok_or_else(|| unsupported("next state"))?
                    }
                };
                let (_, words) = s.ty().array().ok_or_else(|| unsupported("state"))?;
                let mut xs = parts
                    .iter()
                    .map(|&(w, off, width)| {
                        state::read(s.clone(), state::Leaf::new(words, w as u64, off, width)?)
                    })
                    .collect::<R<Vec<_>>>()?;
                if xs.len() == 2 {
                    let hi = xs.remove(1).cast(Int::U128)?.shift_left(Val::u32(64))?;
                    xs.remove(0).cast(Int::U128)?.bit_or(hi)
                } else {
                    Val::array(super::U64, xs)
                }
            }
            RuntimeOp::JavaNot(n) => {
                let x = self.operand(n, Ty::Int(Int::I64))?.cast(Int::I32)?;
                let dist = Val::intrinsic(Intrinsic::LeadingZeros, vec![x.clone()])?
                    .wrapping_sub(Val::u32(1))?
                    .bit_and(Val::u32(31))?;
                x.bit_not()?
                    .bit_and(Val::try_int(Int::I32, i32::MAX.into())?.shift_right(dist)?)?
                    .cast(Int::I64)
            }
            RuntimeOp::Host(op, args) => {
                let args = args
                    .iter()
                    .zip(op.sig().0)
                    .map(|(x, t)| match x.kind() {
                        ExprKind::Runtime(op, _) => self.effect(b, op),
                        _ => self.operand(x, t),
                    })
                    .collect::<R<_>>()?;
                Val::host(*op, args)
            }
            RuntimeOp::Lazy(k) => Ok(Val::u32(*k)),
            RuntimeOp::EnumIndex { table, handle } => {
                arena::enum_index(b, *table, self.operand(handle, super::U32)?)
            }
            RuntimeOp::SetWord {
                table,
                members,
                word,
            } => {
                let slice = self.operand(members, ArenaFn::Members.sig().1)?.field(0)?;
                let bits = b.let_val("bits", Val::u64(0))?;
                let all = b.let_val("all", Val::bool(true))?;
                b.for_range_val("member", Val::u64(0), slice.clone().field(1)?, |b, i| {
                    let x =
                        b.let_val("handle", Val::arena(ArenaFn::At, vec![slice.field(0)?, i])?)?;
                    let at = arena::enum_index(b, *table, x.get())?;
                    b.if_else(
                        at.clone().eq(Val::u64(u64::MAX))?,
                        |b| b.assign_local(&all, Val::bool(false)),
                        |b| {
                            b.if_then(
                                at.clone()
                                    .shift_right(Val::u32(6))?
                                    .eq(Val::u64(*word as u64))?,
                                |b| {
                                    let bit = Val::u64(1).shift_left(at.bit_and(Val::u64(63))?)?;
                                    b.assign_local(&bits, bits.get().bit_or(bit)?)
                                },
                            )
                        },
                    )
                })?;
                Ok(Val::tuple(vec![bits.get(), all.get()]))
            }
            RuntimeOp::Lookup { table, code, last } => {
                let mut i = self.operand(code, super::U64)?;
                if let Some(last) = last {
                    i = Val::intrinsic(Intrinsic::Min, vec![i, Val::u64(*last as u64)])?;
                }
                b.const_val(&format!("UH{table}"))?.index(i)
            }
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
                    Some(Ty::Int(Int::U32)) => failed_handle(),
                    _ => return Err(unsupported("arena guard result")),
                };
                b.if_val(
                    output,
                    self.operand(guard, Ty::Bool)?,
                    |_| Ok(call),
                    |_| Ok(Val::tuple(vec![unused, Val::bool(true)])),
                )
            }
            RuntimeOp::Construct(c, g) => self.construct(b, c, g.as_ref()),
            RuntimeOp::IsTuple(h, n) => Val::arena(
                ArenaFn::IsTuple,
                vec![self.operand(h, super::U32)?, Val::u64(*n as u64)],
            ),
            RuntimeOp::Fold { .. } => self.fold(b, op, state, next),
            RuntimeOp::Iteration(..) | RuntimeOp::Effect(..) => self.effect(b, op),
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

impl Values {
    pub(super) fn with_cursor(cursor: Option<Val>) -> Self {
        Self {
            bindings: cursor.into_iter().map(|v| (Binding::Family, v)).collect(),
            ..Self::default()
        }
    }
    pub(super) fn advance(
        &mut self,
        b: &mut BlockBuilder<'_, '_>,
        s: Val,
        cursor: &warpspec_lir::build::StagedLocal,
        levels: &[crate::stage::Level],
    ) -> R<()> {
        let mut on = Val::bool(true);
        for level in levels {
            on = b
                .let_val("reached", on.and(self.operand(&level.has, Ty::Bool)?)?)?
                .get();
            self.reached.push(on.clone());
        }
        let adv = b.let_val("advanced", Val::bool(false))?;
        for (j, l) in levels.iter().enumerate().rev() {
            b.if_then(adv.get().logical_not()?, |b| {
                let nx = b.if_val(
                    super::U64,
                    self.reached[j].clone(),
                    |b| match l.next.kind() {
                        ExprKind::Runtime(op, _) => self.runtime(b, op, s.clone(), None),
                        _ => self.operand(&l.next, super::U64),
                    },
                    |_| Ok(Val::u64(0)),
                )?;
                let nx = b.let_val("next", nx)?;
                b.assign(cursor.place().index(Val::u64(j as u64))?, nx.get())?;
                b.assign_local(&adv, nx.get().ne(Val::u64(0))?)
            })?;
        }
        Ok(())
    }
    pub(super) fn reached(&self, depth: usize) -> R<Val> {
        if depth == 0 {
            return Ok(Val::bool(true));
        }
        self.reached
            .get(depth - 1)
            .cloned()
            .ok_or_else(|| unsupported("family depth"))
    }
}

// TLC enumerates subsets by cardinality, then lexicographically within a size
fn subset(b: &mut BlockBuilder<'_, '_>, sub: Val, avail: Val) -> R<Val> {
    let top = |x| Val::u32(63).wrapping_sub(Val::intrinsic(Intrinsic::LeadingZeros, vec![x])?);
    let lower = |k| Val::u64(1).shift_left(k)?.wrapping_sub(Val::u64(1));
    let free = avail.clone().bit_and(sub.clone().bit_not()?)?;
    let below = b.once(
        "below",
        sub.clone()
            .bit_and(lower(top(free.bit_or(Val::u64(1))?)?)?)?,
    )?;
    let grow = b.once("grow", below.clone().eq(Val::u64(0))?)?;
    let p = b.once("p", Val::select(grow.clone(), Val::u32(0), top(below)?)?)?;
    let above = b.once(
        "above",
        Val::u64(2)
            .shift_left(p.clone())?
            .wrapping_sub(Val::u64(1))?
            .bit_not()?,
    )?;
    let rest = b.once("rest", avail.clone().bit_and(above.clone())?)?;
    let low_bit = |x: Val| x.clone().bit_and(x.wrapping_neg()?);
    let q = low_bit(rest.clone())?;
    let out = b.let_val(
        "subset",
        Val::select(
            grow.clone(),
            Val::u64(0),
            sub.clone().bit_and(lower(p)?)?.bit_or(q.clone())?,
        )?,
    )?;
    let from = b.let_val(
        "from",
        Val::select(grow.clone(), avail.clone(), rest.bit_and(q.bit_not()?)?)?,
    )?;
    let ones = |x| Val::intrinsic(Intrinsic::CountOnes, vec![x]);
    let count = Val::select(
        grow,
        ones(sub.clone())?.wrapping_add(Val::u32(1))?,
        ones(sub.clone().bit_and(above)?)?,
    )?;
    b.for_range_val("i", Val::u32(0), count, |b, _| {
        let bit = low_bit(from.get())?;
        b.assign_local(&out, out.get().bit_or(bit.clone())?)?;
        b.assign_local(&from, from.get().bit_and(bit.bit_not()?)?)
    })?;
    Val::select(
        sub.eq(avail)?,
        Val::u64(0),
        out.get().bit_or(Val::u64(1 << 63))?,
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cast_resolves_unsuffixed_literals_at_target_width() {
        let values = Values::default();
        let n = Val::u64(3_000_000_000);
        let cast = Root::from(3_000_000_000i64).cast(Int::U64);
        assert_eq!(cast.as_str(), "(3000000000 as u64)");
        assert_eq!(
            values
                .word(&Root::from(1).binary(BinOp::Add, 2).cast(Int::U64))
                .unwrap(),
            Val::i32(1)
                .binary(BinOp::Add, Val::i32(2))
                .unwrap()
                .cast(Int::U64)
                .unwrap()
        );
        assert_eq!(values.word(&cast).unwrap(), n);
        assert_eq!(
            values
                .word(&Root::from(3_000_000_000i64).not().cast(Int::U64))
                .unwrap(),
            n.bit_not().unwrap()
        );
        assert_eq!(
            values
                .word(&Root::literal(1, Some(Int::I32)).cast(Int::U64))
                .unwrap(),
            Val::i32(1).cast(Int::U64).unwrap()
        );
    }

    #[test]
    fn wide_operands_run_only_on_the_selected_path() {
        use warpspec_lir::{
            build::ModuleBuilder,
            interp::{Interp, Value},
        };
        let mut module = ModuleBuilder::new();
        let zero = Root::u64(0).fill(3);
        let divisor = Temp(0);
        let fault = Root::u64(1).binary(BinOp::Div, Root::from(divisor)).fill(3);
        let helpers = crate::stage::WordHelpers::default();
        let wide = fault.wide(&helpers, 3, Wide::Not, None);
        let guarded = Root::from(false).select(&wide, &zero);
        let mut values = Values::default();
        let rhs = wide.index(0).binary(BinOp::Eq, Root::u64(0));
        for (name, expr) in [
            ("select", guarded.index(0).binary(BinOp::Ne, 0)),
            ("and", Root::from(false).binary(BinOp::And, &rhs)),
            ("or", Root::from(true).binary(BinOp::Or, rhs)),
        ] {
            module
                .func(name, Ty::Bool, false, |f| {
                    let arg =
                        f.param("divisor", Ty::Int(Int::U64), warpspec_lir::ir::Pass::Value)?;
                    values.temps.insert(divisor, arg.get());
                    let mut b = f.body();
                    let value = values.eval(&expr, Ty::Bool, Some(&mut b))?;
                    b.ret(value)
                })
                .unwrap();
        }
        let module = module.finish().unwrap();
        let interp = Interp::new(&module).unwrap();
        for (name, expected) in [("select", false), ("and", false), ("or", true)] {
            assert_eq!(
                interp
                    .call(name, &mut [Value::int(Int::U64, 0)], None)
                    .unwrap(),
                Value::Bool(expected)
            );
        }
    }

    /// A member or element read past the end of its slice, such as the first member of an
    /// empty set a `\E` ranges over, is the failed handle, never a value the arena holds
    #[test]
    fn reads_past_a_slice_give_the_failed_handle() {
        use crate::stage::expr::RuntimeOp;
        use warpspec_lir::{
            build::ModuleBuilder,
            interp::{self, Interp, Value},
            ir::{ArenaFn, Pass},
        };
        // an arena whose handle `n` is a collection of `n` values, member `i` of which is
        // handle 100 + i
        struct Arena;
        impl interp::Sink for Arena {
            fn generated(&mut self) {}
            fn overflow(&mut self) {}
            fn emit(&mut self, _: Value) {}
            fn pruned(&mut self, _: u32) {}
            fn arena(&mut self, f: ArenaFn, args: &[Value]) -> Result<Value, interp::Error> {
                let int = |v: &Value| match v {
                    Value::Int(_, n) => *n,
                    _ => panic!("an integer argument"),
                };
                Ok(match f {
                    ArenaFn::Members | ArenaFn::Elems => Value::Tuple(vec![
                        Value::Tuple(vec![
                            Value::int(Int::U32, int(&args[0])),
                            Value::int(Int::U64, int(&args[0])),
                        ]),
                        Value::Bool(true),
                    ]),
                    ArenaFn::At => Value::int(Int::U32, 100 + int(&args[1])),
                    _ => panic!("gm::{} is not read here", f.name()),
                })
            }
        }
        let (slice, at) = (Temp(0), Temp(1));
        let mut module = ModuleBuilder::new();
        for (name, of, op) in [
            (
                "member_at",
                ArenaFn::Members,
                RuntimeOp::MemberAt(Root::from(slice).into(), Root::from(at).into()),
            ),
            (
                "element_0",
                ArenaFn::Elems,
                RuntimeOp::ElementAt(Root::from(slice).into(), 0),
            ),
        ] {
            let mut values = Values::default();
            module
                .func(name, Ty::Int(Int::U32), true, |f| {
                    let h = f.param("h", Ty::Int(Int::U32), Pass::Value)?;
                    let i = f.param("i", Ty::Int(Int::U64), Pass::Value)?;
                    let mut b = f.body();
                    let s = b.let_val("s", Val::arena(of, vec![h.get()])?)?;
                    values.temps.insert(slice, s.get());
                    values.temps.insert(at, i.get());
                    let v = values.runtime(&mut b, &op, Val::u64(0), None)?;
                    b.ret(v)
                })
                .unwrap();
        }
        let module = module.finish().unwrap();
        let interp = Interp::new(&module).unwrap();
        let call = |name: &str, h: u32, i: u64| {
            let mut args = [
                Value::int(Int::U32, i128::from(h)),
                Value::int(Int::U64, i128::from(i)),
            ];
            interp.call(name, &mut args, Some(&mut Arena)).unwrap()
        };
        let failed = Value::int(Int::U32, i128::from(warpspec_intern::gm::FAILED));
        assert_eq!(
            call("member_at", 0, 0),
            failed,
            "the empty set's first member"
        );
        assert_eq!(call("member_at", 2, 1), Value::int(Int::U32, 101));
        assert_eq!(call("member_at", 2, 2), failed, "past the last member");
        assert_eq!(
            call("element_0", 0, 0),
            failed,
            "the empty sequence's first element"
        );
        assert_eq!(call("element_0", 1, 0), Value::int(Int::U32, 100));
    }
}
