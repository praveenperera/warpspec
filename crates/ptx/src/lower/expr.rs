//! Expressions, evaluated into registers

use warpspec_lir::analysis::{Division, pure_within};
use warpspec_lir::ir::{BinOp, ConstVal, Expr, ExprKind, Int, SinkCall, Ty, UnOp};

use crate::isa::{Class, Inst, Op1, Op2, PLogic, Reg, Src};
use crate::lower::layout::{is_wide, it, reg_bits, scalar_class};
use crate::lower::place::Src2;
use crate::lower::value::Val;
use crate::lower::{R, Tr};
use crate::wide;

/// Nodes up to which a side-effect-free operand is computed outright rather than behind a
/// branch
const SAFE_BUDGET: u32 = 48;

impl<'m> Tr<'_, 'm> {
    fn int_const(&mut self, i: Int, v: i128) -> R<Val> {
        if is_wide(i) {
            return Ok(Val::W(wide::imm(self.b, v as u128)));
        }
        let c = scalar_class(&Ty::Int(i)).ok_or_else(|| format!("a {}-bit integer", i.bits()))?;
        Ok(Val::S(self.b.imm(c, reg_bits(i, v))))
    }

    pub(super) fn bool_const(&mut self, b: bool) -> Reg {
        self.b.imm(Class::Pred, u64::from(b))
    }

    pub(super) fn const_val(&mut self, v: &ConstVal, t: &Ty) -> R<Val> {
        Ok(match (v, t) {
            (ConstVal::Int(x), Ty::Int(i)) => self.int_const(*i, *x)?,
            (ConstVal::Bool(b), Ty::Bool) => Val::S(self.bool_const(*b)),
            (ConstVal::Array(vs), Ty::Array(e, n)) if vs.len() as u64 == *n => {
                Val::Agg(vs.iter().map(|v| self.const_val(v, e)).collect::<R<_>>()?)
            }
            (ConstVal::Tuple(vs), Ty::Tuple(ts)) if vs.len() == ts.len() => Val::Agg(
                vs.iter()
                    .zip(ts)
                    .map(|(v, t)| self.const_val(v, t))
                    .collect::<R<_>>()?,
            ),
            _ => return Err(format!("a constant value that is not a {t:?}")),
        })
    }

    pub(super) fn eval_scalar(&mut self, e: &'m Expr) -> R<Reg> {
        self.eval(e)?.s()
    }

    pub(super) fn eval(&mut self, e: &'m Expr) -> R<Val> {
        match &e.kind {
            ExprKind::Int(v) => {
                let i = e.ty.int().ok_or("an integer literal of no integer type")?;
                self.int_const(i, *v)
            }
            ExprKind::Bool(b) => Ok(Val::S(self.bool_const(*b))),
            ExprKind::Local(_) | ExprKind::Const(_) | ExprKind::Index(..) | ExprKind::Field(..) => {
                if let Some(s) = self.expr_src(e)? {
                    return self.read_src(s, &e.ty);
                }
                match &e.kind {
                    ExprKind::Index(a, i) => {
                        let v = self.eval(a)?;
                        let (et, n) = a.ty.array().ok_or("an index into a non-array")?;
                        let s = self.index_src(Src2::Val(v), et, n, i, false)?;
                        self.read_src(s, &e.ty)
                    }
                    ExprKind::Field(b, j) => {
                        let v = self.eval(b)?;
                        Ok(v.parts()?
                            .get(*j as usize)
                            .ok_or("a field out of range")?
                            .clone())
                    }
                    _ => unreachable!("locals and constants are places"),
                }
            }
            ExprKind::Unary(op, x) => {
                let v = self.eval(x)?;
                if let Val::W(w) = v {
                    return Ok(Val::W(match op {
                        UnOp::BitNot => wide::not(self.b, w),
                        UnOp::Neg => wide::neg(self.b, w),
                        UnOp::Not => return Err("a logical not of an integer".into()),
                    }));
                }
                let v = v.s()?;
                Ok(Val::S(match op {
                    UnOp::Not => self.b.pnot(v),
                    UnOp::BitNot => {
                        let i = e.ty.int().ok_or("a bitwise not of a non-integer")?;
                        let r = self.b.op1(Op1::Not, it(i), v);
                        self.normalize(i, r)
                    }
                    UnOp::Neg => {
                        let i = e.ty.int().ok_or("a negation of a non-integer")?;
                        let r = self.b.op1(Op1::Neg, it(i), v);
                        self.normalize(i, r)
                    }
                }))
            }
            ExprKind::Binary(op, l, r) => self.binary(*op, l, r, e),
            ExprKind::Intrinsic(k, args) => self.intrinsic(*k, args),
            ExprKind::Cast(x) => {
                let v = self.eval(x)?;
                if x.ty == e.ty {
                    return Ok(v);
                }
                let to = e.ty.int().ok_or_else(|| format!("a cast to {:?}", e.ty))?;
                self.cast_val(v, &x.ty, to)
            }
            ExprKind::Call { func, args, .. } => self.call(func, args),
            ExprKind::Sink(SinkCall::Trace(ev)) => self.trace_event(ev),
            // the JIT and the PTX kernels check every pruned successor
            ExprKind::Sink(SinkCall::ChecksPruned) => Ok(Val::S(self.bool_const(true))),
            ExprKind::Sink(s) => {
                self.sink_call(s)?;
                Ok(Val::Unit)
            }
            // TLC's registers and prints live on the host, which a kernel cannot reach
            ExprKind::Host(..) => Err("a call to TLC's runtime, which runs on the CPU only".into()),
            ExprKind::Arena(f, _) => Err(format!(
                "gm::{} calls the model's interned-value arena, which only the CPU keeps",
                f.name()
            )),
            ExprKind::Select(c, a, b) => {
                let cv = self.eval_scalar(c)?;
                if safe(a) && safe(b) {
                    let x = self.eval(a)?;
                    let y = self.eval(b)?;
                    return self.select_val(cv, &x, &y);
                }
                let vars = self.storage(&e.ty, false)?;
                let (no, merge) = (self.b.label(), self.b.label());
                self.b.branch(cv, false, no);
                let v = self.eval(a)?;
                self.write(&vars, &e.ty, v)?;
                self.b.goto(merge);
                self.b.place(no);
                let v = self.eval(b)?;
                self.write(&vars, &e.ty, v)?;
                self.b.place(merge);
                self.read(&vars, &e.ty)
            }
            ExprKind::Array(parts) | ExprKind::Tuple(parts) => Ok(if parts.is_empty() {
                Val::Unit
            } else {
                Val::Agg(parts.iter().map(|x| self.eval(x)).collect::<R<_>>()?)
            }),
            ExprKind::Fill(v) => {
                let (_, n) = e.ty.array().ok_or("a fill of a non-array")?;
                let x = self.eval(v)?;
                Ok(Val::Agg(vec![x; n as usize]))
            }
            ExprKind::Block { label, body } => {
                let vars = self.storage(&e.ty, false)?;
                let exit = self.b.label();
                self.frame_mut()
                    .labels
                    .insert(label.0, (exit, Some(vars.clone())));
                let r = self.block(body);
                self.frame_mut().labels.remove(&label.0);
                r?;
                // every path that does not diverge exits
                self.trap.always(self.b);
                self.b.place(exit);
                self.read(&vars, &e.ty)
            }
        }
    }

    fn binary(&mut self, op: BinOp, l: &'m Expr, r: &'m Expr, e: &Expr) -> R<Val> {
        if matches!(op, BinOp::And | BinOp::Or) {
            return self.short_circuit(op == BinOp::And, l, r).map(Val::S);
        }
        let x = self.eval(l)?;
        if matches!(op, BinOp::Shl | BinOp::Shr) {
            let i = e.ty.int().ok_or("a shift of a non-integer")?;
            let amount = self.shift_amount(i, r)?;
            return self.shift_val(op == BinOp::Shr, i, x, amount);
        }
        let y = self.eval(r)?;
        if op.is_cmp() {
            return if l.ty.is_scalar() {
                self.compare_val(op, &l.ty, &x, &y)
            } else {
                self.compare_agg(op, &l.ty, &x, &y)
            }
            .map(Val::S);
        }
        if let (Val::W(x), Val::W(y)) = (&x, &y) {
            let i = l.ty.int().ok_or("a 128-bit operation of a non-integer")?;
            return self.wide_binary(op, i, *x, *y).map(Val::W);
        }
        let (x, y) = (x.s()?, y.s()?);
        if l.ty == Ty::Bool {
            let p = match op {
                BinOp::BitAnd => PLogic::And,
                BinOp::BitOr => PLogic::Or,
                BinOp::BitXor => PLogic::Xor,
                _ => return Err(format!("{op:?} of bools")),
            };
            return Ok(Val::S(self.b.plogic(p, x, y)));
        }
        let i = l.ty.int().ok_or_else(|| format!("{op:?} of {:?}", l.ty))?;
        if let Some(division) = Division::of_binary(op, i) {
            return Ok(Val::S(self.divide(division, x, y)));
        }
        let t = it(i);
        let op = match op {
            BinOp::Add => Op2::Add,
            BinOp::Sub => Op2::Sub,
            BinOp::Mul => Op2::Mul,
            BinOp::BitAnd => Op2::And,
            BinOp::BitOr => Op2::Or,
            BinOp::BitXor => Op2::Xor,
            _ => return Err(format!("{op:?} of integers")),
        };
        let r = self.b.op2(op, t, x, y);
        // Bitwise operations preserve both zero- and sign-extension.
        Ok(Val::S(if matches!(op, Op2::Add | Op2::Sub | Op2::Mul) {
            self.normalize(i, r)
        } else {
            r
        }))
    }

    fn short_circuit(&mut self, and: bool, l: &'m Expr, r: &'m Expr) -> R<Reg> {
        let x = self.eval_scalar(l)?;
        if safe(r) {
            // nothing on the right can trap or act, so both sides are computed, branch free
            let y = self.eval_scalar(r)?;
            let op = if and { PLogic::And } else { PLogic::Or };
            return Ok(self.b.plogic(op, x, y));
        }
        let var = self.b.copy(x);
        let merge = self.b.label();
        // `and` skips the right side when the left is false, `or` when it is true
        self.b.branch(x, !and, merge);
        let y = self.eval_scalar(r)?;
        self.b.push(Inst::Mov {
            d: var,
            a: Src::Reg(y),
        });
        self.b.place(merge);
        Ok(self.b.copy(var))
    }
}

/// Whether `e` can be computed whether or not Rust would have: it cannot trap or act and is
/// small, so `&&`, `||` and a select over it need no branch
fn safe(e: &Expr) -> bool {
    pure_within(e, &mut { SAFE_BUDGET })
}
