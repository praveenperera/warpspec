//! Statements and control flow: blocks, loops, labels and switches as PTX branches

use std::collections::HashSet;

use warpspec_lir::analysis::leaf_count;
use warpspec_lir::ir::{Arm, Block as LBlock, Expr, ExprKind, Int, Stmt};

use crate::isa::{Class, Cmp, Inst, It, Op2, Reg};
use crate::lower::layout::{is_wide, reg_bits, size_align};
use crate::lower::place::Loc;
use crate::lower::value::Val;
use crate::lower::{Loop, R, Tr, VARS_LIMIT};
use crate::wide;

impl<'m> Tr<'_, 'm> {
    pub(super) fn block(&mut self, b: &'m LBlock) -> R<()> {
        for s in &b.stmts {
            if !self.b.live() {
                break;
            }
            self.stmt(s)?;
        }
        Ok(())
    }

    /// Evaluate the right operand before computing the destination, including its indices
    fn assign(&mut self, init: &'m Expr, dest: impl FnOnce(&mut Self) -> R<Loc>) -> R<()> {
        let mut elem = init;
        let mut count = 1u64;
        if leaf_count(&init.ty) > VARS_LIMIT {
            // consecutive fills have contiguous elements, even across nested arrays
            while let ExprKind::Fill(x) = &elem.kind {
                let (_, n) = elem.ty.array().ok_or("a fill of a non-array")?;
                count = count.checked_mul(n).ok_or("oversized array fill")?;
                elem = x;
            }
        }
        let value = self.eval(elem)?;
        if !self.b.live() {
            return Ok(());
        }
        let loc = dest(self)?;
        if !self.b.live() {
            return Ok(());
        }
        if count == 1 {
            return self.write(&loc, &elem.ty, value);
        }
        let Loc::Mem(m) = loc else {
            return Err("an oversized array requires local storage".into());
        };
        let (stride, _) = size_align(&elem.ty)?;
        let i = self.b.imm(Class::B64, 0);
        let top = self.b.label();
        self.b.place(top);
        let dst = self.offset(m, i, stride);
        self.store(&dst, &elem.ty, value)?;
        let next = self.b.op2(Op2::Add, It::U64, i, 1);
        self.b.push(Inst::Mov {
            d: i,
            a: next.into(),
        });
        let more = self.b.setp(Cmp::Lt, It::U64, i, count);
        self.b.branch(more, true, top);
        Ok(())
    }

    fn stmt(&mut self, s: &'m Stmt) -> R<()> {
        match s {
            Stmt::Let { local, init } => {
                let t = self.local_ty(*local)?;
                if t != &init.ty {
                    return Err("a local initialized with a different type".into());
                }
                self.assign(init, |tr| tr.new_local(*local, t))?;
            }
            Stmt::LetRef {
                local,
                place,
                mutable,
            } => {
                if *mutable {
                    self.writable(place)?;
                }
                let shared = !*mutable || self.is_shared(place);
                let (loc, _) = self.place(place)?;
                let fr = self.frame_mut();
                let slot = fr
                    .locals
                    .get_mut(local.0 as usize)
                    .ok_or("an undeclared reference local")?;
                *slot = Some(loc);
                fr.shared[local.0 as usize] = shared;
            }
            Stmt::Assign { place, value } => {
                self.writable(place)?;
                self.assign(value, |tr| {
                    let (loc, ty) = tr.place(place)?;
                    if ty != value.ty {
                        return Err("a value assigned to a place of a different type".into());
                    }
                    Ok(loc)
                })?;
            }
            Stmt::Expr(e) => {
                self.eval(e)?;
            }
            Stmt::If { cond, then, els } => {
                let c = self.eval_scalar(cond)?;
                let merge = self.b.label();
                let other = if els.is_some() { self.b.label() } else { merge };
                self.b.branch(c, false, other);
                self.block(then)?;
                self.b.goto(merge);
                if let Some(els) = els {
                    self.b.place(other);
                    self.block(els)?;
                    self.b.goto(merge);
                }
                self.b.place(merge);
            }
            Stmt::While { cond, body } => {
                let (header, exit) = (self.b.label(), self.b.label());
                self.b.place(header);
                let c = self.eval_scalar(cond)?;
                self.b.branch(c, false, exit);
                self.turn(body, header, exit)?;
            }
            Stmt::Loop { body } => {
                let (header, exit) = (self.b.label(), self.b.label());
                self.b.place(header);
                self.turn(body, header, exit)?;
            }
            Stmt::Break => {
                let exit = (self.frame().loops.last().ok_or("break outside a loop")?).exit;
                self.b.goto(exit);
            }
            Stmt::Continue => {
                let inner = (self.frame_mut().loops.last_mut()).ok_or("continue outside a loop")?;
                inner.continues = true;
                let next = inner.next;
                self.b.goto(next);
            }
            Stmt::Return(v) => {
                if let Some(v) = v {
                    let val = self.eval(v)?;
                    let vars = self
                        .frame()
                        .ret_loc
                        .clone()
                        .ok_or("a value returned from a unit function")?;
                    self.write(&vars, &v.ty, val)?;
                }
                let ret = self.frame().ret;
                self.b.goto(ret);
            }
            Stmt::Labeled { label, body } => {
                let exit = self.b.label();
                self.frame_mut().labels.insert(label.0, (exit, None));
                let r = self.block(body);
                self.frame_mut().labels.remove(&label.0);
                r?;
                self.b.place(exit);
            }
            Stmt::Exit { label, value } => {
                let (l, vars) = self
                    .frame()
                    .labels
                    .get(&label.0)
                    .cloned()
                    .ok_or_else(|| format!("an exit to label {} outside it", label.0))?;
                match (value, vars) {
                    (Some(v), Some(vars)) => {
                        let val = self.eval(v)?;
                        self.write(&vars, &v.ty, val)?;
                    }
                    (None, None) => {}
                    // a statement block's exit with a unit value
                    (Some(v), None) => {
                        self.eval(v)?;
                    }
                    (None, Some(_)) => return Err("an exit without the block's value".into()),
                }
                self.b.goto(l);
            }
            Stmt::Block(b) => self.block(b)?,
            Stmt::Switch { scrutinee, arms } => self.switch(scrutinee, arms)?,
        }
        Ok(())
    }

    /// The body of the loop at `header`, its way back there unless it trapped, and its end `exit`
    fn turn(&mut self, body: &'m LBlock, header: u32, exit: u32) -> R<()> {
        let next = self.b.label();
        self.frame_mut().loops.push(Loop {
            next,
            exit,
            continues: false,
        });
        let r = self.block(body);
        let ended = self.frame_mut().loops.pop();
        r?;
        if ended.is_some_and(|l| l.continues) {
            self.b.place(next);
        }
        self.trap.leave(self.b, exit);
        self.b.goto(header);
        self.b.place(exit);
        Ok(())
    }

    fn switch(&mut self, scrutinee: &'m Expr, arms: &'m [Arm]) -> R<()> {
        let it = scrutinee.ty.int().ok_or("a switch on a non-integer")?;
        let value = self.eval(scrutinee)?;
        if !matches!(
            (is_wide(it), &value),
            (true, Val::W(_)) | (false, Val::S(_))
        ) {
            return Err(format!("switch value does not match {it:?}"));
        }
        let merge = self.b.label();
        let mut seen = HashSet::new();
        let mut keys: Vec<(u64, u32)> = Vec::new();
        let mut default = None;
        let mut labels = Vec::new();
        for arm in arms {
            let l = self.b.label();
            for &c in &arm.cases {
                // The first arm wins. Wide cases use all 128 bits of the literal.
                if !seen.insert(c) {
                    continue;
                }
                if let Val::W(v) = value {
                    let k = wide::imm(self.b, c as u128);
                    let hit = wide::cmp(self.b, Cmp::Eq, false, v, k);
                    self.b.branch(hit, true, l);
                } else if it.holds(c) {
                    keys.push((reg_bits(it, c), l));
                } else {
                    return Err(format!("switch case {c} is not a {it:?}"));
                }
            }
            if arm.default && default.is_none() {
                default = Some(l);
            }
            labels.push(l);
        }
        let no_arm = self.b.label();
        let other = default.unwrap_or(no_arm);
        if matches!(value, Val::W(_)) {
            self.b.goto(other);
        } else {
            self.dispatch(it, value.s()?, &keys, other);
        }
        for (arm, &l) in arms.iter().zip(&labels) {
            self.b.place(l);
            self.block(&arm.body)?;
            self.b.goto(merge);
        }
        if default.is_none() {
            self.b.place(no_arm);
            self.trap.always(self.b);
        }
        self.b.place(merge);
        Ok(())
    }

    /// Branches on `v` to the label of its key, else to `default`: through a jump table when
    /// the keys are dense from zero, else a compare for each
    fn dispatch(&mut self, i: Int, v: Reg, keys: &[(u64, u32)], default: u32) {
        let wide = i.bits() == 64;
        let ut = It::of(wide, false);
        let n = keys
            .iter()
            .map(|&(k, _)| k)
            .max()
            .map_or(0, |m| m.saturating_add(1));
        if keys.len() >= 4 && n <= 4096 && n <= 4 * keys.len() as u64 {
            let mut ls = vec![default; n as usize];
            for &(k, l) in keys {
                ls[k as usize] = l;
            }
            // a negative value reads as a large unsigned one, out of the table
            let out = self.b.setp(Cmp::Ge, ut, v, n);
            self.b.branch(out, true, default);
            let idx = if wide {
                self.b.cvt(It::U32, It::U64, v)
            } else {
                v
            };
            let table = self.b.label();
            self.b.push(Inst::BrxIdx { i: idx, ls, table });
            return;
        }
        for &(k, l) in keys {
            let hit = self.b.setp(Cmp::Eq, ut, v, k);
            self.b.branch(hit, true, l);
        }
        self.b.goto(default);
    }
}
