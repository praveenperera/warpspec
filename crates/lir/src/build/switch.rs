//! Switches and the value-producing control flow built on labeled blocks

use std::collections::HashSet;
use std::ops::Bound;

use super::block::{BlockBuilder, LabelHandle};
use super::error::{BuildError, BuildResult};
use super::flow::{block_diverges, stmt_diverges};
use super::function::FnState;
use super::staged::{StagedVal, all_pure, is_pure_path};
use crate::ir::{Arm, Block, Int, Ty};

/// Builder for the arms of a [`Stmt::Switch`].
pub struct SwitchBuilder<'a, 'm> {
    pub(super) state: &'a mut FnState<'m>,
    pub(super) int_ty: Int,
    pub(super) seen: HashSet<i128>,
    pub(super) has_default: bool,
    pub(super) arms: Vec<Arm>,
}

impl<'a, 'm> SwitchBuilder<'a, 'm> {
    /// Adds a case arm matching any of `cases` (validating range, uniqueness, and divergence).
    pub fn arm<F>(&mut self, cases: &[i128], body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        if cases.is_empty() {
            return Err(BuildError::InvalidSwitch("arm has no case values".into()));
        }
        let mut checked = Vec::with_capacity(cases.len());
        let mut arm_seen = HashSet::with_capacity(cases.len());
        for &c in cases {
            if self.int_ty.wrap(c) != c {
                return Err(BuildError::IntOutOfRange {
                    ty: self.int_ty,
                    value: c,
                });
            }
            if self.seen.contains(&c) || !arm_seen.insert(c) {
                return Err(BuildError::InvalidSwitch(format!(
                    "duplicate switch case {c}"
                )));
            }
            checked.push(c);
        }
        let mut stmts = Vec::new();
        let depth = self.state.loop_depth;
        self.state.switch_loop_depths.push(depth);
        self.state.push_scope()?;
        let res = {
            let mut bb = BlockBuilder {
                state: self.state,
                stmts: &mut stmts,
            };
            body_fn(&mut bb)
        };
        self.state.pop_scope();
        self.state.switch_loop_depths.pop();
        res?;
        let body = Block { stmts };
        if !block_diverges(&body) {
            return Err(BuildError::InvalidSwitch(
                "switch arm can fall through; every arm must return, exit, or diverge".into(),
            ));
        }
        self.seen.extend(arm_seen);
        self.arms.push(Arm {
            cases: checked,
            default: false,
            body,
        });
        Ok(())
    }

    /// Adds the single `default` arm (`_ => { ... }`), validating that it diverges.
    pub fn default<F>(&mut self, body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        if self.has_default {
            return Err(BuildError::InvalidSwitch(
                "switch has more than one default arm".into(),
            ));
        }
        let mut stmts = Vec::new();
        let depth = self.state.loop_depth;
        self.state.switch_loop_depths.push(depth);
        self.state.push_scope()?;
        let res = {
            let mut bb = BlockBuilder {
                state: self.state,
                stmts: &mut stmts,
            };
            body_fn(&mut bb)
        };
        self.state.pop_scope();
        self.state.switch_loop_depths.pop();
        res?;
        let body = Block { stmts };
        if !block_diverges(&body) {
            return Err(BuildError::InvalidSwitch(
                "switch default arm can fall through; every arm must return, exit, or diverge"
                    .into(),
            ));
        }
        self.has_default = true;
        self.arms.push(Arm {
            cases: Vec::new(),
            default: true,
            body,
        });
        Ok(())
    }
}

/// One alternative of a [`BlockBuilder::matches`] pattern over an integer, as a `matches!`
/// arm spells it
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CasePat {
    /// `_`: every value
    Any,
    /// A literal: that value only
    Eq(i128),
    /// A range with each end included, excluded or open (`lo..=hi`, `lo..hi`, `..=hi`, `lo..`)
    Range(Bound<i128>, Bound<i128>),
}

impl<'a, 'm> BlockBuilder<'a, 'm> {
    /// Whether control can no longer reach the end of the statements built so far
    pub fn diverges(&self) -> bool {
        self.stmts.iter().any(stmt_diverges)
    }

    /// `val` as a value that can be read many times with one evaluation: a literal, constant
    /// or local read (through literal indices and fields) as is, anything else bound to a
    /// fresh local named after `hint` first. The binding is a statement here, so `val` runs
    /// at this point of the block: to keep it inside a short-circuit or a select branch, bind
    /// it within that operand's own [`Self::block_val`]. A local read comes back unbound, so it
    /// reads the local where it is used: an assignment to that local in between shows through
    pub fn once(&mut self, hint: &str, val: impl Into<StagedVal>) -> BuildResult<StagedVal> {
        self.once_before(hint, val, &[])
    }

    /// [`Self::once`] for an operand evaluated before `later`: a local read is bound too when
    /// any of `later` calls, since the call could assign it before the read
    pub fn once_before(
        &mut self,
        hint: &str,
        val: impl Into<StagedVal>,
        later: &[&StagedVal],
    ) -> BuildResult<StagedVal> {
        let val = val.into();
        if is_pure_path(&val.expr) && !later.iter().any(|v| v.expr.has_call()) {
            self.state.check_expr(&val.expr, val.owner)?;
            return Ok(val);
        }
        Ok(self.let_val(hint, val)?.get())
    }

    /// The value `f` builds, run so that anything it binds with [`Self::once`] stays at the
    /// operand position: as is when its operands are all pure paths ([`all_pure`]), as
    /// nothing is bound then, and inside a value block of type `ty` otherwise
    pub(super) fn in_place<F>(&mut self, ty: Ty, pure: bool, f: F) -> BuildResult<StagedVal>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<StagedVal>,
    {
        if pure { f(self) } else { self.block_val(ty, f) }
    }

    /// A value block of type `ty` whose statements `body_fn` builds and whose value is the one
    /// it returns (`{ stmts; value }`)
    pub fn block_val<F>(&mut self, ty: Ty, body_fn: F) -> BuildResult<StagedVal>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<StagedVal>,
    {
        self.expr_block(ty, |b, label| {
            let v = body_fn(b)?;
            b.yield_to(label, v)
        })
    }

    /// `if cond { then } else { els }` as a value of type `ty`: only the branch taken runs,
    /// so either may call, assign or fault
    pub fn if_val<FT, FE>(
        &mut self,
        ty: Ty,
        cond: impl Into<StagedVal>,
        then_fn: FT,
        else_fn: FE,
    ) -> BuildResult<StagedVal>
    where
        FT: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<StagedVal>,
        FE: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<StagedVal>,
    {
        let cond = cond.into();
        self.expr_block(ty, |b, label| {
            b.if_else(
                cond,
                |t| {
                    let v = then_fn(t)?;
                    t.yield_to(label, v)
                },
                |e| {
                    let v = else_fn(e)?;
                    e.yield_to(label, v)
                },
            )
        })
    }

    /// `loop { .. }` as a value of type `ty`: `body_fn` leaves it only through
    /// [`Self::exit_val`] on the handle it gets, never a bare `break`
    pub fn loop_val<F>(&mut self, ty: Ty, body_fn: F) -> BuildResult<StagedVal>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>, LabelHandle) -> BuildResult<()>,
    {
        self.expr_block(ty, |b, label| b.infinite_loop(|lb| body_fn(lb, label)))
    }

    /// A `match` on an integer as a value of type `ty`: every arm, the required `default`
    /// among them, gives its value ([`ValueSwitchBuilder`]), and only the arm taken runs
    pub fn switch_val<F>(
        &mut self,
        ty: Ty,
        scrutinee: impl Into<StagedVal>,
        build: F,
    ) -> BuildResult<StagedVal>
    where
        F: FnOnce(&mut ValueSwitchBuilder<'_, '_, 'm>) -> BuildResult<()>,
    {
        let scrutinee = scrutinee.into();
        self.expr_block(ty, |b, label| {
            b.switch(scrutinee, |sw| {
                build(&mut ValueSwitchBuilder { inner: sw, label })
            })
        })
    }

    /// A `match` on an integer for its effects, whose arms may fall through to the statement
    /// after it ([`UnitSwitchBuilder`]); an arm cannot `return`, `break` or `continue` past
    /// it, as every backend leaves it through its own label
    pub fn switch_unit<F>(&mut self, scrutinee: impl Into<StagedVal>, build: F) -> BuildResult<()>
    where
        F: FnOnce(&mut UnitSwitchBuilder<'_, '_, 'm>) -> BuildResult<()>,
    {
        let scrutinee = scrutinee.into();
        self.labeled(|b, label| {
            b.switch(scrutinee, |sw| {
                build(&mut UnitSwitchBuilder { inner: sw, label })
            })
        })
    }

    /// `if !cond { on_fail }`, where `on_fail` must leave (return, exit a label, or continue),
    /// as a fault or a disabled action leaves the expression it stops
    pub fn guard<F>(&mut self, cond: impl Into<StagedVal>, on_fail: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let cond = cond.into();
        if cond.expr.ty != Ty::Bool {
            return Err(BuildError::TypeMismatch {
                context: "guard condition",
                expected: "Bool".into(),
                found: cond.expr.ty,
            });
        }
        self.if_then(cond.logical_not()?, |b| {
            on_fail(b)?;
            if b.diverges() {
                Ok(())
            } else {
                Err(BuildError::ControlFlowCrossing(
                    "a guard's failure branch can fall through; it must return, exit or continue",
                ))
            }
        })
    }

    /// The value of a fallible `(value, ok)` result such as a fallible [`ArenaFn`] call's,
    /// evaluated once: when `ok` is false `on_fail` runs and must leave, as [`Self::guard`].
    /// Like a guard it is a statement, so `fallible` runs here, before any later statement
    pub fn unwrap_ok<F>(
        &mut self,
        hint: &str,
        fallible: impl Into<StagedVal>,
        on_fail: F,
    ) -> BuildResult<StagedVal>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let fallible = fallible.into();
        match fallible.expr.ty.tuple() {
            Some([_, Ty::Bool]) => {}
            _ => {
                return Err(BuildError::TypeMismatch {
                    context: "unwrap_ok operand",
                    expected: "Tuple([T, Bool])".into(),
                    found: fallible.expr.ty,
                });
            }
        }
        self.statements(|b| {
            let r = b.let_val(hint, fallible)?.get();
            b.guard(r.clone().field(1)?, on_fail)?;
            r.field(0)
        })
    }

    /// Whether integer `x` matches any of `pats` (`matches!(x, ..)`), `x` evaluated once
    /// where the result is and the alternatives tested left to right with short-circuit `||`.
    /// A literal outside `x`'s type and a range that holds no value are refused, as `rustc`
    /// refuses them in a pattern
    pub fn matches(&mut self, x: impl Into<StagedVal>, pats: &[CasePat]) -> BuildResult<StagedVal> {
        let x = x.into();
        let Some(it) = x.expr.ty.int() else {
            return Err(BuildError::TypeMismatch {
                context: "matches scrutinee",
                expected: "integer".into(),
                found: x.expr.ty,
            });
        };
        let lit = |v: i128| StagedVal::try_int(it, v);
        // literals are checked before `x` is bound, so a refused pattern emits nothing
        for p in pats {
            match p {
                CasePat::Any => {}
                CasePat::Eq(v) => {
                    lit(*v)?;
                }
                CasePat::Range(lo, hi) => {
                    for b in [lo, hi] {
                        if let Bound::Included(v) | Bound::Excluded(v) = b {
                            lit(*v)?;
                        }
                    }
                    if range_is_empty(it, lo, hi) {
                        return Err(BuildError::InvalidSwitch(format!(
                            "the range pattern ({lo:?}, {hi:?}) holds no {it:?} value"
                        )));
                    }
                }
            }
        }
        let pure = all_pure(&[&x]);
        self.in_place(Ty::Bool, pure, |b| {
            let x = b.once("ws_m", x)?;
            let mut tests = Vec::with_capacity(pats.len());
            for p in pats {
                let t = match p {
                    CasePat::Any => StagedVal::bool(true),
                    CasePat::Eq(v) => x.clone().eq(lit(*v)?)?,
                    CasePat::Range(lo, hi) => {
                        let mut parts = Vec::new();
                        match lo {
                            Bound::Included(v) => parts.push(x.clone().ge(lit(*v)?)?),
                            Bound::Excluded(v) => parts.push(x.clone().gt(lit(*v)?)?),
                            Bound::Unbounded => {}
                        }
                        match hi {
                            Bound::Included(v) => parts.push(x.clone().le(lit(*v)?)?),
                            Bound::Excluded(v) => parts.push(x.clone().lt(lit(*v)?)?),
                            Bound::Unbounded => {}
                        }
                        StagedVal::all(parts)?
                    }
                };
                tests.push(t);
            }
            StagedVal::any(tests)
        })
    }

    /// Half-open range loop `for var in start..end` over a dynamically typed integer, as
    /// [`Self::for_range`]: the cursor advances before the body, so `continue` never skips it
    /// and `start..MAX` never overflows
    pub fn for_range_val<F>(
        &mut self,
        var_name: &str,
        start: impl Into<StagedVal>,
        end: impl Into<StagedVal>,
        body_fn: F,
    ) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>, StagedVal) -> BuildResult<()>,
    {
        let (start, end) = (start.into(), end.into());
        let Some(it) = start.expr.ty.int() else {
            return Err(BuildError::TypeMismatch {
                context: "range start",
                expected: "integer".into(),
                found: start.expr.ty,
            });
        };
        if end.expr.ty != start.expr.ty {
            return Err(BuildError::TypeMismatch {
                context: "range end",
                expected: format!("{:?}", start.expr.ty),
                found: end.expr.ty,
            });
        }
        self.statements(|b| {
            let cursor = b.let_val(&format!("{var_name}_cur"), start)?;
            let end_local = b.let_val(&format!("{var_name}_end"), end)?;
            let cond = cursor.get().lt(end_local.get())?;
            b.while_loop(cond, |b| {
                let item = b.let_val(var_name, cursor.get())?;
                let next = cursor.get().wrapping_add(StagedVal::try_int(it, 1)?)?;
                b.assign_local(&cursor, next)?;
                body_fn(b, item.get())
            })
        })
    }

    /// Leaves value block `label` with `v`, unless the statements already left it
    fn yield_to(&mut self, label: LabelHandle, v: StagedVal) -> BuildResult<()> {
        if self.diverges() {
            return Ok(());
        }
        self.exit_val(label, v)
    }
}

/// Builder for the arms of a value-producing switch ([`BlockBuilder::switch_val`])
pub struct ValueSwitchBuilder<'s, 'a, 'm> {
    inner: &'s mut SwitchBuilder<'a, 'm>,
    label: LabelHandle,
}

impl<'m> ValueSwitchBuilder<'_, '_, 'm> {
    /// The switch's value label, which an arm may leave early through
    /// [`BlockBuilder::exit_val`] with the switch's value
    pub fn label(&self) -> LabelHandle {
        self.label
    }

    /// Adds an arm taking `cases`, whose statements `body_fn` builds and whose value it returns
    pub fn arm<F>(&mut self, cases: &[i128], body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<StagedVal>,
    {
        let label = self.label;
        self.inner.arm(cases, |b| {
            let v = body_fn(b)?;
            b.yield_to(label, v)
        })
    }

    /// Adds the required `default` arm (`_ => ..`)
    pub fn default<F>(&mut self, body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<StagedVal>,
    {
        let label = self.label;
        self.inner.default(|b| {
            let v = body_fn(b)?;
            b.yield_to(label, v)
        })
    }
}

/// Builder for the arms of a switch run for its effects ([`BlockBuilder::switch_unit`])
pub struct UnitSwitchBuilder<'s, 'a, 'm> {
    inner: &'s mut SwitchBuilder<'a, 'm>,
    label: LabelHandle,
}

impl<'m> UnitSwitchBuilder<'_, '_, 'm> {
    /// Adds an arm taking `cases`, which continues after the switch when it falls through
    pub fn arm<F>(&mut self, cases: &[i128], body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let label = self.label;
        self.inner.arm(cases, |b| {
            body_fn(b)?;
            b.leave_unit(label)
        })
    }

    /// Adds the required `default` arm (`_ => ..`)
    pub fn default<F>(&mut self, body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let label = self.label;
        self.inner.default(|b| {
            body_fn(b)?;
            b.leave_unit(label)
        })
    }
}

impl BlockBuilder<'_, '_> {
    /// Leaves statement block `label`, unless the statements already left it
    fn leave_unit(&mut self, label: LabelHandle) -> BuildResult<()> {
        if self.diverges() {
            return Ok(());
        }
        self.exit_unit(label)
    }
}

/// Whether no value of `it` lies between `lo` and `hi`, both literals of `it`. A `u128`
/// literal past `i128::MAX` is held as its bit pattern, so bounds compare by their place in
/// the type's own order: signed values with the sign bit flipped, `u128` by its bits
pub(super) fn range_is_empty(it: Int, lo: &Bound<i128>, hi: &Bound<i128>) -> bool {
    let key = |v: i128| {
        let bits = u128::from_ne_bytes(v.to_ne_bytes());
        if it.signed() { bits ^ (1 << 127) } else { bits }
    };
    let lo = match lo {
        Bound::Included(v) => Some(key(*v)),
        Bound::Excluded(v) => key(*v).checked_add(1),
        Bound::Unbounded => Some(key(it.min())),
    };
    let hi = match hi {
        Bound::Included(v) => Some(key(*v)),
        Bound::Excluded(v) => key(*v).checked_sub(1),
        Bound::Unbounded => Some(it.max().map_or(u128::MAX, key)),
    };
    match (lo, hi) {
        (Some(lo), Some(hi)) => lo > hi,
        _ => true,
    }
}
