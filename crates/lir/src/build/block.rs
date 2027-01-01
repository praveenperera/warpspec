//! [`BlockBuilder`]: the statements of a block, its bindings, sink calls and loops

use std::collections::HashSet;
use std::marker::PhantomData;

use super::error::{BuildError, BuildResult};
use super::flow::block_diverges;
use super::function::FnState;
use super::owner::ValOwner;
use super::staged::{StagedArg, StagedLocal, StagedPlace, StagedVal};
use super::switch::SwitchBuilder;
use super::typed::{IntType, IrType, TypedLocal, TypedVal};
use crate::ir::{ArenaFn, Block, Expr, ExprKind, HostFn, Int, Label, Place, SinkCall, Stmt, Ty};

/// Builder for a structured [`Block`] of IR statements.
pub struct BlockBuilder<'a, 'm> {
    pub(super) state: &'a mut FnState<'m>,
    pub(super) stmts: &'a mut Vec<Stmt>,
}

/// Function-owned label handle yielded by [`BlockBuilder::labeled`] and
/// [`BlockBuilder::expr_block`] so labels from one function cannot exit another function's block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LabelHandle {
    fn_id: u64,
    label: Label,
}

impl LabelHandle {
    /// Returns the underlying raw IR [`Label`].
    pub fn raw(self) -> Label {
        self.label
    }
}

impl<'a, 'm> BlockBuilder<'a, 'm> {
    fn push(&mut self, stmt: Stmt) -> BuildResult<()> {
        self.state
            .budget
            .charge(crate::opt::statement_cost(&stmt))
            .map_err(BuildError::Budget)?;
        self.stmts.push(stmt);
        Ok(())
    }

    /// Bind a computed value before reusing it in this block, including field and index paths
    pub fn share(&mut self, hint: &str, value: StagedVal) -> BuildResult<StagedVal> {
        if matches!(
            value.expr.kind,
            ExprKind::Int(_) | ExprKind::Bool(_) | ExprKind::Local(_) | ExprKind::Const(_)
        ) {
            self.state.check_expr(&value.expr, value.owner)?;
            Ok(value)
        } else {
            Ok(self.let_val(hint, value)?.get())
        }
    }

    /// Commits a multi-statement operation only after its callbacks succeed
    pub(super) fn statements<T>(
        &mut self,
        build: impl FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<T>,
    ) -> BuildResult<T> {
        let mut stmts = Vec::new();
        let result = build(&mut BlockBuilder {
            state: self.state,
            stmts: &mut stmts,
        })?;
        self.stmts.extend(stmts);
        Ok(result)
    }

    /// Looks up a declared module constant as a typed [`StagedVal`].
    pub fn const_val(&self, name: &str) -> BuildResult<StagedVal> {
        self.state.const_val(name)
    }

    /// Looks up a declared module constant as a compile-time typed [`TypedVal<T>`].
    pub fn const_typed<T: IrType>(&self, name: &str) -> BuildResult<TypedVal<T>> {
        TypedVal::from_val(self.state.const_val(name)?)
    }

    /// Builds a checked call expression to another function in the module.
    pub fn call(&self, func: &str, args: Vec<StagedArg>) -> BuildResult<StagedVal> {
        self.state.call(func, args)
    }

    /// Emits a checked call statement to another function in the module.
    pub fn call_stmt(&mut self, func: &str, args: Vec<StagedArg>) -> BuildResult<()> {
        let expr = self.state.call(func, args)?;
        self.push(Stmt::Expr(expr.expr))?;
        Ok(())
    }

    /// Declares a new local initialized to `init`.
    pub fn let_val(&mut self, name: &str, init: impl Into<StagedVal>) -> BuildResult<StagedLocal> {
        let init = init.into();
        self.state.check_expr(&init.expr, init.owner)?;
        let ty = init.expr.ty.clone();
        let (local, actual_name) = self.state.alloc_local(name, ty.clone())?;
        self.push(Stmt::Let {
            local,
            init: init.expr,
        })?;
        Ok(StagedLocal {
            fn_id: self.state.fn_id,
            local,
            name: actual_name,
            ty,
            shared: false,
        })
    }

    /// Declares a compile-time typed local initialized to `init`.
    pub fn let_typed<T: IrType>(
        &mut self,
        name: &str,
        init: TypedVal<T>,
    ) -> BuildResult<TypedLocal<T>> {
        self.state.check_expr(&init.expr, init.owner)?;
        let (local, actual_name) = self.state.alloc_local(name, T::ir_ty())?;
        self.push(Stmt::Let {
            local,
            init: init.expr,
        })?;
        Ok(TypedLocal {
            fn_id: self.state.fn_id,
            local,
            name: actual_name,
            shared: false,
            _marker: PhantomData,
        })
    }

    /// Declares a reference local aliasing `place`.
    pub fn let_ref(
        &mut self,
        name: &str,
        place: StagedPlace,
        mutable: bool,
    ) -> BuildResult<StagedLocal> {
        self.state.check_place(&place)?;
        if mutable && place.shared {
            return Err(BuildError::WriteThroughSharedRef {
                local: place.root_name,
            });
        }
        let ty = place.ty.clone();
        let (local, actual_name) = self.state.alloc_local(name, ty.clone())?;
        self.state.ref_aliases.insert(local.0, place.place.clone());
        self.push(Stmt::LetRef {
            local,
            place: place.place,
            mutable,
        })?;
        Ok(StagedLocal {
            fn_id: self.state.fn_id,
            local,
            name: actual_name,
            ty,
            shared: !mutable || place.shared,
        })
    }

    /// Assigns `value` to `place`, checking ownership, mutability, and type equality.
    pub fn assign(&mut self, place: StagedPlace, value: impl Into<StagedVal>) -> BuildResult<()> {
        self.state.check_place(&place)?;
        if place.shared {
            return Err(BuildError::WriteThroughSharedRef {
                local: place.root_name,
            });
        }
        let value = value.into();
        self.state.check_expr(&value.expr, value.owner)?;
        if value.expr.ty != place.ty {
            return Err(BuildError::TypeMismatch {
                context: "assignment",
                expected: format!("{:?}", place.ty),
                found: value.expr.ty,
            });
        }
        self.push(Stmt::Assign {
            place: place.place,
            value: value.expr,
        })?;
        Ok(())
    }

    /// Assigns `value` to a local variable.
    pub fn assign_local(
        &mut self,
        local: &StagedLocal,
        value: impl Into<StagedVal>,
    ) -> BuildResult<()> {
        self.assign(local.place(), value)
    }

    /// Assigns a compile-time typed `value` to a compile-time typed local.
    pub fn assign_typed<T: IrType>(
        &mut self,
        local: &TypedLocal<T>,
        value: TypedVal<T>,
    ) -> BuildResult<()> {
        if local.fn_id != self.state.fn_id {
            return Err(BuildError::ForeignLocal(local.name.clone()));
        }
        self.state.check_local_in_scope(local.local)?;
        self.state.check_expr(&value.expr, value.owner)?;
        if local.shared {
            return Err(BuildError::WriteThroughSharedRef {
                local: local.name.clone(),
            });
        }
        self.push(Stmt::Assign {
            place: Place::Local(local.local),
            value: value.expr,
        })?;
        Ok(())
    }

    /// Emits an expression evaluated for its effect.
    pub fn expr_stmt(&mut self, expr: impl Into<StagedVal>) -> BuildResult<()> {
        let expr = expr.into();
        self.state.check_expr(&expr.expr, expr.owner)?;
        self.push(Stmt::Expr(expr.expr))?;
        Ok(())
    }

    /// Emits `sink.generated()`.
    pub fn sink_generated(&mut self) -> BuildResult<()> {
        if !self.state.sink {
            return Err(BuildError::MissingSink {
                context: "sink.generated()".into(),
            });
        }
        self.push(Stmt::Expr(Expr {
            kind: ExprKind::Sink(SinkCall::Generated),
            ty: Ty::Unit,
        }))?;
        Ok(())
    }

    /// Emits `sink.overflow()`.
    pub fn sink_overflow(&mut self) -> BuildResult<()> {
        if !self.state.sink {
            return Err(BuildError::MissingSink {
                context: "sink.overflow()".into(),
            });
        }
        self.push(Stmt::Expr(Expr {
            kind: ExprKind::Sink(SinkCall::Overflow),
            ty: Ty::Unit,
        }))?;
        Ok(())
    }

    /// Emits `sink.emit(state)`.
    pub fn sink_emit(&mut self, state: StagedVal) -> BuildResult<()> {
        if !self.state.sink {
            return Err(BuildError::MissingSink {
                context: "sink.emit()".into(),
            });
        }
        self.state.check_expr(&state.expr, state.owner)?;
        let state_words = self.state.state_words;
        let valid_state = match state.expr.ty.array() {
            Some((Ty::Int(Int::U64), n)) => state_words == 0 || n == state_words,
            _ => false,
        };
        if !valid_state {
            return Err(BuildError::TypeMismatch {
                context: "sink.emit",
                expected: if state_words > 0 {
                    format!("[u64; {state_words}]")
                } else {
                    "[u64; W]".into()
                },
                found: state.expr.ty,
            });
        }
        self.push(Stmt::Expr(Expr {
            kind: ExprKind::Sink(SinkCall::Emit(Box::new(state.expr))),
            ty: Ty::Unit,
        }))?;
        Ok(())
    }

    /// Emits `sink.pruned(code)`.
    pub fn sink_pruned(&mut self, code: impl Into<StagedVal>) -> BuildResult<()> {
        if !self.state.sink {
            return Err(BuildError::MissingSink {
                context: "sink.pruned()".into(),
            });
        }
        let code = code.into();
        self.state.check_expr(&code.expr, code.owner)?;
        if code.expr.ty != Ty::Int(Int::U32) {
            return Err(BuildError::TypeMismatch {
                context: "sink.pruned",
                expected: "Int(U32)".into(),
                found: code.expr.ty,
            });
        }
        self.push(Stmt::Expr(Expr {
            kind: ExprKind::Sink(SinkCall::Pruned(Box::new(code.expr))),
            ty: Ty::Unit,
        }))?;
        Ok(())
    }

    /// Whether the sink checks pruned successors ([`SinkCall::ChecksPruned`]), a bool
    pub fn sink_checks_pruned(&self) -> BuildResult<StagedVal> {
        if !self.state.sink {
            return Err(BuildError::MissingSink {
                context: "sink.checks_pruned()".into(),
            });
        }
        Ok(StagedVal::from_expr(Expr {
            kind: ExprKind::Sink(SinkCall::ChecksPruned),
            ty: Ty::Bool,
        }))
    }

    /// Emits a checked runtime/visitor host call statement.
    pub fn host_stmt(&mut self, f: HostFn, args: Vec<StagedVal>) -> BuildResult<()> {
        let e = StagedVal::host(f, args)?;
        self.state.check_expr(&e.expr, e.owner)?;
        self.push(Stmt::Expr(e.expr))?;
        Ok(())
    }

    /// Emits a checked arena call statement.
    pub fn arena_stmt(&mut self, f: ArenaFn, args: Vec<StagedVal>) -> BuildResult<()> {
        let e = StagedVal::arena(f, args)?;
        self.state.check_expr(&e.expr, e.owner)?;
        self.push(Stmt::Expr(e.expr))?;
        Ok(())
    }

    /// Emits `if cond { then }`.
    pub fn if_then<F>(&mut self, cond: impl Into<StagedVal>, then_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let cond = self.if_condition(cond.into())?;
        let then = self.nested(then_fn)?;
        self.push(Stmt::If {
            cond,
            then,
            els: None,
        })?;
        Ok(())
    }

    /// Emits `if cond { then } else { els }`.
    pub fn if_else<FT, FE>(
        &mut self,
        cond: impl Into<StagedVal>,
        then_fn: FT,
        else_fn: FE,
    ) -> BuildResult<()>
    where
        FT: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
        FE: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let cond = self.if_condition(cond.into())?;
        let then = self.nested(then_fn)?;
        let els = self.nested(else_fn)?;
        self.push(Stmt::If {
            cond,
            then,
            els: Some(els),
        })?;
        Ok(())
    }

    fn if_condition(&self, cond: StagedVal) -> BuildResult<Expr> {
        self.state.check_expr(&cond.expr, cond.owner)?;
        if cond.expr.ty != Ty::Bool {
            return Err(BuildError::TypeMismatch {
                context: "if condition",
                expected: "Bool".into(),
                found: cond.expr.ty,
            });
        }
        Ok(cond.expr)
    }

    /// The block `body` emits in a scope of its own
    fn nested(
        &mut self,
        body: impl FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    ) -> BuildResult<Block> {
        let mut stmts = Vec::new();
        self.state.push_scope()?;
        let res = body(&mut BlockBuilder {
            state: self.state,
            stmts: &mut stmts,
        });
        self.state.pop_scope();
        res?;
        Ok(Block { stmts })
    }

    /// Emits `while cond { body }`.
    pub fn while_loop<F>(&mut self, cond: impl Into<StagedVal>, body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let cond = cond.into();
        self.state.check_expr(&cond.expr, cond.owner)?;
        if cond.expr.ty != Ty::Bool {
            return Err(BuildError::TypeMismatch {
                context: "while condition",
                expected: "Bool".into(),
                found: cond.expr.ty,
            });
        }
        let mut body_stmts = Vec::new();
        self.state.loop_depth += 1;
        self.state.push_scope()?;
        let res = {
            let mut bb = BlockBuilder {
                state: self.state,
                stmts: &mut body_stmts,
            };
            body_fn(&mut bb)
        };
        self.state.pop_scope();
        self.state.loop_depth -= 1;
        res?;
        self.push(Stmt::While {
            cond: cond.expr,
            body: Block { stmts: body_stmts },
        })?;
        Ok(())
    }

    /// Emits `loop { body }`.
    pub fn infinite_loop<F>(&mut self, body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let mut body_stmts = Vec::new();
        self.state.loop_depth += 1;
        self.state.push_scope()?;
        let res = {
            let mut bb = BlockBuilder {
                state: self.state,
                stmts: &mut body_stmts,
            };
            body_fn(&mut bb)
        };
        self.state.pop_scope();
        self.state.loop_depth -= 1;
        res?;
        self.push(Stmt::Loop {
            body: Block { stmts: body_stmts },
        })?;
        Ok(())
    }

    /// Structured half-open range loop `for var in start..end` over any integer type `T`.
    ///
    /// Advances the internal cursor before running `body_fn`, so `continue_loop()` always
    /// advances to the next iteration without skipping the increment and `start..T::MAX` never
    /// overflows the cursor.
    pub fn for_range<T: IntType, F>(
        &mut self,
        var_name: &str,
        start: TypedVal<T>,
        end: TypedVal<T>,
        body_fn: F,
    ) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>, TypedVal<T>) -> BuildResult<()>,
    {
        self.for_range_val(var_name, start, end, |b, item| {
            body_fn(b, TypedVal::from_val(item)?)
        })
    }

    /// Emits `break;` (leaves the innermost loop without crossing a labeled block or switch).
    pub fn break_loop(&mut self) -> BuildResult<()> {
        let min_label = self.state.active_labels.last().map_or(0, |&(_, d)| d);
        let min_switch = self.state.switch_loop_depths.last().copied().unwrap_or(0);
        let min_depth = min_label.max(min_switch);
        if self.state.loop_depth <= min_depth {
            return Err(BuildError::ControlFlowCrossing(
                "break outside a loop, leaving a switch arm, or crossing a labeled block",
            ));
        }
        self.push(Stmt::Break)?;
        Ok(())
    }

    /// Emits `continue;` (continues the innermost loop without crossing a labeled block).
    pub fn continue_loop(&mut self) -> BuildResult<()> {
        let min_depth = self.state.active_labels.last().map_or(0, |&(_, d)| d);
        if self.state.loop_depth <= min_depth {
            return Err(BuildError::ControlFlowCrossing(
                "continue outside a loop or crossing a labeled block",
            ));
        }
        self.push(Stmt::Continue)?;
        Ok(())
    }

    /// Emits `return;` for a `Ty::Unit` function.
    pub fn ret_unit(&mut self) -> BuildResult<()> {
        if !self.state.active_labels.is_empty() {
            return Err(BuildError::ControlFlowCrossing(
                "return cannot cross a labeled block",
            ));
        }
        if !self.state.ret.is_unit() {
            return Err(BuildError::TypeMismatch {
                context: "return",
                expected: format!("{:?}", self.state.ret),
                found: Ty::Unit,
            });
        }
        self.push(Stmt::Return(None))?;
        Ok(())
    }

    /// Emits `return val;`, checking `val.ty()` against the function's return type.
    pub fn ret(&mut self, val: impl Into<StagedVal>) -> BuildResult<()> {
        if !self.state.active_labels.is_empty() {
            return Err(BuildError::ControlFlowCrossing(
                "return cannot cross a labeled block",
            ));
        }
        let val = val.into();
        self.state.check_expr(&val.expr, val.owner)?;
        if val.expr.ty != self.state.ret {
            return Err(BuildError::TypeMismatch {
                context: "return",
                expected: format!("{:?}", self.state.ret),
                found: val.expr.ty,
            });
        }
        self.push(Stmt::Return(Some(val.expr)))?;
        Ok(())
    }

    /// Emits a lexical statement block `{ ... }`.
    pub fn block<F>(&mut self, body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let mut stmts = Vec::new();
        self.state.push_scope()?;
        let res = {
            let mut bb = BlockBuilder {
                state: self.state,
                stmts: &mut stmts,
            };
            body_fn(&mut bb)
        };
        self.state.pop_scope();
        res?;
        self.push(Stmt::Block(Block { stmts }))?;
        Ok(())
    }

    /// Emits a labeled statement block `'l: { ... }` exited via [`Self::exit_unit`].
    pub fn labeled<F>(&mut self, body_fn: F) -> BuildResult<()>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>, LabelHandle) -> BuildResult<()>,
    {
        let label = self.state.alloc_label(None)?;
        let handle = LabelHandle {
            fn_id: self.state.fn_id,
            label,
        };
        let mut stmts = Vec::new();
        let depth = self.state.loop_depth;
        self.state.active_labels.push((label, depth));
        self.state.push_scope()?;
        let res = {
            let mut bb = BlockBuilder {
                state: self.state,
                stmts: &mut stmts,
            };
            body_fn(&mut bb, handle)
        };
        self.state.pop_scope();
        self.state.active_labels.pop();
        res?;
        self.push(Stmt::Labeled {
            label,
            body: Block { stmts },
        })?;
        Ok(())
    }

    /// Emits `break 'label;` to exit the innermost labeled statement block.
    pub fn exit_unit(&mut self, handle: LabelHandle) -> BuildResult<()> {
        let label = handle.label;
        if handle.fn_id != self.state.fn_id
            || self.state.active_labels.last().map(|&(l, _)| l) != Some(label)
        {
            return Err(BuildError::InvalidLabel(label));
        }
        if let Some(Some(expected)) = self.state.label_tys.get(label.0 as usize) {
            return Err(BuildError::TypeMismatch {
                context: "exit from value block",
                expected: format!("{expected:?}"),
                found: Ty::Unit,
            });
        }
        self.push(Stmt::Exit { label, value: None })?;
        Ok(())
    }

    /// Emits `break 'label value;` to exit the innermost value-producing expression block.
    pub fn exit_val(
        &mut self,
        handle: LabelHandle,
        value: impl Into<StagedVal>,
    ) -> BuildResult<()> {
        let label = handle.label;
        if handle.fn_id != self.state.fn_id
            || self.state.active_labels.last().map(|&(l, _)| l) != Some(label)
        {
            return Err(BuildError::InvalidLabel(label));
        }
        let value = value.into();
        self.state.check_expr(&value.expr, value.owner)?;
        match self.state.label_tys.get(label.0 as usize) {
            Some(Some(expected)) => {
                if &value.expr.ty != expected {
                    return Err(BuildError::TypeMismatch {
                        context: "exit value",
                        expected: format!("{expected:?}"),
                        found: value.expr.ty,
                    });
                }
            }
            Some(None) => {
                return Err(BuildError::TypeMismatch {
                    context: "exit from statement block",
                    expected: "no value (use exit_unit)".into(),
                    found: value.expr.ty,
                });
            }
            None => return Err(BuildError::InvalidLabel(label)),
        }
        self.push(Stmt::Exit {
            label,
            value: Some(value.expr),
        })?;
        Ok(())
    }

    /// Builds a value-producing expression block (`ExprKind::Block`) of type `ty`.
    ///
    /// Every reachable path must exit the block via [`Self::exit_val`].
    pub fn expr_block<F>(&mut self, ty: Ty, body_fn: F) -> BuildResult<StagedVal>
    where
        F: FnOnce(&mut BlockBuilder<'_, 'm>, LabelHandle) -> BuildResult<()>,
    {
        let label = self.state.alloc_label(Some(ty.clone()))?;
        let handle = LabelHandle {
            fn_id: self.state.fn_id,
            label,
        };
        let mut stmts = Vec::new();
        let depth = self.state.loop_depth;
        self.state.active_labels.push((label, depth));
        self.state.push_scope()?;
        let res = {
            let mut bb = BlockBuilder {
                state: self.state,
                stmts: &mut stmts,
            };
            body_fn(&mut bb, handle)
        };
        self.state.pop_scope();
        self.state.active_labels.pop();
        res?;
        let body = Block { stmts };
        if !block_diverges(&body) {
            return Err(BuildError::ControlFlowCrossing(
                "value block can reach its end without exiting via exit_val",
            ));
        }
        Ok(StagedVal {
            expr: Expr {
                kind: ExprKind::Block { label, body },
                ty,
            },
            owner: ValOwner::for_fn(self.state.fn_id),
        })
    }

    /// Emits a structured integer `switch` (`match`) whose arms each diverge (`return`/`exit`)
    /// and which includes a `default` arm so every backend agrees on unmatched values.
    pub fn switch<F>(&mut self, scrutinee: impl Into<StagedVal>, build: F) -> BuildResult<()>
    where
        F: FnOnce(&mut SwitchBuilder<'_, 'm>) -> BuildResult<()>,
    {
        let scrutinee = scrutinee.into();
        self.state.check_expr(&scrutinee.expr, scrutinee.owner)?;
        let Some(int_ty) = scrutinee.expr.ty.int() else {
            return Err(BuildError::TypeMismatch {
                context: "switch scrutinee",
                expected: "integer".into(),
                found: scrutinee.expr.ty,
            });
        };
        let mut sw = SwitchBuilder {
            state: self.state,
            int_ty,
            seen: HashSet::new(),
            has_default: false,
            arms: Vec::new(),
        };
        build(&mut sw)?;
        if sw.arms.is_empty() {
            return Err(BuildError::InvalidSwitch("switch has no arms".into()));
        }
        if !sw.has_default {
            return Err(BuildError::InvalidSwitch(
                "switch must have a default arm so all backends agree on unmatched values".into(),
            ));
        }
        let arms = sw.arms;
        self.push(Stmt::Switch {
            scrutinee: scrutinee.expr,
            arms,
        })?;
        Ok(())
    }
}
