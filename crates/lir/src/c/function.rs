//! A function as C: its signature, statements and control flow

use super::R;
use super::dialect::Dialect;
use super::exits::{BlockResult, BreakScope, LabelFrame, needs_exit_flag};
use super::expr::staged;
use super::guard::{Guard, TRAP};
use super::module::Emitter;
use crate::build::{block_diverges, reachable_stmts};
use crate::ir::{Arm, Block, Expr, ExprKind, Func, Int, Label, Module, SinkCall, Stmt, Ty};

/// The name of a function's sink parameter
pub(super) const SINK: &str = "ws_sink";

/// Emits one function's body
pub(super) struct FnEmitter<'a> {
    pub(super) e: &'a mut Emitter,
    pub(super) m: &'a Module,
    pub(super) f: &'a Func,
    pub(super) d: Dialect,
    pub(super) out: String,
    pub(super) ind: usize,
    /// Active labeled blocks, innermost last.
    labels: Vec<LabelFrame>,
    /// Counter for unique hoisted temporary and exit-flag names.
    tmp: u32,
}

impl<'a> FnEmitter<'a> {
    pub(super) fn new(e: &'a mut Emitter, m: &'a Module, f: &'a Func) -> Self {
        let d = e.d;
        FnEmitter {
            e,
            m,
            f,
            d,
            out: String::new(),
            ind: 1,
            labels: Vec::new(),
            tmp: 0,
        }
    }

    pub(super) fn fresh(&mut self, prefix: &str) -> String {
        loop {
            let name = format!("{prefix}{}", self.tmp);
            self.tmp += 1;
            if !self.f.locals.iter().any(|l| l.name == name) {
                return name;
            }
        }
    }

    pub(super) fn run(mut self) -> R<String> {
        self.block(&self.f.body)?;
        if self.f.ret != Ty::Unit && !block_diverges(&self.f.body) {
            self.trap()?;
        }
        Ok(self.out)
    }

    /// Traps where control cannot go on, as it would fall off a function, a switch or a block
    /// that owes a value
    fn trap(&mut self) -> R<()> {
        self.e.trapping.insert(self.f.name.clone());
        self.line(&self.d.trap());
        self.return_nothing()
    }

    /// Leaves the function after a trap, with a value nothing reads
    fn return_nothing(&mut self) -> R<()> {
        let ret = match &self.f.ret {
            Ty::Unit => "return;".into(),
            t => format!("return {}{{}};", self.e.ty(t)?),
        };
        self.line(&ret);
        Ok(())
    }

    /// A call of the checked helper `g`
    pub(super) fn guarded(&mut self, g: Guard, args: &[&str]) -> String {
        self.e.guards.insert(g);
        self.e.trapping.insert(self.f.name.clone());
        g.call(self.d, args)
    }

    /// The condition for another turn of a loop, `c` or none: after a trap in MSL nothing it
    /// tests can be trusted to end it
    fn turn(&self, c: Option<&str>) -> String {
        match (self.d, c) {
            (Dialect::Msl, None) => format!("{TRAP} == 0u"),
            (Dialect::Msl, Some(c)) => format!("{TRAP} == 0u && ({c})"),
            (Dialect::Cuda, c) => c.unwrap_or("true").into(),
        }
    }

    /// A call of the sink that gives nothing back. In MSL a trap before it suppresses it
    fn sink_stmt(&mut self, s: &SinkCall) -> R<()> {
        let arg = match s {
            SinkCall::Emit(x) | SinkCall::Pruned(x) => {
                let local = matches!(x.kind, ExprKind::Local(_));
                Some(self.expr_maybe_temp(x, self.d == Dialect::Msl && !local)?)
            }
            _ => None,
        };
        if matches!(s, SinkCall::Pruned(_)) {
            self.e.emits_pruned = true;
        }
        let method = match s {
            SinkCall::Generated => "generated",
            SinkCall::Overflow => "overflow",
            SinkCall::Emit(_) => "emit",
            SinkCall::Pruned(_) => "pruned",
            SinkCall::ChecksPruned | SinkCall::Trace(_) | SinkCall::Initial(_) => {
                return Err("a sink call that gives a value back, as a unit".into());
            }
        };
        let call = format!("{SINK}.{method}({})", arg.unwrap_or_default());
        self.line(&match self.d {
            Dialect::Msl => format!("if ({TRAP} == 0u) {{ {call}; }}"),
            Dialect::Cuda => format!("{call};"),
        });
        Ok(())
    }

    pub(super) fn line(&mut self, s: &str) {
        for _ in 0..self.ind {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    pub(super) fn name(&self, l: crate::ir::Local) -> R<&'a str> {
        self.f
            .locals
            .get(l.0 as usize)
            .map(|d| d.name.as_str())
            .ok_or_else(|| format!("unknown local {}", l.0))
    }

    fn local_ty(&self, l: crate::ir::Local) -> R<&'a Ty> {
        self.f
            .locals
            .get(l.0 as usize)
            .map(|d| &d.ty)
            .ok_or_else(|| format!("unknown local {}", l.0))
    }

    fn block(&mut self, b: &Block) -> R<()> {
        reachable_stmts(b).iter().try_for_each(|s| self.stmt(s))
    }

    fn nested(&mut self, open: &str, b: &Block, close: &str) -> R<()> {
        self.line(open);
        self.ind += 1;
        self.block(b)?;
        self.ind -= 1;
        self.line(close);
        Ok(())
    }

    /// Emits a labeled block (statement or expression block) as structured `do { ... } while (false);`
    /// control flow, introducing a `bool` exit flag when an exit originates inside a nested loop
    /// or native `switch`.
    pub(super) fn labeled_block(
        &mut self,
        label: Label,
        result: BlockResult,
        body: &Block,
    ) -> R<()> {
        let exit_flag = if needs_exit_flag(label, body, self.d, BreakScope::Label) {
            let flag = self.fresh("ws_ex");
            self.line(&format!("bool {flag} = false;"));
            Some(flag)
        } else {
            None
        };
        let owes_value = matches!(result, BlockResult::Value(_));
        self.labels.push(LabelFrame {
            label,
            result,
            exit_flag,
            scope: BreakScope::Label,
        });
        self.line("do {");
        self.ind += 1;
        self.block(body)?;
        if owes_value && !block_diverges(body) {
            self.trap()?;
        }
        self.ind -= 1;
        self.line("} while (false);");
        self.labels.pop();
        Ok(())
    }

    /// If inside a labeled block with an exit flag and `body_exits` is true, propagates the
    /// exit out of the enclosing loop or `do { ... } while (false);` block.
    fn maybe_propagate_exit(&mut self, body_exits: bool) {
        if body_exits && let Some(flag) = self.labels.last().and_then(|f| f.exit_flag.clone()) {
            self.line(&format!("if ({flag}) {{ break; }}"));
        }
    }

    /// Evaluates a unit-typed expression statement without producing a `(void)(...)` wrapper.
    fn unit_expr_stmt(&mut self, e: &Expr) -> R<()> {
        match &e.kind {
            ExprKind::Block { label, body } => {
                self.labeled_block(*label, BlockResult::UnitExpr, body)
            }
            ExprKind::Select(c, x, y) if staged(x) || staged(y) => {
                let cc = self.expr(c)?;
                self.line(&format!("if ({cc}) {{"));
                self.ind += 1;
                self.unit_expr_stmt(x)?;
                self.ind -= 1;
                self.line("} else {");
                self.ind += 1;
                self.unit_expr_stmt(y)?;
                self.ind -= 1;
                self.line("}");
                Ok(())
            }
            ExprKind::Sink(s) => self.sink_stmt(s),
            ExprKind::Call { .. } => {
                let c = self.expr(e)?;
                self.line(&format!("{c};"));
                Ok(())
            }
            ExprKind::Tuple(parts) if parts.is_empty() => Ok(()),
            _ => {
                let c = self.expr(e)?;
                self.line(&format!("(void)({c});"));
                Ok(())
            }
        }
    }

    fn stmt(&mut self, s: &Stmt) -> R<()> {
        match s {
            Stmt::Let { local, init } => {
                let t = self.e.ty(self.local_ty(*local)?)?;
                let v = self.expr(init)?;
                let n = self.name(*local)?;
                self.line(&format!("{t} {n} = {v};"));
            }
            Stmt::LetRef {
                local,
                place,
                mutable,
            } => {
                let t = self.e.ty(self.local_ty(*local)?)?;
                let p = self.place(place)?;
                let n = self.name(*local)?;
                let q = if *mutable { "" } else { "const " };
                self.line(&format!("{}{q}{t}& {n} = {p};", self.d.thread()));
            }
            Stmt::Assign { place, value } => {
                // Rust evaluates the value before computing any destination indices
                let v = self.expr_maybe_temp(value, value.has_call() || place.any(&staged))?;
                let p = self.place(place)?;
                self.line(&format!("{p} = {v};"));
            }
            Stmt::Expr(e) => {
                if e.ty == Ty::Unit {
                    self.unit_expr_stmt(e)?;
                } else {
                    let c = self.expr(e)?;
                    if matches!(e.kind, ExprKind::Call { .. }) {
                        self.line(&format!("{c};"));
                    } else {
                        self.line(&format!("(void)({c});"));
                    }
                }
            }
            Stmt::If { cond, then, els } => {
                let c = self.expr(cond)?;
                match els {
                    None => self.nested(&format!("if ({c}) {{"), then, "}")?,
                    Some(els) => {
                        self.nested(&format!("if ({c}) {{"), then, "} else {")?;
                        self.ind += 1;
                        self.block(els)?;
                        self.ind -= 1;
                        self.line("}");
                    }
                }
            }
            Stmt::While { body, .. } | Stmt::Loop { body } => {
                let cond = if let Stmt::While { cond, .. } = s {
                    Some(cond)
                } else {
                    None
                };
                let (turn, guard) = match cond {
                    Some(c) if staged(c) => (self.turn(None), Some(c)),
                    Some(c) => {
                        let code = self.expr(c)?;
                        (self.turn(Some(&code)), None)
                    }
                    None => (self.turn(None), None),
                };
                self.line(&format!("while ({turn}) {{"));
                self.ind += 1;
                if let Some(c) = guard {
                    let code = self.expr(c)?;
                    self.line(&format!("if (!({code})) {{ break; }}"));
                }
                let outer = self
                    .labels
                    .last_mut()
                    .map(|f| std::mem::replace(&mut f.scope, BreakScope::Loop));
                self.block(body)?;
                self.ind -= 1;
                self.line("}");
                if cond.is_none() && self.d == Dialect::Msl {
                    self.line(&format!("if ({TRAP} != 0u) {{"));
                    self.ind += 1;
                    self.return_nothing()?;
                    self.ind -= 1;
                    self.line("}");
                }
                if let (Some(frame), Some(scope)) = (self.labels.last_mut(), outer) {
                    frame.scope = scope;
                    let exits = needs_exit_flag(frame.label, body, self.d, BreakScope::Loop);
                    self.maybe_propagate_exit(exits);
                }
            }
            Stmt::Break | Stmt::Continue => {
                if self
                    .labels
                    .last()
                    .is_some_and(|f| f.scope != BreakScope::Loop)
                {
                    return Err("a break or continue crosses a labeled block".into());
                }
                self.line(if matches!(s, Stmt::Break) {
                    "break;"
                } else {
                    "continue;"
                });
            }
            Stmt::Return(v) => {
                if !self.labels.is_empty() {
                    return Err("a return inside an expression block".into());
                }
                match v {
                    Some(v) if v.ty == Ty::Unit => {
                        self.unit_expr_stmt(v)?;
                        self.line("return;");
                    }
                    Some(v) => {
                        let c = self.expr(v)?;
                        self.line(&format!("return {c};"));
                    }
                    None => self.line("return;"),
                }
            }
            Stmt::Labeled { label, body } => {
                self.labeled_block(*label, BlockResult::Stmt, body)?;
            }
            Stmt::Exit { label, value } => {
                let (result, exit_flag, scope) = match self.labels.last() {
                    Some(f) if f.label == *label => {
                        (f.result.clone(), f.exit_flag.clone(), f.scope)
                    }
                    _ => return Err("an exit past the innermost labeled block".into()),
                };
                match (result, value) {
                    (BlockResult::Value(res), Some(v)) => {
                        let c = self.expr(v)?;
                        self.line(&format!("{res} = {c};"));
                    }
                    (BlockResult::Stmt, None) => {}
                    (BlockResult::UnitExpr, Some(v)) if v.ty == Ty::Unit => {
                        self.unit_expr_stmt(v)?;
                    }
                    (BlockResult::UnitExpr, Some(_)) => {
                        return Err("an exit with a non-unit value from a unit block".into());
                    }
                    (BlockResult::Value(_) | BlockResult::UnitExpr, None) => {
                        return Err("an exit without a value from a value block".into());
                    }
                    (BlockResult::Stmt, Some(_)) => {
                        return Err("an exit with a value from a statement block".into());
                    }
                }
                if let Some(flag) = exit_flag
                    && scope != BreakScope::Label
                {
                    self.line(&format!("{flag} = true;"));
                }
                self.line("break;");
            }
            Stmt::Block(b) => self.nested("{", b, "}")?,
            Stmt::Switch { scrutinee, arms } => {
                let it = scrutinee.ty.int().ok_or("switch on a non-integer")?;
                let c = self.expr(scrutinee)?;
                if self.d.by_halves(&scrutinee.ty) {
                    return self.word_switch(it, c, arms);
                }
                let outer = self.labels.last_mut().map(|f| {
                    let scope = f.scope;
                    f.scope = scope.switch();
                    scope
                });
                self.line(&format!("switch ({c}) {{"));
                for arm in arms {
                    for v in &arm.cases {
                        let l = self.d.lit(it, *v)?;
                        self.line(&format!("case {l}:"));
                    }
                    if arm.default {
                        self.line("default:");
                    }
                    self.ind += 1;
                    self.nested("{", &arm.body, "}")?;
                    self.ind -= 1;
                }
                if !arms.iter().any(|a| a.default) {
                    self.line("default:");
                    self.ind += 1;
                    self.trap()?;
                    self.ind -= 1;
                }
                self.line("}");
                if let (Some(frame), Some(scope)) = (self.labels.last_mut(), outer) {
                    frame.scope = scope;
                    let exits = arms
                        .iter()
                        .any(|a| needs_exit_flag(frame.label, &a.body, self.d, BreakScope::Switch));
                    self.maybe_propagate_exit(exits);
                }
            }
        }
        Ok(())
    }

    /// A switch on `c`, an integer MSL compares by halves: C++ cannot switch on the 128-bit
    /// struct, and Apple's compiler can abort on a 64-bit switch (`word_equality`). An if chain
    /// over the value read once is the same since no arm falls through, with the default arm last
    fn word_switch(&mut self, it: Int, c: String, arms: &[Arm]) -> R<()> {
        let t = self.d.int(it)?;
        let v = format!("ws_sw{}", self.ind);
        self.line("{");
        self.ind += 1;
        self.line(&format!("{t} {v} = {c};"));
        let mut open = "if";
        for arm in arms.iter().filter(|a| !a.default) {
            let tests = arm
                .cases
                .iter()
                .map(|k| Ok(self.d.equal(&Ty::Int(it), &v, &self.d.lit(it, *k)?)))
                .collect::<R<Vec<_>>>()?;
            if tests.is_empty() {
                continue;
            }
            self.nested(
                &format!("{open} ({}) {{", tests.join(" || ")),
                &arm.body,
                "}",
            )?;
            open = "else if";
        }
        if let Some(arm) = arms.iter().find(|a| a.default) {
            if open == "if" {
                self.nested("{", &arm.body, "}")?;
            } else {
                self.nested("else {", &arm.body, "}")?;
            }
        } else {
            self.line(if open == "if" { "{" } else { "else {" });
            self.ind += 1;
            self.trap()?;
            self.ind -= 1;
            self.line("}");
        }
        self.ind -= 1;
        self.line("}");
        Ok(())
    }
}
