//! The application of a name to arguments, and the arguments an operator parameter takes

use super::references::{Occurrence, Target, entry_for};
use super::{
    Argument, DefScope, Home, LocalEntry, Resolver, mk, undefined, unqualified, unsupported,
};
use crate::binding::TableId;
use crate::hir::{ConstId, Entry, Expr, ExprKind, Lambda, LocalSlot, Reference};
use crate::overrides::StartupLiteral;
use std::sync::Arc;
use warpspec_syntax::lower::{Ast, Name};

/// How many of the operands of a call the source did not write: those that lowering put before
/// `args`, and those an ENABLED reads again past them
fn unwritten_args(name: &Name, args: &[Ast], operands: &[Expr]) -> u32 {
    name.synthetic_args() + (operands.len() - args.len()) as u32
}

impl<'a> Resolver<'a> {
    /// An argument for a parameter of arity `arity`: an operator when it is positive
    pub(super) fn arg(&mut self, a: &Ast, arity: u32) -> Expr {
        self.argument(a, Argument::Known(arity))
    }

    pub(super) fn argument(&mut self, a: &Ast, expected: Argument) -> Expr {
        if let Argument::Known(0) = expected {
            return self.expr(a);
        }
        let n = match a {
            // A parameterized instance passes its own operator as a synthetic lambda.
            Ast::Lambda(ps, body)
                if matches!(expected, Argument::Known(_))
                    && let Ast::Apply(n, _) = &**body
                    && ps.iter().all(|p| {
                        p.strip_prefix(n.as_str())
                            .is_some_and(|p| p.starts_with("!/"))
                    })
                    && self.g.references.occurrence(n) == Ok(Occurrence::Undefined) =>
            {
                return undefined(n);
            }
            Ast::Lambda(ps, body) => return self.lambda(ps, body),
            Ast::Ident(n) => n,
            _ => return self.expr(a),
        };
        if let Some((slot, entry)) = self.lookup(n) {
            if self.passes_undefined(n, &entry) {
                return undefined(n);
            }
            return match entry {
                LocalEntry::LetNative {
                    passed: Err(refusal),
                    ..
                }
                | LocalEntry::LetRefused(refusal) => mk(ExprKind::Unsupported(refusal)),
                LocalEntry::Val if matches!(expected, Argument::Infer) => self.expr(a),
                LocalEntry::LetDef { arities, .. }
                    if matches!(expected, Argument::Infer) && arities.is_empty() =>
                {
                    self.expr(a)
                }
                entry => match self.operator_slot(n, slot, &entry) {
                    Ok(slot) => Expr::with_reference(ExprKind::Local(slot), Reference::direct()),
                    Err(refused) => refused,
                },
            };
        }
        let found = match self.found(n) {
            Ok(Occurrence::Undefined) if matches!(expected, Argument::Known(_)) => {
                return undefined(n);
            }
            Ok(found) => found,
            Err(refused) => return refused,
        };
        let target = match self.target(n, found) {
            Ok(target) => target,
            Err(refused) => return refused,
        };
        let arity = match expected {
            Argument::Known(k) => k,
            Argument::Infer => {
                // A cfg value hides the declaration, but not its written arity.
                let declared = match target {
                    Some(Target::Value(_)) => self.global(n).ok().flatten(),
                    other => other,
                };
                match declared {
                    Some(Target::Operator(id)) if !self.params_of(id).is_empty() => {
                        self.params_of(id).len() as u32
                    }
                    Some(Target::Native(_, k) | Target::Table { arity: k, .. }) if k > 0 => {
                        k as u32
                    }
                    _ => return self.expr(a),
                }
            }
        };
        let args = || {
            (0..arity)
                .map(|idx| {
                    Expr::with_reference(
                        ExprKind::Local(LocalSlot { depth: 0, idx }),
                        Reference::direct(),
                    )
                })
                .collect()
        };
        let body = match target {
            Some(Target::Value(_)) => {
                return unsupported(format!(
                    "the operator constant {n}, which the cfg gives a value"
                ));
            }
            Some(Target::Operator(id)) => {
                let here = match self.op_here(id, n) {
                    Ok(h) => h,
                    Err(refused) => return refused,
                };
                let rebound = matches!(found, Occurrence::Bound(b) if b.rebound);
                if !rebound || !self.params_of(id).iter().all(|&a| a == 0) {
                    return mk(ExprKind::OpRef(here));
                }
                Expr::with_reference(
                    ExprKind::Call(here, args()),
                    Reference {
                        entry: entry_for(self.op_wrapped(id), true, n.origin()),
                        synthetic_args: 0,
                    },
                )
            }
            Some(Target::Native(bi, k)) if k == arity as usize => mk(ExprKind::Builtin(bi, args())),
            Some(Target::Table {
                value, arity: k, ..
            }) if k == arity as usize => mk(ExprKind::App(
                Box::new(mk(ExprKind::Const(value))),
                vec![mk(ExprKind::Tuple(args()))],
            )),
            _ => return unsupported(format!("the operator argument {n}")),
        };
        mk(ExprKind::Lambda(Arc::new(Lambda {
            params: arity,
            literal_body: false,
            body,
        })))
    }

    /// The arguments `args` for parameters of the arities `arities`, then again those at the
    /// positions `branched`, as an ENABLED in the operator reads them
    /// ([`Branched`](super::Branched))
    fn operands(
        &mut self,
        name: &Name,
        args: &[Ast],
        arities: &[u32],
        branched: &[u32],
    ) -> Result<Vec<Expr>, Expr> {
        let arity = |i: usize| arities.get(i).copied().unwrap_or(0);
        let mut operands: Vec<Expr> = args
            .iter()
            .enumerate()
            .map(|(i, a)| self.arg(a, arity(i)))
            .collect();
        if branched.is_empty() {
            return Ok(operands);
        }
        let stated = match &self.home {
            Home::Definition(scope) => scope,
            Home::Sites => (self.g.fresh.scope_of(name)).unwrap_or(&DefScope::Outside),
        };
        let home = match stated {
            DefScope::Inside(f) => Some(f.clone()),
            DefScope::Outside => None,
            DefScope::Ambiguous => {
                return Err(unsupported(format!(
                    "an operator passed to {name}, which reads it under an ENABLED, stated alike \
                     inside different instances, which one namespace cannot tell apart"
                )));
            }
        };
        for &i in branched {
            let Some(a) = args.get(i as usize) else {
                continue;
            };
            let (fresh, branch) = (self.fresh.clone(), self.branch);
            self.fresh.clone_from(&home);
            self.enter_branch();
            operands.push(self.arg(a, arity(i as usize)));
            self.fresh = fresh;
            self.branch = branch;
        }
        Ok(operands)
    }

    pub(super) fn lambda(&mut self, ps: &[String], body: &Ast) -> Expr {
        let literal_body = StartupLiteral::of(body).is_some();
        let body = self.with_frame(
            ps.iter().map(|p| (p.clone(), LocalEntry::Val)).collect(),
            |c| c.expr(body),
        );
        mk(ExprKind::Lambda(Arc::new(Lambda {
            params: ps.len() as u32,
            literal_body,
            body,
        })))
    }

    /// The cfg table `table`, held as the function `value` from argument tuples, applied to
    /// `args`: TLC's `OpRcdValue` reads the row of the arguments where they number its arity,
    /// and otherwise fails once they are evaluated, wherever its declaration takes another
    /// arity
    pub(super) fn apply_table(
        &mut self,
        table: TableId,
        value: ConstId,
        arity: usize,
        args: &[Ast],
    ) -> Expr {
        if args.len() == arity && arity > 0 {
            let tuple = mk(ExprKind::Tuple(self.all(args)));
            return mk(ExprKind::App(
                Box::new(mk(ExprKind::Const(value))),
                vec![tuple],
            ));
        }
        match self.g.table_arity_errors.get(&table) {
            Some(message) => self.fails_after(args, message.clone()),
            None => unsupported("a cfg table no engine holds"),
        }
    }

    /// Whether the occurrence `name`, which finds the local `e`, only passes on a constant no
    /// cfg value reaches, as a LET INSTANCE's substitution does
    fn passes_undefined(&self, name: &Name, e: &LocalEntry) -> bool {
        matches!(e, LocalEntry::LetDef { .. })
            && self.g.references.occurrence(name) == Ok(Occurrence::Undefined)
    }

    pub(super) fn apply(&mut self, name: &Name, args: &[Ast]) -> Expr {
        let is_root_var = name
            .written()
            .is_some_and(|w| self.g.references.is_root_var(w));
        let mark_var = |mut e: Expr| {
            if is_root_var {
                e.named_as_variable = true;
            }
            e
        };
        if let Some((slot, e)) = self.lookup(name) {
            if self.passes_undefined(name, &e) {
                return mark_var(undefined(name));
            }
            match e.clone() {
                LocalEntry::LetNative { bi, arities, .. } => {
                    if arities.len() == args.len() {
                        return mark_var(self.apply_native(bi, &arities, args));
                    }
                    return mark_var(unsupported(format!(
                        "{name}, a Java method of {} arguments, applied to {}",
                        arities.len(),
                        args.len()
                    )));
                }
                LocalEntry::LetRefused(refusal) => {
                    return mark_var(mk(ExprKind::Unsupported(refusal)));
                }
                LocalEntry::LetDef {
                    arities,
                    wrapped,
                    branched,
                    ..
                } => {
                    let slot = match self.operator_slot(name, slot, &e) {
                        Ok(slot) => slot,
                        Err(refused) => return refused,
                    };
                    let operands = match self.operands(name, args, &arities, &branched) {
                        Ok(operands) => operands,
                        Err(refused) => return refused,
                    };
                    let reference = Reference {
                        entry: entry_for(wrapped, false, name.origin()),
                        synthetic_args: unwritten_args(name, args, &operands),
                    };
                    return mark_var(Expr::with_reference(
                        ExprKind::CallLocal(slot, operands),
                        reference,
                    ));
                }
                _ => {
                    let slot = match self.operator_slot(name, slot, &e) {
                        Ok(slot) => slot,
                        Err(refused) => return refused,
                    };
                    let args = args
                        .iter()
                        .map(|a| self.argument(a, Argument::Infer))
                        .collect();
                    let reference = Reference {
                        entry: Entry::Direct,
                        synthetic_args: name.synthetic_args(),
                    };
                    let applied = mark_var(Expr::with_reference(
                        ExprKind::CallLocal(slot, args),
                        reference,
                    ));
                    if matches!(e, LocalEntry::OpParam) {
                        self.g
                            .applied
                            .0
                            .borrow_mut()
                            .insert(applied.id(), Arc::from(name.as_str()));
                    }
                    return applied;
                }
            }
        }
        if let Some(fresh) = self.fresh_var(name, |r| r.apply(name, args)) {
            return fresh;
        }
        let found = match self.found(name) {
            Ok(Occurrence::Undefined) => {
                let mut out = mark_var(undefined(name));
                if !args.is_empty() {
                    let saved_hit = self.hit_replace.replace(false);
                    let saved_refused = self.refused.take();
                    let operands = args
                        .iter()
                        .map(|a| self.argument(a, Argument::Infer))
                        .collect();
                    self.hit_replace.set(saved_hit);
                    self.refused = saved_refused;
                    out.level_body = Some(Box::new(mk(ExprKind::Tuple(operands))));
                }
                return out;
            }
            Ok(found) => found,
            Err(refused) => return refused,
        };
        let target = match self.target(name, found) {
            Ok(t) => t,
            Err(refused) => return refused,
        };
        if let Some(e) = self.java_mismatch(name, found, args) {
            return mark_var(e);
        }
        if let Some(Target::Value(c)) = target {
            // TLC's lookup finds a value, which replaces the whole application, including
            // arguments it never evaluates, while getLevelBound still walks those arguments
            let mut out = mark_var(mk(ExprKind::Const(c)));
            if !args.is_empty() {
                let saved_hit = self.hit_replace.replace(false);
                let saved_refused = self.refused.take();
                let operands = if let Some(&id) = self.g.ops.get(name.as_str())
                    && self.params_of(id).len() == args.len()
                {
                    args.iter()
                        .zip(self.params_of(id))
                        .map(|(a, &k)| self.arg(a, k))
                        .collect()
                } else {
                    args.iter()
                        .map(|a| self.argument(a, Argument::Infer))
                        .collect()
                };
                self.hit_replace.set(saved_hit);
                self.refused = saved_refused;
                out.level_body = Some(Box::new(mk(ExprKind::Tuple(operands))));
            }
            return out;
        }
        if let Some(Target::Table {
            table,
            value,
            arity,
        }) = target
        {
            return mark_var(self.apply_table(table, value, arity, args));
        }
        if let Some(Target::Native(bi, k)) = target {
            if k != args.len() {
                return mark_var(unsupported(format!(
                    "the native replacement of {name} expects {k} arguments"
                )));
            }
            return mark_var(mk(ExprKind::Builtin(bi, self.all(args))));
        }
        if let Some(Target::Operator(id)) = target {
            if let Some(&bi) = self.g.natives.get(&id)
                && self.params_of(id).len() == args.len()
            {
                return mark_var(self.apply_native(bi, self.params_of(id), args));
            }
            let here = match self.op_here(id, name) {
                Ok(h) => h,
                Err(refused) => return refused,
            };
            let arities = self.params_of(id);
            if arities.len() != args.len() {
                return mark_var(unsupported(format!(
                    "{name}, which takes {} arguments, applied to {}",
                    arities.len(),
                    args.len()
                )));
            }
            let operands = match self.operands(name, args, arities, &self.branched.of_op(id)) {
                Ok(operands) => operands,
                Err(refused) => return refused,
            };
            let rebound = matches!(found, Occurrence::Bound(b) if b.rebound);
            let reference = Reference {
                entry: entry_for(self.op_wrapped(id), rebound, name.origin()),
                synthetic_args: unwritten_args(name, args, &operands),
            };
            return mark_var(Expr::with_reference(
                ExprKind::Call(here, operands),
                reference,
            ));
        }
        if name == warpspec_syntax::lower::DECIMAL {
            return unsupported("a decimal number");
        }
        if args.len() == 2
            && let Some(e) = self.bin_op(unqualified(name), &args[0], &args[1])
        {
            return e;
        }
        mark_var(unsupported(format!(
            "the operator {name}, which no loaded definition defines"
        )))
    }
}
