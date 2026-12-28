//! TLC evaluates a constant-level TLCEval operand in the empty state when its
//! context holds no values. An override can read a variable that did not
//! contribute to the level of the written expression

use warpspec_sema::hir::{Expr, ExprKind, PathEl};

use super::env::{Bound, Callable, Env, lookup};
use super::sets::member_frames;
use super::{R, Spec};
use crate::pipeline::analysis::ShapeFrames;

/// One visible read raises the level of the whole expression, even when
/// another operand reads a variable through an override
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum StateRead {
    None,
    Hidden,
    Visible,
}

impl StateRead {
    fn through(self, visible: bool) -> Self {
        if visible {
            self
        } else {
            self.min(Self::Hidden)
        }
    }
}

impl<'a> Spec<'a> {
    /// Whether evaluating the operand without a state can lose a state read
    pub(super) fn hidden_state(&mut self, operand: &'a Expr, env: &Env<'a>) -> R<bool> {
        Ok(self.state_read(operand, env)? == StateRead::Hidden)
    }

    fn state_read(&mut self, e: &'a Expr, env: &Env<'a>) -> R<StateRead> {
        use ExprKind as E;
        self.charge(1)?;
        let read = match &e.kind {
            E::Var(_) | E::Primed(_) => StateRead::Visible,
            E::Let(group, body) => self.state_read(body, &env.let_group(group))?,
            E::Call(op, args) => self.call_read(&Callable::Global(*op), args, env)?,
            E::CallLocal(slot, _) | E::Local(slot) => {
                let args = match &e.kind {
                    E::CallLocal(_, args) => args.as_slice(),
                    _ => &[],
                };
                match lookup(env, *slot) {
                    Some((Bound::Let(def), home)) => {
                        self.call_read(&Callable::Let(def, home), args, env)?
                    }
                    Some((Bound::Lazy(a), _)) => self.unfold(|s| s.state_read(a.expr, &a.env))?,
                    Some((Bound::Op(c), _)) => self.call_read(&c, args, env)?,
                    // member frames bind values whose domains are visited separately
                    Some((Bound::Val(_), _)) | None => StateRead::None,
                }
            }
            E::Builtin(b, args) => {
                let mut read = StateRead::None;
                for (i, arg) in args.iter().enumerate() {
                    read = read.max(
                        self.state_read(arg, env)?
                            .through(b.facts().carries_level(i)),
                    );
                }
                read
            }
            E::Quant(_, binds, body) | E::SetMap(body, binds) | E::FuncCons(binds, body) => {
                let mut read = self.state_read(body, &member_frames(binds, env))?;
                for b in binds {
                    read = read.max(self.state_read(&b.set, env)?);
                }
                read
            }
            E::Choose(b, body) | E::SetFilter(b, body) => self
                .state_read(&b.set, env)?
                .max(self.state_read(body, &env.members(b, env))?),
            E::Except(base, updates) => {
                let mut read = self.state_read(base, env)?;
                for (path, update) in updates {
                    for el in path {
                        if let PathEl::Idx(indices) = el {
                            for index in indices {
                                read = read.max(self.state_read(index, env)?);
                            }
                        }
                    }
                    read = read.max(self.state_read(update, &env.values())?);
                }
                read
            }
            E::Lambda(l) => self.state_read(&l.body, &env.values())?.through(false),
            E::OpRef(_) => StateRead::Hidden,
            _ => {
                let mut result = Ok(StateRead::None);
                e.each_child(&mut |child| {
                    if let Ok(read) = result {
                        result = self.state_read(child, env).map(|r| r.max(read));
                    }
                });
                result?
            }
        };
        Ok(read.through(e.level_body.is_none()))
    }

    fn call_read(
        &mut self,
        call: &Callable<'a>,
        args: &'a [Expr],
        caller: &Env<'a>,
    ) -> R<StateRead> {
        let (replaced, recursive) = match call {
            Callable::Global(op) => {
                let def = &self.input.program.ops[*op];
                (def.uses_cfg_replace, def.recursive)
            }
            Callable::Let(def, _) => (def.uses_cfg_replace, def.recursive),
            Callable::Lambda(..) => (false, false),
        };
        if recursive {
            return Ok(StateRead::Hidden);
        }
        let (body, env) = match call {
            Callable::Let(def, home) if def.params.is_empty() => (&def.body, home.clone()),
            _ => self.call_frame(call, args, caller)?,
        };
        self.unfold(|s| s.state_read(body, &env))
            .map(|read| read.through(!replaced))
    }
}
