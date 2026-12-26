//! Shared variable-alias and `UNCHANGED` / `ENABLED UNCHANGED` walker matching TLC's
//! `SymbolNodeValueLookupProvider.getVar`, `Tool.processUnchangedImpl`, and
//! `Tool.enabledUnchangedImpl`

use crate::hir::{
    Entry, Expr, ExprId, ExprKind, FreshVar, LetDef, LetGroup, LocalSlot, OpId, Ops, VarId,
};

/// Reference to a variable an enclosing `ENABLED` primes apart, with its substitution expression
#[derive(Clone, Copy, Debug)]
pub struct FreshRef<'a> {
    pub slot: u32,
    pub sub: &'a Expr,
}

/// Why an alias walk could not decide a target
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Why {
    /// Followed too many names or definitions (cyclic or deep alias chain)
    Depth,
    /// Encountered a prime inside an expression already under a prime (`(x')'`)
    NestedPrime,
}

/// What an assignment LHS or `getVar` lookup resolves to
#[derive(Debug)]
pub enum Target<'a, F> {
    /// A root state variable
    Variable(VarId),
    /// A variable an enclosing `ENABLED` primes apart, with the frames for its substitution
    Apart(FreshRef<'a>, F),
    /// A primed operator parameter whose actual argument is unavailable to this pass
    Argument,
    /// Not a variable (general expression, folded constant, etc.)
    NotAVariable,
    /// Could not resolve within depth limits or hit a nested prime
    Unresolved(Why),
}

/// One element produced by unfolding `UNCHANGED e`
#[derive(Debug)]
pub enum Part<'a, F> {
    /// A root state variable to assign or check
    Variable(VarId),
    /// A variable an enclosing `ENABLED` primes apart, with the frames for its substitution
    Apart(FreshRef<'a>, F),
    /// Any non-variable or non-unfolded expression, compared whole (`e' = e`)
    Whole(&'a Expr, F),
}

/// Element visit order for `UNCHANGED <<e_0, e_1, ..., e_{n-1}>>`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Order {
    /// `Tool.processUnchangedImplTuple`: `0, 1, ..., n-1`
    Next,
    /// `Tool.enabledUnchangedImpl`: `0, n-1, n-2, ..., 1` (applied recursively to nested tuples)
    Enabled,
}

/// What a local slot resolves to in a host's frames
pub enum Local<'a, F> {
    /// A lazy argument expression in its caller's frames
    Alias(&'a Expr, F),
    /// A `LET` definition in the frames whose innermost frame is its `LET` group
    Let(&'a LetDef, F),
    /// A global operator passed as an operator argument
    Global(OpId),
    /// An operator parameter whose actual argument is unavailable in this pass
    Argument,
    /// An evaluated value or non-unfoldable operator (such as a `LAMBDA`)
    Value,
}

/// Error returned by [`unchanged_parts`]
#[derive(Debug)]
pub enum UnchangedError<E> {
    /// Followed too many names or definitions (cyclic or deep alias chain)
    Depth,
    /// Engine-specific host failure (such as settling a startup-deferred definition)
    Host(E),
}

/// Engine-specific frame and startup-fold adapter for [`variable`], [`target`], and
/// [`unchanged_parts`]
pub trait Host<'a> {
    type Frames: Clone;
    type Error;

    /// Global operator table
    fn ops(&self) -> &'a Ops;

    /// Maximum unfolding steps allowed before returning [`Why::Depth`]
    fn max_depth(&self) -> u32;

    /// Empty global frames (no local bindings)
    fn global(&self) -> Self::Frames;

    /// Push a `LET` group's frame onto `frames`
    fn let_group(
        &mut self,
        frames: &Self::Frames,
        site: ExprId,
        group: &'a LetGroup,
    ) -> Self::Frames;

    /// Push an argument frame binding `args` (written in `caller`) onto `callee`
    fn arguments(
        &mut self,
        callee: &Self::Frames,
        site: ExprId,
        arities: &[u32],
        args: &'a [Expr],
        caller: &Self::Frames,
    ) -> Result<Self::Frames, Self::Error>;

    /// Look up `slot` in `frames`
    fn local(&self, frames: &Self::Frames, slot: LocalSlot) -> Local<'a, Self::Frames>;

    /// Whether global operator `op` was folded to a value at startup in TLC (`defns` holds a
    /// `Value` rather than an `OpDefNode`), so neither `getVar` nor `processUnchanged` unfolds it
    fn is_kept(&self, op: OpId) -> Result<bool, Self::Error>;

    /// Whether `fresh` is primed apart as its own witness slot in this walk
    fn is_apart(&self, fresh: &FreshVar) -> bool;
}

/// Resolves `expr` in `frames` to a single variable as TLC's
/// `SymbolNodeValueLookupProvider.getVar` does: crosses labels, `LET`, `SubstInNode`
/// (`Entry::Substituted`), and written-nullary non-`rec_fn` non-kept names
pub fn variable<'a, H: Host<'a>>(
    host: &mut H,
    expr: &'a Expr,
    frames: H::Frames,
) -> Result<Target<'a, H::Frames>, H::Error> {
    let depth = host.max_depth();
    variable_step(host, expr, frames, depth)
}

fn variable_step<'a, H: Host<'a>>(
    host: &mut H,
    mut expr: &'a Expr,
    mut frames: H::Frames,
    mut remaining: u32,
) -> Result<Target<'a, H::Frames>, H::Error> {
    loop {
        let Some(next) = remaining.checked_sub(1) else {
            return Ok(Target::Unresolved(Why::Depth));
        };
        remaining = next;
        match &expr.kind {
            ExprKind::Var(v) => return Ok(Target::Variable(*v)),
            ExprKind::Fresh(f) => {
                if host.is_apart(f) {
                    return Ok(Target::Apart(
                        FreshRef {
                            slot: f.slot,
                            sub: &f.sub,
                        },
                        frames,
                    ));
                }
                expr = &f.sub;
            }
            ExprKind::Label(x) => expr = x,
            ExprKind::Let(g, body) => {
                frames = host.let_group(&frames, expr.id(), g);
                expr = body;
            }
            ExprKind::Call(op, args) => {
                let reference = expr.reference().expect("Call carries Reference");
                let def = &host.ops()[*op];
                if !reference.is_written_nullary(args.len())
                    || def.params.len() != args.len()
                    || def.rec_fn
                    || host.is_kept(*op)?
                {
                    return Ok(Target::NotAVariable);
                }
                let global = host.global();
                frames = if args.is_empty() {
                    global
                } else {
                    host.arguments(&global, expr.id(), &def.params, args, &frames)?
                };
                expr = &def.body;
            }
            ExprKind::CallLocal(slot, args) => {
                let reference = expr.reference().expect("CallLocal carries Reference");
                if !reference.is_written_nullary(args.len()) {
                    return Ok(Target::NotAVariable);
                }
                match host.local(&frames, *slot) {
                    Local::Let(def, def_frames) if def.params.len() == args.len() => {
                        frames = if args.is_empty() {
                            def_frames
                        } else {
                            host.arguments(&def_frames, expr.id(), &def.params, args, &frames)?
                        };
                        expr = &def.body;
                    }
                    Local::Global(op) => {
                        let def = &host.ops()[op];
                        if def.params.len() != args.len() || def.rec_fn || host.is_kept(op)? {
                            return Ok(Target::NotAVariable);
                        }
                        let global = host.global();
                        frames = if args.is_empty() {
                            global
                        } else {
                            host.arguments(&global, expr.id(), &def.params, args, &frames)?
                        };
                        expr = &def.body;
                    }
                    Local::Alias(x, x_frames) if args.is_empty() => {
                        expr = x;
                        frames = x_frames;
                    }
                    Local::Argument => return Ok(Target::Argument),
                    Local::Let(..) | Local::Alias(..) | Local::Value => {
                        return Ok(Target::NotAVariable);
                    }
                }
            }
            ExprKind::Local(slot) => match host.local(&frames, *slot) {
                Local::Alias(x, x_frames) => {
                    expr = x;
                    frames = x_frames;
                }
                Local::Let(def, def_frames) if def.params.is_empty() => {
                    expr = &def.body;
                    frames = def_frames;
                }
                Local::Global(op) => {
                    let def = &host.ops()[op];
                    if !def.params.is_empty() || def.rec_fn || host.is_kept(op)? {
                        return Ok(Target::NotAVariable);
                    }
                    expr = &def.body;
                    frames = host.global();
                }
                Local::Argument => return Ok(Target::Argument),
                Local::Let(..) | Local::Value => return Ok(Target::NotAVariable),
            },
            _ => return Ok(Target::NotAVariable),
        }
    }
}

/// Resolves the LHS of `=`, `\in`, or `\subseteq` to an assignment target (`x` when `init`,
/// `x'` when `!init`)
pub fn target<'a, H: Host<'a>>(
    host: &mut H,
    mut expr: &'a Expr,
    init: bool,
    mut frames: H::Frames,
) -> Result<Target<'a, H::Frames>, H::Error> {
    let mut remaining = host.max_depth();
    let mut primed = false;
    loop {
        let Some(next) = remaining.checked_sub(1) else {
            return Ok(Target::Unresolved(Why::Depth));
        };
        remaining = next;
        match &expr.kind {
            ExprKind::Var(v) => {
                return if (init && !primed) || (!init && primed) {
                    Ok(Target::Variable(*v))
                } else {
                    Ok(Target::NotAVariable)
                };
            }
            ExprKind::Primed(v) => {
                if primed {
                    return Ok(Target::Unresolved(Why::NestedPrime));
                }
                return if !init {
                    Ok(Target::Variable(*v))
                } else {
                    Ok(Target::NotAVariable)
                };
            }
            ExprKind::Prime(x) => {
                if primed {
                    return Ok(Target::Unresolved(Why::NestedPrime));
                }
                primed = true;
                expr = x;
            }
            ExprKind::Fresh(f) => {
                if !init && primed && host.is_apart(f) {
                    return Ok(Target::Apart(
                        FreshRef {
                            slot: f.slot,
                            sub: &f.sub,
                        },
                        frames,
                    ));
                }
                expr = &f.sub;
            }
            ExprKind::Label(x) => expr = x,
            ExprKind::Let(g, body) => {
                frames = host.let_group(&frames, expr.id(), g);
                expr = body;
            }
            ExprKind::Call(op, args) => {
                let reference = expr.reference().expect("Call carries Reference");
                let def = &host.ops()[*op];
                if !reference.is_written_nullary(args.len())
                    || def.params.len() != args.len()
                    || def.rec_fn
                    || host.is_kept(*op)?
                {
                    return Ok(Target::NotAVariable);
                }
                let global = host.global();
                frames = if args.is_empty() {
                    global
                } else {
                    host.arguments(&global, expr.id(), &def.params, args, &frames)?
                };
                expr = &def.body;
            }
            ExprKind::CallLocal(slot, args) => {
                let reference = expr.reference().expect("CallLocal carries Reference");
                if !reference.is_written_nullary(args.len()) {
                    return Ok(Target::NotAVariable);
                }
                match host.local(&frames, *slot) {
                    Local::Let(def, def_frames) if def.params.len() == args.len() => {
                        frames = if args.is_empty() {
                            def_frames
                        } else {
                            host.arguments(&def_frames, expr.id(), &def.params, args, &frames)?
                        };
                        expr = &def.body;
                    }
                    Local::Global(op) => {
                        let def = &host.ops()[op];
                        if def.params.len() != args.len() || def.rec_fn || host.is_kept(op)? {
                            return Ok(Target::NotAVariable);
                        }
                        let global = host.global();
                        frames = if args.is_empty() {
                            global
                        } else {
                            host.arguments(&global, expr.id(), &def.params, args, &frames)?
                        };
                        expr = &def.body;
                    }
                    Local::Alias(x, x_frames) if args.is_empty() => {
                        expr = x;
                        frames = x_frames;
                    }
                    Local::Argument => {
                        return Ok(if primed {
                            Target::Argument
                        } else {
                            Target::NotAVariable
                        });
                    }
                    Local::Let(..) | Local::Alias(..) | Local::Value => {
                        return Ok(Target::NotAVariable);
                    }
                }
            }
            ExprKind::Local(slot) => match host.local(&frames, *slot) {
                Local::Alias(x, x_frames) => {
                    expr = x;
                    frames = x_frames;
                }
                Local::Let(def, def_frames) if def.params.is_empty() => {
                    expr = &def.body;
                    frames = def_frames;
                }
                Local::Global(op) => {
                    let def = &host.ops()[op];
                    if !def.params.is_empty() || def.rec_fn || host.is_kept(op)? {
                        return Ok(Target::NotAVariable);
                    }
                    expr = &def.body;
                    frames = host.global();
                }
                Local::Argument => {
                    return Ok(if primed {
                        Target::Argument
                    } else {
                        Target::NotAVariable
                    });
                }
                Local::Let(..) | Local::Value => return Ok(Target::NotAVariable),
            },
            _ => return Ok(Target::NotAVariable),
        }
    }
}

/// Unfolds `UNCHANGED expr` into its parts in `order`, matching TLC's `processUnchangedImpl`
/// (`Order::Next`) and `enabledUnchangedImpl` (`Order::Enabled`)
pub fn unchanged_parts<'a, H: Host<'a>>(
    host: &mut H,
    expr: &'a Expr,
    frames: H::Frames,
    order: Order,
    out: &mut Vec<Part<'a, H::Frames>>,
) -> Result<(), UnchangedError<H::Error>> {
    let depth = host.max_depth();
    unchanged_step(host, expr, frames, order, depth, out)
}

fn unchanged_step<'a, H: Host<'a>>(
    host: &mut H,
    expr: &'a Expr,
    frames: H::Frames,
    order: Order,
    remaining: u32,
    out: &mut Vec<Part<'a, H::Frames>>,
) -> Result<(), UnchangedError<H::Error>> {
    let Some(next) = remaining.checked_sub(1) else {
        return Err(UnchangedError::Depth);
    };
    // step 1: TLC calls `getVar` first, which crosses `SubstInNode`, `LET`, and labels to find
    // a single variable
    match variable_step(host, expr, frames.clone(), remaining).map_err(UnchangedError::Host)? {
        Target::Variable(v) => {
            out.push(Part::Variable(v));
            return Ok(());
        }
        Target::Apart(fresh, f_frames) => {
            out.push(Part::Apart(fresh, f_frames));
            return Ok(());
        }
        Target::Unresolved(Why::Depth) => return Err(UnchangedError::Depth),
        Target::Argument | Target::NotAVariable | Target::Unresolved(Why::NestedPrime) => {}
    }
    // step 2: otherwise unfold only tuples, non-apart substitutions, and `Entry::Direct`
    // written-nullary names; `Entry::Substituted`, `LET`, `Label`, applied calls, and arbitrary
    // expressions stay whole
    match &expr.kind {
        ExprKind::Tuple(xs) => {
            if xs.is_empty() {
                return Ok(());
            }
            match order {
                Order::Next => {
                    for y in xs {
                        unchanged_step(host, y, frames.clone(), order, next, out)?;
                    }
                }
                Order::Enabled => {
                    // TLC's `enabledUnchangedImpl` conses `xs[1..]` onto a LIFO stack before
                    // recursing on `xs[0]`, visiting `0, n-1, n-2, ..., 1` recursively
                    unchanged_step(host, &xs[0], frames.clone(), order, next, out)?;
                    for y in xs[1..].iter().rev() {
                        unchanged_step(host, y, frames.clone(), order, next, out)?;
                    }
                }
            }
            Ok(())
        }
        ExprKind::Fresh(f) if !host.is_apart(f) => {
            unchanged_step(host, &f.sub, frames, order, next, out)
        }
        ExprKind::Call(op, args) => {
            let reference = expr.reference().expect("Call carries Reference");
            let def = &host.ops()[*op];
            if reference.entry == Entry::Direct
                && reference.is_written_nullary(args.len())
                && def.params.len() == args.len()
                && !def.rec_fn
                && !host.is_kept(*op).map_err(UnchangedError::Host)?
            {
                let global = host.global();
                let inner = if args.is_empty() {
                    global
                } else {
                    host.arguments(&global, expr.id(), &def.params, args, &frames)
                        .map_err(UnchangedError::Host)?
                };
                return unchanged_step(host, &def.body, inner, order, next, out);
            }
            out.push(Part::Whole(expr, frames));
            Ok(())
        }
        ExprKind::CallLocal(slot, args) => {
            let reference = expr.reference().expect("CallLocal carries Reference");
            if reference.entry == Entry::Direct && reference.is_written_nullary(args.len()) {
                match host.local(&frames, *slot) {
                    Local::Let(def, def_frames) if def.params.len() == args.len() => {
                        let inner = if args.is_empty() {
                            def_frames
                        } else {
                            host.arguments(&def_frames, expr.id(), &def.params, args, &frames)
                                .map_err(UnchangedError::Host)?
                        };
                        return unchanged_step(host, &def.body, inner, order, next, out);
                    }
                    Local::Global(op) => {
                        let def = &host.ops()[op];
                        if def.params.len() == args.len()
                            && !def.rec_fn
                            && !host.is_kept(op).map_err(UnchangedError::Host)?
                        {
                            let global = host.global();
                            let inner = if args.is_empty() {
                                global
                            } else {
                                host.arguments(&global, expr.id(), &def.params, args, &frames)
                                    .map_err(UnchangedError::Host)?
                            };
                            return unchanged_step(host, &def.body, inner, order, next, out);
                        }
                    }
                    Local::Alias(x, x_frames) if args.is_empty() => {
                        return unchanged_step(host, x, x_frames, order, next, out);
                    }
                    Local::Let(..) | Local::Alias(..) | Local::Argument | Local::Value => {}
                }
            }
            out.push(Part::Whole(expr, frames));
            Ok(())
        }
        ExprKind::Local(slot) => {
            let reference = expr.reference().expect("Local carries Reference");
            if reference.entry == Entry::Direct {
                match host.local(&frames, *slot) {
                    Local::Alias(x, x_frames) => {
                        return unchanged_step(host, x, x_frames, order, next, out);
                    }
                    Local::Let(def, def_frames) if def.params.is_empty() => {
                        return unchanged_step(host, &def.body, def_frames, order, next, out);
                    }
                    Local::Global(op) => {
                        let def = &host.ops()[op];
                        if def.params.is_empty()
                            && !def.rec_fn
                            && !host.is_kept(op).map_err(UnchangedError::Host)?
                        {
                            let global = host.global();
                            return unchanged_step(host, &def.body, global, order, next, out);
                        }
                    }
                    Local::Let(..) | Local::Argument | Local::Value => {}
                }
            }
            out.push(Part::Whole(expr, frames));
            Ok(())
        }
        _ => {
            out.push(Part::Whole(expr, frames));
            Ok(())
        }
    }
}
