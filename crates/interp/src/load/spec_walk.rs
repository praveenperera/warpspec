//! Walking `SPECIFICATION` and `PROPERTY` definitions to extract `Init`, `Next`, fairness,
//! constant conjuncts, and property parts

use std::collections::HashMap;
use std::rc::Rc;
use std::sync::Arc;

use warpspec_sema::MAX_SPLIT_DEPTH;
use warpspec_sema::binding::{LookupSite, Meaning, Source};
use warpspec_sema::hir::{Expr, ExprId, ExprKind, OpDef, OpId};
use warpspec_sema::level::{self, Level, LevelSemantics};
use warpspec_sema::liveness::{self, Property, SpecBox};
use warpspec_sema::resolve::Occurrence;
use warpspec_syntax::lower::{self, Ast, Def, QualifiedName};

use super::program::{InitSource, SpecConstant};
use super::spec_scope::{
    SpecBound, SpecConjunct, SpecItem, SpecOperator, SpecPart, SpecParts, SpecScope, spec_formal,
    spec_let, spec_lookup,
};
use super::{L, Loader, cyclic, method_value, refused_reference, unsupported};
use crate::value::Value;

/// A conjunct of a PROPERTY that TLC checks as it searches, rather than in its liveness pass,
/// with the name TLC reports its violation by (`SpecProcessor.processConfigProps`): the
/// PROPERTY's, where the innermost conjunct holding it is written, or the innermost definition
/// it was unfolded from, whichever TLC met last
pub(super) enum Part<'a> {
    /// `[]P` for a state predicate P, which TLC checks on every state as an invariant: under
    /// P's name when P is a bare name, else under the name the `[]` was reached by
    Always(String, &'a Ast),
    /// A state predicate, which TLC checks on the initial states
    Init(String, &'a Ast),
    /// `[A]_v` of a `[][A]_v`, which TLC checks on every step it generates
    Action(String, &'a Ast),
    /// A temporal conjunct that only a liveness check decides
    Live(&'a Ast),
    /// A conjunct under a quantifier, an operator's application, a LET or another form the
    /// split does not see through, resolved at startup by `SpecProcessor.processConfigProps`
    Opaque {
        name: String,
        whole: bool,
        ast: &'a Ast,
    },
}

impl Loader<'_> {
    pub(super) fn init_source(&self, a: &Ast) -> Option<InitSource> {
        self.init_node(a, true)
    }

    /// The source of an initial predicate of the SPECIFICATION, a LET definition's body
    /// where `part` names one
    pub(super) fn part_source(&self, part: &SpecPart<'_>) -> Option<InitSource> {
        match part.ast {
            Ast::Ident(n) if let Some(bound) = spec_lookup(&part.scope, n) => match bound {
                SpecBound::Let(d, _) => self.init_node(&d.body, false),
                SpecBound::Param(..) | SpecBound::Operator(..) => None,
            },
            a => self.init_source(a),
        }
    }

    fn init_node(&self, a: &Ast, resolve: bool) -> Option<InitSource> {
        let text = match a {
            Ast::Num(n) => n.to_string(),
            _ => self.locate(a)?,
        };
        let target = match a {
            // a refused occurrence stopped loading where the INIT was compiled
            Ast::Ident(n) if resolve => &self.site_def(n).ok()??.1.body,
            _ => a,
        };
        let parts = match target {
            Ast::And(xs) | Ast::Or(xs) => xs.iter().map(|x| self.init_node(x, false)).collect(),
            Ast::Quant(_, _, body) => vec![self.init_node(body, false)],
            _ => Vec::new(),
        };
        Some(InitSource {
            text,
            parts,
            literal: matches!(a, Ast::Num(_) | Ast::Str(_)),
        })
    }

    /// The parts of the SPECIFICATION `spec`, as `SpecProcessor.processConfigSpec` splits it:
    /// through conjunctions, LETs, names, and operators applied to arguments, each part read in
    /// the scope of the LET definitions and parameters around it
    pub(super) fn spec_parts<'b>(&'b self, spec: &'b Def) -> L<SpecParts<'b>> {
        let mut parts = SpecParts::default();
        let whole = SpecPart {
            ast: &spec.body,
            scope: None,
            substituted: self.substitutes(spec),
            subst_stack: self.def_subst_stack_or(spec, &[]).to_vec(),
        };
        self.walk_spec(&whole, &mut parts, 0)?;
        Ok(parts)
    }

    /// Whether the body of `d` is wrapped in an INSTANCE's substitutions
    pub(super) fn substitutes(&self, d: &Def) -> bool {
        matches!(
            d.instance,
            lower::InstanceRole::SubstitutedCopy | lower::InstanceRole::LetPrivateSubstituted
        ) || self.substituted_copies.contains(&d.name)
    }

    fn walk_spec<'b>(
        &'b self,
        part: &SpecPart<'b>,
        parts: &mut SpecParts<'b>,
        depth: u32,
    ) -> L<()> {
        if depth > MAX_SPLIT_DEPTH {
            return Err(cyclic("SPECIFICATION"));
        }
        let SpecPart {
            ast: a,
            scope,
            substituted,
            subst_stack,
        } = part;
        let at = |ast: &'b Ast| SpecPart {
            ast,
            ..part.clone()
        };
        // the body of `d`, which `scope` binds the parameters of
        let into = |d: &'b Def, scope: SpecScope<'b>| SpecPart {
            ast: &d.body,
            scope,
            substituted: *substituted || self.substitutes(d),
            subst_stack: self.def_subst_stack_or(d, subst_stack).to_vec(),
        };
        match a {
            Ast::And(xs) => {
                for x in xs {
                    self.walk_spec(&at(x), parts, depth + 1)?;
                    if parts.invalid.is_some() {
                        break;
                    }
                }
                Ok(())
            }
            Ast::Temporal("[]", xs, _) if xs.len() == 1 => {
                // TLC reads SANY's level of the operand here, not its level in context
                match liveness::spec_box(&xs[0], |x| self.spec_level(x, &spec_formal(scope))) {
                    SpecBox::Next(step) => {
                        if parts.next.is_some() {
                            return Err(unsupported(
                                "a SPECIFICATION with two [][Next]_vars parts",
                            ));
                        }
                        parts.next = Some(at(step.action));
                        parts.items.push(SpecItem::BoxSub(at(step.subscript)));
                    }
                    // defer the error until preceding constant conjuncts have run
                    SpecBox::Invalid(inner) => {
                        parts.invalid = Some(
                            self.locate(inner)
                                .unwrap_or_else(|| "[]P in SPECIFICATION".into()),
                        );
                    }
                    SpecBox::Assumption => parts.fair.push(part.clone()),
                }
                Ok(())
            }
            // ENABLED makes a state predicate, which TLC conjoins into Init
            // (`SpecProcessor.processConfigSpec` falls through to `getLevelBound <= 1`)
            Ast::Temporal("ENABLED", _, _) => {
                parts.items.push(SpecItem::Conjunct(self.conjunct(part)));
                Ok(())
            }
            Ast::Temporal(op, _, _)
                if liveness::fairness(a).is_some() || matches!(*op, "<>" | "~>") =>
            {
                parts.fair.push(part.clone());
                Ok(())
            }
            Ast::Temporal(op, _, _) => Err(unsupported(format!(
                "the temporal operator {op} in SPECIFICATION"
            ))),
            // a part that holds no temporal formula is a constant or an initial predicate,
            // which `spec_conjunct` reads
            _ if self.spec_level(a, scope) != Level::Temporal => {
                parts.items.push(SpecItem::Conjunct(self.conjunct(part)));
                Ok(())
            }
            Ast::Let(defs, body) => {
                let inner = SpecPart {
                    ast: body,
                    scope: spec_let(scope, defs, subst_stack.clone()),
                    substituted: *substituted,
                    subst_stack: subst_stack.clone(),
                };
                self.walk_spec(&inner, parts, depth + 1)
            }
            Ast::Ident(n) => {
                let named = match spec_lookup(scope, n) {
                    Some(SpecBound::Param(f, arg, s)) => Some(SpecPart {
                        ast: arg,
                        scope: s.clone(),
                        substituted: *substituted,
                        subst_stack: f.subst_stack.clone(),
                    }),
                    Some(SpecBound::Let(d, s)) if d.params.is_empty() => Some(into(d, s.clone())),
                    Some(SpecBound::Let(..) | SpecBound::Operator(..)) => None,
                    None => self.spec_def(n)?.map(|d| into(d, None)),
                };
                match named {
                    Some(p) => self.walk_spec(&p, parts, depth + 1),
                    None => {
                        parts.fair.push(part.clone());
                        Ok(())
                    }
                }
            }
            Ast::Apply(n, args) => {
                match self.spec_operator(n, scope, args)? {
                    // TLC keeps a written application inside an INSTANCE's substitutions whole,
                    // while a threaded call represents a zero-written-arity name
                    Some(op)
                        if !*substituted
                            || warpspec_sema::resolve::is_threaded_call(op.params, args) =>
                    {
                        let body = op.body;
                        let substituted =
                            *substituted || op.def.is_some_and(|d| self.substitutes(d));
                        let inner_stack = op.def.map_or_else(
                            || subst_stack.clone(),
                            |d| self.def_subst_stack_or(d, subst_stack).to_vec(),
                        );
                        let scope = op.call(args, scope, subst_stack).ok_or_else(|| {
                            unsupported(format!(
                                "the SPECIFICATION's {n} applied to an operator the \
                                 loader cannot name"
                            ))
                        })?;
                        let inner = SpecPart {
                            ast: body,
                            scope,
                            substituted,
                            subst_stack: inner_stack,
                        };
                        self.walk_spec(&inner, parts, depth + 1)
                    }
                    _ => {
                        parts.fair.push(part.clone());
                        Ok(())
                    }
                }
            }
            _ => {
                parts.fair.push(part.clone());
                Ok(())
            }
        }
    }

    /// Refuses the operator `n` of an instance the loader did not expand: nothing is known of
    /// it, and it may hold the behavior
    fn expanded(&self, n: &str) -> L<()> {
        match QualifiedName::parse(n).path().next() {
            Some(inst) if self.skipped.contains(inst) => Err(unsupported(format!(
                "{n}, of the INSTANCE {inst}, which the interpreter does not expand"
            ))),
            _ => Ok(()),
        }
    }

    /// The operator `n`, read in `scope`, that TLC sees through where it is applied to `args`:
    /// a definition of the spec that is not RECURSIVE, or the definition or LAMBDA an operator
    /// parameter is bound to
    fn spec_operator<'b>(
        &'b self,
        n: &lower::Name,
        scope: &SpecScope<'b>,
        args: &[Ast],
    ) -> L<Option<SpecOperator<'b>>> {
        let (d, up) = match spec_lookup(scope, n) {
            Some(SpecBound::Let(d, s)) => (d, s.clone()),
            Some(SpecBound::Operator(_, Ast::Ident(m), s)) => {
                return self.spec_operator(m, s, args);
            }
            Some(SpecBound::Operator(_, Ast::Lambda(params, body), s)) => {
                let op = SpecOperator {
                    body,
                    def: None,
                    params,
                    up: s.clone(),
                };
                return Ok((params.len() == args.len()).then_some(op));
            }
            Some(SpecBound::Param(..) | SpecBound::Operator(..)) => return Ok(None),
            None => {
                self.expanded(n)?;
                match self.site_def(n).map_err(refused_reference)? {
                    Some((id, d)) if !self.java_def(id) => (d, None),
                    _ => return Ok(None),
                }
            }
        };
        let whole = d.in_recursive || d.params.len() != args.len();
        Ok((!whole).then(|| SpecOperator {
            body: &d.body,
            def: Some(d),
            params: &d.params,
            up,
        }))
    }

    /// The constant or initial predicate `part`, at the argument a parameter stands for, as
    /// TLC reads one (`LazyValue`)
    fn conjunct<'b>(&self, part: &SpecPart<'b>) -> SpecPart<'b> {
        let mut part = part.clone();
        while let Ast::Ident(n) = part.ast
            && let Some(SpecBound::Param(f, arg, s)) = spec_lookup(&part.scope, n)
        {
            part = SpecPart {
                ast: arg,
                scope: s.clone(),
                substituted: part.substituted,
                subst_stack: f.subst_stack.clone(),
            };
        }
        part
    }

    /// Checks whether TLC's `SpecProcessor.SubscriptCollector` enters a confirmed cycle walking
    /// the subscript `sub` of `[][Next]_sub`, where TLC unconditionally throws
    /// `StackOverflowError` (exit 255). Structural nesting (tuples, labels, LET wrappers) does
    /// not count toward the call depth bound; higher-order operator arguments are included in
    /// the active call key so finite higher-order reductions like `F(Wrap, x) -> F(Id, x)`
    /// terminate, and reaching the call depth or step limit without confirming a cycle returns a
    /// refusal rather than a false exit 255.
    pub(super) fn subscript_cycles(&self, sub: &Ast) -> L<bool> {
        const MAX_SUBSCRIPT_STEPS: u32 = 4096;

        #[derive(Clone, Copy, PartialEq, Eq)]
        enum SubTarget {
            Op(OpId),
            Let(*const Def),
        }
        #[derive(Clone, PartialEq, Eq)]
        struct SubActive {
            target: SubTarget,
            /// Resolved operator targets for higher-order parameters in scope (both the callee's
            /// own `op_arity[i] > 0` arguments and any enclosing operator parameters for a `LET`)
            op_args: Vec<Option<SubTarget>>,
        }
        enum SubFrame<'b> {
            Param {
                name: &'b str,
                arg: &'b Ast,
                arg_scope: SubScope<'b>,
                caller_active: Rc<[SubActive]>,
                /// `Some(target)` when this parameter has operator arity `> 0`
                op_target: Option<Option<SubTarget>>,
                up: SubScope<'b>,
            },
            Let(&'b [Arc<Def>], SubScope<'b>),
        }
        type SubScope<'b> = Option<Rc<SubFrame<'b>>>;

        enum Found<'a, 'b> {
            Param(&'b Ast, &'a SubScope<'b>, &'a Rc<[SubActive]>),
            Let(&'b Arc<Def>, SubScope<'b>),
        }

        fn lookup<'a, 'b>(mut s: &'a SubScope<'b>, name: &str) -> Option<Found<'a, 'b>> {
            while let Some(node) = s {
                match &**node {
                    SubFrame::Param {
                        name: p,
                        arg,
                        arg_scope,
                        caller_active,
                        up,
                        ..
                    } => {
                        if *p == name {
                            return Some(Found::Param(arg, arg_scope, caller_active));
                        }
                        s = up;
                    }
                    SubFrame::Let(defs, up) => {
                        if let Some(d) = defs.iter().rev().find(|d| d.name == name) {
                            return Some(Found::Let(d, Some(node.clone())));
                        }
                        s = up;
                    }
                }
            }
            None
        }

        /// Collects all enclosing higher-order operator parameter bindings from `scope`
        fn scope_op_args(mut scope: &SubScope<'_>, out: &mut Vec<Option<SubTarget>>) {
            while let Some(node) = scope {
                match &**node {
                    SubFrame::Param { op_target, up, .. } => {
                        if let Some(t) = op_target {
                            out.push(*t);
                        }
                        scope = up;
                    }
                    SubFrame::Let(_, up) => scope = up,
                }
            }
        }

        fn extend_active(active: &[SubActive], item: SubActive) -> Rc<[SubActive]> {
            let mut next = Vec::with_capacity(active.len() + 1);
            next.extend_from_slice(active);
            next.push(item);
            Rc::from(next)
        }

        /// Resolves an operator name `n` in `scope`, chasing operator-parameter bindings
        fn resolve_op<'b>(
            loader: &'b Loader<'_>,
            mut name: &'b lower::Name,
            mut scope: SubScope<'b>,
            steps: &mut u32,
        ) -> L<Option<(&'b Arc<Def>, SubScope<'b>, SubTarget)>> {
            loop {
                *steps += 1;
                if *steps > MAX_SUBSCRIPT_STEPS {
                    return Err(cyclic("SPECIFICATION"));
                }
                match lookup(&scope, name) {
                    Some(Found::Let(d, s)) => {
                        return Ok(Some((d, s, SubTarget::Let(Arc::as_ptr(d)))));
                    }
                    Some(Found::Param(arg, arg_scope, _)) => match arg {
                        Ast::Ident(next_name) => {
                            name = next_name;
                            scope = arg_scope.clone();
                        }
                        _ => {
                            return Err(unsupported(
                                "a higher-order operator argument in the SPECIFICATION subscript",
                            ));
                        }
                    },
                    None => {
                        return Ok(loader
                            .site_def(name)
                            .map_err(refused_reference)?
                            .map(|(id, d)| (d, None, SubTarget::Op(id))));
                    }
                }
            }
        }

        /// Resolves a higher-order operator argument expression in `scope`
        fn resolve_op_arg<'b>(
            loader: &'b Loader<'_>,
            arg: &'b Ast,
            scope: &SubScope<'b>,
            steps: &mut u32,
        ) -> L<Option<SubTarget>> {
            match arg {
                Ast::Ident(name) => Ok(
                    resolve_op(loader, name, scope.clone(), steps)?.map(|(_, _, target)| target)
                ),
                _ => Err(unsupported(
                    "a higher-order operator argument in the SPECIFICATION subscript",
                )),
            }
        }

        fn walk<'b>(
            loader: &'b Loader<'_>,
            a: &'b Ast,
            scope: &SubScope<'b>,
            active: &Rc<[SubActive]>,
            call_depth: u32,
            steps: &mut u32,
        ) -> L<bool> {
            *steps += 1;
            if call_depth > MAX_SPLIT_DEPTH || *steps > MAX_SUBSCRIPT_STEPS {
                return Err(cyclic("SPECIFICATION"));
            }
            match a {
                Ast::Tuple(xs) => {
                    for x in xs {
                        if walk(loader, x, scope, active, call_depth, steps)? {
                            return Ok(true);
                        }
                    }
                    Ok(false)
                }
                Ast::Label(body) => walk(loader, body, scope, active, call_depth, steps),
                Ast::Let(defs, body) => {
                    let inner = Some(Rc::new(SubFrame::Let(defs, scope.clone())));
                    walk(loader, body, &inner, active, call_depth, steps)
                }
                Ast::Ident(n) => {
                    if let Some(bound) = lookup(scope, n) {
                        return match bound {
                            Found::Param(arg, s, caller_active) => {
                                walk(loader, arg, s, caller_active, call_depth, steps)
                            }
                            Found::Let(d, s) if d.params.is_empty() => {
                                let mut op_args = Vec::new();
                                scope_op_args(&s, &mut op_args);
                                let key = SubActive {
                                    target: SubTarget::Let(Arc::as_ptr(d)),
                                    op_args,
                                };
                                if active.contains(&key) {
                                    return Ok(true);
                                }
                                let next_active = extend_active(active, key);
                                walk(loader, &d.body, &s, &next_active, call_depth + 1, steps)
                            }
                            Found::Let(..) => Ok(false),
                        };
                    }
                    let Some((id, d)) = loader.site_def(n).map_err(refused_reference)? else {
                        return Ok(false);
                    };
                    if !d.params.is_empty() {
                        return Ok(false);
                    }
                    let key = SubActive {
                        target: SubTarget::Op(id),
                        op_args: Vec::new(),
                    };
                    if active.contains(&key) {
                        return Ok(true);
                    }
                    let next_active = extend_active(active, key);
                    walk(loader, &d.body, &None, &next_active, call_depth + 1, steps)
                }
                Ast::Apply(n, args) => {
                    let Some((d, s, target)) = resolve_op(loader, n, scope.clone(), steps)? else {
                        return Ok(false);
                    };
                    if d.params.len() != args.len() {
                        return Ok(false);
                    }
                    let mut op_args = Vec::new();
                    if matches!(target, SubTarget::Let(_)) {
                        scope_op_args(&s, &mut op_args);
                    }
                    let mut bound_op_targets: Vec<Option<Option<SubTarget>>> =
                        Vec::with_capacity(args.len());
                    for (arg, arity) in args
                        .iter()
                        .zip(d.op_arity.iter().copied().chain(std::iter::repeat(0usize)))
                    {
                        if arity > 0 {
                            let resolved = resolve_op_arg(loader, arg, scope, steps)?;
                            op_args.push(resolved);
                            bound_op_targets.push(Some(resolved));
                        } else {
                            bound_op_targets.push(None);
                        }
                    }
                    let key = SubActive { target, op_args };
                    if active.contains(&key) {
                        return Ok(true);
                    }
                    let next_active = extend_active(active, key);
                    let inner = d.params.iter().zip(args).zip(bound_op_targets).fold(
                        s,
                        |up, ((p, arg), op_target)| {
                            Some(Rc::new(SubFrame::Param {
                                name: p.as_str(),
                                arg,
                                arg_scope: scope.clone(),
                                caller_active: active.clone(),
                                op_target,
                                up,
                            }))
                        },
                    );
                    walk(loader, &d.body, &inner, &next_active, call_depth + 1, steps)
                }
                _ => Ok(false),
            }
        }
        let empty: Rc<[SubActive]> = Rc::from([]);
        let mut steps = 0u32;
        walk(self, sub, &None, &empty, 0, &mut steps)
    }

    /// The conjunct `a` of a SPECIFICATION as `SpecProcessor.processConfigSpec` reads it: it
    /// sees through LET and the application of a defined operator to the parts of a
    /// conjunction, drops `TRUE` and a cfg value TRUE, checks `FALSE` and a constant
    /// definition at startup, and makes any other part of state level an initial predicate;
    /// another constant TLC words its own way, and a part above state level is liveness or an
    /// error, so both are refused
    pub(super) fn spec_conjunct<'b>(
        &'b self,
        part: &SpecPart<'b>,
        ops: &[OpDef],
    ) -> L<SpecConjunct> {
        let mut out = SpecConjunct::default();
        self.spec_unfold(part, ops, &mut out, 0)?;
        Ok(out)
    }

    fn spec_unfold<'b>(
        &'b self,
        part: &SpecPart<'b>,
        ops: &[OpDef],
        out: &mut SpecConjunct,
        depth: u32,
    ) -> L<()> {
        if depth > MAX_SPLIT_DEPTH {
            return Err(cyclic("SPECIFICATION"));
        }
        let SpecPart {
            ast: a,
            scope,
            substituted,
            subst_stack,
        } = part;
        let at = |ast: &'b Ast, scope: &SpecScope<'b>| SpecPart {
            ast,
            scope: scope.clone(),
            substituted: *substituted,
            subst_stack: subst_stack.clone(),
        };
        let leaf = |out: &mut SpecConjunct| -> L<()> {
            if self.spec_level(a, scope) > Level::State {
                return Err(unsupported(
                    "a conjunct of the SPECIFICATION above state level that is not [][Next]_vars \
                     or fairness",
                ));
            }
            out.state = true;
            out.source = self.init_source(a);
            Ok(())
        };
        if let Ast::Ident(n) = a
            && spec_lookup(scope, n).is_none()
        {
            self.expanded(n)?;
        }
        match a {
            Ast::Bool(true) => Ok(()),
            Ast::Bool(false) => {
                out.checks.push(SpecConstant::False("FALSE".into()));
                Ok(())
            }
            Ast::And(xs) => xs
                .iter()
                .try_for_each(|x| self.spec_unfold(&at(x, scope), ops, out, depth + 1)),
            Ast::Let(defs, body) => {
                let inner = at(body, &spec_let(scope, defs, subst_stack.clone()));
                self.spec_unfold(&inner, ops, out, depth + 1)
            }
            Ast::Ident(n) => match spec_lookup(scope, n) {
                Some(SpecBound::Param(f, arg, s)) => {
                    let inner = SpecPart {
                        subst_stack: f.subst_stack.clone(),
                        ..at(arg, s)
                    };
                    self.spec_unfold(&inner, ops, out, depth + 1)
                }
                // TLC makes a definition of state level an initial predicate and sees
                // through any other, except one whose body is a literal TLC gave a value
                // at startup, which its lookup of the name returns in place of the
                // definition
                Some(SpecBound::Let(d, s)) if d.params.is_empty() => {
                    if let Some(v) = self.startup_literal(&d.body) {
                        out.checks
                            .push(SpecConstant::Equals(n.to_string(), v.to_string()));
                        Ok(())
                    } else if self.spec_level(&d.body, s) == Level::State {
                        out.state = true;
                        Ok(())
                    } else {
                        let inner = SpecPart {
                            substituted: *substituted || self.substitutes(d),
                            subst_stack: self.def_subst_stack_or(d, subst_stack).to_vec(),
                            ..at(&d.body, s)
                        };
                        self.spec_unfold(&inner, ops, out, depth + 1)
                    }
                }
                Some(SpecBound::Let(..) | SpecBound::Operator(..)) => Err(unsupported(format!(
                    "the operator {n} named without arguments in the SPECIFICATION"
                ))),
                None => self.spec_name(a, n, ops, out),
            },
            Ast::Apply(n, args) => {
                // TLC leaves a RECURSIVE operator, an operator of the standard modules and any
                // written application inside an INSTANCE's substitutions whole, while a threaded
                // call represents a zero-written-arity name
                let op = match self.spec_operator(n, scope, args)? {
                    Some(op)
                        if !*substituted
                            || warpspec_sema::resolve::is_threaded_call(op.params, args) =>
                    {
                        op
                    }
                    _ => return leaf(out),
                };
                let (body, def) = (op.body, op.def);
                let inner_stack = def.map_or_else(
                    || subst_stack.clone(),
                    |d| self.def_subst_stack_or(d, subst_stack).to_vec(),
                );
                let Some(inner) = op.call(args, scope, subst_stack) else {
                    return leaf(out);
                };
                let inner = SpecPart {
                    ast: body,
                    scope: inner,
                    substituted: *substituted || def.is_some_and(|d| self.substitutes(d)),
                    subst_stack: inner_stack,
                };
                self.spec_unfold(&inner, ops, out, depth + 1)
            }
            _ => leaf(out),
        }
    }

    /// A name `n` outside any LET or parameter in a conjunct of the SPECIFICATION: a constant
    /// TLC checks at startup, or a state predicate
    fn spec_name(
        &self,
        ident: &Ast,
        n: &lower::Name,
        ops: &[OpDef],
        out: &mut SpecConjunct,
    ) -> L<()> {
        let refuse = || {
            Err(unsupported(format!(
                "the SPECIFICATION's conjunct {n}, a constant TLC does not read as TRUE or FALSE"
            )))
        };
        let held = |out: &mut SpecConjunct, v: &Value| {
            match v {
                Value::Bool(true) => {}
                Value::Bool(false) => out.checks.push(SpecConstant::False(n.to_string())),
                v => out
                    .checks
                    .push(SpecConstant::Equals(n.to_string(), v.to_string())),
            }
            Ok(())
        };
        // TLC's lookup of the conjunct: what a cfg binding or Java method put in its place,
        // else the declaration as written or one of TLC's predefined names
        let replaced = match self.references.occurrence(n).map_err(refused_reference)? {
            Occurrence::Bound(b) => match b.meaning {
                Meaning::Value(c) => return held(out, &self.const_table[c.index()]),
                Meaning::Native(java) => {
                    out.checks
                        .push(SpecConstant::Equals(n.to_string(), method_value(java)));
                    return Ok(());
                }
                Meaning::Table(t) => {
                    out.checks
                        .push(SpecConstant::Equals(n.to_string(), self.table_shown(t)?));
                    return Ok(());
                }
                Meaning::Written(_) => b.rebound,
                Meaning::Own(_) | Meaning::Variable(_) | Meaning::Absent => false,
            },
            Occurrence::Variable(_) | Occurrence::Undefined | Occurrence::Global => {
                let r = self.plan.lookup(LookupSite::Occurrence {
                    module: self.plan.root_module(),
                    name: n,
                });
                match (r.source, r.meaning) {
                    (Source::Builtin, Meaning::Value(c)) => {
                        return held(out, &self.const_table[c.index()]);
                    }
                    (Source::Builtin, Meaning::Native(java)) => {
                        out.checks
                            .push(SpecConstant::Equals(n.to_string(), method_value(java)));
                        return Ok(());
                    }
                    // TLC's lookup finds the variable's declaration, which it shows by where
                    // it is written
                    (_, Meaning::Variable(_)) => {
                        let at = self.variable_location(n).ok_or_else(|| {
                            unsupported(format!(
                                "the SPECIFICATION's conjunct {n}, a variable whose declaration the loader cannot place"
                            ))
                        })?;
                        out.checks
                            .push(SpecConstant::Declaration(n.to_string(), at));
                        return Ok(());
                    }
                    _ => false,
                }
            }
        };
        match self.site_def(n).map_err(refused_reference)? {
            Some(_) if self.spec_level(ident, &None) > Level::State => Err(unsupported(format!(
                "the SPECIFICATION's conjunct {n}, which is above state level"
            ))),
            Some((id, d))
                if d.params.is_empty()
                    && ops[id.index()].constant
                    && !self.above_constant(ident) =>
            {
                if !replaced && ops[id.index()].startup.keeps_value() {
                    out.checks.push(SpecConstant::Def(n.to_string(), id));
                    Ok(())
                } else if !replaced && let Some(v) = self.startup_literal(&d.body) {
                    out.checks
                        .push(SpecConstant::Equals(n.to_string(), v.to_string()));
                    Ok(())
                } else {
                    refuse()
                }
            }
            _ => {
                out.state = true;
                Ok(())
            }
        }
    }

    /// Where the state variable `n` is declared, as SANY's `toString` of its declaration
    /// gives it, looked for in the root module first and then in the modules loaded before
    /// it, latest first, so the answer never depends on a map's iteration order
    fn variable_location(&self, n: &str) -> Option<String> {
        let loaded = self.modules.iter().rev();
        loaded
            .filter_map(|m| self.parsed.get(&m.name))
            .find_map(|m| {
                m.units.iter().find_map(|u| match u {
                    warpspec_syntax::ast::Unit::Variables { names, .. } => names
                        .iter()
                        .find(|i| &*i.name == n)
                        .map(|i| format!("{} of module {}", i.range, m.name.name)),
                    _ => None,
                })
            })
    }

    /// The value TLC's startup (`SpecProcessor.processConstants`) gives `a` itself, which
    /// its lookup of a definition whose body is `a` returns: a numeral's or a string's. A
    /// numeral past TLC's integers stops TLC at startup, as the loader does anywhere
    fn startup_literal(&self, a: &Ast) -> Option<Value> {
        use warpspec_sema::overrides::StartupLiteral;
        Some(match StartupLiteral::of(a)? {
            StartupLiteral::Number(n) => Value::Int(n),
            StartupLiteral::Text(s) => Value::Str(self.interner.atom(s)),
        })
    }

    fn spec_def(&self, n: &lower::Name) -> L<Option<&Arc<Def>>> {
        Ok(self
            .site_def(n)
            .map_err(refused_reference)?
            .map(|(_, d)| d)
            .filter(|d| d.params.is_empty()))
    }

    /// The conjuncts of `a`, through definitions without parameters, as TLC checks them: `[]P`
    /// and state predicates P, free of temporal operators and primes, `[][A]_v`, [`Part::Live`]
    /// for each other temporal conjunct, which only a liveness check decides, and
    /// [`Part::Opaque`] for a form the split does not see through; `whole` when no conjunction
    /// holds `a`, and `name` the name TLC reached `a` under ([`Part`])
    pub(super) fn safety_parts<'b>(
        &'b self,
        name: &str,
        a: &'b Ast,
        whole: bool,
        out: &mut Vec<Part<'b>>,
        depth: u32,
    ) -> L<()> {
        if depth > MAX_SPLIT_DEPTH {
            return Err(cyclic("PROPERTY"));
        }
        match a {
            // TLC names each conjunct by where it is written (SpecProcessor.processConfigProps)
            Ast::And(xs) => {
                for x in xs {
                    let by = self.locate(x).ok_or_else(|| {
                        unsupported(
                            "a PROPERTY conjunct with no source location, which TLC names a \
                             violation of it by",
                        )
                    })?;
                    self.safety_parts(&by, x, false, out, depth + 1)?;
                }
            }
            // nullary recursion has no changing arguments to terminate a split cycle
            Ast::Ident(n)
                if !self.substituted_copies.contains(n.as_str())
                    && let Some((_, d)) = self.site_def(n).map_err(refused_reference)?
                    && d.in_recursive
                    && d.params.is_empty() =>
            {
                self.safety_parts(n, &d.body, whole, out, depth + 1)?;
            }
            // the scoped split must consult startup values before opening a definition
            Ast::Ident(_) | Ast::Apply(..) | Ast::Let(..) | Ast::Quant(true, ..) | Ast::Bool(_) => {
                out.push(Part::Opaque {
                    name: name.to_string(),
                    whole,
                    ast: a,
                })
            }
            _ => {
                let opaque = || Part::Opaque {
                    name: name.to_string(),
                    whole,
                    ast: a,
                };
                let part = liveness::property(a, |x| {
                    level::module_level(self, x, LevelSemantics::TlcBound)
                });
                out.push(match part {
                    Property::Invariant(p) => {
                        Part::Always(liveness::always_name(name, p).to_string(), p)
                    }
                    Property::Step(step) => Part::Action(name.to_string(), step.expr),
                    Property::Initial(Ast::Label(inner)) => Part::Init(name.to_string(), inner),
                    Property::Initial(p) => Part::Init(name.to_string(), p),
                    Property::Temporal(Ast::Label(inner)) => Part::Live(inner),
                    Property::Temporal(p @ Ast::Temporal(..)) => Part::Live(p),
                    // calls, LETs and bounded universals still need their scoped expansion
                    Property::Temporal(_) | Property::BareAction => opaque(),
                });
            }
        }
        Ok(())
    }

    /// Records source locations of heap-allocated `And` conjuncts and `\A` bodies, plus the
    /// source names of `CallLocal` / `Local` sites (formal operator parameter names), so
    /// runtime `processConfigProps` reports TLC's exact names on violation
    pub(super) fn record_prop_meta(
        &self,
        a: &Ast,
        e: &Expr,
        locs: &mut HashMap<ExprId, String>,
        call_names: &mut HashMap<ExprId, String>,
    ) {
        match (a, &e.kind) {
            (Ast::And(xs), ExprKind::And(exs)) => {
                for (x, ex) in xs.iter().zip(exs) {
                    if let Some(loc) = self.locate(x) {
                        locs.insert(ex.id(), loc);
                    }
                    self.record_prop_meta(x, ex, locs, call_names);
                }
            }
            (Ast::Quant(true, _, body), ExprKind::Quant(true, _, e_body)) => {
                if let Some(loc) = self.locate(body) {
                    locs.insert(e_body.id(), loc);
                }
                self.record_prop_meta(body, e_body, locs, call_names);
            }
            (Ast::Let(defs, body), ExprKind::Let(e_let, e_body)) => {
                for (d, ed) in defs.iter().zip(&e_let.defs) {
                    self.record_prop_meta(&d.body, &ed.body, locs, call_names);
                }
                self.record_prop_meta(body, e_body, locs, call_names);
            }
            (Ast::Label(inner), ExprKind::Label(e_inner)) => {
                self.record_prop_meta(inner, e_inner, locs, call_names);
            }
            (Ast::Apply(n, args), ExprKind::CallLocal(_, e_args)) => {
                call_names.insert(e.id(), n.to_string());
                for (arg, e_arg) in args.iter().zip(e_args) {
                    self.record_prop_meta(arg, e_arg, locs, call_names);
                }
            }
            (Ast::Ident(n), _) => {
                call_names.insert(e.id(), n.to_string());
            }
            (Ast::Apply(_, args), ExprKind::Call(_, e_args)) => {
                for (arg, e_arg) in args.iter().zip(e_args) {
                    self.record_prop_meta(arg, e_arg, locs, call_names);
                }
            }
            (Ast::Lambda(_, body), ExprKind::Lambda(lam)) => {
                self.record_prop_meta(body, &lam.body, locs, call_names);
            }
            (Ast::Temporal(_, xs, _), ExprKind::Temporal(_, exs)) => {
                for (x, ex) in xs.iter().zip(exs) {
                    self.record_prop_meta(x, ex, locs, call_names);
                }
            }
            _ => {}
        }
    }
}
