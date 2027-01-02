//! Operators TLC computes in Java: their native operations, parameter lists and arity errors

use super::references::Occurrence;
use super::{Resolver, mk, unsupported};
use crate::hir::{BuiltinId, Expr, ExprKind, JavaNative, LocalSlot, Reference};
use crate::overrides::{
    ConfigBinding, JavaOverride as Id, OverrideResolution, resolve_declaration,
};
use std::collections::HashSet;
use std::sync::Arc;
use warpspec_syntax::lower::Ast;

/// Whether `e` is `DOMAIN IOEnv`, the names of the whole environment
pub(super) fn is_env_domain(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Builtin(BuiltinId::Domain, d)
        if matches!(d.as_slice(), [x] if matches!(&x.kind,
            ExprKind::Builtin(BuiltinId::Java(JavaNative::IoEnv), a) if a.is_empty())))
}

/// The CommunityModules operators taking an operator argument that TLC overrides in Java
/// (`@TLAPlusOperator`), by module of origin and name, with the arity of each parameter. TLC
/// runs the method wherever the module's definition is reached, through an INSTANCE or a cfg
/// `x <- y` too, and whatever the module's text, so such a definition is evaluated as the
/// method rather than as written. `MapThenFoldSet` has no method and is evaluated as written,
/// lazily, as are the folds TLC defines through it without one
fn java_override(id: Id) -> Option<(BuiltinId, &'static [u32])> {
    use BuiltinId as B;
    Some(match id {
        Id::FoldSet => (B::FoldSet, &[2, 0, 0]),
        Id::Quantify => (B::Quantify, &[0, 1]),
        Id::FoldFunction => (B::FoldFunction, &[2, 0, 0]),
        Id::FoldSeq => (B::FoldSeq, &[2, 0, 0]),
        Id::FoldFunctionOnSet => (B::FoldFunctionOnSet, &[2, 0, 0, 0]),
        Id::FoldLeft => (B::FoldLeft, &[2, 0, 0]),
        Id::FoldRight => (B::FoldRight, &[2, 0, 0]),
        Id::FoldLeftDomain => (B::FoldLeftDomain, &[2, 0, 0]),
        Id::FoldRightDomain => (B::FoldRightDomain, &[2, 0, 0]),
        Id::SelectInSeq => (B::SelectInSeq, &[0, 1]),
        Id::SelectInSubSeq => (B::SelectInSubSeq, &[0, 0, 0, 1]),
        Id::SelectLastInSeq => (B::SelectLastInSeq, &[0, 1]),
        Id::SelectLastInSubSeq => (B::SelectLastInSubSeq, &[0, 0, 0, 1]),
        Id::RemoveFirstMatch => (B::RemoveFirstMatch, &[0, 1]),
        Id::FoldBag => (B::FoldBag, &[2, 0, 0]),
        Id::DotDiGraph => (B::DotDiGraph, &[0, 1, 1]),
        _ => return None,
    })
}

/// Whether some operator taking an operator argument that TLC overrides in Java has this
/// unqualified name
pub fn is_java_override_name(name: &str) -> bool {
    Id::ALL
        .iter()
        .any(|&id| id.operator().name == name && java_override(id).is_some())
}

/// The body of a definition TLC overrides with the Java method `bi`: the method applied to
/// the definition's `n` parameters, which a call binds as it binds any definition's
fn java_body(bi: BuiltinId, n: usize) -> Expr {
    mk(ExprKind::Builtin(
        bi,
        (0..n as u32)
            .map(|idx| {
                Expr::with_reference(
                    ExprKind::Local(LocalSlot { depth: 0, idx }),
                    Reference::direct(),
                )
            })
            .collect(),
    ))
}

/// The resolved body (or refusal) for a definition whose origin `(om, on)` TLC overrides in
/// Java, shared by module-level definitions and `LET`-expanded `INSTANCE` definitions. When
/// `inline_nullary` is true, 0-arity `TLCExt!Trace` and `TLCExt!CounterExample` resolve to
/// their builtin node so module-level references stay volatile; inside `LET`,
/// `Entry::LetNative` inlines them at each reference site so unused bindings do not trigger
/// trace collection
pub fn java_def_body(
    library: &HashSet<String>,
    om: &str,
    on: &str,
    params: &[u32],
    inline_nullary: bool,
) -> Option<Expr> {
    if !library.contains(om) {
        return None;
    }
    let id = Id::lookup(om, on)?;
    match resolve_declaration(om, on, params.len(), ConfigBinding::None) {
        OverrideResolution::SourceDefinition if !matches!(id, Id::Host | Id::Clock) => {
            return None;
        }
        OverrideResolution::Refused(_) => {
            return Some(unsupported(format!(
                "{om}!{on}, which TLC computes in Java"
            )));
        }
        _ => {}
    }
    match java_override(id) {
        _ if inline_nullary
            && matches!(
                JavaNative::of(om, on),
                Some((
                    JavaNative::Trace | JavaNative::CounterExample | JavaNative::Counts,
                    0
                ))
            )
            && params.is_empty() =>
        {
            let (op, _) = JavaNative::of(om, on).expect("matched Some");
            Some(java_body(BuiltinId::Java(op), 0))
        }
        _ if let Some((op, n)) = JavaNative::of(om, on) => {
            if n == params.len() && n > 0 && id.takes_values() && params.iter().all(|&k| k == 0) {
                Some(java_body(BuiltinId::Java(op), n))
            } else if n == params.len() {
                Some(unsupported(format!(
                    "{om}!{on} passed as an operator, which the interpreter computes only where it is applied"
                )))
            } else {
                Some(unsupported(format!(
                    "{om}!{on}, which TLC computes in Java, defined with other parameters"
                )))
            }
        }
        _ if matches!(
            id,
            Id::SimplePath
                | Id::IsStronglyConnected
                | Id::UndirectedSimplePath
                | Id::UndirectedAreConnectedIn
                | Id::Host
                | Id::Clock
        ) =>
        {
            Some(unsupported(format!(
                "{om}!{on}, which TLC computes in Java"
            )))
        }
        Some((bi, arities)) if arities == params => Some(java_body(bi, arities.len())),
        // TLC calls the method with the arguments a definition of another signature passes,
        // which no engine models
        Some(_) => Some(unsupported(format!(
            "{om}!{on}, which TLC computes in Java, defined with other parameters"
        ))),
        None => None,
    }
}

impl<'a> Resolver<'a> {
    pub(super) fn apply_native(&mut self, bi: BuiltinId, arities: &[u32], args: &[Ast]) -> Expr {
        if bi == BuiltinId::Java(JavaNative::TlcCache) && args.len() == 2 {
            let prev = self.hit_replace.replace(false);
            let e0 = self.arg(&args[0], arities[0]);
            let e0_replaced = self.hit_replace.get();
            self.hit_replace.set(prev || e0_replaced);
            if e0_replaced {
                return unsupported(
                    "TLCExt!TLCCache over an expression referencing a cfg-replaced operator, whose pre-replacement SANY level differs",
                );
            }
            let e1 = self.arg(&args[1], arities[1]);
            return mk(ExprKind::Builtin(bi, vec![e0, e1]));
        }
        let args = args
            .iter()
            .zip(arities)
            .map(|(a, &k)| self.arg(a, k))
            .collect();
        mk(ExprKind::Builtin(bi, args))
    }

    /// Where a cfg binding put a Java method that takes another number of arguments than
    /// `args`, the application TLC makes: the arguments evaluated in order as values, then
    /// the method handle's refusal
    pub(super) fn java_mismatch(
        &mut self,
        name: &str,
        found: Occurrence,
        args: &[Ast],
    ) -> Option<Expr> {
        let Occurrence::Bound(b) = found else {
            return None;
        };
        let java = b.java()?;
        let arity = java.operator().arity;
        if arity == args.len() {
            return None;
        }
        let Some(message) = java.arity_error(args.len()) else {
            return Some(unsupported(format!(
                "{name}, replaced by a Java method of {arity} arguments, applied to {}",
                args.len()
            )));
        };
        Some(self.fails_after(args, Arc::from(message.as_str())))
    }

    /// The arguments `args` evaluated in order as values, then the error `message`, as TLC
    /// applies a method or table value to the wrong number of arguments
    pub(super) fn fails_after(&mut self, args: &[Ast], message: Arc<str>) -> Expr {
        let error = || mk(ExprKind::EvalError(message.clone()));
        if args.is_empty() {
            return error();
        }
        // every engine evaluates both sides of an equality before comparing, so the
        // arguments run, prints included, before the error whatever the comparison gives
        let values = args.iter().map(|a| self.expr(a)).collect();
        let evaluated = mk(ExprKind::Eq(
            Box::new(mk(ExprKind::Tuple(values))),
            Box::new(mk(ExprKind::Tuple(Vec::new()))),
        ));
        mk(ExprKind::If(
            Box::new(evaluated),
            Box::new(error()),
            Box::new(error()),
        ))
    }
}
