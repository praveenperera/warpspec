//! Bind source ranges while the lowered and resolved trees are both available

use std::{collections::HashMap, fmt};
use warpspec_sema::hir::{Expr, ExprId, ExprKind};
use warpspec_syntax::{
    ast::Module,
    lower::{self, Ast, AstStep},
};

use super::SpecLoc;

impl SpecLoc {
    /// The range as TLC prints a source location (`Location.toString`), as in a fingerprint
    /// trace raised outside its call-stack tool, or an expression that is no literal
    pub fn location(&self) -> String {
        format!(
            "line {}, col {} to line {}, col {} of module {}",
            self.begin_line, self.begin_col, self.end_line, self.end_col, self.module
        )
    }
}

impl fmt::Display for SpecLoc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Line {}, column {} to line {}, column {} in {}",
            self.begin_line, self.begin_col, self.end_line, self.end_col, self.module
        )
    }
}

/// Each expression's source range, as TLC's call stack names the frame it evaluates
#[derive(Default)]
pub(crate) struct Locations {
    at: HashMap<ExprId, SpecLoc>,
    /// The range of the variable a primed variable's node primes: TLC evaluates `x'` as the
    /// prime of `x`, so reading `x` is a frame of its own, and its errors name `x` there
    primed: HashMap<ExprId, SpecLoc>,
}

impl Locations {
    /// Drops the ranges of the nodes around an initial predicate of the SPECIFICATION:
    /// `SpecProcessor.processConfigSpec` keeps the body of the definition or LET it names, so
    /// neither reaches TLC's call stack
    pub(super) fn unwrap_predicate(&mut self, predicate: &Expr) {
        let mut at = predicate;
        while let ExprKind::Let(_, body) = &at.kind {
            self.at.remove(&at.id());
            at = body;
        }
        if matches!(at.kind, ExprKind::Call(..)) {
            self.at.remove(&at.id());
        }
    }

    /// The range of the initial predicate TLC keeps of a SPECIFICATION conjunct, once
    /// [`Self::unwrap_predicate`] dropped the nodes around it
    pub(super) fn predicate(&self, predicate: &Expr) -> Option<&SpecLoc> {
        let mut at = predicate;
        while let ExprKind::Let(_, body) = &at.kind {
            at = body;
        }
        self.at.get(&at.id())
    }

    /// The range of the expression `id`
    pub(crate) fn get(&self, id: &ExprId) -> Option<&SpecLoc> {
        self.at.get(id)
    }

    /// The range of the variable the primed variable's node `id` primes
    pub(crate) fn primed(&self, id: &ExprId) -> Option<&SpecLoc> {
        self.primed.get(id)
    }
}

fn spec_loc(module: &Module, name: &str, path: &[AstStep]) -> Option<SpecLoc> {
    lower::expr_range(module, name, path).map(|r| SpecLoc {
        module: module.name.name.to_string(),
        begin_line: r.begin_line,
        begin_col: r.begin_col,
        end_line: r.end_line,
        end_col: r.end_col,
    })
}

pub(super) fn record(
    module: &Module,
    name: &str,
    ast: &Ast,
    expr: &Expr,
    path: &mut Vec<AstStep>,
    out: &mut Locations,
) {
    if let Some(at) = spec_loc(module, name, path) {
        out.at.insert(expr.id(), at);
    }
    match (ast, &expr.kind) {
        (Ast::Prime(_), ExprKind::Primed(_)) => {
            path.push(AstStep::Child(0));
            if let Some(at) = spec_loc(module, name, path) {
                out.primed.insert(expr.id(), at);
            }
            path.pop();
            return;
        }
        // the resolver's tree has no node for an instance's substitutions: it holds the
        // definitions it instantiated around the body, or the body alone when it binds none
        (Ast::LetInstance(_, body), kind) => {
            let inner = match kind {
                ExprKind::Let(_, inner) => inner,
                _ => expr,
            };
            path.push(AstStep::LetBody);
            record(module, name, body, inner, path, out);
            path.pop();
            return;
        }
        _ => {}
    }
    let nodes = lower::children(ast);
    let mut children = Vec::new();
    expr.kind.each_child(&mut |e| children.push(e));
    // resolution can replace an entire subtree with a native operation
    if children.len() != nodes.len() {
        return;
    }
    for (i, (a, e)) in nodes.into_iter().zip(children).enumerate() {
        path.push(match ast {
            Ast::Let(defs, _) => defs
                .get(i)
                .map_or(AstStep::LetBody, |d| AstStep::LetDef(d.name.clone())),
            _ => AstStep::Child(i),
        });
        record(module, name, a, e, path, out);
        path.pop();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_sema::hir::LetGroup;

    fn at(locations: &Locations, e: &Expr) -> String {
        locations
            .get(&e.id())
            .map_or_else(|| "none".into(), SpecLoc::location)
    }

    #[test]
    fn let_instance_body_keeps_its_own_ranges() {
        let src = "---- MODULE M ----\nInv == LET I == INSTANCE N IN ~TRUE\n====\n";
        let parsed = warpspec_syntax::parse("M", src).unwrap();
        let lowered = lower::lower(&parsed).unwrap();
        let def = lowered.defs.iter().find(|d| d.name == "Inv").unwrap();
        assert!(matches!(def.body, Ast::LetInstance(..)));
        let body = "line 2, col 31 to line 2, col 35 of module M";
        let operand = "line 2, col 32 to line 2, col 35 of module M";
        let whole = "line 2, col 8 to line 2, col 35 of module M";

        // an instance that binds no definition resolves to its body alone
        let alone = Expr::new(ExprKind::Not(Box::new(Expr::bool(true))));
        let mut locations = Locations::default();
        record(
            &parsed,
            "Inv",
            &def.body,
            &alone,
            &mut Vec::new(),
            &mut locations,
        );
        let ExprKind::Not(inner) = &alone.kind else {
            unreachable!()
        };
        assert_eq!(at(&locations, &alone), body);
        assert_eq!(at(&locations, inner), operand);

        // one that binds definitions keeps the LET around the body
        let wrapped = Expr::new(ExprKind::Let(
            Box::new(LetGroup { defs: Vec::new() }),
            Box::new(Expr::new(ExprKind::Not(Box::new(Expr::bool(true))))),
        ));
        let mut locations = Locations::default();
        record(
            &parsed,
            "Inv",
            &def.body,
            &wrapped,
            &mut Vec::new(),
            &mut locations,
        );
        let ExprKind::Let(_, not) = &wrapped.kind else {
            unreachable!()
        };
        let ExprKind::Not(inner) = &not.kind else {
            unreachable!()
        };
        assert_eq!(at(&locations, &wrapped), whole);
        assert_eq!(at(&locations, not), body);
        assert_eq!(at(&locations, inner), operand);
    }
}
