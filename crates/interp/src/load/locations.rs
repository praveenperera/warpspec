//! Bind source ranges while the lowered and resolved trees are both available

use std::{collections::HashMap, fmt};
use warpspec_sema::hir::{Expr, ExprId, ExprKind, OpDef};
use warpspec_sema::startup::{Definition, Definitions};
use warpspec_syntax::{
    Range,
    ast::{DefKind, Module, Unit},
    lower::{self, Ast, AstStep},
};

use super::SpecLoc;

impl SpecLoc {
    fn of(module: &Module, range: Range) -> Self {
        Self {
            module: module.name.name.to_string(),
            begin_line: range.begin_line,
            begin_col: range.begin_col,
            end_line: range.end_line,
            end_col: range.end_col,
        }
    }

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
    /// Where each function constructor and filter is written, by its body
    constructors: HashMap<ExprId, ConstructorSource>,
    /// The name of each definition and where it is written, by its body
    definitions: HashMap<ExprId, (String, Option<SpecLoc>)>,
    /// The file name of each loaded module, by the module's name
    files: HashMap<String, String>,
}

/// What TLC writes of a function constructor or filter it cannot list
pub(crate) struct ConstructorSource {
    /// The names each bound binds
    pub(crate) names: Vec<String>,
    /// How TLC names the body, a numeral by itself and any other expression by its range
    pub(crate) body: String,
}

impl Definitions for Locations {
    fn definition(&self, body: ExprId) -> Option<Definition> {
        let (name, at) = self.definitions.get(&body)?;
        let place = at.as_ref().and_then(|at| {
            let file = self.files.get(&at.module)?;
            Some(format!("{file}:{}:{}", at.begin_line, at.begin_col))
        });
        Some(Definition {
            name: name.clone(),
            place,
        })
    }
}

impl Locations {
    /// No range yet, for modules written in `files`
    pub(super) fn new(files: HashMap<String, String>) -> Self {
        Self {
            files,
            ..Self::default()
        }
    }

    /// Names the operator `op`, which `written` of `module` defines
    pub(super) fn define(&mut self, op: &OpDef, module: Option<&Module>, written: &str) {
        let at = module.and_then(|m| Some(SpecLoc::of(m, definition_name(m, written)?)));
        self.name(&op.body, &op.name, at);
    }

    fn name(&mut self, body: &Expr, name: &str, at: Option<SpecLoc>) {
        let name = name.strip_suffix(lower::FUNCTION_APP).unwrap_or(name);
        self.definitions.insert(body.id(), (name.into(), at));
    }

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

    /// The source of the constructor over the body `id`
    pub(crate) fn constructor(&self, id: &ExprId) -> Option<&ConstructorSource> {
        self.constructors.get(id)
    }
}

/// Where the module writes the name of its last definition of `name`
fn definition_name(module: &Module, name: &str) -> Option<Range> {
    let name = name.strip_suffix(lower::FUNCTION_APP).unwrap_or(name);
    module.units.iter().rev().find_map(|unit| match unit {
        Unit::Def(d) if *d.name.name == *name => Some(d.name.range),
        _ => None,
    })
}

fn spec_loc(module: &Module, name: &str, path: &[AstStep]) -> Option<SpecLoc> {
    lower::expr_range(module, name, path).map(|r| SpecLoc::of(module, r))
}

/// How TLC names e in the module's definition `name[x \in S] == e`
fn function_body(module: &Module, name: &str) -> Option<String> {
    let body = module.units.iter().rev().find_map(|unit| match unit {
        Unit::Def(d) if *d.name.name == *name => match &d.kind {
            DefKind::Fcn { body, .. } => Some(body),
            _ => None,
        },
        _ => None,
    })?;
    Some(lower::node_text(module, body))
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
    let last = AstStep::Child(nodes.len().saturating_sub(1));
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
        if let Some(AstStep::LetDef(defined)) = path.pop() {
            let written = defined
                .strip_suffix(lower::FUNCTION_APP)
                .unwrap_or(&defined);
            path.push(AstStep::LetName(written.into()));
            let at = spec_loc(module, name, path);
            path.pop();
            out.name(e, &defined, at);
        }
    }
    // `FcnParams.toString` brackets the names of a tuple, `SetPredValue.toString` does not
    let (names, body) = match (ast, &expr.kind) {
        (Ast::FuncCons(bounds, _), ExprKind::FuncCons(_, body)) => {
            let shown = bounds.iter().map(|b| match b.tuple {
                true => format!("<<{}>>", b.names.join(", ")),
                false => b.names.join(", "),
            });
            (shown.collect(), body)
        }
        (Ast::SetFilter(bound, _), ExprKind::SetFilter(_, body)) => {
            (vec![bound.names.join(", ")], body)
        }
        _ => return,
    };
    path.push(last);
    let at = lower::expr_text(module, name, path);
    path.pop();
    // lowering `f[x \in S] == e` moves e to an operator the constructor applies
    let function = || path.is_empty().then(|| function_body(module, name))?;
    if let Some(text) = at.or_else(function) {
        let source = ConstructorSource { names, body: text };
        out.constructors.insert(body.id(), source);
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
