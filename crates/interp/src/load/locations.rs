//! Bind source ranges while the lowered and resolved trees are both available

use std::{collections::HashMap, fmt};
use warpspec_sema::hir::{Expr, ExprId};
use warpspec_syntax::{
    ast::Module,
    lower::{self, Ast, AstStep},
};

use super::SpecLoc;

impl SpecLoc {
    pub(crate) fn location(&self) -> String {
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

pub(super) fn record(
    module: &Module,
    name: &str,
    ast: &Ast,
    expr: &Expr,
    path: &mut Vec<AstStep>,
    out: &mut HashMap<ExprId, SpecLoc>,
) {
    if let Some(r) = lower::expr_range(module, name, path) {
        out.insert(
            expr.id(),
            SpecLoc {
                module: module.name.name.to_string(),
                begin_line: r.begin_line,
                begin_col: r.begin_col,
                end_line: r.end_line,
                end_col: r.end_col,
            },
        );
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
            Ast::LetInstance(inst, _) if i == inst.subs.len() => AstStep::LetBody,
            _ => AstStep::Child(i),
        });
        record(module, name, a, e, path, out);
        path.pop();
    }
}
