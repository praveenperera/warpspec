//! `GraphViz!DotDiGraph`, the text of a graph whose nodes are named by their fingerprints

use warpspec_sema::hir::Expr;
use warpspec_sema::overrides::JavaOverride;

use crate::error::{Fault, R};
use crate::eval::{Ctx, Env, Machine, concrete_function};
use crate::value::Value;

impl<'p> Machine<'p> {
    /// Builds GraphViz text with `"digraph MyGraph {"`, then each node `n \in G.node` as `{fp64(n)}[label={VL(n)}];`,
    /// then each edge `<<u, v>> \in G.edge` as `{fp64(u)}->{fp64(v)}[label={EL(e)}];`, then `"}"`.
    pub(super) fn dot_di_graph(&self, args: &'p [Expr], env: &Env<'p>, cx: &Ctx) -> R<Value> {
        let call = (JavaOverride::DotDiGraph.call()).expect("a method the table states");
        let operands = self.java_operands(call, args, env, cx)?;
        let (g, vl, el) = (
            operands[0].value(),
            operands[1].operator(),
            operands[2].operator(),
        );
        let budget = self.budget();
        let i = &self.prog.interner;
        let graph = concrete_function(g, budget)?;
        let Value::Rec(fs, _) = graph.as_ref() else {
            return Err(Fault::eval(format!(
                "DotDiGraph: first argument {g} is not a graph record"
            )));
        };
        // the Java interns each name as it looks the field up, the edges' after the nodes' labels
        let field = |n: &str| {
            let a = i.atom(n);
            fs.iter()
                .find(|(k, _)| *k == a)
                .map(|(_, v)| v)
                .ok_or_else(|| {
                    Fault::eval(format!(
                        "DotDiGraph: graph record {g} must have 'node' and 'edge' fields"
                    ))
                })
        };
        let nodes_val = field("node")?;
        let fp64 = self.value_fingerprint()?;
        let nodes = nodes_val.members(budget)?;
        let mut out = String::from("digraph MyGraph {");
        for n in nodes.iter() {
            budget.tick()?;
            let id = fp64.fingerprint(n, budget)?;
            let label = self.apply_closure(vl, vec![n.clone()], cx)?;
            let piece = format!("{id}[label={label}];");
            budget.reserve_str(&mut out, piece.len())?;
            out.push_str(&piece);
        }
        let edges = field("edge")?.members(budget)?;
        for e in edges.iter() {
            budget.tick()?;
            let pair = self.to_tuple(e)?;
            let Some([from, to]) = pair.as_deref() else {
                return Err(Fault::eval(format!(
                    "DotDiGraph: edge {e} is not a pair <<from, to>>"
                )));
            };
            let u = fp64.fingerprint(from, budget)?;
            let v = fp64.fingerprint(to, budget)?;
            let label = self.apply_closure(el, vec![e.clone()], cx)?;
            let piece = format!("{u}->{v}[label={label}];");
            budget.reserve_str(&mut out, piece.len())?;
            out.push_str(&piece);
        }
        budget.reserve_str(&mut out, 1)?;
        out.push('}');
        budget.admit(out.len() as u64)?;
        Ok(Value::Str(i.atom(&out)))
    }
}
