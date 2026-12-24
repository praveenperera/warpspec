//! The operator call graph of a resolved program, what the search reaches of it, and its
//! strongly connected components (Tarjan's algorithm, iterative so a deep program cannot
//! overflow the stack)

use std::collections::BTreeSet;

use warpspec_sema::hir::{Expr, ExprKind, OpId};
use warpspec_sema::startup::CompilerInput;

/// Which operators each operator's body names, and which the search reaches
pub(crate) struct CallGraph<'p> {
    /// The executable roots, including definitions from captured frames
    pub roots: Vec<&'p Expr>,
    /// The operators each operator's body calls or passes, by [`OpId`]
    pub edges: Vec<Vec<OpId>>,
    /// Whether the search evaluates the operator, by [`OpId`]
    pub reachable: Vec<bool>,
}

/// Whether startup kept the value of a parameterless operator and every use reads that value, so
/// the search never evaluates its body
pub(crate) fn kept(input: &CompilerInput<'_>, id: OpId) -> bool {
    input.program.ops[id].params.is_empty()
        && !input.program.as_written.reads(id)
        && matches!(input.startup.memos.get(id.index()), Some(Some(Ok(_))))
}

/// Every operator `e` calls or passes, at any depth of its own text
pub(crate) fn refs(e: &Expr, out: &mut BTreeSet<OpId>) {
    match &e.kind {
        ExprKind::Call(id, _) | ExprKind::OpRef(id) => {
            out.insert(*id);
        }
        _ => {}
    }
    e.each_child(&mut |c| refs(c, out));
}

impl<'p> CallGraph<'p> {
    /// The call graph of `input`'s program, reached from the expressions its search evaluates
    pub fn new(input: &CompilerInput<'_>, roots: Vec<&'p Expr>) -> Self {
        let ops = &input.program.ops;
        let edges: Vec<Vec<OpId>> = ops
            .iter()
            .map(|(id, op)| {
                let mut out = BTreeSet::new();
                // a kept value is read, never computed again
                if !kept(input, id) {
                    refs(&op.body, &mut out);
                }
                out.into_iter().collect()
            })
            .collect();
        let mut reachable = vec![false; ops.len()];
        let mut work: Vec<OpId> = {
            let mut calls = BTreeSet::new();
            for e in &roots {
                refs(e, &mut calls);
            }
            calls.into_iter().collect()
        };
        while let Some(id) = work.pop() {
            if std::mem::replace(&mut reachable[id.index()], true) {
                continue;
            }
            work.extend(edges[id.index()].iter().copied());
        }
        Self {
            roots,
            edges,
            reachable,
        }
    }

    /// The strongly connected components, callees before their callers
    pub fn sccs(&self) -> Vec<Vec<OpId>> {
        let n = self.edges.len();
        let mut index = vec![u32::MAX; n];
        let mut low = vec![0u32; n];
        let mut on_stack = vec![false; n];
        let mut stack: Vec<usize> = Vec::new();
        let mut out: Vec<Vec<OpId>> = Vec::new();
        let mut next = 0u32;
        for root in 0..n {
            if index[root] != u32::MAX {
                continue;
            }
            // each frame is a node and the position of the next edge to follow
            let mut frames: Vec<(usize, usize)> = vec![(root, 0)];
            index[root] = next;
            low[root] = next;
            next += 1;
            stack.push(root);
            on_stack[root] = true;
            while let Some(&(v, at)) = frames.last() {
                if let Some(w) = self.edges[v].get(at).map(|w| w.index()) {
                    if let Some(top) = frames.last_mut() {
                        top.1 += 1;
                    }
                    if index[w] == u32::MAX {
                        index[w] = next;
                        low[w] = next;
                        next += 1;
                        stack.push(w);
                        on_stack[w] = true;
                        frames.push((w, 0));
                    } else if on_stack[w] {
                        low[v] = low[v].min(index[w]);
                    }
                    continue;
                }
                frames.pop();
                if let Some(&(parent, _)) = frames.last() {
                    low[parent] = low[parent].min(low[v]);
                }
                if low[v] == index[v] {
                    let mut scc = Vec::new();
                    while let Some(w) = stack.pop() {
                        on_stack[w] = false;
                        scc.push(OpId::from_index(w));
                        if w == v {
                            break;
                        }
                    }
                    scc.sort();
                    out.push(scc);
                }
            }
        }
        out
    }

    /// Whether the component `scc` is a cycle: more than one operator, or one calling itself
    pub fn is_cycle(&self, scc: &[OpId]) -> bool {
        match scc {
            [one] => self.edges[one.index()].contains(one),
            _ => true,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::CallGraph;
    use warpspec_sema::hir::OpId;

    fn graph(edges: &[&[usize]]) -> CallGraph<'static> {
        CallGraph {
            roots: Vec::new(),
            edges: edges
                .iter()
                .map(|es| es.iter().map(|&i| OpId::from_index(i)).collect())
                .collect(),
            reachable: vec![true; edges.len()],
        }
    }

    #[test]
    fn components_come_callees_first() {
        // 0 -> 1 <-> 2 -> 3, 3 -> 3
        let g = graph(&[&[1], &[2], &[1, 3], &[3]]);
        let ids = |xs: &[usize]| xs.iter().map(|&i| OpId::from_index(i)).collect::<Vec<_>>();
        assert_eq!(g.sccs(), vec![ids(&[3]), ids(&[1, 2]), ids(&[0])]);
        assert!(g.is_cycle(&ids(&[3])));
        assert!(g.is_cycle(&ids(&[1, 2])));
        assert!(!g.is_cycle(&ids(&[0])));
    }
}
