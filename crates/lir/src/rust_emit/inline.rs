//! Which functions the search needs inlined, and which it must keep out of line

use std::collections::{HashMap, HashSet};

use crate::ir::{Expr, ExprKind, Func, Liveness, Module};
use crate::walk::Walk;

/// How rustc may compile an emitted function. Every function the search's hot loop reaches is
/// inlined into it; `pruned`, with what only it reaches, stays cold and out of line
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Inline {
    Always,
    Free,
}

impl Inline {
    /// The attribute written before the function, if any
    pub(super) fn attr(self) -> &'static str {
        match self {
            Inline::Always => "#[inline(always)]\n",
            Inline::Free => "",
        }
    }
}

/// The module's functions the search calls, besides every liveness function
const SEARCH_ENTRIES: [&str; 6] = [
    "successors",
    "invariants_hold",
    "fingerprint",
    "fingerprint_hi",
    "canon",
    "enabled",
];

/// The check of a successor the CONSTRAINT or ACTION_CONSTRAINT prunes
const PRUNED_CHECK: &str = "pruned";

/// Each function's [`Inline`] from the call graph: what a search entry reaches without passing
/// through [`PRUNED_CHECK`] is inlined always, and the rest is left to rustc
pub(super) fn inline_policy(m: &Module) -> HashMap<&str, Inline> {
    /// The functions `f` calls
    fn callees(f: &Func) -> Vec<&str> {
        let mut out = Vec::new();
        Walk::Reachable.expressions(&f.body, |e: &Expr| {
            if let ExprKind::Call { func, .. } = &e.kind {
                out.push(func.as_str());
            }
        });
        out
    }
    /// The functions of `funcs` that `roots` reach, without passing through `skip`
    fn reach<'m>(
        funcs: &HashMap<&'m str, &'m Func>,
        roots: Vec<&'m str>,
        skip: &HashSet<&'m str>,
    ) -> HashSet<&'m str> {
        let mut seen = HashSet::new();
        let mut todo = roots;
        while let Some(n) = todo.pop() {
            let Some(f) = funcs.get(n) else { continue };
            if skip.contains(n) || !seen.insert(n) {
                continue;
            }
            todo.extend(callees(f));
        }
        seen
    }
    let funcs: HashMap<&str, &Func> = m.all_funcs().map(|f| (f.name.as_str(), f)).collect();
    let live = match &m.live {
        Liveness::Lowered(l) => l.funcs.iter().map(|f| f.name.as_str()).collect(),
        _ => Vec::new(),
    };
    let always = reach(
        &funcs,
        SEARCH_ENTRIES.into_iter().chain(live).collect(),
        &HashSet::from([PRUNED_CHECK]),
    );
    funcs
        .into_keys()
        .map(|n| {
            let how = if always.contains(n) {
                Inline::Always
            } else {
                Inline::Free
            };
            (n, how)
        })
        .collect()
}
