//! The files the search reads, each read once when startup ends
//!
//! TLC computes a constant definition before the ASSUMEs, so `S == JsonDeserialize("s.json")`
//! has no kept value where an ASSUME writes the file, and TLC reads the file at each use. Where
//! nothing the search evaluates writes a file, every one of those reads gives the same value

use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, reachable};

use crate::error::Fault;
use crate::eval::{Ctx, Machine};
use crate::par::encode_value;
use crate::reach::searched_exprs;
use crate::value::holds_unsorted;

/// What one expression of the search reads from a file
pub(crate) struct FileRead {
    pub(crate) expr: ExprId,
    /// The value, encoded against the strings startup interned, or TLC's error
    pub(crate) value: Result<Vec<u8>, String>,
}

impl FileRead {
    /// Every file read of the search whose path startup knows, none where the search writes a
    /// file. Left out are a read the interpreter refuses, a value with a string startup left
    /// without a rank (one of the first `ranked`), and a set TLC still holds as its elements
    /// were written
    pub(crate) fn each(m: &Machine<'_>, ranked: usize) -> Vec<Self> {
        let ops = &m.prog.hir.ops;
        let kept = |id| m.prog.cache(id).memo.borrow().value().is_some();
        let roots: Vec<_> = searched_exprs(m).collect();
        let reached = reachable(ops.defs(), roots.iter().copied(), |id| !kept(id));
        let bodies = ops
            .iter()
            .filter(|(id, _)| reached[id.index()] && !kept(*id))
            .map(|(_, op)| &op.body);
        let mut found = Found::default();
        roots
            .iter()
            .copied()
            .chain(bodies)
            .for_each(|e| found.visit(e));
        if found.writes {
            return Vec::new();
        }
        found
            .reads
            .into_iter()
            .filter(|(e, args)| m.reads_same_file(e, args))
            .filter_map(|(e, _)| {
                // the search may never evaluate `e`, so a string it makes is not TLC's next one
                m.prog.interner.rehearse(|| {
                    let v = match m.eval(e, &None, &Ctx::CONSTANT) {
                        Ok(v) => v,
                        Err(Fault::Eval(why) | Fault::Method(why)) => {
                            return Some(Self {
                                expr: e.id(),
                                value: Err(why),
                            });
                        }
                        Err(_) => return None,
                    };
                    if v.has_opaque_lazy() || holds_unsorted(&v) {
                        return None;
                    }
                    let (mut value, mut fresh) = (Vec::new(), false);
                    encode_value(&mut value, &v, ranked, &mut fresh);
                    (!fresh).then(|| Self {
                        expr: e.id(),
                        value: Ok(value),
                    })
                })
            })
            .collect()
    }
}

/// What the expressions of a search do with files
#[derive(Default)]
struct Found<'p> {
    reads: Vec<(&'p Expr, &'p [Expr])>,
    writes: bool,
}

impl<'p> Found<'p> {
    fn visit(&mut self, e: &'p Expr) {
        if let ExprKind::Builtin(b, args) = &e.kind
            && let Some(id) = b.effect_source()
        {
            self.writes |= id.changes_files();
            if id.reads_file() {
                self.reads.push((e, args));
            }
        }
        e.each_child(&mut |child| self.visit(child));
    }
}

impl Machine<'_> {
    /// Whether `args` of the file read `e` are values startup holds, and reading now leaves no
    /// trace on this machine: the first method of IOUtils interns the environment
    fn reads_same_file(&self, e: &Expr, args: &[Expr]) -> bool {
        let in_io_utils = matches!(&e.kind, ExprKind::Builtin(b, _)
            if b.effect_source().is_some_and(|id| id.operator().module == "IOUtils"));
        (!in_io_utils || self.io_utils_initialized()) && args.iter().all(|a| self.holds(a))
    }

    /// Whether startup left everything `e` is computed from
    fn holds(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Lit(_) | ExprKind::Const(_) => true,
            ExprKind::Label(x) => self.holds(x),
            ExprKind::Tuple(xs) => xs.iter().all(|x| self.holds(x)),
            ExprKind::Builtin(BuiltinId::Concat, xs) => xs.iter().all(|x| self.holds(x)),
            ExprKind::Call(id, args) if args.is_empty() => {
                self.prog.hir.ops[*id].body.is_bare_literal()
                    || self.prog.cache(*id).memo.borrow().value().is_some()
            }
            _ => false,
        }
    }
}
