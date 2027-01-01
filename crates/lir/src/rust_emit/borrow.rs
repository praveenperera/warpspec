//! Whether a call's reference arguments overlap in a way Rust refuses

use std::collections::{HashMap, HashSet};

use crate::ir::{Arg, Expr, ExprKind, Local, Pass, Place};
use crate::walk::{Access, Node, Walk};

/// Checks that call arguments obey Rust's non-aliasing borrow rules (rejecting overlapping
/// `&mut`/`&` or `&mut`/`&mut` borrows across arguments and reads/mut-borrows of earlier
/// borrowed places while evaluating later arguments). Shared by both `build` and `rust_emit`.
pub(crate) fn check_call_arg_borrows(
    args: &[Arg],
    passes: &[Pass],
    fn_passes: &HashMap<&str, Vec<Pass>>,
    ref_aliases: &HashMap<u32, Place>,
) -> Result<(), (usize, &'static str)> {
    let mut active = Vec::<Borrow<'_>>::new();
    for (idx, (arg, &pass)) in args.iter().zip(passes).enumerate() {
        for &borrow in &active {
            let check = |e| borrow.check(Node::Expr(e), fn_passes, ref_aliases);
            let reason = match (arg, pass) {
                (Arg::Value(_), Pass::RefMut) => continue,
                (Arg::Value(e), Pass::Value | Pass::Ref) => {
                    if check(e).is_ok() {
                        continue;
                    }
                    match borrow {
                        Borrow::Exclusive(_) => {
                            "evaluating a place while mutably borrowed by an earlier argument"
                        }
                        Borrow::Shared(_) => {
                            "mutably borrowing a place while borrowed by an earlier argument"
                        }
                    }
                }
                (Arg::Place(p), _) => {
                    let exclusive = matches!(borrow, Borrow::Exclusive(_));
                    if (exclusive || pass == Pass::RefMut) && borrow.conflicts(p, ref_aliases) {
                        if pass == Pass::Value {
                            "reading a place while mutably borrowed by an earlier argument"
                        } else {
                            "overlapping borrows across call arguments violate non-aliasing rules"
                        }
                    } else if p.indices(&mut |i| check(i)).is_err() {
                        match borrow {
                            Borrow::Exclusive(_) if pass == Pass::Value => {
                                "reading a place while mutably borrowed by an earlier argument"
                            }
                            Borrow::Exclusive(_) => {
                                "reading a mutably borrowed place inside a later argument index"
                            }
                            Borrow::Shared(_) => {
                                "mutably borrowing a borrowed place inside a later argument index"
                            }
                        }
                    } else {
                        continue;
                    }
                }
            };
            return Err((idx, reason));
        }
        if let Arg::Place(p) = arg {
            match pass {
                Pass::Ref => active.push(Borrow::Shared(p)),
                Pass::RefMut => active.push(Borrow::Exclusive(p)),
                Pass::Value => {}
            }
        }
    }
    Ok(())
}

/// Whether two borrowed places may conflict under Rust's MIR borrow checker.
///
/// Walks each place's `LetRef` alias chain to find the lowest common ancestor local:
/// - `let r = &mut x; let a = &mut r.0; take(&mut *a, &mut r.1)` has common ancestor `r` with
///   paths `[Field(0)]` vs `[Field(1)]` -> disjoint (valid Rust).
/// - `let r = &mut x; take(&mut x.0, &mut r.1)` has common ancestor `x` with paths `[Field(0)]`
///   vs `[]` (`r` borrows all of `x`) -> conflict (rejected).
fn places_conflict_in_rust(a: &Place, b: &Place, aliases: &HashMap<u32, Place>) -> bool {
    #[derive(PartialEq, Eq)]
    enum Step {
        Field(u32),
        Index,
    }
    fn own_path(p: &Place, out: &mut Vec<Step>) -> Local {
        match p {
            Place::Local(l) => *l,
            Place::Field(base, j) => {
                let root = own_path(base, out);
                out.push(Step::Field(*j));
                root
            }
            Place::Index(base, _) => {
                let root = own_path(base, out);
                out.push(Step::Index);
                root
            }
        }
    }
    fn alias_chain(p: &Place, aliases: &HashMap<u32, Place>) -> Vec<(Local, Vec<Step>)> {
        let mut chain = Vec::new();
        let mut seen = HashSet::new();
        let mut cur = p;
        loop {
            let mut steps = Vec::new();
            let root = own_path(cur, &mut steps);
            chain.push((root, steps));
            if let Some(target) = aliases.get(&root.0)
                && seen.insert(root.0)
            {
                cur = target;
            } else {
                break;
            }
        }
        chain
    }
    let ca = alias_chain(a, aliases);
    let cb = alias_chain(b, aliases);
    for (la, pa) in &ca {
        if let Some((_, pb)) = cb.iter().find(|(lb, _)| lb == la) {
            for (sa, sb) in pa.iter().zip(pb) {
                match (sa, sb) {
                    (Step::Field(x), Step::Field(y)) if x != y => return false,
                    (Step::Field(_), Step::Field(_)) | (Step::Index, Step::Index) => continue,
                    _ => return true,
                }
            }
            return true;
        }
    }
    false
}

pub(super) fn writes(access: Access<'_>, passes: &HashMap<&str, Vec<Pass>>) -> bool {
    match access {
        Access::Assign | Access::MutableBorrow => true,
        Access::Shared => false,
        Access::Argument { function, index } => passes
            .get(function)
            .and_then(|ps| ps.get(index))
            .is_none_or(|&pass| pass == Pass::RefMut),
    }
}

fn try_expr_place(e: &Expr) -> Option<Place> {
    match &e.kind {
        ExprKind::Local(l) => Some(Place::Local(*l)),
        ExprKind::Index(a, i) => Some(Place::Index(Box::new(try_expr_place(a)?), i.clone())),
        ExprKind::Field(b, j) => Some(Place::Field(Box::new(try_expr_place(b)?), *j)),
        _ => None,
    }
}

#[derive(Clone, Copy)]
enum Borrow<'a> {
    Shared(&'a Place),
    Exclusive(&'a Place),
}

impl Borrow<'_> {
    fn conflicts(self, place: &Place, aliases: &HashMap<u32, Place>) -> bool {
        match self {
            Self::Shared(prev) | Self::Exclusive(prev) => {
                places_conflict_in_rust(prev, place, aliases)
            }
        }
    }

    fn check(
        self,
        node: Node<'_>,
        passes: &HashMap<&str, Vec<Pass>>,
        aliases: &HashMap<u32, Place>,
    ) -> Result<(), ()> {
        match node {
            Node::Expr(e) => {
                if let Self::Exclusive(_) = self
                    && let Some(p) = try_expr_place(e)
                {
                    if self.conflicts(&p, aliases) {
                        return Err(());
                    }
                    return p.indices(&mut |i| self.check(Node::Expr(i), passes, aliases));
                }
            }
            Node::Place(p, access) => {
                if (matches!(self, Self::Exclusive(_)) || writes(access, passes))
                    && self.conflicts(p, aliases)
                {
                    return Err(());
                }
            }
            Node::Stmt(_) | Node::Block(_) => {}
        }
        node.children(Walk::Reachable, |child| self.check(child, passes, aliases))
    }
}
