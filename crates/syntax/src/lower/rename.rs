//! Renaming a free name apart, refusing a binder that would capture it

use super::{Ast, Name, map_children};

/// `a` with every free use of the name x renamed y; a binder of x inside is refused, and so is
/// one of y, which would capture the y the rename means
pub fn rename(a: &Ast, x: &str, y: &str) -> Result<Ast, String> {
    let named = |n: &str| n == x || n == y;
    let shadows = match a {
        Ast::Quant(_, bs, _) | Ast::SetMap(_, bs) | Ast::FuncCons(bs, _) => {
            bs.iter().any(|b| b.names.iter().any(|n| named(n)))
        }
        Ast::Choose(b, _) | Ast::SetFilter(b, _) => b.names.iter().any(|n| named(n)),
        Ast::Lambda(ps, _) => ps.iter().any(|p| named(p)),
        Ast::Let(ds, _) => ds
            .iter()
            .any(|d| named(&d.name) || d.params.iter().any(|p| named(p))),
        Ast::LetInstance(inst, _) => inst.params.iter().any(|(p, _)| named(p)),
        _ => false,
    };
    if shadows {
        return Err(format!(
            "a binder of {x} or {y} inside would change what it names"
        ));
    }
    let mut err = None;
    let out = match a {
        Ast::Ident(n) if n == x => Ast::Ident(Name::new(y)),
        Ast::Apply(n, args) if n == x => Ast::Apply(
            Name::new(y),
            args.iter()
                .map(|e| {
                    rename(e, x, y).unwrap_or_else(|w| {
                        err.get_or_insert(w);
                        e.clone()
                    })
                })
                .collect(),
        ),
        _ => map_children(a, &mut |e| {
            rename(e, x, y).unwrap_or_else(|w| {
                err.get_or_insert(w);
                e.clone()
            })
        }),
    };
    match err {
        Some(w) => Err(w),
        None => Ok(out),
    }
}
