//! The generator's interned-arena vocabulary, rewritten into the subset the frontend lowers
//!
//! A model whose values have no packed shape holds handles into an arena
//! (`warpspec_intern::gm`) and writes Rust around its calls the rest of the frontend has no
//! use for: slices of members, `Vec` buffers, `for` loops over slices, a seeded
//! `gm::Model` with its lazily built sets and permutations. [`desugar`] reads the arena's
//! seed into [`Intern`], drops the prelude that builds it, and rewrites each use into
//! `gm::name(..)` calls of [`ArenaFn`](crate::ir::ArenaFn) names on handles, integers and
//! buffer tokens, with `while` loops over `(handle, len)` slices

use std::collections::{BTreeMap, HashSet};

use quote::ToTokens;
use syn::punctuated::Punctuated;
use syn::visit_mut::{self, VisitMut};
use syn::{Expr, ExprCall, Item, Lit, Pat, Token, parse_quote};

use super::R;
use crate::ir::{Intern, LazySet};

/// Reads the arena's seed from `file` and rewrites its uses into `gm::name(..)` calls; `None`
/// for a model without an arena, which it leaves as it was
pub(super) fn desugar(file: &mut syn::File) -> R<Option<Intern>> {
    if !file
        .items
        .iter()
        .any(|i| matches!(i, Item::Static(s) if s.ident == "ARENA"))
    {
        return Ok(None);
    }
    let mut intern = Intern::default();
    let mut lazies = BTreeMap::new();
    let mut kept = Vec::new();
    for item in std::mem::take(&mut file.items) {
        match &item {
            Item::Static(s) => match s.ident.to_string().as_str() {
                "SEED" => {
                    intern.seed = list(&s.expr)?
                        .iter()
                        .map(|e| int(e).and_then(|n| u32::try_from(n).map_err(|e| e.to_string())))
                        .collect::<R<_>>()?
                }
                "ORDER" => intern.order = list(&s.expr)?.iter().map(str_lit).collect::<R<_>>()?,
                "SEED_STR" => {
                    intern.seed_strs = list(&s.expr)?.iter().map(str_lit).collect::<R<_>>()?
                }
                "ARENA" => {}
                // a universe's members as handles, a table like any other
                n if n.starts_with("UH") => {
                    let (attrs, ident, ty, expr) = (&s.attrs, &s.ident, &s.ty, &s.expr);
                    kept.push(Item::Const(
                        parse_quote!(#(#attrs)* const #ident: #ty = #expr;),
                    ));
                }
                _ => kept.push(item),
            },
            Item::Fn(f) => {
                let name = f.sig.ident.to_string();
                if let Some(k) = lazy_index(&name) {
                    lazies.insert(k, lazy_fn(f).map_err(|e| format!("{name}: {e}"))?);
                } else if !matches!(
                    name.as_str(),
                    "arena" | "intern_export" | "intern_install" | "seed" | "sym_perms"
                ) {
                    kept.push(item);
                }
            }
            Item::Const(c) if c.ident == "INTERN_HOOKS" => {}
            Item::Const(c) if c.ident == "SYM_PERM" => intern.perms = perms(&c.expr)?,
            _ => kept.push(item),
        }
    }
    file.items = kept;
    for (i, (k, l)) in lazies.into_iter().enumerate() {
        if k != i {
            return Err(format!("lazy{i} is missing"));
        }
        intern.lazies.push(l);
    }
    let mut d = Desugar {
        fresh: 0,
        slices: HashSet::new(),
        err: None,
    };
    d.visit_file_mut(file);
    match d.err {
        Some(e) => Err(e),
        None => Ok(Some(intern)),
    }
}

/// `lazy<k>`'s `k`
fn lazy_index(name: &str) -> Option<usize> {
    name.strip_prefix("lazy").and_then(|k| k.parse().ok())
}

/// The elements of an array, behind any `&`
fn list(e: &Expr) -> R<Vec<&Expr>> {
    match e {
        Expr::Reference(r) => list(&r.expr),
        Expr::Array(a) => Ok(a.elems.iter().collect()),
        _ => Err("an arena table that is not an array".into()),
    }
}

fn int(e: &Expr) -> R<i128> {
    match e {
        Expr::Lit(syn::ExprLit {
            lit: Lit::Int(i), ..
        }) => i.base10_parse::<i128>().map_err(|e| e.to_string()),
        _ => Err("not an integer literal".into()),
    }
}

fn str_lit(e: &&Expr) -> R<String> {
    match e {
        Expr::Lit(syn::ExprLit {
            lit: Lit::Str(s), ..
        }) => Ok(s.value()),
        _ => Err("not a string literal".into()),
    }
}

/// `SYM_PERM`'s permutations, each as the model values it maps
fn perms(e: &Expr) -> R<Vec<Vec<(String, String)>>> {
    list(e)?
        .into_iter()
        .map(|p| {
            list(p)?
                .into_iter()
                .map(|pair| match pair {
                    Expr::Tuple(t) if t.elems.len() == 2 => {
                        Ok((str_lit(&&t.elems[0])?, str_lit(&&t.elems[1])?))
                    }
                    _ => Err("a SYM_PERM entry that is not a pair".to_string()),
                })
                .collect()
        })
        .collect()
}

/// The set a `lazy<k>` function builds: `L.get_or_init(|| gm::Lazy::..)`
fn lazy_fn(f: &syn::ItemFn) -> R<LazySet> {
    let Some(syn::Stmt::Expr(Expr::MethodCall(mc), None)) = f.block.stmts.last() else {
        return Err("no get_or_init".into());
    };
    match mc.args.first() {
        Some(Expr::Closure(c)) if mc.method == "get_or_init" => lazy(&c.body),
        _ => Err("no get_or_init closure".into()),
    }
}

/// A `gm::Lazy` expression
fn lazy(e: &Expr) -> R<LazySet> {
    let last = |p: &syn::Path| p.segments.last().map(|s| s.ident.to_string());
    match e {
        Expr::Path(p) => match last(&p.path).as_deref() {
            Some("Int") => Ok(LazySet::Int),
            Some("Nat") => Ok(LazySet::Nat),
            Some("Str") => Ok(LazySet::Str),
            _ => Err("an unknown lazy set".into()),
        },
        Expr::Call(c) => {
            let Expr::Path(p) = &*c.func else {
                return Err("an unknown lazy set".into());
            };
            let args: Vec<&Expr> = c.args.iter().collect();
            let boxed = |i: usize| -> R<Box<LazySet>> {
                let a = args.get(i).ok_or("a lazy set missing an argument")?;
                match a {
                    Expr::Call(b) if matches!(&*b.func, Expr::Path(bp) if last(&bp.path).as_deref() == Some("new")) => {
                        Ok(Box::new(lazy(b.args.first().ok_or("an empty Box::new")?)?))
                    }
                    _ => Err("a lazy set not boxed".into()),
                }
            };
            match last(&p.path).as_deref() {
                Some("Fin") => Ok(LazySet::Fin(
                    u32::try_from(int(args.first().ok_or("Fin of nothing")?)?)
                        .map_err(|e| e.to_string())?,
                )),
                Some("Subset") => Ok(LazySet::Subset(boxed(0)?)),
                Some("Seq") => Ok(LazySet::Seq(boxed(0)?)),
                Some("FuncSet") => Ok(LazySet::FuncSet(boxed(0)?, boxed(1)?)),
                Some("Cup") => Ok(LazySet::Cup(boxed(0)?, boxed(1)?)),
                Some("Product") => Ok(LazySet::Product(
                    vec_items(args.first().copied())?
                        .iter()
                        .map(lazy)
                        .collect::<R<_>>()?,
                )),
                Some("RecSet") => Ok(LazySet::RecSet(
                    vec_items(args.first().copied())?
                        .iter()
                        .map(|f| match f {
                            Expr::Tuple(t) if t.elems.len() == 2 => Ok((
                                u32::try_from(int(&t.elems[0])?).map_err(|e| e.to_string())?,
                                lazy(&t.elems[1])?,
                            )),
                            _ => Err("a RecSet field that is not a pair".to_string()),
                        })
                        .collect::<R<_>>()?,
                )),
                _ => Err("an unknown lazy set".into()),
            }
        }
        _ => Err("an unknown lazy set".into()),
    }
}

/// The elements of a `vec![..]`
fn vec_items(e: Option<&Expr>) -> R<Vec<Expr>> {
    match e {
        Some(Expr::Macro(m)) if m.mac.path.is_ident("vec") => Ok(m
            .mac
            .parse_body_with(Punctuated::<Expr, Token![,]>::parse_terminated)
            .map_err(|e| e.to_string())?
            .into_iter()
            .collect()),
        _ => Err("not a vec!".into()),
    }
}

/// The statements of a block a condition evaluates (under `!` and parentheses), leaving its
/// tail as the condition
fn cond_stmts(cond: &mut Expr) -> Option<Vec<syn::Stmt>> {
    match cond {
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Not(_)) => cond_stmts(&mut u.expr),
        Expr::Paren(p) => cond_stmts(&mut p.expr),
        Expr::Block(b) if b.block.stmts.len() > 1 => {
            let Some(syn::Stmt::Expr(tail, None)) = b.block.stmts.pop() else {
                return None;
            };
            let stmts = std::mem::take(&mut b.block.stmts);
            *cond = tail;
            Some(stmts)
        }
        _ => None,
    }
}

/// Whether `e` is the model's arena, `arena()` or `super::arena()`
fn is_arena(e: &Expr) -> bool {
    matches!(e, Expr::Call(c) if c.args.is_empty()
        && matches!(&*c.func, Expr::Path(p) if p.path.segments.last().is_some_and(|s| s.ident == "arena")))
}

/// The path segments of a call's function
fn callee(c: &ExprCall) -> Option<Vec<String>> {
    match &*c.func {
        Expr::Path(p) => Some(
            p.path
                .segments
                .iter()
                .map(|s| s.ident.to_string())
                .collect(),
        ),
        _ => None,
    }
}

struct Desugar {
    /// Numbers the locals the rewrites introduce
    fresh: usize,
    /// The locals typed `(&[u32], bool)`, a member slice the rewrite holds as
    /// `((handle, len), ok)`
    slices: HashSet<String>,
    err: Option<String>,
}

impl Desugar {
    /// Whether `e` is `x.0` of a member slice `x`
    fn slice_field(&self, e: &Expr) -> bool {
        matches!(e, Expr::Field(f)
            if matches!(&f.member, syn::Member::Unnamed(i) if i.index == 0)
                && matches!(&*f.base, Expr::Path(p) if p.path.get_ident().is_some_and(|i| self.slices.contains(&i.to_string()))))
    }

    fn fresh(&mut self, base: &str) -> syn::Ident {
        self.fresh += 1;
        quote::format_ident!("__{base}{}", self.fresh)
    }

    fn fail(&mut self, why: String) {
        self.err.get_or_insert(why);
    }

    /// `gm::f(arena(), args..)` without the arena, its slices built into buffers and its
    /// lazy sets and permutations by index
    fn gm_call(&mut self, name: &str, args: Vec<Expr>) -> R<Expr> {
        let id = |n: &str| quote::format_ident!("{n}");
        match name {
            "set_of" | "seq_of" | "rec_of" | "fun_of" => {
                let [arg] = <[Expr; 1]>::try_from(args).map_err(|_| format!("gm::{name} arity"))?;
                let f = id(&format!("{name}_vec"));
                let pairs = matches!(name, "rec_of" | "fun_of");
                self.buffer(&f, arg, pairs)
            }
            "mem_lazy" | "subseteq_lazy" => {
                let [x, l] =
                    <[Expr; 2]>::try_from(args).map_err(|_| format!("gm::{name} arity"))?;
                let k = match &l {
                    Expr::Call(c) if c.args.is_empty() => callee(c)
                        .and_then(|p| p.last().and_then(|n| lazy_index(n)))
                        .ok_or("a lazy set that is no lazy<k>()")?,
                    _ => return Err("a lazy set that is no lazy<k>()".into()),
                };
                let k = u32::try_from(k).map_err(|e| e.to_string())?;
                let f = id(name);
                Ok(parse_quote!(gm::#f(#x, #k)))
            }
            "orbit_ok" => {
                let [x, p] = <[Expr; 2]>::try_from(args).map_err(|_| "gm::orbit_ok arity")?;
                if !matches!(&p, Expr::Call(c) if c.args.is_empty() && callee(c).is_some_and(|p| p.last().is_some_and(|n| n == "sym_perms")))
                {
                    return Err("expected the model's sym_perms()".into());
                }
                Ok(parse_quote!(gm::orbit_ok(#x)))
            }
            "permute" => {
                let [x, p] = <[Expr; 2]>::try_from(args).map_err(|_| "gm::permute arity")?;
                // `&sym_perms()[k]`
                let k = match &p {
                    Expr::Reference(r) => match &*r.expr {
                        Expr::Index(ix) if matches!(&*ix.expr, Expr::Call(c) if callee(c).is_some_and(|p| p.last().is_some_and(|n| n == "sym_perms"))) => {
                            ix.index.clone()
                        }
                        _ => return Err("a permutation that is no &sym_perms()[k]".into()),
                    },
                    _ => return Err("a permutation that is no &sym_perms()[k]".into()),
                };
                Ok(parse_quote!(gm::permute(#x, (#k) as u32)))
            }
            _ => {
                let f = id(name);
                Ok(parse_quote!(gm::#f(#(#args),*)))
            }
        }
    }

    /// A buffer built from `arg` and consumed by `gm::f`: `&acc` names one the code built,
    /// `&[a, b, ..]` lists its handles (pairs for a record or function), and
    /// `&[..][..(n).max(0) as usize]` its first `n` of them
    fn buffer(&mut self, f: &syn::Ident, arg: Expr, pairs: bool) -> R<Expr> {
        let Expr::Reference(r) = arg else {
            return Err(format!("gm::{f} of no reference"));
        };
        let (elems, prefix) = match *r.expr {
            Expr::Path(p) => return Ok(parse_quote!(gm::#f(#p))),
            // `&{ let mut m: Vec<u32> = Vec::new(); ..; m }`, whose pushes are already the
            // buffer's and which ends in its token
            Expr::Block(b) => return Ok(parse_quote!(gm::#f(#b))),
            Expr::Array(a) => (a.elems.into_iter().collect::<Vec<_>>(), None),
            Expr::Index(ix) => match (*ix.expr, *ix.index) {
                (Expr::Array(a), Expr::Range(rg)) if rg.start.is_none() => (
                    a.elems.into_iter().collect(),
                    Some(*rg.end.ok_or("an unbounded slice of handles")?),
                ),
                _ => return Err(format!("gm::{f} of an unknown slice")),
            },
            _ => return Err(format!("gm::{f} of an unknown slice")),
        };
        let b = self.fresh("b");
        let n = self.fresh("n");
        let mut stmts: Vec<syn::Stmt> = vec![parse_quote!(let #b: u64 = gm::vec_new();)];
        if let Some(end) = &prefix {
            // `(n).max(0) as usize`, held as a u64 count
            let end = match end {
                Expr::Cast(c) => (*c.expr).clone(),
                e => e.clone(),
            };
            stmts.push(parse_quote!(let #n: u64 = (#end) as u64;));
        }
        for (i, e) in elems.into_iter().enumerate() {
            let push: syn::Stmt = if pairs {
                let Expr::Tuple(t) = e else {
                    return Err(format!("gm::{f} of an entry that is not a pair"));
                };
                let (k, v) = (&t.elems[0], &t.elems[1]);
                parse_quote!(gm::vec_push2(#b, #k, #v);)
            } else {
                parse_quote!(gm::vec_push(#b, #e);)
            };
            let i = i as u64;
            stmts.push(match prefix {
                None => push,
                Some(_) => parse_quote!(if #i < #n { #push }),
            });
        }
        Ok(parse_quote!({ #(#stmts)* gm::#f(#b) }))
    }

    /// `for pat in s.iter()` or `for (i, pat) in s.iter().enumerate()` over a slice
    /// `(handle, len)`, as a `while` loop reading each element with `gm::at`; with
    /// `gm::forall_walk(s)` for `s.iter()`, the first element and then the rest last first
    fn for_loop(&mut self, fl: &syn::ExprForLoop) -> R<Option<Expr>> {
        // the slice a walk reads and whether it walks first-then-reverse
        let walk = |e: &Expr| -> Option<(Expr, bool)> {
            match e {
                Expr::MethodCall(it) if it.method == "iter" && it.args.is_empty() => {
                    Some(((*it.receiver).clone(), false))
                }
                Expr::Call(c)
                    if callee(c).is_some_and(|p| {
                        p.ends_with(&["gm".to_string(), "forall_walk".to_string()])
                    }) && c.args.len() == 1 =>
                {
                    Some((c.args[0].clone(), true))
                }
                _ => None,
            }
        };
        let (recv, enumerate, reverse_rest) = match &*fl.expr {
            Expr::MethodCall(e) if e.method == "enumerate" && e.args.is_empty() => {
                match walk(&e.receiver) {
                    Some((r, rev)) => (r, true, rev),
                    None => return Ok(None),
                }
            }
            // `for &x in ms.0` over a member slice
            e if self.slice_field(e) => (e.clone(), false, false),
            e => match walk(e) {
                Some((r, rev)) => (r, false, rev),
                None => return Ok(None),
            },
        };
        let (index, elem) = match (&*fl.pat, enumerate) {
            (Pat::Tuple(t), true) if t.elems.len() == 2 => (Some(&t.elems[0]), &t.elems[1]),
            (p, false) => (None, p),
            _ => return Err("an enumerate loop that binds no pair".into()),
        };
        let elem = match elem {
            Pat::Reference(r) => &*r.pat,
            p => p,
        };
        let (s, i) = (self.fresh("s"), self.fresh("i"));
        let body = &fl.body;
        let mut head: Vec<syn::Stmt> = Vec::new();
        if let Some(Pat::Ident(ix)) = index {
            let ix = &ix.ident;
            head.push(parse_quote!(let #ix: u64 = #i;));
        }
        match elem {
            Pat::Ident(p) => {
                let p = &p.ident;
                if reverse_rest {
                    head.push(parse_quote!(let #p: u32 = gm::at(#s.0, if #i == 0 { 0 } else { #s.1 - #i });));
                } else {
                    head.push(parse_quote!(let #p: u32 = gm::at(#s.0, #i);));
                }
            }
            Pat::Wild(_) => {}
            _ => return Err("a loop over handles binding a pattern".into()),
        }
        Ok(Some(parse_quote!({
            let #s = #recv;
            let mut #i: u64 = 0;
            while #i < #s.1 {
                #(#head)*
                #i += 1;
                #body
            }
        })))
    }
}

impl VisitMut for Desugar {
    fn visit_item_fn_mut(&mut self, f: &mut syn::ItemFn) {
        // the trace module's decoder of a handle, which `v.handle(x)` replaces
        if f.sig.ident == "dyn_visit" {
            return;
        }
        visit_mut::visit_item_fn_mut(self, f);
    }

    fn visit_local_mut(&mut self, l: &mut syn::Local) {
        if let Pat::Type(pt) = &mut l.pat {
            // compared as tokens, as syn's types compare only with its extra-traits feature
            let ty = pt.ty.to_token_stream().to_string();
            let tokens = |t: syn::Type| t.to_token_stream().to_string();
            if ty == tokens(parse_quote!((&[u32], bool))) {
                if let Pat::Ident(i) = &*pt.pat {
                    self.slices.insert(i.ident.to_string());
                }
                *pt.ty = parse_quote!(((u32, u64), bool));
            } else if [
                tokens(parse_quote!(Vec<u32>)),
                tokens(parse_quote!(Vec<(u32, u32)>)),
            ]
            .contains(&ty)
            {
                *pt.ty = parse_quote!(u64);
            }
        }
        visit_mut::visit_local_mut(self, l);
    }

    fn visit_expr_mut(&mut self, e: &mut Expr) {
        visit_mut::visit_expr_mut(self, e);
        if self.err.is_some() {
            return;
        }
        let new: R<Option<Expr>> = match e {
            Expr::Call(c) => match callee(c).as_deref() {
                Some([m, name]) if m == "gm" && c.args.first().is_some_and(is_arena) => {
                    let args = c.args.iter().skip(1).cloned().collect();
                    self.gm_call(name, args).map(Some)
                }
                Some([v, n]) if v == "Vec" && n == "new" => Ok(Some(parse_quote!(gm::vec_new()))),
                Some([d, n]) if d == "Default" && n == "default" => Ok(Some(parse_quote!(0))),
                Some([n]) if n == "dyn_visit" && c.args.len() == 2 => {
                    let (x, v) = (&c.args[0], &c.args[1]);
                    Ok(Some(parse_quote!(#v.handle(#x))))
                }
                Some([r, n]) if r == "rt" && n == "fx_at" && c.args.len() == 2 => {
                    let (fx, i) = (&c.args[0], &c.args[1]);
                    let (a, b, z) = (self.fresh("fx"), self.fresh("fi"), self.fresh("z"));
                    // host/src/rt.rs's `fx_at`: splitmix64's finalizer over the pair
                    Ok(Some(parse_quote!({
                        let #a: u64 = #fx;
                        let #b: u64 = #i;
                        let mut #z: u64 = #a.wrapping_mul(0x9E37_79B9_7F4A_7C15u64)
                            ^ #b.wrapping_add(0xBF58_476D_1CE4_E5B9u64);
                        #z = (#z ^ (#z >> 30u32)).wrapping_mul(0xBF58_476D_1CE4_E5B9u64);
                        #z = (#z ^ (#z >> 27u32)).wrapping_mul(0x94D0_49BB_1331_11EBu64);
                        (#z ^ (#z >> 31u32)) | (1u64 << 63u32)
                    })))
                }
                _ => Ok(None),
            },
            Expr::MethodCall(mc) if mc.method == "push" && mc.args.len() == 1 => {
                let b = &mc.receiver;
                Ok(Some(match &mc.args[0] {
                    Expr::Tuple(t) if t.elems.len() == 2 => {
                        let (k, v) = (&t.elems[0], &t.elems[1]);
                        parse_quote!(gm::vec_push2(#b, #k, #v))
                    }
                    x => parse_quote!(gm::vec_push(#b, #x)),
                }))
            }
            Expr::MethodCall(mc)
                if matches!(
                    mc.method.to_string().as_str(),
                    "saturating_mul" | "saturating_add"
                ) && mc.args.len() == 1 =>
            {
                // the accumulators are i64; the product or sum of two fits in an i128
                let (a, b) = (&mc.receiver, &mc.args[0]);
                let op: syn::BinOp = if mc.method == "saturating_mul" {
                    parse_quote!(*)
                } else {
                    parse_quote!(+)
                };
                let p = self.fresh("p");
                Ok(Some(parse_quote!({
                    let #p: i128 = ((#a) as i128) #op ((#b) as i128);
                    (if #p > 9223372036854775807i128 {
                        9223372036854775807i128
                    } else if #p < -9223372036854775808i128 {
                        -9223372036854775808i128
                    } else {
                        #p
                    }) as i64
                })))
            }
            // `ms.0.len()` of a member slice: its length
            Expr::MethodCall(mc)
                if mc.method == "len" && mc.args.is_empty() && self.slice_field(&mc.receiver) =>
            {
                let s = &mc.receiver;
                Ok(Some(parse_quote!((#s).1)))
            }
            // `ms.0.get(i).copied().unwrap_or(d)`: the member at `i`, or `d` past the end
            Expr::MethodCall(un) if un.method == "unwrap_or" && un.args.len() == 1 => {
                match &*un.receiver {
                    Expr::MethodCall(cp) if cp.method == "copied" && cp.args.is_empty() => {
                        match &*cp.receiver {
                            Expr::MethodCall(g)
                                if g.method == "get"
                                    && g.args.len() == 1
                                    && self.slice_field(&g.receiver) =>
                            {
                                let (s, d) = (&g.receiver, &un.args[0]);
                                let i = match &g.args[0] {
                                    Expr::Cast(c) => (*c.expr).clone(),
                                    i => i.clone(),
                                };
                                let k = self.fresh("k");
                                Ok(Some(parse_quote!({
                                    let #k: u64 = (#i) as u64;
                                    if #k < (#s).1 { gm::at((#s).0, #k) } else { #d }
                                })))
                            }
                            _ => Ok(None),
                        }
                    }
                    _ => Ok(None),
                }
            }
            Expr::ForLoop(fl) => self.for_loop(fl),
            // `if !({ let (b, ok) = gm::get_bool(..); if !ok { ..; break; } b }) { .. }`: the
            // condition's statements, which may leave the enclosing loop, run before the `if`
            Expr::If(i) => Ok(cond_stmts(&mut i.cond).map(|stmts| parse_quote!({ #(#stmts)* #i }))),
            _ => Ok(None),
        };
        match new {
            Ok(Some(x)) => *e = x,
            Ok(None) => {}
            Err(why) => self.fail(why),
        }
    }
}
