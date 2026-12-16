//! SYMMETRY: the cfg's permutations of model values, closed into the group they generate
//! as TLC does (`tlc2/value/impl/MVPerms.java`, `permutationSubgroup`), and lowered per
//! group element to masked shifts and table lookups over the packed layout. `fingerprint`
//! hashes the least of a state and its images, which is constant on each orbit, so the
//! distinct states found are the orbits TLC's least-value representative finds, whatever
//! order either side compares in
//!
//! Permutations of disjoint sets of model values (`Permutations(A) \cup Permutations(B)`)
//! generate the direct product of their groups. When the images show that no factor moves a
//! bit another factor moves or reads (no variable holds values of both sets, say), the least
//! image under the product is each factor's least image in its own bits, so `canon` finds it
//! factor by factor, `|A|! + |B|!` images in place of `|A|! * |B|!`, with the same result to
//! the bit. Any coupling, down to one field whose position one set picks and whose value the
//! other remaps, keeps the whole group's images

use crate::ty::{Edge, KeySeg, Lay, Layout, Pos, Ty, clog2};
use crate::univ::Staged;
use crate::univ::{Lazy, R, Univ, Value};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::rc::Rc;
use warpspec_abi::FaultCause;
use warpspec_tlc_value::{Budget, DomainOrder, Items};

/// A permutation of model values; points it fixes are left out
pub type Perm = BTreeMap<String, String>;

/// Above this many group elements the per-state cost (one map per element) is too high
const MAX_GROUP: usize = 40320;

/// The adjacent transpositions of `vals`, which generate every permutation of it
pub fn generators(vals: &[Value]) -> R<Vec<Perm>> {
    let names: Vec<String> = vals
        .iter()
        .map(|v| match v {
            Value::Model(m) => Ok(m.to_string()),
            v => Err(format!("SYMMETRY permutes model values only, not {v}").into()),
        })
        .collect::<R<_>>()?;
    Ok(names
        .windows(2)
        .map(|w| Perm::from([(w[0].clone(), w[1].clone()), (w[1].clone(), w[0].clone())]))
        .collect())
}

/// A permutation given as a constant function from model values to model values
pub fn from_fun(f: &Value) -> R<Perm> {
    let g = f
        .stage_graph()
        .ok_or_else(|| format!("SYMMETRY: {f} is not a function"))?;
    // TLC takes a member that merges or leaves its domain as given, and then finds orbits
    // that are not ones, so only a bijection of the domain onto itself is taken
    let domain: BTreeSet<&Value> = g.iter().map(|(k, _)| k).collect();
    let image: BTreeSet<&Value> = g.iter().map(|(_, v)| v).collect();
    if domain != image || domain.len() != g.len() {
        return Err(format!("SYMMETRY: {f} is not a permutation of its domain").into());
    }
    let mut p = Perm::new();
    for (k, v) in g {
        match (k, v) {
            (Value::Model(a), Value::Model(b)) if a != b => {
                p.insert(a.to_string(), b.to_string());
            }
            (Value::Model(_), Value::Model(_)) => {}
            (k, v) => {
                return Err(
                    format!("SYMMETRY: {k} :> {v} does not map a model value to one").into(),
                );
            }
        }
    }
    Ok(p)
}

/// `a` after `b`: x -> a(b(x))
fn compose(a: &Perm, b: &Perm) -> Perm {
    let keys: BTreeSet<&String> = a.keys().chain(b.keys()).collect();
    let mut out = Perm::new();
    for k in keys {
        let mid = b.get(k).unwrap_or(k);
        let img = a.get(mid).unwrap_or(mid);
        if img != k {
            out.insert(k.clone(), img.clone());
        }
    }
    out
}

/// The group the generators generate, without the identity
pub fn group(gens: &[Perm]) -> R<Vec<Perm>> {
    let gens: Vec<&Perm> = gens.iter().filter(|p| !p.is_empty()).collect();
    let mut seen: BTreeSet<Perm> = gens.iter().map(|p| (*p).clone()).collect();
    let mut out: Vec<Perm> = seen.iter().cloned().collect();
    let mut frontier = out.clone();
    while !frontier.is_empty() {
        let mut next = Vec::new();
        for p in &frontier {
            for g in &gens {
                let q = compose(g, p);
                if !q.is_empty() && seen.insert(q.clone()) {
                    if seen.len() > MAX_GROUP {
                        return Err(format!("SYMMETRY group has over {MAX_GROUP} elements").into());
                    }
                    next.push(q);
                }
            }
        }
        out.extend(next.iter().cloned());
        frontier = next;
    }
    Ok(out)
}

/// `c` with every model value renamed by `p`
fn apply(c: &Value, p: &Perm) -> R<Value> {
    let b = Budget::OUTSIDE_EVAL;
    Ok(match c {
        warpspec_tlc_value::Value::LazyFun(_) => unreachable!("not constructed during staging"),
        Value::Model(m) => p
            .get(m.as_str())
            .cloned()
            .map_or_else(|| c.clone(), |name| Value::Model(m.renamed(name))),
        Value::Seq(xs, dom) => Value::Seq(
            xs.updated(b.try_collect(xs.iter().map(|x| apply(x, p)))?, b)?,
            *dom,
        ),
        Value::Rec(fs, form) => Value::Rec(
            fs.updated(
                b.try_collect(fs.iter().map(|(k, x)| Ok((k.clone(), apply(x, p)?))))?,
                b,
            )?,
            *form,
        ),
        Value::Fun(kv, dom) => {
            let entries = b.try_collect(
                kv.snapshot_iter()
                    .map(|(k, v)| Ok((apply(k, p)?, apply(v, p)?))),
            )?;
            // a renamed key can change the canonical slot, but never the order TLC has observed
            let graph = crate::stage::TlcOrder::default().tlc(|b| match kv.domain_order() {
                DomainOrder::Insertion | DomainOrder::Failed => Items::insertion_graph(entries, b),
                DomainOrder::Normalized => Items::normalized_graph(entries, b),
                DomainOrder::Unchecked => b.items(Items::normalized_graph(entries, b)?.to_vec()),
            })?;
            Value::Fun(graph, *dom)
        }
        Value::Set(xs) => Value::stage_listed(b.try_collect(xs.iter().map(|x| apply(x, p)))?),
        Value::Lazy(s) => Value::Lazy(s.described_like(apply_sym(s, p)?)),
        Value::Bool(_) | Value::Int(_) | Value::Str(_) => c.clone(),
    })
}

/// A described set with every model value in its parameters renamed by `p`, so that
/// `SUBSET {a}` and `[{a} -> BOOLEAN]` move with `a` the way their elements would
fn apply_sym(s: &Lazy, p: &Perm) -> R<Lazy> {
    Ok(match s {
        warpspec_tlc_value::Lazy::Cap(..)
        | warpspec_tlc_value::Lazy::Filter(_)
        | warpspec_tlc_value::Lazy::FailedFilter(..)
        | warpspec_tlc_value::Lazy::Unreduced(..) => unreachable!("not constructed during staging"),
        Lazy::Nat | Lazy::Int | Lazy::Strings | Lazy::Any | Lazy::Interval(..) => s.clone(),
        Lazy::Seq(x) => Lazy::Seq(apply(x, p)?),
        Lazy::FunSet(d, r) => Lazy::FunSet(apply(d, p)?, apply(r, p)?),
        Lazy::Subset(x) => Lazy::Subset(apply(x, p)?),
        Lazy::RecSet(fs) => Lazy::RecSet(
            fs.iter()
                .map(|(n, x)| Ok((n.clone(), apply(x, p)?)))
                .collect::<R<_>>()?,
        ),
        Lazy::Product(xs) => Lazy::Product(xs.iter().map(|x| apply(x, p)).collect::<R<_>>()?),
        Lazy::Union(sets) => Lazy::Union(apply(sets, p)?),
        Lazy::Cup(a, b, _) => Lazy::cup(apply(a, p)?, apply(b, p)?),
        Lazy::Held(_, x) => {
            let v = apply(x, p)?;
            let Value::Set(xs) = &v else { unreachable!() };
            Lazy::Held(xs.clone(), v)
        }
        Lazy::Diff(a, b) => Lazy::Diff(apply(a, p)?, apply(b, p)?),
        Lazy::Perms(b) => Lazy::Perms(apply(b, p)?),
    })
}

/// `t` without where its bounds came from: that changes what crossing a bound means, not how
/// a value is stored, so two leaves that differ only in it can trade bits
fn encoding(t: &Ty) -> Ty {
    match t {
        Ty::Dyn => Ty::Dyn,
        Ty::Int { lo, hi, .. } => Ty::Int {
            lo: *lo,
            hi: *hi,
            lo_e: Edge::Encoding,
            hi_e: Edge::Encoding,
        },
        Ty::Rec(fs) => Ty::Rec(fs.iter().map(|(n, t)| (n.clone(), encoding(t))).collect()),
        Ty::Var { shapes, fields } => Ty::Var {
            shapes: shapes.clone(),
            fields: fields
                .iter()
                .map(|(n, t)| (n.clone(), encoding(t)))
                .collect(),
        },
        Ty::Fun(kv) => Ty::Fun(kv.iter().map(|(k, t)| (k.clone(), encoding(t))).collect()),
        Ty::Seq { elem, cap, .. } => Ty::Seq {
            elem: Box::new(encoding(elem)),
            cap: *cap,
            cap_c: false,
        },
        Ty::Map { keys, val } => Ty::Map {
            keys: keys.clone(),
            val: Box::new(encoding(val)),
        },
        Ty::Bool | Ty::Enum(_) | Ty::Set(_) | Ty::Sparse { .. } => t.clone(),
    }
}

/// Self-comparability results shared across one pass over a layout
#[derive(Default)]
struct SymCache {
    feedback: Rc<crate::ctx::Feedback>,
    comparable: HashMap<*const Univ, bool>,
    comparable_dom: HashMap<*const Univ, bool>,
}

impl SymCache {
    /// Where each element of `u` goes under `p`, by index, using a cached hash index for `u`
    fn remap(&mut self, u: &Univ, p: &Perm, path: &str) -> R<Vec<usize>> {
        u.list
            .iter()
            .map(|x| {
                let y = apply(x, p)?;
                u.code_of(&y)?.ok_or_else(|| {
                    self.feedback.want(u, &y);
                    format!(
                        "{path}: holds {x} but not its symmetric image {y}, so SYMMETRY does not apply"
                    ).into()
                })
            })
            .collect()
    }

    fn univ_comparable(&mut self, u: &Univ) -> bool {
        *self
            .comparable
            .entry(u as *const Univ)
            .or_insert_with(|| <crate::stage::Gen>::cvs_compare(u.list.iter()))
    }

    fn univ_comparable_dom(&mut self, u: &Univ) -> bool {
        *self
            .comparable_dom
            .entry(u as *const Univ)
            .or_insert_with(|| <crate::stage::Gen>::cvs_compare_dom(u.list.iter()))
    }

    fn ty_self_comparable(&mut self, t: &Ty) -> bool {
        match t {
            Ty::Int { .. } | Ty::Bool | Ty::Dyn => true,
            Ty::Enum(u) | Ty::Set(u) => self.univ_comparable(u),
            Ty::Seq { elem, .. } | Ty::Sparse { elem, .. } => self.ty_self_comparable(elem),
            Ty::Rec(fs) => fs.iter().all(|(_, ft)| self.ty_self_comparable(ft)),
            Ty::Fun(kv) => {
                <crate::stage::Gen>::cvs_compare_dom(kv.iter().map(|(k, _)| k))
                    && kv.iter().all(|(_, vt)| self.ty_self_comparable(vt))
            }
            Ty::Map { keys, val } => self.univ_comparable_dom(keys) && self.ty_self_comparable(val),
            Ty::Var { shapes, fields } => {
                shapes.list.iter().all(|sh| {
                    matches!(sh, Value::Set(ns) if ns.iter().all(|n| matches!(n, Value::Str(_))))
                        || matches!(sh, Value::Model(m) if crate::univ::model_type(m).is_none())
                }) && fields.iter().all(|(_, ft)| self.ty_self_comparable(ft))
            }
        }
    }
}

fn is_id(m: &[usize]) -> bool {
    m.iter().enumerate().all(|(i, j)| i == *j)
}

/// A test on the source state that a remapped field is present: the code at (word, bit,
/// width) is one of the bits of `mask`. A sequence position past the length and a field
/// a variant record's shape lacks are packed as zero bits, which must stay zero in the
/// image rather than be remapped as if they held the code 0
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct Cond {
    w: usize,
    off: u32,
    width: u32,
    mask: u64,
}

/// The bits of a packed value, lowest first: one field, or one per word the value crosses
/// when it is part of a sequence wider than a word (`Lay::Wide`). A value of at most 64 bits
/// crosses at most one word boundary, so it has at most two
#[derive(Clone, Debug)]
struct Span {
    parts: Vec<Pos>,
}

impl Span {
    fn one(p: Pos) -> Span {
        Span { parts: vec![p] }
    }

    fn width(&self) -> u32 {
        self.parts.iter().map(|p| p.width).sum()
    }

    /// The part holding the low bits
    fn lo(&self) -> Pos {
        self.parts[0]
    }

    /// The part holding the high bits of a field that crosses a word boundary
    fn hi(&self) -> Option<Pos> {
        self.parts.get(1).copied()
    }

    /// The field holding the `width` bits at `off`, which must not cross a word boundary
    fn piece(&self, off: u32, width: u32, path: &str) -> R<Pos> {
        match sub(self, off, width).parts[..] {
            [p] => Ok(p),
            _ => Err(format!(
                "{path}: SYMMETRY tests a field that crosses the word boundary of a sequence wider than a word, which is not supported"
            ).into()),
        }
    }
}

/// A field read from the source state, remapped through a table, and written to the image,
/// when every one of `conds` holds: the table's value shifted right by `dshr`, so a value
/// split across two destination fields is written as two lookups
struct Look {
    src: Span,
    dst: Pos,
    dshr: u32,
    tab: u32,
    conds: Vec<Cond>,
}

/// The image of one group element over the packed layout: bit runs copied by a shift, which
/// merge into one masked shift per (source word, destination word, distance), and fields
/// remapped through tables
struct Emit<'b> {
    p: &'b Perm,
    /// (destination word, source word, distance) -> the source bits moved that far
    shifts: BTreeMap<(usize, usize, i32), u64>,
    looks: Vec<Look>,
    /// handles into the interned arena, permuted there (`tab` unused)
    dyns: Vec<Look>,
    /// remap tables, flat, shared across fields and elements by contents
    tables: &'b mut HashMap<Vec<u64>, u32>,
    flat: &'b mut Vec<u64>,
    /// the sparse sets whose slots the image must sort again: (member count, slots), each in
    /// the image
    sorts: Vec<(Pos, Vec<Pos>)>,
    /// shared caches across group elements
    cache: &'b mut SymCache,
    /// per-element remap cache, keyed by `Univ` identity
    remaps: HashMap<*const Univ, Rc<Vec<usize>>>,
    /// per-element table offset cache, keyed by `(Univ, field width)`
    univ_tables: HashMap<(*const Univ, u32), (u32, bool)>,
}

/// The `width` bits at `off` within the field at `p`
fn at(p: &Pos, off: u32, width: u32) -> Pos {
    Pos {
        id: p.id,
        w: p.w,
        off: p.off + off,
        width,
    }
}

/// The `width` bits at `off` within the value at `s`
fn sub(s: &Span, off: u32, width: u32) -> Span {
    let mut parts = Vec::new();
    let mut base = 0;
    for p in &s.parts {
        let end = base + p.width;
        let (lo, hi) = (off.max(base), (off + width).min(end));
        if lo < hi {
            parts.push(at(p, lo - base, hi - lo));
        }
        base = end;
    }
    if parts.is_empty() {
        // no bits, which have nothing to move
        parts.push(at(&s.parts[0], 0, 0));
    }
    Span { parts }
}

/// Where each part of `s` ends, as offsets within the value
fn ends(s: &Span) -> impl Iterator<Item = u32> + '_ {
    s.parts.iter().scan(0, |end, p| {
        *end += p.width;
        Some(*end)
    })
}

impl Emit<'_> {
    /// Cached remap of `u` under `self.p`
    fn remap(&mut self, u: &Univ, path: &str) -> R<Rc<Vec<usize>>> {
        let key = u as *const Univ;
        if let Some(m) = self.remaps.get(&key) {
            return Ok(Rc::clone(m));
        }
        let m = Rc::new(self.cache.remap(u, self.p, path)?);
        self.remaps.insert(key, Rc::clone(&m));
        Ok(m)
    }

    /// Cached table offset for remapping `u` in a `width`-bit field under `self.p`
    fn table_for(&mut self, u: &Univ, m: &[usize], width: u32) -> (u32, bool) {
        let key = (u as *const Univ, width);
        if let Some(&res) = self.univ_tables.get(&key) {
            return res;
        }
        let res = self.table(m, width);
        self.univ_tables.insert(key, res);
        res
    }

    /// Copies the bits of `a` into `b`, which has as many, split wherever either is
    fn copy(&mut self, a: &Span, b: &Span) {
        let n = a.width();
        let mut cuts: Vec<u32> = [0, n]
            .into_iter()
            .chain(ends(a))
            .chain(ends(b))
            .filter(|&c| c <= n)
            .collect();
        cuts.sort_unstable();
        cuts.dedup();
        for c in cuts.windows(2) {
            let (x, y) = (sub(a, c[0], c[1] - c[0]), sub(b, c[0], c[1] - c[0]));
            self.copy_pos(&x.lo(), &y.lo());
        }
    }

    fn copy_pos(&mut self, a: &Pos, b: &Pos) {
        if a.width == 0 {
            return;
        }
        let d = b.off as i32 - a.off as i32;
        *self.shifts.entry((b.w, a.w, d)).or_default() |= crate::stage::mask(a.width) << a.off;
    }

    /// Looks the field at `a` up in table `tab` and writes the value to `b`, a part at a time
    /// when `b` is split
    fn look(&mut self, a: &Span, b: &Span, tab: u32, conds: Vec<Cond>) {
        // a table lists every code of its field, which is so narrow it crosses at most one
        // word boundary
        debug_assert!(
            a.parts.len() <= 2,
            "a looked-up field in {} parts",
            a.parts.len()
        );
        let mut dshr = 0;
        for &dst in &b.parts {
            self.looks.push(Look {
                src: a.clone(),
                dst,
                dshr,
                tab,
                conds: conds.clone(),
            });
            dshr += dst.width;
        }
    }

    /// Offset of the table mapping each code of a `width`-bit field through `m`, and whether
    /// it maps 0 to itself
    fn table(&mut self, m: &[usize], width: u32) -> (u32, bool) {
        // padded to every code the field can hold, so a lookup never goes out of bounds
        let mut v: Vec<u64> = (0..1u64 << width).collect();
        for (i, j) in m.iter().enumerate() {
            v[i] = *j as u64;
        }
        let zero = v[0] == 0;
        if let Some(o) = self.tables.get(&v) {
            return (*o, zero);
        }
        let o = self.flat.len() as u32;
        self.flat.extend(&v);
        self.tables.insert(v, o);
        (o, zero)
    }

    /// Whether `p` leaves every value of `t` unchanged; an error when it takes some value of
    /// `t` outside `t`. Every part is checked, a zero-width one included, since a part `p`
    /// fixes can still be one whose image is missing
    fn fixed(&mut self, t: &Ty, path: &str) -> R<bool> {
        Ok(match t {
            // a handle's value is only in the arena, which `canon` permutes at run time
            Ty::Dyn => false,
            Ty::Int { .. } | Ty::Bool => true,
            Ty::Enum(u) | Ty::Set(u) => is_id(&self.remap(u, path)?),
            // a shape that is a model value, rather than a field set, moves with its image
            Ty::Var { shapes, fields } => {
                let mut all = is_id(&self.remap(shapes, path)?);
                for (n, t) in fields {
                    all &= self.fixed(t, &format!("{path}.{n}"))?;
                }
                all
            }
            Ty::Rec(fs) => {
                let mut all = true;
                for (n, t) in fs {
                    all &= self.fixed(t, &format!("{path}.{n}"))?;
                }
                all
            }
            Ty::Fun(kv) => {
                let mut all = true;
                for (k, t) in kv {
                    let k2 = apply(k, self.p)?;
                    let Some((_, target)) = kv.iter().find(|(k, _)| k.same_runtime_identity(&k2))
                    else {
                        return Err(format!(
                            "{path}: domain holds {k} but not its symmetric image {k2}"
                        )
                        .into());
                    };
                    // a singleton range takes no bits, but its value can still change
                    if k2 != *k && encoding(t) != encoding(target) {
                        return Err(format!(
                            "{path}[{k}]: its type differs from its symmetric image's ({t:?} against {target:?}), so SYMMETRY does not apply"
                        ).into());
                    }
                    all &= k2 == *k;
                    all &= self.fixed(t, &format!("{path}[{k}]"))?;
                }
                all
            }
            Ty::Map { keys, val } => is_id(&self.remap(keys, path)?) && self.fixed(val, path)?,
            // a sequence bounded to length 0 is only `<<>>`, so its element type holds nothing
            Ty::Seq { cap: Some(0), .. } => true,
            Ty::Seq { elem, .. } | Ty::Sparse { elem, .. } => self.fixed(elem, path)?,
        })
    }

    /// Whether the image of a value of type `t` reads the conditions `leaf` is given: whether
    /// a lookup in it could turn the zero bits of an absent value into nonzero ones. Shifts,
    /// and a set's moved bits, keep zero bits zero, and so does a table that maps 0 to itself
    fn reads_conds(&mut self, t: &Ty, path: &str) -> R<bool> {
        if t.width()? == 0 || self.fixed(t, path)? {
            return Ok(false);
        }
        Ok(match t {
            Ty::Int { .. } | Ty::Bool | Ty::Set(_) => false,
            // the image of handle 0 is some other value's handle
            Ty::Dyn => true,
            Ty::Enum(u) => self.remap(u, path)?.first().is_some_and(|&j| j != 0),
            Ty::Var { shapes, fields } => {
                let mut any = self.remap(shapes, path)?.first().is_some_and(|&j| j != 0);
                for (n, t) in fields {
                    any |= self.reads_conds(t, &format!("{path}.{n}"))?;
                }
                any
            }
            Ty::Rec(fs) => {
                let mut any = false;
                for (n, t) in fs {
                    any |= self.reads_conds(t, &format!("{path}.{n}"))?;
                }
                any
            }
            Ty::Fun(kv) => {
                let mut any = false;
                for (k, t) in kv {
                    any |= self.reads_conds(t, &format!("{path}[{k}]"))?;
                }
                any
            }
            Ty::Seq { elem, .. } | Ty::Sparse { elem, .. } => self.reads_conds(elem, path)?,
            // `leaf` refuses a map it would have to remap
            Ty::Map { .. } => false,
        })
    }

    /// Whether every two values of `t` compare in TLC without an error; refused when
    /// permuting states under SYMMETRY could compare incomparable types where packed `canon`
    /// would silently order their bit patterns
    fn check_comparable_ty(&mut self, t: &Ty, path: &str) -> R<()> {
        if !self.cache.ty_self_comparable(t) {
            return Err(format!(
                "{path}: SYMMETRY may compare values of incomparable types in TLC, which the packed canonicalizer does not reproduce"
            ).into());
        }
        Ok(())
    }

    /// Moves the image of the value of type `t` packed at `a` into `b`, inside one leaf;
    /// `conds` say when the value is present at all, and `moved` whether an enclosing
    /// container already moves this value to a different slot under `self.p`
    fn leaf(
        &mut self,
        t: &Ty,
        a: &Span,
        b: &Span,
        conds: &[Cond],
        moved: bool,
        path: &str,
    ) -> R<()> {
        // a zero-width value has no bits to move, but its type must still hold its image
        let fixed = self.fixed(t, path)?;
        if moved {
            self.check_comparable_ty(t, path)?;
        }
        if fixed || a.width() == 0 {
            self.copy(a, b);
            return Ok(());
        }
        match t {
            Ty::Int { .. } | Ty::Bool => self.copy(a, b),
            Ty::Dyn => {
                // a handle is read and written whole, so it must not cross a word boundary
                let src = Span::one(a.piece(0, a.width(), path)?);
                let dst = b.piece(0, b.width(), path)?;
                self.dyns.push(Look {
                    src,
                    dst,
                    dshr: 0,
                    tab: 0,
                    conds: conds.to_vec(),
                });
            }
            Ty::Enum(u) => {
                self.check_comparable_ty(t, path)?;
                let m = self.remap(u, path)?;
                let (tab, zero) = self.table_for(u, &m, a.width());
                // absent bits are zero, and a table that keeps 0 keeps them so
                let conds = if zero { Vec::new() } else { conds.to_vec() };
                self.look(a, b, tab, conds);
            }
            Ty::Set(u) => {
                self.check_comparable_ty(t, path)?;
                let m = self.remap(u, path)?;
                for (i, &j) in m.iter().enumerate() {
                    self.copy(&sub(a, i as u32, 1), &sub(b, j as u32, 1));
                }
            }
            Ty::Rec(fs) => {
                let mut off = 0;
                for (n, ft) in fs {
                    let fw = ft.width()?;
                    let (x, y) = (sub(a, off, fw), sub(b, off, fw));
                    self.leaf(ft, &x, &y, conds, moved, &format!("{path}.{n}"))?;
                    off += fw;
                }
            }
            Ty::Fun(kv) => {
                let mut offs = Vec::with_capacity(kv.len());
                let mut off = 0;
                for (_, ft) in kv {
                    offs.push(off);
                    off += ft.width()?;
                }
                for (i, (k, ft)) in kv.iter().enumerate() {
                    let k2 = apply(k, self.p)?;
                    let j = kv
                        .iter()
                        .position(|(k, _)| k.same_runtime_identity(&k2))
                        .ok_or_else(|| {
                            format!("{path}: domain holds {k} but not its symmetric image {k2}")
                        })?;
                    let fw = ft.width()?;
                    let (x, y) = (sub(a, offs[i], fw), sub(b, offs[j], fw));
                    self.leaf(ft, &x, &y, conds, moved || i != j, &format!("{path}[{k}]"))?;
                }
            }
            Ty::Seq {
                elem,
                cap: Some(cap),
                ..
            } => {
                let lw = clog2(*cap as u128 + 1);
                let ew = elem.width()?;
                self.copy(&sub(a, 0, lw), &sub(b, 0, lw));
                if ew == 0 {
                    // only the length is stored, and `fixed` has checked the elements' images
                    return Ok(());
                }
                // a sequence that fits one word holds fewer than 64 nonzero-width elements, so
                // every length code has a bit in the mask; a wider one may not, and needs the
                // test only where a lookup could turn an absent element's zero bits nonzero
                if *cap >= 64 && self.reads_conds(elem, path)? {
                    return Err(format!(
                        "{path}: SYMMETRY remaps the elements of a sequence of up to {cap} elements, over the 63 whose presence it can test"
                    ).into());
                }
                let len = a.piece(0, lw, path)?;
                for i in 0..*cap as u32 {
                    let longer =
                        (i as u64 + 1..=(*cap as u64).min(63)).fold(0u64, |m, n| m | 1 << n);
                    let mut c = conds.to_vec();
                    c.push(Cond {
                        w: len.w,
                        off: len.off,
                        width: lw,
                        mask: longer,
                    });
                    let off = lw + ew * i;
                    let (x, y) = (sub(a, off, ew), sub(b, off, ew));
                    self.leaf(elem, &x, &y, &c, moved, &format!("{path}[{}]", i + 1))?;
                }
            }
            Ty::Seq { .. } => {
                return Err(format!("{path}: a sequence without a length bound").into());
            }
            Ty::Map { .. } => {
                return Err(format!(
                    "{path}: SYMMETRY over a function whose domain varies, held in another value, is not supported"
                ).into());
            }
            // a permuted member would move to another slot to keep the slots sorted, which
            // no per-leaf table does
            Ty::Sparse { .. } => {
                return Err(format!(
                    "{path}: SYMMETRY permutes the members of a sparse set, which is not supported"
                )
                .into());
            }
            Ty::Var { shapes, fields } => {
                let sw = clog2(shapes.len() as u128);
                let m = self.remap(shapes, path)?;
                let shape_moved = !is_id(&m);
                if shape_moved {
                    self.check_comparable_ty(t, path)?;
                }
                if !shape_moved {
                    self.copy(&sub(a, 0, sw), &sub(b, 0, sw));
                } else {
                    // a shape that is a symmetric model value takes its image's index, as
                    // an enum's code does; field sets name strings, which stay put
                    let (tab, zero) = self.table_for(shapes, &m, sw);
                    let conds = if zero { Vec::new() } else { conds.to_vec() };
                    self.look(&sub(a, 0, sw), &sub(b, 0, sw), tab, conds);
                }
                let mut off = sw;
                for (n, ft) in fields {
                    let fw = ft.width()?;
                    let has: Vec<bool> = shapes
                        .list
                        .iter()
                        .map(|s| {
                            s.elems().is_ok_and(|xs| {
                                xs.iter().any(|x| matches!(x, Value::Str(k) if k == n))
                            })
                        })
                        .collect();
                    let mut c = conds.to_vec();
                    let path_n = format!("{path}.{n}");
                    // an absent field's zero bits stay zero under a shift or a table that
                    // keeps 0, so only a field remapped through another table needs the test
                    // that it is present
                    if has.iter().any(|h| !h) && self.reads_conds(ft, &path_n)? {
                        if shapes.len() > 64 {
                            return Err(format!(
                                "{path}: SYMMETRY permutes field {n} of a record with over 64 shapes, which is not supported"
                            ).into());
                        }
                        let mask = has
                            .iter()
                            .enumerate()
                            .filter(|(_, h)| **h)
                            .fold(0u64, |m, (i, _)| m | 1 << i);
                        let tag = a.piece(0, sw, path)?;
                        c.push(Cond {
                            w: tag.w,
                            off: tag.off,
                            width: sw,
                            mask,
                        });
                    }
                    let (x, y) = (sub(a, off, fw), sub(b, off, fw));
                    self.leaf(ft, &x, &y, &c, moved || shape_moved, &path_n)?;
                    off += fw;
                }
            }
        }
        Ok(())
    }

    /// The image of each member of a sparse set of members of type `t`, from slot `ps[i]`
    /// into `qs[i]`. A slot holds a member's order key, whose leaves are the code's in
    /// another order (`Ty::key_perm`), so the member's image is built over its code as
    /// `leaf` builds any value's, and each bit it moves, and each field it looks up, is then
    /// placed where the key holds it. An empty slot's lookups can write nonzero bits, which
    /// the image clears when it sorts the slots
    fn sparse(&mut self, t: &Ty, ps: &[Pos], qs: &[Pos], path: &str) -> R<()> {
        let cw = t.width()?;
        // the key bit of each code bit
        let mut kb = vec![None; cw as usize];
        // the key bits a set's member count takes, which no code bit does
        let mut counts = Vec::new();
        for (seg, d) in t.key_perm()? {
            match seg {
                KeySeg::Bits { off, w } => {
                    for k in 0..w {
                        kb[(off + k) as usize] = Some(d + k);
                    }
                }
                // a member's bit lands reversed, and complemented, which a permutation of
                // the members' bits keeps; the count above them stays as it is
                KeySeg::Set { off, n } => {
                    for i in 0..n {
                        kb[(off + i) as usize] = Some(d + n - 1 - i);
                    }
                    counts.push((d + n, seg.width() - n));
                }
            }
        }
        let key = |b: u32| -> R<u32> {
            kb.get(b as usize).copied().flatten().ok_or_else(|| {
                format!("{path}: bit {b} of a member is not in its order key").into()
            })
        };
        // a field the key holds in a run of bits, as the code does
        let run = |p: &Pos| -> R<u32> {
            let d = key(p.off)?;
            for k in 1..p.width {
                if key(p.off + k)? != d + k {
                    return Err(format!(
                        "{path}: SYMMETRY remaps a field of a member that its order key does not hold whole"
                    ).into());
                }
            }
            Ok(d)
        };
        let code = Span::one(Pos {
            id: 0,
            w: 0,
            off: 0,
            width: cw,
        });
        let mut e = Emit {
            p: self.p,
            shifts: BTreeMap::new(),
            looks: Vec::new(),
            dyns: Vec::new(),
            tables: &mut *self.tables,
            flat: &mut *self.flat,
            sorts: Vec::new(),
            cache: &mut *self.cache,
            remaps: HashMap::new(),
            univ_tables: HashMap::new(),
        };
        e.leaf(t, &code, &code, &[], true, path)?;
        // a handle's image is computed in the arena, whose order keys the slots cannot sort
        if !e.dyns.is_empty() {
            return Err(format!(
                "{path}: SYMMETRY over a sparse set of interned values is not supported"
            )
            .into());
        }
        let (shifts, looks) = (e.shifts, e.looks);
        for (a, b) in ps.iter().zip(qs) {
            for (&(_, _, d), &mask) in &shifts {
                for bit in (0..64).filter(|i| mask >> i & 1 != 0) {
                    let to = (bit as i32 + d) as u32;
                    self.copy_pos(&at(a, key(bit)?, 1), &at(b, key(to)?, 1));
                }
            }
            for &(off, w) in &counts {
                self.copy_pos(&at(a, off, w), &at(b, off, w));
            }
            for l in &looks {
                let mut conds = Vec::with_capacity(l.conds.len());
                for c in &l.conds {
                    let p = Pos {
                        id: 0,
                        w: 0,
                        off: c.off,
                        width: c.width,
                    };
                    conds.push(Cond {
                        w: a.w,
                        off: a.off + run(&p)?,
                        ..*c
                    });
                }
                self.looks.push(Look {
                    src: Span::one(at(a, run(&l.src.lo())?, l.src.lo().width)),
                    dst: at(b, run(&l.dst)?, l.dst.width),
                    dshr: 0,
                    tab: l.tab,
                    conds,
                });
            }
        }
        Ok(())
    }

    /// Moves the image of the value at `src` into `dst`, which has the same type
    fn mv(&mut self, src: &Lay, dst: &Lay, moved: bool, path: &str) -> R<()> {
        match (src, dst) {
            // a field and its image can have different encodings (bounds inferred per
            // argument, say 0..2 at f[a] and 1..3 at f[b]); copying bits between them would
            // give symmetric states different images, so they must be stored the same way
            (Lay::Leaf(_, t), Lay::Leaf(_, t2)) if encoding(t) != encoding(t2) => {
                return Err(format!(
                    "{path}: its type differs from its symmetric image's ({t:?} against {t2:?}), so SYMMETRY does not apply"
                ).into());
            }
            (Lay::Sparse(t, ..), Lay::Sparse(t2, ..)) if encoding(t) != encoding(t2) => {
                return Err(format!(
                    "{path}: its type differs from its symmetric image's ({t:?} against {t2:?}), so SYMMETRY does not apply"
                ).into());
            }
            (Lay::Set(u, _), Lay::Set(u2, _)) if u != u2 => {
                return Err(format!(
                    "{path}: a set over a different universe than its symmetric image's, so SYMMETRY does not apply"
                ).into());
            }
            (Lay::Rec(fs), Lay::Rec(gs))
                if fs.len() != gs.len() || fs.iter().zip(gs).any(|((n, _), (m, _))| n != m) =>
            {
                return Err(format!(
                    "{path}: record fields differ from its symmetric image's, so SYMMETRY does not apply"
                ).into());
            }
            (Lay::Leaf(a, t), Lay::Leaf(b, _)) => {
                self.leaf(t, &Span::one(*a), &Span::one(*b), &[], moved, path)?
            }
            (Lay::Wide(ps, t), Lay::Wide(qs, t2)) => {
                if encoding(t) != encoding(t2) {
                    return Err(format!(
                        "{path}: its type differs from its symmetric image's ({t:?} against {t2:?}), so SYMMETRY does not apply"
                    ).into());
                }
                let (a, b) = (Span { parts: ps.clone() }, Span { parts: qs.clone() });
                self.leaf(t, &a, &b, &[], moved, path)?;
            }
            (Lay::Set(u, ps), Lay::Set(_, qs)) => {
                let m = self.remap(u, path)?;
                if (moved || !is_id(&m)) && !self.cache.univ_comparable(u) {
                    return Err(format!(
                        "{path}: SYMMETRY may compare sets with incomparable elements in TLC, which the packed canonicalizer does not reproduce"
                    ).into());
                }
                for (i, j) in m.iter().enumerate() {
                    let a = at(&ps[i / 64], (i % 64) as u32, 1);
                    let b = at(&qs[j / 64], (j % 64) as u32, 1);
                    self.copy_pos(&a, &b);
                }
            }
            (Lay::Map { keys: u, .. }, Lay::Map { keys: u2, .. }) if u != u2 => {
                return Err(format!(
                    "{path}: a function over different keys than its symmetric image's, so SYMMETRY does not apply"
                ).into());
            }
            // values copy bit for bit, so both maps must store them the same way
            (Lay::Map { val: t, .. }, Lay::Map { val: t2, .. }) if encoding(t) != encoding(t2) => {
                return Err(format!(
                    "{path}: its values' type differs from its symmetric image's ({t:?} against {t2:?}), so SYMMETRY does not apply"
                ).into());
            }
            (
                Lay::Map {
                    keys,
                    dom,
                    vals,
                    val,
                },
                Lay::Map {
                    dom: dom2,
                    vals: vals2,
                    ..
                },
            ) => {
                // a key's domain bit and value move to its image's; a value is remapped only
                // where its key is present, so an absent key's zero bits stay zero
                let m = self.remap(keys, path)?;
                let fixed = val.width()? == 0 || self.fixed(val, path)?;
                if moved || !is_id(&m) || !fixed {
                    if !self.cache.univ_comparable_dom(keys) {
                        return Err(format!(
                            "{path}: SYMMETRY may compare functions with incomparable domain keys in TLC, which the packed canonicalizer does not reproduce"
                        ).into());
                    }
                    self.check_comparable_ty(val, path)?;
                }
                let tab = match (fixed, val) {
                    (true, _) => None,
                    (false, Ty::Enum(u)) => {
                        let r = self.remap(u, path)?;
                        Some(self.table_for(u, &r, val.width()?))
                    }
                    (false, t) => {
                        return Err(format!(
                            "{path}: SYMMETRY over function values of {t:?} is not supported"
                        )
                        .into());
                    }
                };
                let bit = |ps: &[Pos], i: usize| at(&ps[i / 64], (i % 64) as u32, 1);
                for (i, j) in m.iter().enumerate() {
                    let (a, b) = (bit(dom, i), bit(dom2, *j));
                    self.copy_pos(&a, &b);
                    let Some((tab, zero)) = tab else {
                        self.copy_pos(&vals[i], &vals2[*j]);
                        continue;
                    };
                    // the value is looked up only where its key's domain bit is 1, unless the
                    // table keeps an absent value's 0
                    let conds = if zero {
                        Vec::new()
                    } else {
                        vec![Cond {
                            w: a.w,
                            off: a.off,
                            width: 1,
                            mask: 1 << 1,
                        }]
                    };
                    self.looks.push(Look {
                        src: Span::one(vals[i]),
                        dst: vals2[*j],
                        dshr: 0,
                        tab,
                        conds,
                    });
                }
            }
            (Lay::Sparse(t, n, ps), Lay::Sparse(_, m, qs)) => {
                self.copy_pos(n, m);
                let fixed = self.fixed(t, path)?;
                if moved || !fixed {
                    self.check_comparable_ty(t, path)?;
                }
                if fixed {
                    for (a, b) in ps.iter().zip(qs) {
                        self.copy_pos(a, b);
                    }
                } else {
                    let Ty::Sparse { elem, .. } = &**t else {
                        return Err(format!("{path}: a sparse set's layout of {t:?}").into());
                    };
                    self.sparse(elem, ps, qs, path)?;
                    // a permuted member's key can land anywhere among the others', so the
                    // image sorts its slots again
                    self.sorts.push((*m, qs.clone()));
                }
            }
            (Lay::Rec(fs), Lay::Rec(gs)) => {
                for ((n, a), (_, b)) in fs.iter().zip(gs) {
                    self.mv(a, b, moved, &format!("{path}.{n}"))?;
                }
            }
            (Lay::Fun(kv), Lay::Fun(kv2)) => {
                for (k, a) in kv {
                    let k2 = apply(k, self.p)?;
                    let b = kv2
                        .iter()
                        .find(|(k, _)| k.same_runtime_identity(&k2))
                        .map(|(_, l)| l)
                        .ok_or_else(|| {
                            format!("{path}: domain holds {k} but not its symmetric image {k2}")
                        })?;
                    self.mv(a, b, moved || k2 != *k, &format!("{path}[{k}]"))?;
                }
            }
            _ => return Err(format!("{path}: layouts differ under SYMMETRY").into()),
        }
        Ok(())
    }
}

/// The tables `canon` walks, grouped by (group element, destination word)
#[derive(Default)]
struct Tables {
    /// where each group's masked shifts start; one more entry than there are groups
    shift_at: Vec<usize>,
    /// (source word, left shift, right shift, source mask)
    shifts: Vec<(usize, u32, u32, u64)>,
    look_at: Vec<usize>,
    looks: Vec<LookRow>,
    dyn_at: Vec<usize>,
    /// (source word, source bit, destination bit, first condition, end)
    dyns: Vec<(usize, u32, u32, usize, usize)>,
    conds: Vec<Cond>,
    cond_ix: HashMap<Vec<Cond>, usize>,
    /// the sparse sets the image sorts, by the id of their member count's field
    sorts: BTreeMap<usize, (Pos, Vec<Pos>)>,
}

/// One table lookup as `canon` reads it
struct LookRow {
    src: Span,
    dst: Pos,
    dshr: u32,
    tab: u32,
    c0: usize,
    c1: usize,
}

impl Tables {
    /// The range of `cs` in the flat condition list, shared by every look with the same list
    fn conds(&mut self, cs: &[Cond]) -> (usize, usize) {
        if cs.is_empty() {
            return (0, 0);
        }
        let at = match self.cond_ix.get(cs) {
            Some(&at) => at,
            None => {
                let at = self.conds.len();
                self.conds.extend_from_slice(cs);
                self.cond_ix.insert(cs.to_vec(), at);
                at
            }
        };
        (at, at + cs.len())
    }

    fn push(&mut self, e: &Image, words: usize) {
        for w in 0..words {
            self.shift_at.push(self.shifts.len());
            self.look_at.push(self.looks.len());
            self.dyn_at.push(self.dyns.len());
            for (&(_, sw, d), &mask) in e.shifts.range((w, 0, i32::MIN)..=(w, usize::MAX, i32::MAX))
            {
                let (l, r) = if d >= 0 {
                    (d as u32, 0)
                } else {
                    (0, d.unsigned_abs())
                };
                self.shifts.push((sw, l, r, mask));
            }
            for l in e.looks.iter().filter(|l| l.dst.w == w) {
                let (c0, c1) = self.conds(&l.conds);
                self.looks.push(LookRow {
                    src: l.src.clone(),
                    dst: l.dst,
                    dshr: l.dshr,
                    tab: l.tab,
                    c0,
                    c1,
                });
            }
            for l in e.dyns.iter().filter(|l| l.dst.w == w) {
                let (c0, c1) = self.conds(&l.conds);
                self.dyns
                    .push((l.src.lo().w, l.src.lo().off, l.dst.off, c0, c1));
            }
        }
        for (n, slots) in &e.sorts {
            self.sorts.entry(n.id).or_insert((*n, slots.clone()));
        }
    }

    /// Whether some lookup reads or writes a field in two parts, or some image must sort a
    /// sparse set's slots, which only the extended `canon` does
    fn extended(&self) -> bool {
        !self.sorts.is_empty()
            || self
                .looks
                .iter()
                .any(|l| l.src.hi().is_some() || l.dshr != 0)
    }
}

fn row<T: std::fmt::Debug>(xs: impl IntoIterator<Item = T>) -> String {
    xs.into_iter()
        .map(|x| format!("{x:?}"))
        .collect::<Vec<_>>()
        .join(", ")
}

/// A `const` array of `items`, or of the single `zero` when there are none: the `_AT` bounds
/// never reach that entry, and the C-family lowerings have no type for an empty array
fn table_const(name: &str, ty: &str, items: Vec<String>, zero: &str) -> String {
    let items = if items.is_empty() {
        vec![zero.to_string()]
    } else {
        items
    };
    format!(
        "const {name}: [{ty}; {}] = [{}];\n",
        items.len(),
        items.join(", ")
    )
}

/// Rust source for `canon`, the least of a state and its images under `group`. Each image
/// is a few masked shifts and table lookups per word, read from tables rather than unrolled,
/// so code size does not grow with the group. Images are built a word at a time and
/// compared with the least so far as they go, so most stop after their first word
#[cfg(test)]
pub fn canon_src(layout: &Layout, group: &[Perm]) -> R<String> {
    let mut tables = HashMap::new();
    let mut flat = Vec::new();
    let mut cache = SymCache::default();
    let images = images(layout, group, &mut tables, &mut flat, &mut cache)?;
    Ok(plan(layout, &[images], flat).source())
}

/// The images of the elements of `group` over `layout`, their remap tables added to `tables`
/// and `flat`
fn images(
    layout: &Layout,
    group: &[Perm],
    tables: &mut HashMap<Vec<u64>, u32>,
    flat: &mut Vec<u64>,
    cache: &mut SymCache,
) -> R<Vec<Image>> {
    let mut out = Vec::new();
    for p in group {
        let mut e = Emit {
            p,
            shifts: BTreeMap::new(),
            looks: Vec::new(),
            dyns: Vec::new(),
            tables: &mut *tables,
            flat: &mut *flat,
            sorts: Vec::new(),
            cache: &mut *cache,
            remaps: HashMap::new(),
            univ_tables: HashMap::new(),
        };
        for (n, l) in &layout.vars {
            if let Err(why) = e.mv(l, l, false, n) {
                // the arena can represent images outside a packed sequence's element type
                if matches!(
                    l,
                    Lay::Leaf(_, Ty::Seq { .. }) | Lay::Wide(_, Ty::Seq { .. })
                ) {
                    cache
                        .feedback
                        .encoding
                        .dyn_want
                        .borrow_mut()
                        .insert(n.clone(), why.to_string());
                }
                return Err(why);
            }
        }
        out.push(Image {
            perm: p.clone(),
            shifts: e.shifts,
            looks: e.looks,
            dyns: e.dyns,
            sorts: e.sorts,
        });
    }
    Ok(out)
}

/// `canon` for a SYMMETRY group, with how it walks the group
pub struct Canon {
    handles: Vec<(String, Pos)>,
    comparison_fault: FaultCause,
    tables: Tables,
    flat: Vec<u64>,
    group: Vec<Perm>,
    at: Vec<usize>,
    pub walk: Walk,
}

/// How `canon` finds a state's least image
pub enum Walk {
    /// Over every element of the group, of this order (the identity included)
    Whole { order: usize },
    /// Factor by factor, over a direct product of groups of these orders
    Factored { orders: Vec<usize> },
}

impl Walk {
    /// The group's order in decimal, exact however many factors multiply into it
    pub fn order(&self) -> String {
        match self {
            Walk::Whole { order } => order.to_string(),
            Walk::Factored { orders } => decimal_product(orders),
        }
    }

    /// The images `canon` builds per state, the state itself included
    pub fn images(&self) -> usize {
        match self {
            Walk::Whole { order } => *order,
            Walk::Factored { orders } => orders.iter().map(|f| f - 1).sum::<usize>() + 1,
        }
    }
}

/// The product of `xs` in decimal, in base-10^9 limbs so no product overflows
fn decimal_product(xs: &[usize]) -> String {
    const BASE: u128 = 1_000_000_000;
    // least significant limb first
    let mut limbs: Vec<u128> = vec![1];
    for &x in xs {
        let mut carry = 0u128;
        for l in &mut limbs {
            let v = *l * x as u128 + carry;
            *l = v % BASE;
            carry = v / BASE;
        }
        while carry > 0 {
            limbs.push(carry % BASE);
            carry /= BASE;
        }
    }
    let mut out = limbs.last().unwrap().to_string();
    for l in limbs.iter().rev().skip(1) {
        out.push_str(&format!("{l:09}"));
    }
    out
}

/// State variables whose packed values every generator in `gens` leaves unchanged
pub fn fixed_vars(
    feedback: Rc<crate::ctx::Feedback>,
    layout: &Layout,
    gens: &[Perm],
) -> R<BTreeSet<String>> {
    fn ty_fixed(t: &Ty, p: &Perm, path: &str, cache: &mut SymCache) -> R<bool> {
        Ok(match t {
            Ty::Dyn => false,
            Ty::Int { .. } | Ty::Bool => true,
            Ty::Enum(u) | Ty::Set(u) => is_id(&cache.remap(u, p, path)?),
            Ty::Var { shapes, fields } => {
                let mut all = is_id(&cache.remap(shapes, p, path)?);
                for (n, ft) in fields {
                    all &= ty_fixed(ft, p, &format!("{path}.{n}"), cache)?;
                }
                all
            }
            Ty::Rec(fs) => {
                let mut all = true;
                for (n, ft) in fs {
                    all &= ty_fixed(ft, p, &format!("{path}.{n}"), cache)?;
                }
                all
            }
            Ty::Fun(kv) => {
                let mut all = true;
                for (k, ft) in kv {
                    all &= apply(k, p)?.same_runtime_identity(k);
                    all &= ty_fixed(ft, p, &format!("{path}[{k}]"), cache)?;
                }
                all
            }
            Ty::Map { keys, val } => {
                is_id(&cache.remap(keys, p, path)?) && ty_fixed(val, p, path, cache)?
            }
            Ty::Seq { cap: Some(0), .. } => true,
            Ty::Seq { elem, .. } | Ty::Sparse { elem, .. } => ty_fixed(elem, p, path, cache)?,
        })
    }
    fn lay_fixed(l: &Lay, p: &Perm, path: &str, cache: &mut SymCache) -> R<bool> {
        Ok(match l {
            Lay::Leaf(_, t) | Lay::Wide(_, t) => ty_fixed(t, p, path, cache)?,
            Lay::Set(u, _) => is_id(&cache.remap(u, p, path)?),
            Lay::Map { keys, val, .. } => {
                is_id(&cache.remap(keys, p, path)?) && ty_fixed(val, p, path, cache)?
            }
            Lay::Sparse(t, ..) => ty_fixed(t, p, path, cache)?,
            Lay::Rec(fs) => {
                let mut all = true;
                for (n, f) in fs {
                    all &= lay_fixed(f, p, &format!("{path}.{n}"), cache)?;
                }
                all
            }
            Lay::Fun(kv) => {
                let mut all = true;
                for (k, f) in kv {
                    all &= apply(k, p)?.same_runtime_identity(k);
                    all &= lay_fixed(f, p, &format!("{path}[{k}]"), cache)?;
                }
                all
            }
        })
    }
    let mut cache = SymCache {
        feedback,
        ..Default::default()
    };
    let mut out = BTreeSet::new();
    for (n, l) in &layout.vars {
        let mut is_fixed = true;
        for p in gens {
            if !lay_fixed(l, p, n, &mut cache)? {
                is_fixed = false;
                break;
            }
        }
        if is_fixed {
            out.insert(n.clone());
        }
    }
    Ok(out)
}

/// `canon` for the group the generators `gens` generate: factor by factor when the group is a
/// direct product whose factors' images are independent over `layout` ([`independent`]), else
/// over every element of the group
pub fn canon(feedback: Rc<crate::ctx::Feedback>, layout: &Layout, gens: &[Perm]) -> R<Canon> {
    for (name, l) in &layout.vars {
        if l.holds_dyn() && !matches!(l, Lay::Leaf(_, Ty::Dyn)) {
            return Err(format!("{name}: SYMMETRY needs the whole variable in the arena").into());
        }
    }
    let mut cache = SymCache {
        feedback,
        ..Default::default()
    };
    let comps = components(gens);
    if comps.len() > 1 {
        let mut tables = HashMap::new();
        let mut flat = Vec::new();
        let mut factors = Vec::new();
        for c in &comps {
            factors.push(images(
                layout,
                &group(c)?,
                &mut tables,
                &mut flat,
                &mut cache,
            )?);
        }
        if independent(&factors, layout.words) {
            return Ok(plan(layout, &factors, flat));
        }
    }
    let g = group(gens)?;
    let mut tables = HashMap::new();
    let mut flat = Vec::new();
    let imgs = images(layout, &g, &mut tables, &mut flat, &mut cache)?;
    Ok(plan(layout, &[imgs], flat))
}

/// The generators split by the model values they move: two generators that move a common
/// value land in one part, so the parts move disjoint sets of values, commute, and generate
/// the direct product of the groups each part generates. Parts keep the generators' order,
/// by their first generator
fn components(gens: &[Perm]) -> Vec<Vec<Perm>> {
    let gens: Vec<&Perm> = gens.iter().filter(|p| !p.is_empty()).collect();
    // union-find over generator indices, joined through the values they move
    let mut parent: Vec<usize> = (0..gens.len()).collect();
    fn root(parent: &mut [usize], mut i: usize) -> usize {
        while parent[i] != i {
            parent[i] = parent[parent[i]];
            i = parent[i];
        }
        i
    }
    let mut owner: HashMap<&String, usize> = HashMap::new();
    for (i, p) in gens.iter().enumerate() {
        for v in p.keys().chain(p.values()) {
            match owner.get(v) {
                Some(&j) => {
                    let (a, b) = (root(&mut parent, i), root(&mut parent, j));
                    parent[a.max(b)] = a.min(b);
                }
                None => {
                    owner.insert(v, i);
                }
            }
        }
    }
    let mut parts: BTreeMap<usize, Vec<Perm>> = BTreeMap::new();
    for (i, p) in gens.iter().enumerate() {
        let r = root(&mut parent, i);
        parts.entry(r).or_default().push((*p).clone());
    }
    parts.into_values().collect()
}

/// A group element's image over the layout: the masked shifts and lookups `Emit` made
struct Image {
    /// The element, which the arena applies to interned handles
    perm: Perm,
    shifts: BTreeMap<(usize, usize, i32), u64>,
    looks: Vec<Look>,
    /// Handles into the interned arena, permuted there
    dyns: Vec<Look>,
    /// Sparse sets whose slots must be sorted again
    sorts: Vec<(Pos, Vec<Pos>)>,
}

/// Per word, a set of bit positions
type Bits = Vec<u64>;

fn set_field(b: &mut Bits, w: usize, off: u32, width: u32) {
    b[w] |= crate::stage::mask(width) << off;
}

impl Image {
    /// The bits the image copies to themselves, the bits it writes otherwise (moved by a
    /// shift or written by a lookup), and the source bits those other writes read
    fn effect(&self, words: usize) -> (Bits, Bits, Bits) {
        let (mut same, mut moved, mut reads) = (vec![0; words], vec![0; words], vec![0; words]);
        for (&(w, sw, d), &m) in &self.shifts {
            let to = if d >= 0 {
                m << d
            } else {
                m >> d.unsigned_abs()
            };
            if w == sw && d == 0 {
                same[w] |= m;
            } else {
                moved[w] |= to;
                reads[sw] |= m;
            }
        }
        for l in self.looks.iter().chain(&self.dyns) {
            set_field(&mut moved, l.dst.w, l.dst.off, l.dst.width);
            set_field(&mut reads, l.src.lo().w, l.src.lo().off, l.src.lo().width);
            if let Some(hi) = l.src.hi() {
                set_field(&mut reads, hi.w, hi.off, hi.width);
            }
            for c in &l.conds {
                set_field(&mut reads, c.w, c.off, c.width);
            }
        }
        (same, moved, reads)
    }
}

/// Whether the factors' images are independent: over the bits some image writes (the rest
/// are zero in every state and every image), no two factors change a common bit, and no
/// factor's changes read a bit another factor changes, where an image changes every bit it
/// writes other than by copying it to itself. Then an element `a b` of the product, `a` and
/// `b` from different factors, gives `a`'s image in the bits `a`'s factor changes, `b`'s in
/// the bits `b`'s factor changes and the state's own bits elsewhere, so the least image
/// under the product, compared word by word and so bit by bit, is each factor's least image
/// in its own bits, and finding the factors' least images one after another, each from the
/// last's result, gives it exactly
fn independent(factors: &[Vec<Image>], words: usize) -> bool {
    // an interned value can hold model values of every factor, and its image comes from the
    // arena, not from its bits, so no bit test shows the factors apart; extended layouts
    // (split-word lookups or re-sorted sparse sets) keep the whole group's CANON_EXT
    if factors.iter().flatten().any(|i| {
        !i.dyns.is_empty()
            || !i.sorts.is_empty()
            || i.looks.iter().any(|l| l.src.hi().is_some() || l.dshr != 0)
    }) {
        return false;
    }
    let effects: Vec<Vec<(Bits, Bits, Bits)>> = factors
        .iter()
        .map(|f| f.iter().map(|i| i.effect(words)).collect())
        .collect();
    let mut written = vec![0u64; words];
    for (same, moved, _) in effects.iter().flatten() {
        for w in 0..words {
            written[w] |= same[w] | moved[w];
        }
    }
    // per factor, the bits some element changes and the bits those changes read
    let per: Vec<(Bits, Bits)> = effects
        .iter()
        .map(|f| {
            let (mut changed, mut reads) = (vec![0u64; words], vec![0u64; words]);
            for (same, moved, r) in f {
                for w in 0..words {
                    changed[w] |= written[w] & (moved[w] | !same[w]);
                    reads[w] |= r[w];
                }
            }
            (changed, reads)
        })
        .collect();
    per.iter().enumerate().all(|(i, (ci, ri))| {
        per.iter().enumerate().all(|(j, (cj, _))| {
            i == j || (0..words).all(|w| ci[w] & cj[w] == 0 && ri[w] & cj[w] == 0)
        })
    })
}

/// Rust source for `canon` over the images of `factors`, one factor's elements after
/// another's, each factor's images taken of the least image the factors before it left; one
/// factor holding the whole group's elements is the plain least image
fn plan(layout: &Layout, factors: &[Vec<Image>], flat: Vec<u64>) -> Canon {
    let mut t = Tables::default();
    for f in factors {
        for i in f {
            t.push(i, layout.words);
        }
    }
    let group: Vec<Perm> = factors.iter().flatten().map(|i| i.perm.clone()).collect();

    t.shift_at.push(t.shifts.len());
    t.look_at.push(t.looks.len());
    t.dyn_at.push(t.dyns.len());
    let mut at = vec![0];
    for f in factors {
        at.push(at.last().unwrap() + f.len());
    }
    let walk = if factors.len() == 1 {
        Walk::Whole {
            order: group.len() + 1,
        }
    } else {
        Walk::Factored {
            orders: factors.iter().map(|f| f.len() + 1).collect(),
        }
    };
    Canon {
        handles: handles(layout)
            .map(|(name, p)| (name.to_owned(), p))
            .collect(),
        // only a sole comparison is independent of SANY's variable and permutation order
        comparison_fault: if layout.vars.len() == 1 && group.len() == 1 {
            FaultCause::EvalError
        } else {
            FaultCause::UnknownError
        },
        tables: t,
        flat,
        group,
        at,
        walk,
    }
}

impl Canon {
    pub(crate) fn checks_orbit(&self) -> bool {
        !self.handles.is_empty()
    }

    pub(crate) fn source(&self) -> String {
        let Self {
            tables: t,
            flat,
            group,
            at,
            ..
        } = self;
        let group_len = group.len();
        let interned = self.checks_orbit();

        let mut o = String::new();
        let hex = |m: u64| format!("{m:#x}");
        writeln!(
            o,
            "/// SYMMETRY: the group's elements other than the identity"
        )
        .unwrap();
        writeln!(o, "const SYM_N: usize = {group_len};").unwrap();
        writeln!(
        o,
        "/// Where the masked shifts building word w of element k's image start: entry k * W + w"
    )
    .unwrap();
        writeln!(
            o,
            "const SYM_SHIFT_AT: [u32; {}] = [{}];",
            t.shift_at.len(),
            row(&t.shift_at)
        )
        .unwrap();
        writeln!(o, "/// (source word, left shift, right shift, source mask)").unwrap();
        o.push_str(&table_const(
            "SYM_SHIFT",
            "(u32, u32, u32, u64)",
            t.shifts
                .iter()
                .map(|(w, l, r, m)| format!("({w}, {l}, {r}, {})", hex(*m)))
                .collect(),
            "(0, 0, 0, 0)",
        ));
        writeln!(
            o,
            "/// Where the table lookups building word w of element k's image start"
        )
        .unwrap();
        writeln!(
            o,
            "const SYM_LOOK_AT: [u32; {}] = [{}];",
            t.look_at.len(),
            row(&t.look_at)
        )
        .unwrap();
        let ext = t.extended();
        if ext {
            writeln!(
            o,
            "/// (source word, source bit, width, high part's word, bit, width, destination bit, right shift, destination mask, table offset, first condition, end)"
        )
        .unwrap();
            o.push_str(&table_const(
                "SYM_LOOK",
                "(u32, u32, u32, u32, u32, u32, u32, u32, u64, u32, u32, u32)",
                t.looks
                    .iter()
                    .map(|l| {
                        let hi = l.src.hi().unwrap_or(Pos {
                            id: 0,
                            w: 0,
                            off: 0,
                            width: 0,
                        });
                        format!(
                            "({}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {}, {})",
                            l.src.lo().w,
                            l.src.lo().off,
                            l.src.lo().width,
                            hi.w,
                            hi.off,
                            hi.width,
                            l.dst.off,
                            l.dshr,
                            hex(crate::stage::mask(l.dst.width)),
                            l.tab,
                            l.c0,
                            l.c1
                        )
                    })
                    .collect(),
                "(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)",
            ));
            let mut sorts = Vec::new();
            let mut slots = Vec::new();
            for (n, qs) in t.sorts.values() {
                sorts.push(format!(
                    "({}, {}, {}, {}, {})",
                    n.w,
                    n.off,
                    n.width,
                    slots.len(),
                    qs.len()
                ));
                slots.extend(
                    qs.iter()
                        .map(|q| format!("({}, {}, {})", q.w, q.off, q.width)),
                );
            }
            writeln!(o, "/// The sparse sets whose slots an image sorts again").unwrap();
            writeln!(o, "const SYM_SORT_N: usize = {};", sorts.len()).unwrap();
            writeln!(
                o,
                "/// (member count's word, bit, width, first slot, slots)"
            )
            .unwrap();
            o.push_str(&table_const(
                "SYM_SORT",
                "(u32, u32, u32, u32, u32)",
                sorts,
                "(0, 0, 0, 0, 0)",
            ));
            writeln!(o, "/// (word, bit, width) of each slot").unwrap();
            o.push_str(&table_const(
                "SYM_SLOT",
                "(u32, u32, u32)",
                slots,
                "(0, 0, 0)",
            ));
        } else {
            writeln!(
            o,
            "/// (source word, source bit, width, destination bit, table offset, first condition, end)"
        )
        .unwrap();
            o.push_str(&table_const(
                "SYM_LOOK",
                "(u32, u32, u32, u32, u32, u32, u32)",
                t.looks
                    .iter()
                    .map(|l| {
                        format!(
                            "({}, {}, {}, {}, {}, {}, {})",
                            l.src.lo().w,
                            l.src.lo().off,
                            l.src.lo().width,
                            l.dst.off,
                            l.tab,
                            l.c0,
                            l.c1
                        )
                    })
                    .collect(),
                "(0, 0, 0, 0, 0, 0, 0)",
            ));
        }
        writeln!(
        o,
        "/// (word, bit, width, codes): a lookup applies only when each of its fields holds one of the codes"
    )
    .unwrap();
        o.push_str(&table_const(
            "SYM_COND",
            "(u32, u32, u32, u64)",
            t.conds
                .iter()
                .map(|c| format!("({}, {}, {}, {})", c.w, c.off, c.width, hex(c.mask)))
                .collect(),
            "(0, 0, 0, 0)",
        ));
        writeln!(o, "/// Remap tables, flat").unwrap();
        o.push_str(&table_const(
            "SYM_TAB",
            "u64",
            flat.iter().map(|x| hex(*x)).collect(),
            "0",
        ));
        if interned {
            o.push_str(&dyn_src(self, t, group));
        }
        o.push_str(SYM_FIELD);
        if at.len() == 2 {
            let dyn_loop = if interned {
                "            x |= sym_dyn(s, k, g);\n"
            } else {
                ""
            };
            o.push_str(
                &(if ext { CANON_EXT } else { CANON })
                    .replace("@DYN@", dyn_loop)
                    .replace(
                        "@COMPARE@",
                        match (ext, interned) {
                            (false, false) => "x > m[w]",
                            (false, true) => "sym_less(m[w], x, w)",
                            (true, false) => "t[w] < m[w]",
                            (true, true) => "sym_less(t[w], m[w], w)",
                        },
                    ),
            );
        } else {
            debug_assert!(!ext && !interned);
            writeln!(
            o,
            "/// SYMMETRY: the factors of the group, a direct product, whose least images `canon` finds in turn"
        )
        .unwrap();
            writeln!(o, "const SYM_FACTORS: usize = {};", at.len() - 1).unwrap();
            writeln!(
                o,
                "/// Where each factor's elements start among the elements, and where the last ends"
            )
            .unwrap();
            writeln!(
                o,
                "const SYM_FACTOR_AT: [u32; {}] = [{}];",
                at.len(),
                row(at)
            )
            .unwrap();
            o.push_str(FACTORED);
        }
        o
    }
}

/// Reads a single-word field from `s`
const SYM_FIELD: &str = r#"
#[inline(always)]
fn sym_field(s: &State, w: u32, off: u32, width: u32) -> u64 {
    let m = if width >= 64 { u64::MAX } else { (1u64 << width) - 1 };
    (s[w as usize] >> off) & m
}
"#;

/// `canon` over a layout of single-field lookups and no sparse set to sort
const CANON: &str = r#"
/// The least of `s` and its images under the other elements of the SYMMETRY group, which
/// TLC fingerprints. An image is built a word at a time and dropped at the first word above
/// the least so far. Inlined because the GPU build allows no calls in the PTX; the body is
/// a walk over the tables, so each copy stays small whatever the group's size
#[inline(always)]
pub fn canon(s: &State) -> State {
    let mut m = *s;
    let mut k = 0;
    while k < SYM_N {
        let mut t = [0u64; W];
        // whether the image's words so far equal the least's
        let mut tie = true;
        let mut w = 0;
        while w < W {
            let g = k * W + w;
            let mut x = 0u64;
            let mut i = SYM_SHIFT_AT[g] as usize;
            while i < SYM_SHIFT_AT[g + 1] as usize {
                let (sw, l, r, mask) = SYM_SHIFT[i];
                x |= ((s[sw as usize] & mask) << l) >> r;
                i += 1;
            }
            let mut i = SYM_LOOK_AT[g] as usize;
            while i < SYM_LOOK_AT[g + 1] as usize {
                let (sw, so, width, dof, tab, c0, c1) = SYM_LOOK[i];
                let mut on = true;
                let mut c = c0 as usize;
                while c < c1 as usize {
                    let (cw, co, cwidth, codes) = SYM_COND[c];
                    on &= (codes >> sym_field(s, cw, co, cwidth)) & 1 != 0;
                    c += 1;
                }
                if on {
                    x |= SYM_TAB[tab as usize + sym_field(s, sw, so, width) as usize] << dof;
                }
                i += 1;
            }
@DYN@            t[w] = x;
            if tie {
                if @COMPARE@ {
                    break;
                }
                tie = x == m[w];
            }
            w += 1;
        }
        // an image that stopped early is above the least; one equal to it changes nothing
        if !tie {
            m = t;
        }
        k += 1;
    }
    m
}

"#;

/// `canon` where a lookup reads or writes a field split across two words, or a sparse set's
/// slots must be sorted again: each image is built whole, its sparse sets' slots past the
/// member count cleared and the rest sorted, and only then compared with the least
const CANON_EXT: &str = r#"
/// The least of `s` and its images under the other elements of the SYMMETRY group, which
/// TLC fingerprints. Inlined because the GPU build allows no calls in the PTX; the body is a
/// walk over the tables, so each copy stays small whatever the group's size
#[inline(always)]
pub fn canon(s: &State) -> State {
    let mut m = *s;
    let mut k = 0;
    while k < SYM_N {
        let mut t = [0u64; W];
        let mut w = 0;
        while w < W {
            let g = k * W + w;
            let mut x = 0u64;
            let mut i = SYM_SHIFT_AT[g] as usize;
            while i < SYM_SHIFT_AT[g + 1] as usize {
                let (sw, l, r, mask) = SYM_SHIFT[i];
                x |= ((s[sw as usize] & mask) << l) >> r;
                i += 1;
            }
            let mut i = SYM_LOOK_AT[g] as usize;
            while i < SYM_LOOK_AT[g + 1] as usize {
                let (sw, so, width, hw, ho, hwidth, dof, dshr, dmask, tab, c0, c1) = SYM_LOOK[i];
                let mut on = true;
                let mut c = c0 as usize;
                while c < c1 as usize {
                    let (cw, co, cwidth, codes) = SYM_COND[c];
                    on &= (codes >> sym_field(s, cw, co, cwidth)) & 1 != 0;
                    c += 1;
                }
                if on {
                    let mut f = sym_field(s, sw, so, width);
                    if hwidth > 0 {
                        f |= sym_field(s, hw, ho, hwidth) << width;
                    }
                    x |= ((SYM_TAB[tab as usize + f as usize] >> dshr) & dmask) << dof;
                }
                i += 1;
            }
@DYN@            t[w] = x;
            w += 1;
        }
        // a sparse set's slots hold its members' keys ascending, then zeros
        let mut j = 0;
        while j < SYM_SORT_N {
            let (nw, no, nwidth, s0, ns) = SYM_SORT[j];
            let n = ((t[nw as usize] >> no) & ((1u64 << nwidth) - 1)) as u32;
            let mut a = 0;
            while a < ns {
                let (aw, ao, awidth) = SYM_SLOT[(s0 + a) as usize];
                let am = if awidth >= 64 { u64::MAX } else { (1u64 << awidth) - 1 };
                let v = (t[aw as usize] >> ao) & am;
                if a >= n {
                    t[aw as usize] &= !(am << ao);
                } else {
                    // insertion: the slots before `a` are sorted, so larger keys move up one
                    let mut b = a;
                    while b > 0 {
                        let (pw, po, pwidth) = SYM_SLOT[(s0 + b - 1) as usize];
                        let pm = if pwidth >= 64 { u64::MAX } else { (1u64 << pwidth) - 1 };
                        let u = (t[pw as usize] >> po) & pm;
                        if u <= v {
                            break;
                        }
                        let (bw, bo, _) = SYM_SLOT[(s0 + b) as usize];
                        t[bw as usize] = (t[bw as usize] & !(pm << bo)) | (u << bo);
                        b -= 1;
                    }
                    let (bw, bo, _) = SYM_SLOT[(s0 + b) as usize];
                    t[bw as usize] = (t[bw as usize] & !(am << bo)) | (v << bo);
                }
                a += 1;
            }
            j += 1;
        }
        let mut w = 0;
        while w < W {
            if t[w] != m[w] {
                if @COMPARE@ {
                    m = t;
                }
                break;
            }
            w += 1;
        }
        k += 1;
    }
    m
}

"#;

/// The whole handles a state stores, independent of the packing of adjacent fields
fn handles(layout: &Layout) -> impl Iterator<Item = (&str, Pos)> {
    layout.vars.iter().filter_map(|(n, l)| match l {
        Lay::Leaf(p, Ty::Dyn) => Some((n.as_str(), *p)),
        _ => None,
    })
}

impl Canon {
    /// Initial states bypass the successor builder. Check them in a separate arena so
    /// interning images cannot change the ids the seed must reproduce
    pub(crate) fn check_initial(
        &self,
        init: &[Vec<u64>],
        seed: &crate::stage::dynv::Prelude,
    ) -> R<()> {
        use warpspec_intern::gm;
        let model = gm::Model::with_order(seed.order.clone());
        let a = model.get(|a| {
            for (op, want) in &seed.ops {
                gm::expect(gm::seed_op(a, op), *want);
            }
        });
        let perms: Vec<_> = self
            .group
            .iter()
            .map(|p| {
                let pairs: Vec<_> = p.iter().map(|(x, y)| (x.as_str(), y.as_str())).collect();
                gm::perm_named(a, &pairs)
            })
            .collect();
        for (name, pos) in &self.handles {
            for s in init {
                if gm::orbit_ok(a, (s[pos.w] >> pos.off) as u32, &perms) != (true, true) {
                    return Err(format!(
                        "{name}: SYMMETRY cannot compare the initial value's symmetric images in TLC"
                    )
                    .into());
                }
            }
        }
        Ok(())
    }
}
/// The tables and code that permute the handles a state holds into the interned arena:
/// each group element's permutation, built in the arena once, and `sym_dyn`, the handles'
/// images in word `g` of element `k`'s image. An image the arena cannot build stops the run
fn dyn_src(plan: &Canon, t: &Tables, group: &[Perm]) -> String {
    let mut o = String::new();
    let fault = plan.comparison_fault.to_base_code();
    writeln!(o, "fn sym_fault(s: &State) -> u32 {{").unwrap();
    for (_, Pos { w, off, .. }) in &plan.handles {
        writeln!(o, "    let (comparable, built) = gm::orbit_ok(arena(), (s[{w}] >> {off}) as u32, sym_perms());
    if !built {{
        if !comparable {{ return FAULT_EVAL | FAULT_UNKNOWN; }}
        return FAULT_OVERFLOW;
    }}
    if !comparable {{ return {fault}; }}").unwrap();
    }
    o.push_str("    0\n}\n");
    // equal handles name the same value, so only packed bits can decide the final tie
    o.push_str("fn sym_less(left: u64, right: u64, w: usize) -> bool {\n");
    for (_, Pos { w, off, .. }) in &plan.handles {
        writeln!(
            o,
            "    if w == {w} {{
        let x = (left >> {off}) as u32;
        let y = (right >> {off}) as u32;
        if x != y {{ return gm::sym_less(arena(), x, y); }}
    }}"
        )
        .unwrap();
    }
    o.push_str("    left < right\n}\n");
    writeln!(
        o,
        "/// Where the permuted handles of word w of element k's image start"
    )
    .unwrap();
    writeln!(
        o,
        "const SYM_DYN_AT: [u32; {}] = [{}];",
        t.dyn_at.len(),
        row(&t.dyn_at)
    )
    .unwrap();
    writeln!(
        o,
        "/// (source word, source bit, destination bit, first condition, end)"
    )
    .unwrap();
    o.push_str(&table_const(
        "SYM_DYN",
        "(u32, u32, u32, u32, u32)",
        t.dyns.iter().map(|x| format!("{x:?}")).collect(),
        "(0, 0, 0, 0, 0)",
    ));
    let perms: Vec<String> = group
        .iter()
        .map(|p| {
            let pairs: Vec<String> = p.iter().map(|(a, b)| format!("({a:?}, {b:?})")).collect();
            format!("&[{}]", pairs.join(", "))
        })
        .collect();
    writeln!(
        o,
        "/// Each group element as pairs of model values\nconst SYM_PERM: [&[(&str, &str)]; {}] = [{}];",
        perms.len(),
        perms.join(", ")
    )
    .unwrap();
    o.push_str(
        r#"
/// The group's elements as permutations of the arena's model values, built once
fn sym_perms() -> &'static [::warpspec_intern::Perm] {
    static P: std::sync::OnceLock<Vec<::warpspec_intern::Perm>> = std::sync::OnceLock::new();
    P.get_or_init(|| SYM_PERM.iter().map(|p| gm::perm_named(arena(), p)).collect())
}

/// The permuted handles of word `g` of element `k`'s image of `s`
#[inline(always)]
fn sym_dyn(s: &State, k: usize, g: usize) -> u64 {
    let mut x = 0u64;
    let mut i = SYM_DYN_AT[g] as usize;
    while i < SYM_DYN_AT[g + 1] as usize {
        let (sw, so, dof, c0, c1) = SYM_DYN[i];
        let mut on = true;
        let mut c = c0 as usize;
        while c < c1 as usize {
            let (cw, co, cwidth, codes) = SYM_COND[c];
            on &= (codes >> sym_field(s, cw, co, cwidth)) & 1 != 0;
            c += 1;
        }
        if on {
            let h = sym_field(s, sw, so, 32) as u32;
            x |= (gm::permute(arena(), h, &sym_perms()[k]) as u64) << dof;
        }
        i += 1;
    }
    x
}
"#,
    );
    o
}

/// `canon` factor by factor
const FACTORED: &str = r#"
/// The least of `s` and its images under the other elements of the SYMMETRY group, which
/// TLC fingerprints, found factor by factor: the group is the direct product of the factors,
/// whose images change disjoint bits and read none another changes, so each factor's least
/// image of what the factors before it left is the least image under the whole group. An
/// image is built a word at a time and dropped at the first word above the least so far.
/// Inlined because the GPU build allows no calls in the PTX
#[inline(always)]
pub fn canon(s: &State) -> State {
    let mut m = *s;
    let mut f = 0;
    while f < SYM_FACTORS {
        // the least image so far, which this factor's elements map
        let src = m;
        let mut k = SYM_FACTOR_AT[f] as usize;
        while k < SYM_FACTOR_AT[f + 1] as usize {
            let mut t = [0u64; W];
            // whether the image's words so far equal the least's
            let mut tie = true;
            let mut w = 0;
            while w < W {
                let g = k * W + w;
                let mut x = 0u64;
                let mut i = SYM_SHIFT_AT[g] as usize;
                while i < SYM_SHIFT_AT[g + 1] as usize {
                    let (sw, l, r, mask) = SYM_SHIFT[i];
                    x |= ((src[sw as usize] & mask) << l) >> r;
                    i += 1;
                }
                let mut i = SYM_LOOK_AT[g] as usize;
                while i < SYM_LOOK_AT[g + 1] as usize {
                    let (sw, so, width, dof, tab, c0, c1) = SYM_LOOK[i];
                    let mut on = true;
                    let mut c = c0 as usize;
                    while c < c1 as usize {
                        let (cw, co, cwidth, codes) = SYM_COND[c];
                        on &= (codes >> sym_field(&src, cw, co, cwidth)) & 1 != 0;
                        c += 1;
                    }
                    if on {
                        x |= SYM_TAB[tab as usize + sym_field(&src, sw, so, width) as usize] << dof;
                    }
                    i += 1;
                }
                t[w] = x;
                if tie {
                    if x > m[w] {
                        break;
                    }
                    tie = x == m[w];
                }
                w += 1;
            }
            // an image that stopped early is above the least; one equal to it changes nothing
            if !tie {
                m = t;
            }
            k += 1;
        }
        f += 1;
    }
    m
}

"#;

#[cfg(test)]
pub(crate) mod test_support {
    use super::{Image, Perm, R, components, group, images, independent};
    use crate::ty::Layout;
    use std::collections::HashMap;

    fn field(s: &[u64], w: usize, off: u32, width: u32) -> u64 {
        (s[w] >> off) & crate::stage::mask(width)
    }

    impl Image {
        /// The image of `s`, as `canon` builds it from the tables
        fn apply(&self, s: &[u64], flat: &[u64]) -> Vec<u64> {
            let mut t = vec![0u64; s.len()];
            for (&(w, sw, d), &m) in &self.shifts {
                let x = s[sw] & m;
                t[w] |= if d >= 0 {
                    x << d
                } else {
                    x >> d.unsigned_abs()
                };
            }
            for l in &self.looks {
                let on = l
                    .conds
                    .iter()
                    .all(|c| c.mask.wrapping_shr(field(s, c.w, c.off, c.width) as u32) & 1 != 0);
                if on {
                    let mut code = field(s, l.src.lo().w, l.src.lo().off, l.src.lo().width);
                    if let Some(hi) = l.src.hi() {
                        code |= field(s, hi.w, hi.off, hi.width) << l.src.lo().width;
                    }
                    let val = (flat[l.tab as usize + code as usize] >> l.dshr)
                        & crate::stage::mask(l.dst.width);
                    t[l.dst.w] |= val << l.dst.off;
                }
            }
            for (cnt, slots) in &self.sorts {
                let n = field(&t, cnt.w, cnt.off, cnt.width) as usize;
                let mut vals: Vec<u64> = slots
                    .iter()
                    .take(n)
                    .map(|q| field(&t, q.w, q.off, q.width))
                    .collect();
                vals.sort_unstable();
                for (i, q) in slots.iter().enumerate() {
                    let m = crate::stage::mask(q.width);
                    t[q.w] &= !(m << q.off);
                    if let Some(&v) = vals.get(i) {
                        t[q.w] |= (v & m) << q.off;
                    }
                }
            }
            t
        }
    }

    /// The least of `s` and its images under `elems`, compared word by word as `canon` does
    fn least(s: &[u64], elems: &[Image], flat: &[u64]) -> Vec<u64> {
        elems
            .iter()
            .map(|e| e.apply(s, flat))
            .fold(s.to_vec(), |m, t| m.min(t))
    }

    /// What [`differential`] found
    pub struct Differential {
        /// Whether `canon` finds the least image factor by factor
        pub factored: bool,
        /// States whose least image, found factor by factor, differs from the whole group's:
        /// zero whenever `factored` holds, and the reason it does not otherwise
        pub naive_misses: usize,
    }

    /// Checks `canon`'s tables for the group `gens` generates over `layout` against the
    /// group's orbits, enumerated in full: on the `reachable` states, the least image is the
    /// same from every member of the orbit; and on those and on `random` pseudo-random bit
    /// patterns over the bits the images write (which need not be states, but the proof of
    /// [`independent`] is over bits), when the group factors, the least image found factor by
    /// factor is the whole group's, bit for bit. Fails with the first state where either does
    /// not hold
    pub fn differential(
        layout: &Layout,
        gens: &[Perm],
        reachable: &[Vec<u64>],
        random: usize,
    ) -> R<Differential> {
        let (mut tables, mut flat) = (HashMap::new(), Vec::new());
        let mut cache = super::SymCache::default();
        let whole = images(layout, &group(gens)?, &mut tables, &mut flat, &mut cache)?;
        let factors: Vec<Vec<Image>> = components(gens)
            .iter()
            .map(|c| images(layout, &group(c)?, &mut tables, &mut flat, &mut cache))
            .collect::<R<_>>()?;
        let words = layout.words;
        let factored = factors.len() > 1 && independent(&factors, words);
        // the bits some image writes; every other bit is zero in a packed state
        let mut written = vec![0u64; words];
        for (same, moved, _) in whole.iter().map(|i| i.effect(words)) {
            for w in 0..words {
                written[w] |= same[w] | moved[w];
            }
        }
        let mut x = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            x ^= x << 13;
            x ^= x >> 7;
            x ^= x << 17;
            x
        };
        let patterns: Vec<Vec<u64>> = (0..random)
            .map(|n| {
                // sparse patterns too, as states are mostly zero bits
                let thin = n % 2 == 0;
                written
                    .iter()
                    .map(|&m| {
                        let r = next();
                        m & if thin { r & next() & next() } else { r }
                    })
                    .collect()
            })
            .collect();
        let mut naive_misses = 0;
        for (n, s) in reachable.iter().chain(&patterns).enumerate() {
            let want = least(s, &whole, &flat);
            if n < reachable.len() {
                for g in &whole {
                    let other = least(&g.apply(s, &flat), &whole, &flat);
                    if other != want {
                        return Err(format!(
                            "{s:x?} and its image {:x?} have least images {want:x?} and {other:x?}",
                            g.apply(s, &flat)
                        )
                        .into());
                    }
                }
            }
            let stepwise = factors.iter().fold(s.clone(), |m, f| least(&m, f, &flat));
            if stepwise != want {
                if factored {
                    return Err(format!(
                        "{s:x?}: least image {want:x?}, found factor by factor {stepwise:x?}"
                    )
                    .into());
                }
                naive_misses += 1;
            }
        }
        Ok(Differential {
            factored,
            naive_misses,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{canon_src, generators};
    use crate::ty::{Lay, Layout, Pos, Ty};
    use crate::univ::Value;
    use std::rc::Rc;

    /// f[a] and f[b] are sparse sets of integers with different bounds, so their slot keys
    /// encode a member differently; copying keys between them would give symmetric states
    /// different images, so the permutation must be refused
    #[test]
    fn symmetry_refuses_sparse_sets_with_different_encodings() {
        let sparse = |lo, hi| {
            Rc::new(Ty::Sparse {
                elem: Box::new(Ty::int_range(lo, hi)),
                cap: Some(1),
            })
        };
        let at = |w| Pos {
            id: w,
            w,
            off: 0,
            width: 14,
        };
        let key = |name: &str, t, w| {
            (
                crate::stage::TlcOrder::default().model(name.into()),
                Lay::Sparse(t, at(w), vec![at(w + 1)]),
            )
        };
        let layout = |tb| Layout {
            vars: vec![(
                "f".into(),
                Lay::Fun(vec![key("a", sparse(0, 9999), 0), key("b", tb, 2)]),
            )],
            words: 4,
            table: Vec::new(),
            arena_temps: None,
        };
        let group = generators(&[
            crate::stage::TlcOrder::default().model("a".into()),
            crate::stage::TlcOrder::default().model("b".into()),
        ])
        .unwrap();
        let err = canon_src(&layout(sparse(1, 10000)), &group)
            .expect_err("sparse sets of different encodings must be refused");
        assert!(
            err.message()
                .contains("f[a]: its type differs from its symmetric image's"),
            "{err}"
        );
        // the same encoding at both keys copies slot by slot
        assert!(canon_src(&layout(sparse(0, 9999)), &group).is_ok());
    }

    #[test]
    fn canon_and_fixed_vars_reuse_cached_remaps_for_repeated_enum_sequences() {
        use super::{canon, fixed_vars};
        use crate::univ::Univ;
        use std::collections::BTreeSet;

        let vals: Vec<Value> = ["a1", "a2", "a3"]
            .into_iter()
            .flat_map(|a| {
                ["p1", "p2"].into_iter().map(move |p| {
                    crate::stage::TlcOrder::default().record(vec![
                        (
                            "addr".into(),
                            crate::stage::TlcOrder::default().model(a.into()),
                        ),
                        (
                            "proc".into(),
                            crate::stage::TlcOrder::default().model(p.into()),
                        ),
                    ])
                })
            })
            .collect();
        let u = Rc::new(Univ::new(vals));
        let seq_ty = Ty::Seq {
            elem: Box::new(Ty::Enum(Rc::clone(&u))),
            cap: Some(4),
            cap_c: false,
        };
        let pos = |id, w| Pos {
            id,
            w,
            off: 0,
            width: 15,
        };
        let layout = Layout {
            vars: vec![
                (
                    "stack".into(),
                    Lay::Fun(vec![
                        (
                            crate::stage::TlcOrder::default().model("p1".into()),
                            Lay::Leaf(pos(0, 0), seq_ty.clone()),
                        ),
                        (
                            crate::stage::TlcOrder::default().model("p2".into()),
                            Lay::Leaf(pos(1, 1), seq_ty),
                        ),
                    ]),
                ),
                ("count".into(), Lay::Leaf(pos(2, 2), Ty::int_range(0, 3))),
            ],
            words: 3,
            table: Vec::new(),
            arena_temps: None,
        };
        let mut gens = generators(&[
            crate::stage::TlcOrder::default().model("p1".into()),
            crate::stage::TlcOrder::default().model("p2".into()),
        ])
        .unwrap();
        gens.extend(
            generators(&[
                crate::stage::TlcOrder::default().model("a1".into()),
                crate::stage::TlcOrder::default().model("a2".into()),
                crate::stage::TlcOrder::default().model("a3".into()),
            ])
            .unwrap(),
        );
        let c = canon(Default::default(), &layout, &gens)
            .expect("coupled two-component symmetry canonicalizes");
        assert_eq!(c.walk.images(), 12);
        let fixed = fixed_vars(Default::default(), &layout, &gens).expect("fixed_vars succeeds");
        assert_eq!(fixed, BTreeSet::from(["count".to_string()]));
    }
}

pub(crate) mod direct;
