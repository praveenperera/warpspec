//! `canon`: the least image of a state under the SYMMETRY's group, which every key of the
//! state is taken from
//!
//! TLC's `TLCStateMut.fingerPrint` permutes the values one variable at a time and keeps an
//! image whose first variable that differs from the least so far is smaller. `canon` does the
//! same over the register forms of the variables a permutation can move, in the states'
//! variable order and in TLC's order of values ([`Lowering::less`]), so an orbit has one least
//! image whatever state of it the search met. Where TLC's own choice depends on the order of
//! SANY's symbol table, the analysis has shown that the key does not
//!
//! A small closed group without a VIEW can instead use the least packed word vector.
//! Other members run as one loop over a table of where each sends each model value, so the
//! code does not grow with the group. An image is built in the canonical form of its register:
//! a mask is remapped, a function is keyed by the images of its keys, a set held as its members
//! is sorted again, and every slot past a length or count stays zero. A handle's image and
//! order come from the interned-value arena, so a module without one calls no arena function
//! and runs on a GPU

mod packed;

use warpspec_lir::build::state::{Leaf, read as read_leaf, write as write_leaf};
use warpspec_lir::build::{
    BlockBuilder, BuildResult, ConstRef, ModuleBuilder, StagedArg, StagedLocal, StagedVal as V,
};
use warpspec_lir::ir::{ArenaFn, Int, Pass};
use warpspec_value::canon::{CanonValue, Node, Tree};

use super::compare::eq;
use super::mask::{self, Bits, UniverseId, each};
use super::rep::{Keys, Kind, Rep, Universes, index};
use super::state::Field;
use super::stop::{LR, Stop, bug, carry};
use super::walk::{Lowering, u64v};
use super::words_ty;
use crate::pipeline::symmetry::{CanonMode, Group};
use crate::pipeline::types::{DeclineReason, LayoutPlan, VarRepr};

/// The function that gives a state's least image
pub(super) const CANON: &str = "canon";

/// The table of the position each member sends each model value to, and what the name of a
/// listed universe's own starts with
const IMAGES: &str = "SYMMETRY_IMAGES";

/// The inverse of [`IMAGES`]: which model value member `k` maps to position `j`
const INV_IMAGES: &str = "SYMMETRY_INV_IMAGES";

/// Cumulative member offsets for each factor in factored canonicalization
const FACTOR_AT: &str = "SYM_FACTOR_AT";

/// Declines a layout that holds a value and not each of its images under `group`, since an
/// image outside its layout would be stored as another value, and resolves the [`CanonMode`]
/// (declining coupled groups that exceed `MAX_GROUP` with their exact order).
pub(super) fn check_layout(layout: &LayoutPlan, group: &Group, tree: &Tree) -> LR<CanonMode> {
    for v in &layout.schema.vars {
        if !closed(&v.repr, group, tree)? {
            return Err(Stop::Decline(DeclineReason::LayoutLimit {
                var: Some(v.var),
                why: format!(
                    "the layout of {} holds a value and not its image under the SYMMETRY",
                    v.name
                ),
            }));
        }
    }
    Ok(group.canon_mode(&layout.schema)?)
}

fn closed(r: &VarRepr, group: &Group, tree: &Tree) -> LR<bool> {
    let all = |values: &[CanonValue]| Ok(group.preserves(values, tree)?);
    match r {
        VarRepr::Bool | VarRepr::Int { .. } | VarRepr::Interned => Ok(true),
        VarRepr::Enum { values, .. } => all(values),
        VarRepr::BitSet { universe, .. } => all(universe),
        VarRepr::Function { keys, range } => Ok(all(keys)? && closed(range, group, tree)?),
        VarRepr::SparseSet { elem, .. } | VarRepr::Seq { elem, .. } => closed(elem, group, tree),
        VarRepr::Tuple(parts) => every(parts.iter(), group, tree),
        VarRepr::Record(fields) => every(fields.iter().map(|(_, f)| f), group, tree),
        VarRepr::Map { universe, range } => Ok(all(universe)? && closed(range, group, tree)?),
    }
}

fn every<'r>(parts: impl Iterator<Item = &'r VarRepr>, group: &Group, tree: &Tree) -> LR<bool> {
    for r in parts {
        if !closed(r, group, tree)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Whether `v` holds any model value
fn value_holds_model(v: &CanonValue) -> bool {
    match v.node() {
        Node::Bool(_) | Node::Int(_) | Node::Str(_) => false,
        Node::Model(_) => true,
        Node::Set(xs) | Node::Seq(xs) => xs.iter().any(value_holds_model),
        Node::Rec(fs) => fs.iter().any(|(_, x)| value_holds_model(x)),
        Node::Fun(kv) => kv
            .iter()
            .any(|(k, x)| value_holds_model(k) || value_holds_model(x)),
    }
}

/// Whether a value of this form can hold a model value
fn holds_model(rep: &Rep, u: &Universes) -> bool {
    match rep {
        Rep::Handle
        | Rep::Atom(Kind::Model | Kind::Symbol)
        | Rep::Set(Kind::Model | Kind::Symbol)
        | Rep::Fun(Keys::Scalar(Kind::Model | Kind::Symbol), _) => true,
        Rep::Fun(Keys::Compound(c), e) => Positions::compound(*c, u).is_some() || holds_model(e, u),
        Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) => false,
        Rep::Mask(id) => holds_model(u.universe(*id).rep(), u),
        Rep::Members(e, _) | Rep::Seq(e, _) | Rep::Fun(_, e) => holds_model(e, u),
        Rep::Tuple(xs) | Rep::Variants(xs) => xs.iter().any(|x| holds_model(x, u)),
        Rep::Record(fs) => fs.iter().any(|(_, x)| holds_model(x, u)),
    }
}

/// Positions in a register whose indices move with their values
#[derive(Clone, Copy, PartialEq, Eq)]
enum Positions {
    Mask(UniverseId),
    Keys(usize),
}

impl Positions {
    fn compound(c: usize, u: &Universes) -> Option<Self> {
        u.keys(Keys::Compound(c))
            .iter()
            .any(value_holds_model)
            .then_some(Self::Keys(c))
    }
}

fn universes(rep: &Rep, u: &Universes, out: &mut Vec<Positions>) {
    if !holds_model(rep, u) {
        return;
    }
    match rep {
        Rep::Mask(id) if !out.contains(&Positions::Mask(*id)) => out.push(Positions::Mask(*id)),
        Rep::Fun(Keys::Compound(c), e) => {
            if let Some(positions) = Positions::compound(*c, u)
                && !out.contains(&positions)
            {
                out.push(positions);
            }
            universes(e, u, out);
        }
        Rep::Members(e, _) | Rep::Seq(e, _) | Rep::Fun(_, e) => universes(e, u, out),
        Rep::Tuple(xs) | Rep::Variants(xs) => xs.iter().for_each(|x| universes(x, u, out)),
        Rep::Record(fs) => fs.iter().for_each(|(_, x)| universes(x, u, out)),
        Rep::Mask(_) | Rep::Handle | Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) => {}
    }
}

/// Whether a value of this form can hold an interned arena handle
fn holds_handle(rep: &Rep, u: &Universes) -> bool {
    match rep {
        Rep::Handle => true,
        Rep::Bool | Rep::Int | Rep::Atom(_) | Rep::Set(_) => false,
        Rep::Mask(id) => holds_handle(u.universe(*id).rep(), u),
        Rep::Members(e, _) | Rep::Seq(e, _) | Rep::Fun(_, e) => holds_handle(e, u),
        Rep::Tuple(xs) | Rep::Variants(xs) => xs.iter().any(|x| holds_handle(x, u)),
        Rep::Record(fs) => fs.iter().any(|(_, x)| holds_handle(x, u)),
    }
}

/// The scalar leaf holding a field when it packs into a single word slice whose raw code
/// uniquely identifies its value, or `Some(None)` when the field has a single possible value
fn single_scalar_leaf(field: &Field) -> Option<Option<Leaf>> {
    match field {
        Field::Bool(leaf) => Some(Some(*leaf)),
        Field::Int { leaf, .. } | Field::Enum { leaf, .. } => Some(*leaf),
        Field::Handle(_)
        | Field::BitSet { .. }
        | Field::Tuple(_)
        | Field::Record(_)
        | Field::Fun { .. }
        | Field::Map { .. }
        | Field::Seq { .. }
        | Field::Sparse { .. } => None,
    }
}

/// Whether two scalar slots encode values identically, so swapping their raw leaf codes
/// permutes their TLA+ values without changing any value's meaning
fn same_scalar_encoding(a: &Field, b: &Field) -> bool {
    match (a, b) {
        (Field::Bool(la), Field::Bool(lb)) => la.width() == lb.width(),
        (
            Field::Int {
                leaf: la,
                min: mina,
                max: maxa,
            },
            Field::Int {
                leaf: lb,
                min: minb,
                max: maxb,
            },
        ) => mina == minb && maxa == maxb && la.map(Leaf::width) == lb.map(Leaf::width),
        (
            Field::Enum {
                leaf: la,
                values: va,
            },
            Field::Enum {
                leaf: lb,
                values: vb,
            },
        ) => la.map(Leaf::width) == lb.map(Leaf::width) && va.all().eq(vb.all()),
        _ => false,
    }
}

/// When `canon` is only used to key orbits (no VIEW and no arena handle whose TLC order could
/// fail), a single moving total-domain function on model keys with a non-model single-leaf
/// range under the full symmetric group on its moved keys is canonicalized by sorting those
/// leaves directly without iterating over the group
fn full_symmetric_fun_leaves(
    l: &Lowering<'_>,
    group: &Group,
    moving: &[usize],
) -> Option<Vec<Leaf>> {
    if l.view.is_some() || moving.len() != 1 {
        return None;
    }
    let var = moving[0];
    let rep = &l.var_reps[var];
    if holds_handle(rep, l.u) {
        return None;
    }
    let Rep::Fun(Keys::Scalar(Kind::Model), elem) = rep else {
        return None;
    };
    if holds_model(elem, l.u) {
        return None;
    }
    let Field::Fun { keys, range } = &l.fields[var] else {
        return None;
    };
    let moved_atoms = group.atoms();
    if moved_atoms.len() < 2 || moved_atoms.len() > 12 {
        return None;
    }
    let whole_len = group.whole_len()?;
    let factorial = (1..=moved_atoms.len() as u64).try_fold(1u64, u64::checked_mul)?;
    if factorial != whole_len as u64 + 1 {
        return None;
    }
    let mut leaves = Vec::with_capacity(moved_atoms.len());
    let mut first_slot: Option<&Field> = None;
    let mut matched = 0usize;
    for (key, slot) in keys.iter().zip(range) {
        if moved_atoms.contains(key) {
            matched += 1;
            let leaf = single_scalar_leaf(slot)?;
            match first_slot {
                None => first_slot = Some(slot),
                Some(first) if !same_scalar_encoding(first, slot) => return None,
                Some(_) => {}
            }
            if let Some(leaf) = leaf {
                leaves.push(leaf);
            }
        }
    }
    (matched == moved_atoms.len()).then_some(leaves)
}

/// Whether `v` is a fixed-domain model-keyed function whose domain is closed under `group`
/// and whose range values never move under `group`
fn is_fixed_model_fun(l: &Lowering<'_>, group: &Group, var: usize) -> bool {
    let Field::Fun { keys, .. } = &l.fields[var] else {
        return false;
    };
    let Rep::Fun(Keys::Scalar(Kind::Model), elem) = &l.var_reps[var] else {
        return false;
    };
    !holds_model(elem, l.u) && group.atoms().iter().all(|a| keys.contains(a))
}

/// Builds the inverse of `table` (`models` entries per member)
fn invert_table(table: &[u32], models: usize) -> Vec<u32> {
    let mut inv = vec![0u32; table.len()];
    if models == 0 {
        return inv;
    }
    for (row, inv_row) in table.chunks_exact(models).zip(inv.chunks_exact_mut(models)) {
        for (from, &to) in row.iter().enumerate() {
            inv_row[to as usize] = from as u32;
        }
    }
    inv
}

/// Emits [`CANON`], which every function that keys a state calls. Where no variable can hold a
/// model value it gives each state itself
pub(super) fn canon(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    group: &Group,
    mode: CanonMode,
    words: u64,
) -> LR<()> {
    let moving: Vec<usize> = (0..l.var_reps.len())
        .filter(|&i| holds_model(&l.var_reps[i], l.u))
        .collect();
    if mode == CanonMode::Factored
        && moving.iter().any(|&i| holds_handle(&l.var_reps[i], l.u))
    {
        return bug("factored SYMMETRY lowering reached an interned handle variable");
    }
    if group.fits_whole() {
        if let Some(leaves) = full_symmetric_fun_leaves(l, group, &moving) {
            return carry(|_| {
                out.func(CANON, words_ty(words), false, |f| {
                    let s = f.param("s", words_ty(words), Pass::Ref)?;
                    let mut b = f.body();
                    if leaves.len() < 2 {
                        return b.ret(s.get());
                    }
                    let mut vals = Vec::with_capacity(leaves.len());
                    for (i, &leaf) in leaves.iter().enumerate() {
                        let v = read_leaf(s.get(), leaf)?;
                        vals.push(b.let_val(&format!("slot{i}"), v)?);
                    }
                    // branchless insertion sorting network over the packed leaf codes
                    for i in 1..vals.len() {
                        for j in (0..i).rev() {
                            let a = b.let_val("a", vals[j].get())?;
                            let c = vals[j + 1].get();
                            let ordered = b.share("ord", a.get().le(c.clone())?)?;
                            let lo = V::select(ordered.clone(), a.get(), c.clone())?;
                            let hi = V::select(ordered, c, a.get())?;
                            b.assign_local(&vals[j], lo)?;
                            b.assign_local(&vals[j + 1], hi)?;
                        }
                    }
                    let t = b.let_val("t", s.get())?;
                    for (&leaf, val) in leaves.iter().zip(&vals) {
                        write_leaf(&mut b, t.place(), leaf, val.get())?;
                    }
                    b.ret(t.get())
                })
            });
        }
        if let Some(result) = packed::emit(out, l, group, &moving, words) {
            return Ok(result?);
        }
    }
    let images = if moving.is_empty() {
        None
    } else {
        let mut listed = Vec::new();
        for &i in &moving {
            universes(&l.var_reps[i], l.u, &mut listed);
        }
        let mut positions = Vec::with_capacity(listed.len());
        for id in listed {
            let values = match id {
                Positions::Mask(id) => l.u.universe(id).values(),
                Positions::Keys(c) => l.u.keys(Keys::Compound(c)),
            };
            let name = format!("{IMAGES}_{}", positions.len());
            let table = group.table_for(mode, values, l.tree)?;
            if let Positions::Keys(_) = id {
                let mut seen = vec![false; values.len()];
                for row in table.chunks_exact(values.len()) {
                    seen.fill(false);
                    for &j in row {
                        if std::mem::replace(&mut seen[j as usize], true) {
                            return bug("a SYMMETRY image repeats a function key");
                        }
                    }
                }
            }
            positions.push((id, out.add_u32_table(&name, &table)?));
        }
        let models = l.u.values(Kind::Model);
        // a symbol's rank is its model value's, or follows every one of them for a string
        let atoms = match l.u.values(Kind::Symbol) {
            [] => models,
            symbols => symbols,
        };
        let table = group.table_for(mode, atoms, l.tree)?;
        let inv_table = if moving.iter().any(|&i| is_fixed_model_fun(l, group, i)) {
            let inv = invert_table(&group.table_for(mode, models, l.tree)?, models.len());
            Some(out.add_u32_table(INV_IMAGES, &inv)?)
        } else {
            None
        };
        let factor_at = match mode {
            CanonMode::Whole => None,
            CanonMode::Factored => Some(out.add_u32_table(FACTOR_AT, group.factor_at())?),
        };
        Some(Images {
            l,
            table: out.add_u32_table(IMAGES, &table)?,
            inv_table,
            factor_at,
            models: models.len() as u64,
            atoms: atoms.len() as u64,
            positions,
        })
    };
    carry(|held| {
        out.func(CANON, words_ty(words), false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let mut b = f.body();
            let Some(images) = &images else {
                return b.ret(s.get());
            };
            let mut vars = Vec::with_capacity(moving.len());
            for &i in &moving {
                let value = held.hold(l.fields[i].read(&mut b, &s.get(), &l.var_reps[i], l.u))?;
                let own = b.let_val(&format!("own{i}"), value)?;
                let least = b.let_val(&format!("least{i}"), own.get())?;
                vars.push(Moving {
                    var: i,
                    rep: &l.var_reps[i],
                    fixed_model_fun: is_fixed_model_fun(l, group, i),
                    own,
                    least,
                });
            }
            match mode {
                CanonMode::Whole => {
                    let members = group.whole_len().unwrap_or(0) as u64;
                    b.for_range_val("member", u64v(0), u64v(members), |b, k| {
                        held.hold(images.keep_least(b, &vars, k))
                    })?;
                }
                CanonMode::Factored => {
                    let factor_at = images
                        .factor_at
                        .as_ref()
                        .expect("factor boundaries emitted for Factored mode");
                    let factors = group.factor_count() as u64;
                    b.for_range_val("factor", u64v(0), u64v(factors), |b, fi| {
                        let start = b.share(
                            "start",
                            factor_at.val().index(fi.clone())?.cast(Int::U64)?,
                        )?;
                        let end = b.share(
                            "end",
                            factor_at
                                .val()
                                .index(fi.wrapping_add(u64v(1))?)?
                                .cast(Int::U64)?,
                        )?;
                        b.for_range_val("member", start, end, |b, k| {
                            held.hold(images.keep_least(b, &vars, k))
                        })?;
                        for v in &vars {
                            b.assign_local(&v.own, v.least.get())?;
                        }
                        Ok(())
                    })?;
                }
            }
            let t = b.let_val("t", s.get())?;
            for v in &vars {
                held.hold(l.fields[v.var].store(&mut b, &t.place(), v.least.get(), v.rep, l.u))?;
            }
            b.ret(t.get())
        })
    })
}

/// The least image of the state at `s`, for a function emitted after [`canon`]
pub(super) fn least(b: &mut BlockBuilder<'_, '_>, s: &StagedLocal) -> BuildResult<StagedLocal> {
    let image = b.call(CANON, vec![StagedArg::local_ref(s)])?;
    b.let_val("canonical", image)
}

/// A variable some member may move: its value in the state, and in the least image so far
struct Moving<'a> {
    var: usize,
    rep: &'a Rep,
    fixed_model_fun: bool,
    own: StagedLocal,
    least: StagedLocal,
}

/// The images of register values under each member
struct Images<'a> {
    l: &'a Lowering<'a>,
    table: ConstRef,
    /// Inverse of `table` when some moving variable is a fixed-domain model-keyed function
    inv_table: Option<ConstRef>,
    /// Factor boundaries when lowering in factored mode
    factor_at: Option<ConstRef>,
    /// The model values, the first entries of each member's row of the table
    models: u64,
    /// The model values and strings each member's row of the table has
    atoms: u64,
    /// The table of each listed universe whose values some member may move
    positions: Vec<(Positions, ConstRef)>,
}

impl Images<'_> {
    fn positions(&self, id: Positions) -> LR<&ConstRef> {
        let Some((_, table)) = self.positions.iter().find(|(held, _)| *held == id) else {
            return bug("a moving universe without a table of images");
        };
        Ok(table)
    }

    /// Takes the image under member `k` for the least where it is smaller, its first variable
    /// that differs deciding. Once one is greater no later image is built
    fn keep_least(&self, b: &mut BlockBuilder<'_, '_>, vars: &[Moving<'_>], k: V) -> LR<()> {
        let tied = b.let_val("tied", V::bool(true))?;
        let smaller = b.let_val("smaller", V::bool(false))?;
        let mut images: Vec<Option<StagedLocal>> = Vec::with_capacity(vars.len());
        for v in vars {
            if v.fixed_model_fun
                && let (Some(inv), Rep::Fun(_, elem)) = (self.inv_table.as_ref(), v.rep)
            {
                // compare entry-by-entry via the inverse permutation with immediate exit on
                // the first differing key; materialize into `least` only if this member wins
                let row = b.share("inv_row", k.clone().wrapping_mul(u64v(self.models))?)?;
                carry(|held| {
                    b.if_then(tied.get(), |b| {
                        b.for_range_val("key", u64v(0), u64v(self.models), |b, j| {
                            let from = inv
                                .val()
                                .index(row.clone().wrapping_add(j.clone())?)?
                                .cast(Int::U64)?;
                            let cand = b.share("cand", v.own.get().field(1)?.index(from)?)?;
                            let best = b.share("best", v.least.get().field(1)?.index(j)?)?;
                            let same = eq(b, elem, &cand, &best, self.l.u)?;
                            b.if_then(same.logical_not()?, |b| {
                                let less = held.hold(self.l.less(b, elem, cand, best))?;
                                b.assign_local(&smaller, less)?;
                                b.assign_local(&tied, V::bool(false))?;
                                b.break_loop()
                            })
                        })
                    })
                })?;
                images.push(None);
                continue;
            }
            let image = b.let_val(&format!("image{}", v.var), v.own.get())?;
            carry(|held| {
                b.if_then(tied.get().or(smaller.get())?, |b| {
                    let x = held.hold(self.image(b, v.rep, &v.own.get(), &k))?;
                    b.assign_local(&image, x)?;
                    b.if_then(tied.get(), |b| {
                        let same = eq(b, v.rep, &image.get(), &v.least.get(), self.l.u)?;
                        b.if_then(same.logical_not()?, |b| {
                            let less =
                                held.hold(self.l.less(b, v.rep, image.get(), v.least.get()))?;
                            b.assign_local(&smaller, less)?;
                            b.assign_local(&tied, V::bool(false))
                        })
                    })
                })
            })?;
            images.push(Some(image));
        }
        Ok(b.if_then(smaller.get(), |b| {
            for (v, image) in vars.iter().zip(&images) {
                match image {
                    Some(image) => b.assign_local(&v.least, image.get())?,
                    None => {
                        let Some(inv) = self.inv_table.as_ref() else {
                            continue;
                        };
                        let row = b.share("inv_row", k.clone().wrapping_mul(u64v(self.models))?)?;
                        b.for_range_val("key", u64v(0), u64v(self.models), |b, j| {
                            let from = inv
                                .val()
                                .index(row.clone().wrapping_add(j.clone())?)?
                                .cast(Int::U64)?;
                            let val = v.own.get().field(1)?.index(from)?;
                            b.assign(v.least.place().field(1)?.index(j)?, val)
                        })?;
                    }
                }
            }
            Ok(())
        })?)
    }

    /// Where member `k` sends the model value or symbol at position `at`
    fn atom(&self, k: &V, at: V) -> BuildResult<V> {
        self.table
            .val()
            .index(k.clone().wrapping_mul(u64v(self.atoms))?.wrapping_add(at)?)
    }

    /// The image of `x` under member `k`, in the same register form
    fn image(&self, b: &mut BlockBuilder<'_, '_>, rep: &Rep, x: &V, k: &V) -> LR<V> {
        let u = self.l.u;
        if !holds_model(rep, u) {
            return Ok(x.clone());
        }
        match rep {
            Rep::Handle => Ok(V::arena(
                ArenaFn::Permute,
                vec![x.clone(), k.clone().cast(Int::U32)?],
            )?),
            Rep::Atom(_) => Ok(self.atom(k, x.clone().cast(Int::U64)?)?),
            Rep::Set(kind) => {
                let count = u64v(u.values(*kind).len() as u64);
                let from = b.let_val("members", x.clone())?;
                let to = b.let_val("moved", u64v(0))?;
                b.for_range_val("atom", u64v(0), count, |b, i| {
                    b.if_then(has(&from.get(), &i)?, |b| {
                        let j = self.atom(k, i)?.cast(Int::U64)?;
                        b.assign_local(&to, to.get().bit_or(u64v(1).shift_left(j)?)?)
                    })
                })?;
                Ok(to.get())
            }
            Rep::Fun(kind, r) => {
                let count = u.keys(*kind).len() as u64;
                let moved = match *kind {
                    Keys::Scalar(Kind::Model | Kind::Symbol) => Some((&self.table, self.atoms)),
                    Keys::Compound(c) => Positions::compound(c, u)
                        .map(|id| self.positions(id))
                        .transpose()?
                        .map(|table| (table, count)),
                    Keys::Scalar(Kind::Bool | Kind::Int | Kind::Str) => None,
                };
                let from = b.let_val("function", x.clone())?;
                let to = b.let_val("moved", rep.zero(u)?)?;
                carry(|held| {
                    b.for_range_val("key", u64v(0), u64v(count), |b, i| {
                        b.if_then(has(&from.get().field(0)?, &i)?, |b| {
                            let value = from.get().field(1)?.index(i.clone())?;
                            let value = held.hold(self.image(b, r, &value, k))?;
                            let j = if let Some((table, stride)) = moved {
                                let row = k.clone().wrapping_mul(u64v(stride))?;
                                table.val().index(row.wrapping_add(i)?)?.cast(Int::U64)?
                            } else {
                                i
                            };
                            let j = b.let_val("to", j)?;
                            let domain = to.get().field(0)?.bit_or(u64v(1).shift_left(j.get())?)?;
                            b.assign(to.place().field(0)?, domain)?;
                            b.assign(to.place().field(1)?.index(j.get())?, value)
                        })
                    })
                })?;
                Ok(to.get())
            }
            Rep::Seq(e, _) => {
                let to = b.let_val("moved", x.clone())?;
                carry(|held| {
                    b.for_range_val("at", u64v(0), to.get().field(0)?, |b, i| {
                        let value = to.get().field(1)?.index(i.clone())?;
                        let value = held.hold(self.image(b, e, &value, k))?;
                        b.assign(to.place().field(1)?.index(i)?, value)
                    })
                })?;
                Ok(to.get())
            }
            Rep::Members(e, _) => self.members(b, rep, e, x, k),
            Rep::Tuple(parts) => Ok(V::tuple(self.parts(b, parts.iter(), x, k)?)),
            Rep::Record(fields) => {
                let forms = fields.iter().map(|(_, r)| r);
                Ok(V::tuple(self.parts(b, forms, x, k)?))
            }
            Rep::Variants(rows) => {
                let to = b.let_val("moved", x.clone())?;
                for (i, row) in rows.iter().enumerate() {
                    // a permutation keeps a record's domain, and an inactive payload is zero
                    let live = to.get().field(0)?.eq(V::u32(index(i)?))?;
                    let at = index(i + 1)?;
                    carry(|held| {
                        b.if_then(live, |b| {
                            let value = to.get().field(at)?;
                            let value = held.hold(self.image(b, row, &value, k))?;
                            b.assign(to.place().field(at)?, value)
                        })
                    })?;
                }
                Ok(to.get())
            }
            Rep::Mask(id) => {
                let table = self.positions(Positions::Mask(*id))?;
                let from = b.share("members", x.clone())?;
                let Some(bits) = Bits::of(rep, &from, u)? else {
                    return bug("a set of bits without words");
                };
                let row = k.clone().wrapping_mul(u64v(u.universe(*id).len() as u64))?;
                let row = b.share("row", row)?;
                let to = b.let_val("moved", rep.zero(u)?)?;
                each(b, &bits, None, &from, &mut |b, at| {
                    let j = table.val().index(row.clone().wrapping_add(at)?)?;
                    let j = b.share("to", j.cast(Int::U64)?)?;
                    mask::add(b, rep, &to, &j)
                })?;
                Ok(to.get())
            }
            Rep::Bool | Rep::Int => Ok(x.clone()),
        }
    }

    /// The images of a product's parts, each in its own form
    fn parts<'r>(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        forms: impl Iterator<Item = &'r Rep>,
        x: &V,
        k: &V,
    ) -> LR<Vec<V>> {
        forms
            .enumerate()
            .map(|(i, r)| {
                let part = x.clone().field(index(i)?)?;
                let image = self.image(b, r, &part, k)?;
                Ok(b.share("part", image)?)
            })
            .collect()
    }

    /// The images of a set's members in order. Distinct members have distinct images, so the
    /// count stays and each goes in before the first greater one
    fn members(&self, b: &mut BlockBuilder<'_, '_>, rep: &Rep, elem: &Rep, x: &V, k: &V) -> LR<V> {
        let from = b.let_val("members", x.clone())?;
        let to = b.let_val("moved", rep.zero(self.l.u)?)?;
        carry(|held| {
            b.for_range_val("at", u64v(0), from.get().field(0)?, |b, i| {
                let value = from.get().field(1)?.index(i.clone())?;
                let value = held.hold(self.image(b, elem, &value, k))?;
                let value = b.let_val("member_image", value)?;
                let j = b.let_val("slot", i.clone())?;
                let open = b.let_val("open", j.get().gt(u64v(0))?)?;
                b.while_loop(open.get(), |b| {
                    let before = b.let_val("before", j.get().wrapping_sub(u64v(1))?)?;
                    let other = b.let_val("other", to.get().field(1)?.index(before.get())?)?;
                    let less = held.hold(self.l.less(b, elem, value.get(), other.get()))?;
                    b.assign_local(&open, less)?;
                    b.if_then(open.get(), |b| {
                        b.assign(to.place().field(1)?.index(j.get())?, other.get())?;
                        b.assign_local(&j, before.get())?;
                        b.assign_local(&open, j.get().gt(u64v(0))?)
                    })
                })?;
                b.assign(to.place().field(1)?.index(j.get())?, value.get())?;
                b.assign(to.place().field(0)?, i.wrapping_add(u64v(1))?)
            })
        })?;
        Ok(to.get())
    }
}

/// Whether `mask` holds the universe position `i`
fn has(mask: &V, i: &V) -> BuildResult<V> {
    mask.clone()
        .shift_right(i.clone())?
        .bit_and(u64v(1))?
        .ne(u64v(0))
}
