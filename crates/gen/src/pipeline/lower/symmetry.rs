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
//! code does not grow with the group. Where the layout relates no two of the group's factors
//! ([`Group::canon_mode`]), the loop runs over each factor's members in turn, each from the
//! least image the last factor left, which is the least image under the whole group. Where the
//! layout may relate two and the group is too large to walk whole, each state is judged before
//! it is kept (`guard`). An image is built in the canonical form of its register:
//! a mask is remapped, a function is keyed by the images of its keys, a set held as its members
//! is sorted again, and every slot past a length or count stays zero. A handle's image and
//! order come from the interned-value arena, so a module without one calls no arena function
//! and runs on a GPU

mod guard;
mod packed;
mod sorted;

use sorted::Columns;
use warpspec_lir::build::{
    BlockBuilder, BuildResult, ConstRef, ModuleBuilder, StagedArg, StagedLocal, StagedVal as V,
};
use warpspec_lir::ir::{ArenaFn, Int, Pass};
use warpspec_value::canon::{CanonValue, Node, Tree};

use super::compare::eq;
use super::mask::{self, Bits, UniverseId, Way, each};
use super::rep::{Keys, Kind, Rep, Universes, index};
use super::state::Field;
use super::stop::{LR, Stop, bug, carry};
use super::walk::{Lowering, u64v};
use super::words_ty;
use crate::pipeline::symmetry::{CanonMode, Group, ImageTable, Walked};
use crate::pipeline::types::{DeclineReason, LayoutPlan, VarRepr};

/// The function that gives a state's least image
pub(super) const CANON: &str = "canon";

/// The table of the position each member sends each model value to, and what the name of a
/// listed universe's own starts with
const IMAGES: &str = "SYMMETRY_IMAGES";

/// The inverse of [`IMAGES`]: which model value each member maps to a position
const INV_IMAGES: &str = "SYMMETRY_INV_IMAGES";

/// What the name of the slots of a table ends with ([`ImageTable::slots`])
const SLOTS: &str = "SLOTS";

/// The number of the first member of each factor
const FACTORS: &str = "SYMMETRY_FACTORS";

/// Declines a layout that holds a value and not each of its images under `group`, since an
/// image outside its layout would be stored as another value
pub(super) fn check_layout(layout: &LayoutPlan, group: &Group, tree: &Tree) -> LR<()> {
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
    Ok(())
}

/// The permutations [`canon`] walks over the states of `layout`, whose variables load into `reps`
pub(super) fn canon_mode(
    layout: &LayoutPlan,
    group: &Group,
    reps: &[Rep],
    u: &Universes,
) -> LR<CanonMode> {
    let handles = reps.iter().any(|r| holds_handle(r, u));
    Ok(group.canon_mode(&layout.schema, handles)?)
}

fn closed(r: &VarRepr, group: &Group, tree: &Tree) -> LR<bool> {
    let all = |values: &[CanonValue]| Ok(group.preserves(values, tree)?);
    match r {
        VarRepr::Bool | VarRepr::Int { .. } | VarRepr::Interned => Ok(true),
        VarRepr::Enum { values, .. } => all(values),
        VarRepr::BitSet { universe, .. } => all(universe),
        VarRepr::Function { keys, range } => Ok(all(keys)? && closed(range, group, tree)?),
        VarRepr::SparseSet { elem, .. } => closed(elem, group, tree),
        VarRepr::Seq { elem, .. } => closed(elem, group, tree),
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
        Node::Set(xs) | Node::Unsorted(xs) | Node::Seq(xs) => xs.iter().any(value_holds_model),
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
        Rep::Members(e, _) | Rep::Seq(e, _) | Rep::Fun(_, e) | Rep::Graph(_, e, _) => {
            holds_model(e, u)
        }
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
        Rep::Members(e, _) | Rep::Seq(e, _) | Rep::Fun(_, e) | Rep::Graph(_, e, _) => {
            universes(e, u, out)
        }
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
        Rep::Members(e, _) | Rep::Seq(e, _) | Rep::Fun(_, e) | Rep::Graph(_, e, _) => {
            holds_handle(e, u)
        }
        Rep::Tuple(xs) | Rep::Variants(xs) => xs.iter().any(|x| holds_handle(x, u)),
        Rep::Record(fs) => fs.iter().any(|(_, x)| holds_handle(x, u)),
    }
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

/// A table of where each member sends the values of a universe, as the module holds it
struct Lookup {
    images: ConstRef,
    stride: u64,
    slots: Option<ConstRef>,
    universe: u64,
}

impl Lookup {
    fn add(out: &mut ModuleBuilder, name: &str, table: &ImageTable, universe: usize) -> LR<Self> {
        let slots = match &table.slots {
            Some(slots) => Some(out.add_u32_table(format!("{name}_{SLOTS}"), slots)?),
            None => None,
        };
        Ok(Self {
            images: out.add_u32_table(name, &table.images)?,
            stride: table.stride as u64,
            slots,
            universe: universe as u64,
        })
    }

    /// The position member `m` sends the value at position `at` to, a `u32`
    fn image(&self, b: &mut BlockBuilder<'_, '_>, m: &Member, at: V) -> BuildResult<V> {
        let row = m.number.clone().wrapping_mul(u64v(self.stride))?;
        let Some(slots) = &self.slots else {
            return self.images.val().index(row.wrapping_add(at)?);
        };
        let at = b.share("at", at)?;
        let slot = m.factor.clone().wrapping_mul(u64v(self.universe))?;
        let slot = slots.val().index(slot.wrapping_add(at.clone())?)?;
        let by = self
            .images
            .val()
            .index(row.wrapping_add(slot.cast(Int::U64)?)?)?;
        at.cast(Int::U32)?.wrapping_add(by)
    }
}

/// One of the permutations [`canon`] walks
struct Member {
    /// Its number, which starts its row of each table
    number: V,
    /// The factor it is of, 0 where the whole group is walked
    factor: V,
}

/// Emits [`CANON`], which every function that keys a state calls. Where no variable can hold a
/// model value it gives each state itself
pub(super) fn canon(
    out: &mut ModuleBuilder,
    l: &Lowering<'_>,
    group: &Group,
    mode: &CanonMode,
    words: u64,
) -> LR<()> {
    if let CanonMode::Factored { checked, .. } = mode
        && mode.judges()
    {
        guard::emit(out, l, group, checked, words)?;
    }
    let moving: Vec<usize> = (0..l.var_reps.len())
        .filter(|&i| holds_model(&l.var_reps[i], l.u))
        .collect();
    // any state of an orbit can key it, but a VIEW is of the least image. No value relates two
    // factors of a large group here, as the layout or the guard of the state shows
    let large = group.whole_len().is_none();
    let function = match moving[..] {
        [i] => matches!(l.var_reps[i], Rep::Fun(Keys::Scalar(Kind::Model), _)),
        _ => false,
    };
    let sorts = l.view.is_none() && (large || function && group.factors() == 1);
    let (mut sorted, mut left) = (Vec::new(), Vec::new());
    for f in 0..group.factors() {
        let columns = match sorts {
            true => Columns::of(l, group, &moving, f)?,
            false => None,
        };
        // a group walked whole keeps its least image unless the sort is of one leaf a value
        match columns.filter(|c| large || c.is_narrow()) {
            Some(columns) => sorted.push(columns),
            None => left.push(f),
        }
    }
    if !left.is_empty()
        && let Some(result) = packed::emit(out, l, group, &moving, words)
    {
        return Ok(result?);
    }
    let walk = Walk::of(out, l, group, mode, &moving, &left)?;
    carry(|held| {
        out.func(CANON, words_ty(words), false, |f| {
            let s = f.param("s", words_ty(words), Pass::Ref)?;
            let mut b = f.body();
            let t = b.let_val("t", s.get())?;
            if let Some(walk) = &walk {
                held.hold(walk.emit(&mut b, &t))?;
            }
            for columns in &sorted {
                columns.sort(&mut b, &t)?;
            }
            b.ret(t.get())
        })
    })
}

/// The walk over the members of a group, or of some of its factors, for the least image
struct Walk<'a> {
    images: Images<'a>,
    /// The variables a member walked may move
    moving: Vec<usize>,
    /// For each of them, the one factor whose members move it, by its place among those walked,
    /// none where more than one may or the whole group is walked
    only: Vec<Option<usize>>,
    /// Whether each is a function [`is_fixed_model_fun`] tells
    fixed: Vec<bool>,
    /// The number of the first member of each factor and how many factors there are, none
    /// where the whole group is walked
    factors: Option<(ConstRef, usize)>,
    /// How many members the whole group has
    members: usize,
}

impl<'a> Walk<'a> {
    /// The walk over `left`, the factors that are not sorted, or over the whole group where
    /// `mode` takes it whole. None where no member walked moves a variable of `moving`
    fn of(
        out: &mut ModuleBuilder,
        l: &'a Lowering<'a>,
        group: &Group,
        mode: &CanonMode,
        moving: &[usize],
        left: &[usize],
    ) -> LR<Option<Self>> {
        if left.is_empty() {
            return Ok(None);
        }
        let (walked, moving, only) = match mode {
            CanonMode::Whole => (Walked::Whole, moving.to_vec(), vec![None; moving.len()]),
            CanonMode::Factored { mover, .. } => {
                let (mut kept, mut only) = (Vec::new(), Vec::new());
                for &i in moving {
                    let place = mover[i].map(|f| left.iter().position(|&x| x == f));
                    // what a sorted factor alone moves is left to the sort
                    if place != Some(None) {
                        kept.push(i);
                        only.push(place.flatten());
                    }
                }
                (Walked::Factors(left), kept, only)
            }
        };
        if moving.is_empty() {
            return Ok(None);
        }
        if matches!(walked, Walked::Factors(_))
            && moving.iter().any(|&i| holds_handle(&l.var_reps[i], l.u))
        {
            return bug(
                "a handle, which only members of the whole group permute, in a state taken by \
                 factors",
            );
        }
        let images = Images::of(out, l, group, &walked, &moving)?;
        let factors = match walked {
            Walked::Whole => None,
            Walked::Factors(left) => Some((
                out.add_u32_table(FACTORS, &group.factor_bounds(left))?,
                left.len(),
            )),
        };
        let fixed = moving.iter().map(|&i| is_fixed_model_fun(l, group, i));
        Ok(Some(Self {
            images,
            fixed: fixed.collect(),
            moving,
            only,
            factors,
            members: group.whole_len().unwrap_or(0),
        }))
    }

    /// Stores the least image of the state `t` in it
    fn emit(&self, b: &mut BlockBuilder<'_, '_>, t: &StagedLocal) -> LR<()> {
        let l = self.images.l;
        let mut vars = Vec::with_capacity(self.moving.len());
        for (n, &i) in self.moving.iter().enumerate() {
            let value = l.fields[i].read(b, &t.get(), &l.var_reps[i], l.u)?;
            let own = b.let_val(&format!("own{i}"), value)?;
            let least = b.let_val(&format!("least{i}"), own.get())?;
            vars.push(Moving {
                var: i,
                rep: &l.var_reps[i],
                fixed_model_fun: self.fixed[n],
                factor: self.only[n],
                own,
                least,
            });
        }
        carry(|held| match &self.factors {
            None => b.for_range_val("member", u64v(0), u64v(self.members as u64), |b, k| {
                let m = Member {
                    number: k,
                    factor: u64v(0),
                };
                held.hold(self.images.keep_least(b, &vars, &m))
            }),
            Some((bounds, count)) => {
                b.for_range_val("factor", u64v(0), u64v(*count as u64), |b, f| {
                    let bound = |f: V| bounds.val().index(f)?.cast(Int::U64);
                    let first = b.share("first", bound(f.clone())?)?;
                    let end = b.share("end", bound(f.clone().wrapping_add(u64v(1))?)?)?;
                    b.for_range_val("member", first, end, |b, k| {
                        let m = Member {
                            number: k,
                            factor: f.clone(),
                        };
                        held.hold(self.images.keep_least(b, &vars, &m))
                    })?;
                    for v in &vars {
                        b.assign_local(&v.own, v.least.get())?;
                    }
                    Ok(())
                })
            }
        })?;
        for v in &vars {
            l.fields[v.var].store(b, &t.place(), v.least.get(), v.rep, l.u)?;
        }
        Ok(())
    }
}

/// The least image of the state at `s`, for a function emitted after [`canon`]
pub(super) fn least(b: &mut BlockBuilder<'_, '_>, s: &StagedLocal) -> BuildResult<StagedLocal> {
    let image = b.call(CANON, vec![StagedArg::local_ref(s)])?;
    b.let_val("canonical", image)
}

/// Whether the state `t` has a least image [`canon`] finds, for a function emitted after it, or
/// none where the layout shows that every state does
pub(super) fn judged(
    b: &mut BlockBuilder<'_, '_>,
    mode: &CanonMode,
    t: &StagedLocal,
) -> BuildResult<Option<V>> {
    mode.judges().then(|| guard::separable(b, t)).transpose()
}

/// A variable some member may move, with its value in the least image so far
struct Moving<'a> {
    var: usize,
    rep: &'a Rep,
    fixed_model_fun: bool,
    /// The one factor whose members move it, where the factors are walked in turn
    factor: Option<usize>,
    /// Its value in the state the members walked now permute
    own: StagedLocal,
    least: StagedLocal,
}

impl Moving<'_> {
    /// Whether member `m` may move it, or none where that is known
    fn moved_by(&self, m: &Member) -> BuildResult<Option<V>> {
        let f = self.factor.map(|f| m.factor.clone().eq(u64v(f as u64)));
        f.transpose()
    }
}

/// The images of register values under each member
struct Images<'a> {
    l: &'a Lowering<'a>,
    /// Of the model values and the strings beside them
    table: Lookup,
    /// The inverse over the model values, where a moving variable is a function keyed by every
    /// one a member moves
    inverse: Option<Lookup>,
    /// The model values, which every atom's position counts first
    models: u64,
    /// The table of each listed universe whose values some member may move
    positions: Vec<(Positions, Lookup)>,
}

impl<'a> Images<'a> {
    /// The tables of the members `walked`, for the variables `moving`
    fn of(
        out: &mut ModuleBuilder,
        l: &'a Lowering<'a>,
        group: &Group,
        walked: &Walked<'_>,
        moving: &[usize],
    ) -> LR<Self> {
        let mut listed = Vec::new();
        for &i in moving {
            universes(&l.var_reps[i], l.u, &mut listed);
        }
        let mut positions = Vec::with_capacity(listed.len());
        for id in listed {
            let values = match id {
                Positions::Mask(id) => l.u.universe(id).values(),
                Positions::Keys(c) => l.u.keys(Keys::Compound(c)),
            };
            let name = format!("{IMAGES}_{}", positions.len());
            let table = group.table(walked, values, l.tree)?;
            if let (Positions::Keys(_), None) = (id, &table.slots) {
                let mut seen = vec![false; values.len()];
                for row in table.images.chunks_exact(values.len()) {
                    seen.fill(false);
                    for &j in row {
                        if std::mem::replace(&mut seen[j as usize], true) {
                            return bug("a SYMMETRY image repeats a function key");
                        }
                    }
                }
            }
            positions.push((id, Lookup::add(out, &name, &table, values.len())?));
        }
        let models = l.u.values(Kind::Model);
        // a symbol's rank is its model value's, or follows every one of them for a string
        let atoms = match l.u.values(Kind::Symbol) {
            [] => models,
            symbols => symbols,
        };
        let table = group.table(walked, atoms, l.tree)?;
        let inverse = if moving.iter().any(|&i| is_fixed_model_fun(l, group, i)) {
            let inverse = group.inverse(walked, &group.table(walked, models, l.tree)?);
            Some(Lookup::add(out, INV_IMAGES, &inverse, models.len())?)
        } else {
            None
        };
        Ok(Self {
            l,
            table: Lookup::add(out, IMAGES, &table, atoms.len())?,
            inverse,
            models: models.len() as u64,
            positions,
        })
    }

    fn positions(&self, id: Positions) -> LR<&Lookup> {
        let Some((_, table)) = self.positions.iter().find(|(held, _)| *held == id) else {
            return bug("a moving universe without a table of images");
        };
        Ok(table)
    }

    /// Takes the image under member `m` for the least where it is smaller, its first variable
    /// that differs deciding. Once one is greater no later image is built
    fn keep_least(&self, b: &mut BlockBuilder<'_, '_>, vars: &[Moving<'_>], m: &Member) -> LR<()> {
        let tied = b.let_val("tied", V::bool(true))?;
        let smaller = b.let_val("smaller", V::bool(false))?;
        let mut images: Vec<Option<StagedLocal>> = Vec::with_capacity(vars.len());
        for v in vars {
            if v.fixed_model_fun
                && let (Some(inverse), Rep::Fun(_, elem)) = (&self.inverse, v.rep)
            {
                // compare entry-by-entry via the inverse permutation with immediate exit on
                // the first differing key; materialize into `least` only if this member wins
                let open = match v.moved_by(m)? {
                    Some(moved) => tied.get().and(moved)?,
                    None => tied.get(),
                };
                carry(|held| {
                    b.if_then(open, |b| {
                        b.for_range_val("key", u64v(0), u64v(self.models), |b, j| {
                            let from = inverse.image(b, m, j.clone())?.cast(Int::U64)?;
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
            let open = tied.get().or(smaller.get())?;
            let open = match v.moved_by(m)? {
                Some(moved) => open.and(moved)?,
                None => open,
            };
            carry(|held| {
                b.if_then(open, |b| {
                    let x = held.hold(self.image(b, v.rep, &v.own.get(), m))?;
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
                        let Some(inverse) = &self.inverse else {
                            continue;
                        };
                        b.for_range_val("key", u64v(0), u64v(self.models), |b, j| {
                            let from = inverse.image(b, m, j.clone())?.cast(Int::U64)?;
                            let val = v.own.get().field(1)?.index(from)?;
                            b.assign(v.least.place().field(1)?.index(j)?, val)
                        })?;
                    }
                }
            }
            Ok(())
        })?)
    }

    /// The image of `x` under member `m`, in the same register form
    fn image(&self, b: &mut BlockBuilder<'_, '_>, rep: &Rep, x: &V, m: &Member) -> LR<V> {
        let u = self.l.u;
        if !holds_model(rep, u) {
            return Ok(x.clone());
        }
        match rep {
            Rep::Handle => Ok(V::arena(
                ArenaFn::Permute,
                vec![x.clone(), m.number.clone().cast(Int::U32)?],
            )?),
            Rep::Atom(_) => Ok(self.table.image(b, m, x.clone().cast(Int::U64)?)?),
            Rep::Set(kind) => {
                let count = u64v(u.values(*kind).len() as u64);
                let from = b.let_val("members", x.clone())?;
                let to = b.let_val("moved", u64v(0))?;
                b.for_range_val("atom", u64v(0), count, |b, i| {
                    b.if_then(has(&from.get(), &i)?, |b| {
                        let j = self.table.image(b, m, i)?.cast(Int::U64)?;
                        b.assign_local(&to, to.get().bit_or(u64v(1).shift_left(j)?)?)
                    })
                })?;
                Ok(to.get())
            }
            Rep::Fun(kind, r) => {
                let count = u.keys(*kind).len() as u64;
                let moved = match *kind {
                    Keys::Scalar(Kind::Model | Kind::Symbol) => Some(&self.table),
                    Keys::Compound(c) => Positions::compound(c, u)
                        .map(|id| self.positions(id))
                        .transpose()?,
                    Keys::Scalar(Kind::Bool | Kind::Int | Kind::Str) => None,
                };
                let present = u.present(*kind);
                let from = b.let_val("function", x.clone())?;
                let to = b.let_val("moved", rep.zero(u)?)?;
                carry(|held| {
                    b.for_range_val("key", u64v(0), u64v(count), |b, i| {
                        b.if_then(present.has(from.get().field(0)?, &i)?, |b| {
                            let value = from.get().field(1)?.index(i.clone())?;
                            let value = held.hold(self.image(b, r, &value, m))?;
                            let j = match moved {
                                Some(table) => table.image(b, m, i)?.cast(Int::U64)?,
                                None => i,
                            };
                            let j = b.let_val("to", j)?;
                            let (place, held) = (to.place().field(0)?, to.get().field(0)?);
                            present.add(b, place, held, &j.get())?;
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
                        let value = held.hold(self.image(b, e, &value, m))?;
                        b.assign(to.place().field(1)?.index(i)?, value)
                    })
                })?;
                Ok(to.get())
            }
            Rep::Members(e, _) => self.members(b, rep, e, x, m),
            // a state keeps a place for each key, so only a computed function is listed
            Rep::Graph(..) => bug("a listed function in a state"),
            Rep::Tuple(parts) => Ok(V::tuple(self.parts(b, parts.iter(), x, m)?)),
            Rep::Record(fields) => {
                let forms = fields.iter().map(|(_, r)| r);
                Ok(V::tuple(self.parts(b, forms, x, m)?))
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
                            let value = held.hold(self.image(b, row, &value, m))?;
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
                let to = b.let_val("moved", rep.zero(u)?)?;
                each(b, &bits, &Way::Up, &from, &mut |b, at| {
                    let j = table.image(b, m, at)?.cast(Int::U64)?;
                    let j = b.share("to", j)?;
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
        m: &Member,
    ) -> LR<Vec<V>> {
        forms
            .enumerate()
            .map(|(i, r)| {
                let part = x.clone().field(index(i)?)?;
                let image = self.image(b, r, &part, m)?;
                Ok(b.share("part", image)?)
            })
            .collect()
    }

    /// The images of a set's members in order. Distinct members have distinct images, so the
    /// count stays and each goes in before the first greater one
    fn members(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        elem: &Rep,
        x: &V,
        m: &Member,
    ) -> LR<V> {
        let from = b.let_val("members", x.clone())?;
        let to = b.let_val("moved", rep.zero(self.l.u)?)?;
        carry(|held| {
            b.for_range_val("at", u64v(0), from.get().field(0)?, |b, i| {
                let value = from.get().field(1)?.index(i.clone())?;
                let value = held.hold(self.image(b, elem, &value, m))?;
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
