//! The SYMMETRY's permutations, and the least of a state's images under them

use std::cell::Cell;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, HashSet};

use warpspec_sema::hir::OpDef;
use warpspec_tlc_value::RuntimeClass;

use crate::error::{Fault, R};
use crate::eval::{Ctx, Machine};
use crate::fingerprint;
use crate::list::List;
use crate::load::Program;
use crate::par;
use crate::value::{self, Atom, Budget, Items, Lazy, Value};

/// Result of canonicalizing a state under `SYMMETRY`
#[derive(Debug, PartialEq)]
pub(crate) struct Orbit {
    /// The least permutation in TLC's `compareTo` order
    pub(crate) state: List<Value>,
    /// Whether some permutation strictly improved on the original state (`minvals != this.values`
    /// in TLC, which decides whether `VIEW` evaluates on a fresh `TLCStateMut(minvals)` at level
    /// 1 with a singleton `Trace`, or on `this`)
    pub(crate) changed: bool,
    /// Per variable index, whether any permutation moved this variable's value
    pub(crate) moved: Vec<bool>,
    /// Per variable index, whether TLC permutes this variable's value in whichever order it
    /// compares the variables. Its loop leaves an image at the first variable greater than the
    /// least one's, so it may never build what a later variable holds
    pub(crate) reached: Vec<bool>,
}

/// The atoms one permutation moves, and where to
type Moves = BTreeMap<Atom, Atom>;

/// The permutations of the SYMMETRY's group, less the identity, in the order TLC's closure gives
/// them. Every image of a state looks each of its model values up in one, so the lookup is by
/// index
#[derive(Clone, Default)]
pub(crate) struct Permutations {
    /// The atoms some permutation moves
    atoms: Vec<Atom>,
    /// By an atom's rank, its index in `atoms`, or [`STAYS`]
    index: Vec<u32>,
    /// What each permutation maps each of `atoms` to, a permutation after another
    images: Vec<Value>,
    /// Whether some image is of another model type than its atom
    type_changing: bool,
}

/// The index of an atom no permutation moves
const STAYS: u32 = u32::MAX;

/// One of the [`Permutations`]
#[derive(Clone, Copy)]
struct Permutation<'a> {
    group: &'a Permutations,
    /// By the index of an atom
    images: &'a [Value],
}

impl Permutations {
    fn of(group: &[Moves]) -> Self {
        // by rank, as comparing two atoms of unknown order spoils the run's answer
        let moved: BTreeMap<usize, &Atom> = group
            .iter()
            .flat_map(BTreeMap::keys)
            .map(|a| (a.rank(), a))
            .collect();
        let atoms: Vec<Atom> = moved.into_values().cloned().collect();
        let mut index = vec![STAYS; atoms.last().map_or(0, |a| a.rank() + 1)];
        for (a, i) in atoms.iter().zip(0..) {
            index[a.rank()] = i;
        }
        let mut images = Vec::with_capacity(group.len() * atoms.len());
        for moves in group {
            let image = |a| Value::Model(moves.get(a).unwrap_or(a).clone());
            images.extend(atoms.iter().map(image));
        }
        let type_changing = group
            .iter()
            .flatten()
            .any(|(a, b)| value::model_type(a) != value::model_type(b));
        Permutations {
            atoms,
            index,
            images,
            type_changing,
        }
    }

    /// The group whose members move the atoms `group` gives, each an atom and its image
    pub(crate) fn thawed(group: impl Iterator<Item = Vec<(Atom, Atom)>>) -> Self {
        let group: Vec<Moves> = group.map(|p| p.into_iter().collect()).collect();
        Self::of(&group)
    }

    /// Whether the check has no symmetry
    pub(crate) fn is_empty(&self) -> bool {
        self.atoms.is_empty()
    }

    fn iter(&self) -> impl Iterator<Item = Permutation<'_>> {
        // a group that moves nothing has no members, so no chunk is empty
        let width = self.atoms.len().max(1);
        self.images.chunks_exact(width).map(|images| Permutation {
            group: self,
            images,
        })
    }

    /// The atoms each permutation moves, with their images
    pub(crate) fn moves(&self) -> impl Iterator<Item = Vec<(&Atom, &Atom)>> {
        self.iter().map(|p| {
            let pairs = self.atoms.iter().zip(p.images);
            pairs
                .filter_map(|(a, image)| match image {
                    Value::Model(b) if a != b => Some((a, b)),
                    _ => None,
                })
                .collect()
        })
    }

    fn index(&self, a: &Atom) -> Option<usize> {
        let i = *self.index.get(a.rank())? as usize;
        self.atoms.get(i).is_some_and(|b| a == b).then_some(i)
    }

    /// Whether some permutation may give `v` another image. A lazy value's image is of what it
    /// lists, so taking it can raise or list the value even where no permutation moves a member
    fn may_move(&self, v: &Value) -> bool {
        v.has_model()
            && match v {
                Value::Model(a) => self.index(a).is_some(),
                Value::Bool(_) | Value::Int(_) | Value::Str(_) => false,
                Value::Set(xs) => xs.iter().any(|x| self.may_move(x)),
                Value::Seq(xs, _) => xs.iter().any(|x| self.may_move(x)),
                Value::Rec(fs, _) => fs.iter().any(|(_, x)| self.may_move(x)),
                Value::Fun(kv, _) => kv.iter().any(|(k, x)| self.may_move(k) || self.may_move(x)),
                Value::Lazy(_) | Value::LazyFun(_) => true,
            }
    }
}

impl Permutation<'_> {
    fn image(&self, a: &Atom) -> Option<&Value> {
        self.group.index(a).map(|i| &self.images[i])
    }
}

/// Coarse TLC comparability shape for a `Value`, analogous to `StrictShape` in `warpspec-gen`:
/// when a function's values under moved keys unify without `Bad`, any two permuted images of
/// that value are guaranteed pairwise comparable in TLC without running an O(|G|^2) pairwise scan
#[derive(Clone, PartialEq)]
enum ValShape {
    Any,
    Bool,
    Int,
    Str,
    Model(char),
    DomModel,
    Set(Box<ValShape>),
    Seq(BTreeMap<usize, Vec<ValShape>>),
    Rec(BTreeMap<Vec<Atom>, BTreeMap<Atom, ValShape>>),
    Fun(BTreeMap<usize, (ValShape, ValShape)>),
    Bad,
}

impl ValShape {
    pub(super) fn of(v: &Value) -> Self {
        match v {
            Value::Bool(_) => Self::Bool,
            Value::Int(_) => Self::Int,
            Value::Str(_) => Self::Str,
            Value::Model(m) => value::model_type(m).map_or(Self::Any, Self::Model),
            Value::Seq(xs, _) => {
                let mut m = BTreeMap::new();
                m.insert(xs.len(), xs.iter().map(Self::of).collect());
                Self::Seq(m)
            }
            Value::Rec(fs, _) => {
                let names: Vec<Atom> = fs.iter().map(|(n, _)| n.clone()).collect();
                let fields = fs.iter().map(|(n, x)| (n.clone(), Self::of(x))).collect();
                let mut m = BTreeMap::new();
                m.insert(names, fields);
                Self::Rec(m)
            }
            Value::Fun(kv, _) => {
                let dom = kv.iter().fold(Self::Any, |a, (k, _)| {
                    let ks = match k {
                        Value::Model(n) if value::model_type(n).is_none() => Self::DomModel,
                        _ => Self::of(k),
                    };
                    a.unify(ks)
                });
                if dom.bad() {
                    return Self::Bad;
                }
                let val = Self::all(kv.iter().map(|(_, x)| x));
                let mut m = BTreeMap::new();
                m.insert(kv.len(), (dom, val));
                Self::Fun(m)
            }
            Value::Set(xs) => Self::Set(Box::new(Self::all(xs.iter()))),
            Value::Lazy(_) | Value::LazyFun(_) => Self::Bad,
        }
    }

    pub(super) fn all<'a>(xs: impl Iterator<Item = &'a Value>) -> Self {
        xs.fold(Self::Any, |a, x| a.unify(Self::of(x)))
    }

    fn unify(self, o: Self) -> Self {
        match (self, o) {
            (Self::Any, x) | (x, Self::Any) => x,
            (Self::Set(a), Self::Set(b)) => Self::Set(Box::new(a.unify(*b))),
            (Self::Seq(mut m1), Self::Seq(m2)) => {
                for (len, v2) in m2 {
                    match m1.remove(&len) {
                        Some(v1) => {
                            let merged = v1.into_iter().zip(v2).map(|(a, b)| a.unify(b)).collect();
                            m1.insert(len, merged);
                        }
                        None => {
                            m1.insert(len, v2);
                        }
                    }
                }
                Self::Seq(m1)
            }
            (Self::Rec(mut m1), Self::Rec(m2)) => {
                for (names, f2) in m2 {
                    match m1.remove(&names) {
                        Some(mut f1) => {
                            for (k, x) in f2 {
                                let y = match f1.remove(&k) {
                                    Some(y) => y.unify(x),
                                    None => x,
                                };
                                f1.insert(k, y);
                            }
                            m1.insert(names, f1);
                        }
                        None => {
                            m1.insert(names, f2);
                        }
                    }
                }
                Self::Rec(m1)
            }
            (Self::Fun(mut m1), Self::Fun(m2)) => {
                for (len, (d2, v2)) in m2 {
                    match m1.remove(&len) {
                        Some((d1, v1)) => {
                            m1.insert(len, (d1.unify(d2), v1.unify(v2)));
                        }
                        None => {
                            m1.insert(len, (d2, v2));
                        }
                    }
                }
                Self::Fun(m1)
            }
            (a, b) if a == b && a != Self::Bad => a,
            _ => Self::Bad,
        }
    }

    fn bad(&self) -> bool {
        match self {
            Self::Bad => true,
            Self::Set(x) => x.bad(),
            Self::Seq(m) => m.values().any(|xs| xs.iter().any(Self::bad)),
            Self::Rec(m) => m.values().any(|fs| fs.values().any(Self::bad)),
            Self::Fun(m) => m.values().any(|(d, v)| d.bad() || v.bad()),
            _ => false,
        }
    }
}

/// O(|v|) check that every two permutations of `v` under a type-preserving symmetry group are
/// guaranteed pairwise comparable in TLC. When this returns `true` (all ordinary TLA+ states),
/// `min_orbit` avoids the O(|G|^2) pairwise orbit-image scan completely.
fn value_orbit_safe(v: &Value, type_changing: bool) -> bool {
    if !v.has_model() {
        return true;
    }
    match v {
        Value::Bool(_) | Value::Int(_) | Value::Str(_) => true,
        Value::Model(_) => !type_changing,
        Value::Set(xs) => !type_changing && !ValShape::all(xs.iter()).bad(),
        Value::Seq(xs, _) => xs.iter().all(|x| value_orbit_safe(x, type_changing)),
        Value::Rec(fs, _) => fs.iter().all(|(_, x)| value_orbit_safe(x, type_changing)),
        Value::Fun(kv, _) => {
            let keys_move = kv.iter().any(|(k, _)| k.has_model());
            if keys_move && (type_changing || ValShape::all(kv.iter().map(|(_, x)| x)).bad()) {
                return false;
            }
            kv.iter().all(|(_, x)| value_orbit_safe(x, type_changing))
        }
        Value::Lazy(_) | Value::LazyFun(_) => false,
    }
}

/// The least permutation of state `built` under `perms` in TLC's `compareTo` order
/// (`TLCStateMut.fingerPrint`), checking all variables so an incomparable variable whose
/// reachability depends on SANY's internal `Hashtable` variable order or TLC's permutation
/// order is refused rather than silently short-circuited or failed differently from TLC
pub(crate) fn min_orbit(built: &List<Value>, perms: &Permutations, budget: Budget<'_>) -> R<Orbit> {
    let n = built.len();
    let mut best: Vec<Value> = built.iter().cloned().collect();
    let mut changed = false;
    let mut moved = vec![false; n];
    let mut reached = vec![false; n];
    let mut cmp_err: Option<(usize, Fault)> = None;
    let mut temp: Vec<Value> = Vec::with_capacity(n);
    let may_move: Vec<bool> = built.iter().map(|v| perms.may_move(v)).collect();
    for p in perms.iter() {
        temp.clear();
        for i in 0..n {
            temp.push(match may_move[i] {
                true => permute(&built[i], p, budget)?,
                false => built[i].clone(),
            });
        }
        let mut ord = Ordering::Equal;
        // the variables an order may leave this image at, and the last of them
        let (mut leaving, mut last) = (0, 0);
        for i in (0..n).filter(|&i| may_move[i]) {
            let c = if temp[i].identical(&best[i]) {
                Ok(Ordering::Equal)
            } else {
                value::cmp(&temp[i], &best[i], budget)
            };
            match c {
                Ok(Ordering::Equal) => {}
                Ok(o) => {
                    moved[i] = true;
                    if o == Ordering::Greater {
                        (leaving, last) = (leaving + 1, i);
                    }
                    if ord == Ordering::Equal {
                        ord = o;
                    }
                }
                Err(f) => {
                    moved[i] = true;
                    (leaving, last) = (leaving + 1, i);
                    if cmp_err.is_none() {
                        cmp_err = Some((i, f));
                    }
                }
            }
        }
        // an order that found a lesser image before this one permuted every variable for it
        if !changed {
            match leaving {
                0 => reached.fill(true),
                1 => reached[last] = true,
                _ => {}
            }
        }
        if cmp_err.is_none() && ord == Ordering::Less {
            std::mem::swap(&mut best, &mut temp);
            changed = true;
        }
    }
    let moved_count = moved.iter().filter(|&&m| m).count();
    if let Some((err_var, f)) = cmp_err {
        if moved_count > 1 {
            return Err(Fault::unsupported(format!(
                "SYMMETRY on a state with multiple moving variables where variable #{err_var} \
                 fails TLC's comparison, whose outcome depends on SANY's internal variable order"
            )));
        }
        return Err(f);
    }
    // Only when a moving variable's shape admits incomparable permuted images (the rare
    // heterogeneous case), check all distinct orbit images pairwise so neither SANY's
    // Hashtable variable order nor TLC's permutation order can expose an error we missed
    if moved_count > 0 {
        for (i, &is_moved) in moved.iter().enumerate() {
            if !is_moved || value_orbit_safe(&built[i], perms.type_changing) {
                continue;
            }
            let mut distinct_imgs: Vec<Value> = vec![built[i].clone()];
            for p in perms.iter() {
                let v = permute(&built[i], p, budget)?;
                let mut seen = false;
                for u in &distinct_imgs {
                    if v.identical(u) {
                        seen = true;
                        break;
                    }
                    match value::cmp(&v, u, budget) {
                        Ok(Ordering::Equal) => {
                            seen = true;
                            break;
                        }
                        Ok(_) => {}
                        Err(_) => {
                            return Err(Fault::unsupported(format!(
                                "SYMMETRY on a state whose permuted images of variable #{i} fail \
                                 TLC's comparison under another variable or permutation order"
                            )));
                        }
                    }
                }
                if !seen {
                    distinct_imgs.push(v);
                }
            }
        }
    }
    let state = if !changed {
        built.clone()
    } else {
        List::try_from_slice(&best)
            .ok_or_else(|| Fault::unsupported("state wider than the interpreter holds"))?
    };
    Ok(Orbit {
        state,
        changed,
        moved,
        reached,
    })
}

/// Validates that a `VIEW` + `SYMMETRY` orbit choice and lazy filter listing do not depend on
/// SANY's internal `Hashtable` variable order
pub(crate) fn check_view_symmetry_order(
    prog: &Program,
    built: &List<Value>,
    orbit: &Orbit,
) -> R<()> {
    let moved_count = orbit.moved.iter().filter(|&&m| m).count();
    if moved_count > 1 && !prog.view_projection.order_independent(&orbit.moved) {
        return Err(Fault::unsupported(
            "VIEW with SYMMETRY that can distinguish orbit representatives chosen in \
             SANY's internal variable order",
        ));
    }
    for (i, v) in built.iter().enumerate() {
        if par::value_holds_filter(v) {
            let other_moved = orbit.moved.iter().enumerate().any(|(j, &m)| j != i && m);
            if other_moved {
                return Err(Fault::unsupported(
                    "VIEW with SYMMETRY on a state holding a lazy filter beside a permuted \
                     variable, where whether TLC lists the filter depends on SANY's internal \
                     variable order",
                ));
            }
            value::fingerprinted(v);
        }
    }
    Ok(())
}

/// The functions a SYMMETRY lists. TLC checks Java classes before it compares the set's size with
/// its written operands (`Tool.getSymmetryPerms`) and stops where one is wrong, so a set it would
/// go on to ignore is refused too. It takes only a set enumeration of `FcnRcdValue`s, never a lazy
/// set such as `[S -> S]`, nor a tuple or a record
fn symmetry_members(m: &Machine<'_>, set: &Value) -> R<Items<Value>> {
    if set.runtime_class() != RuntimeClass::SetEnum {
        return Err(Fault::unsupported(
            "a SYMMETRY that is not an enumerated set of functions",
        ));
    }
    let members = set.members(m.budget())?;
    let function = |p: &Value| p.runtime_class() == RuntimeClass::FcnRcd;
    if !members.iter().all(function) {
        return Err(Fault::unsupported(
            "a SYMMETRY whose members are not functions",
        ));
    }
    Ok(members)
}

/// The permutations of the SYMMETRY that `op` defines, none for a set
/// TLC warns "contains less than two elements" and checks without symmetry, though its members
/// may be permutations other than the identity. That is one of no more members than `op` is
/// written with operands, so a set whose members are listed one by one never reduces
pub(crate) fn permutations<'a>(m: &Machine<'a>, op: &'a OpDef) -> R<Permutations> {
    let set = m.eval(&op.body, &None, &Ctx::CONSTANT)?;
    let members = symmetry_members(m, &set)?;
    match op.written_operands {
        // TLC crashes casting such a body to an operator application (exit 255)
        None => {
            return Err(Fault::unsupported(
                "a SYMMETRY whose definition is not an operator application, such as a LET",
            ));
        }
        Some(operands) if operands > 0 && members.len() <= operands => {
            return Ok(Permutations::default());
        }
        // with no operand to set the set aside by, TLC crashes sizing the group (exit 255)
        Some(_) if members.len() < 2 => {
            return Err(Fault::unsupported(
                "a SYMMETRY of fewer than two functions written without operands, such as {}",
            ));
        }
        Some(_) => {}
    }
    let mut out = Vec::new();
    for p in members.iter() {
        let mut map = BTreeMap::new();
        let graph = p
            .graph(m.budget())?
            .expect("a SYMMETRY member is a function");
        for (k, v) in graph.iter() {
            match (k, v) {
                (Value::Model(a), Value::Model(b)) => {
                    map.insert(a.clone(), b.clone());
                }
                _ => {
                    return Err(Fault::unsupported(
                        "a SYMMETRY that permutes values other than model values",
                    ));
                }
            }
        }
        // TLC takes a member that merges or leaves its domain as given, and then finds
        // orbits that are not ones, so only a bijection of the domain onto itself is taken
        let image: HashSet<&Atom> = map.values().collect();
        if image.len() != map.len() || !image.iter().all(|&b| map.contains_key(b)) {
            return Err(Fault::unsupported(format!(
                "a SYMMETRY member, {p}, that is not a permutation of its domain"
            )));
        }
        out.push(map);
    }
    group(out, &|| m.past_deadline())
}

/// The most permutations a SYMMETRY's group may have, as the generator takes
const MAX_GROUP: usize = 40_320;

/// The group the permutations `ps` generate, as TLC closes a SYMMETRY set
/// (`MVPerms.permutationSubgroup`), less the identity: over a group every state of an orbit
/// has the same images, so the least of them names the orbit whatever the order, as TLC's
/// least fingerprint does
fn group(ps: Vec<Moves>, past_deadline: &dyn Fn() -> bool) -> R<Permutations> {
    // only the atoms it moves, so ones written over different domains compare
    let moves = |mut p: Moves| {
        p.retain(|a, b| a != b);
        p
    };
    // p after q, over every atom either moves
    let after = |p: &Moves, q: &Moves| -> Moves {
        q.keys()
            .chain(p.keys())
            .filter_map(|a| {
                let b = q.get(a).unwrap_or(a);
                let c = p.get(b).unwrap_or(b);
                (c != a).then(|| (a.clone(), c.clone()))
            })
            .collect()
    };
    let mut seen: HashSet<Moves> = HashSet::with_capacity(ps.len());
    let mut all: Vec<Moves> = Vec::with_capacity(ps.len());
    for m in ps.into_iter().map(moves).filter(|m| !m.is_empty()) {
        if seen.insert(m.clone()) {
            if seen.len() > MAX_GROUP {
                return Err(Fault::unsupported(format!(
                    "a SYMMETRY whose group has more than {MAX_GROUP} permutations"
                )));
            }
            all.push(m);
        }
    }
    // every permutation of the atoms they move, as `Permutations(S)` gives, is a group
    // already, whose closure would compose each pair for nothing
    let moved: BTreeSet<&Atom> = all.iter().flat_map(|m| m.keys()).collect();
    let whole = (1..=moved.len()).try_fold(1usize, |n, k| n.checked_mul(k));
    if whole == Some(all.len() + 1) {
        return Ok(Permutations::of(&all));
    }
    let gens = all.clone();
    let mut frontier = all.clone();
    while !frontier.is_empty() {
        let mut next = Vec::new();
        for p in &frontier {
            if past_deadline() {
                return Err(Fault::unsupported(
                    "closing the SYMMETRY passed the time limit",
                ));
            }
            for g in &gens {
                let pg = after(g, p);
                if !pg.is_empty() && seen.insert(pg.clone()) {
                    if seen.len() > MAX_GROUP {
                        return Err(Fault::unsupported(format!(
                            "a SYMMETRY whose group has more than {MAX_GROUP} permutations"
                        )));
                    }
                    all.push(pg.clone());
                    next.push(pg);
                }
            }
        }
        frontier = next;
    }
    Ok(Permutations::of(&all))
}

/// What `of` tells of each comparison TLC may fail on a variable of state `built` under `perms`,
/// `None` where it differs between them. TLC compares an image a permutation makes with the
/// least one before it, the variable's own value at first, and which comparison comes first
/// depends on its own order of the variables and permutations
pub(crate) fn failing_images<T: PartialEq>(
    built: &[Value],
    perms: &Permutations,
    budget: Budget<'_>,
    of: impl Fn(&Value, &Value, Budget<'_>) -> Option<T>,
) -> Option<T> {
    let mut found = None;
    for v in built.iter().filter(|v| perms.may_move(v)) {
        let images = perms.iter().map(|p| permute(v, p, budget));
        let images = images.collect::<R<Vec<_>>>().ok()?;
        for (i, image) in images.iter().enumerate() {
            let others = images.iter().enumerate().filter(|(j, _)| *j != i);
            for least in std::iter::once(v).chain(others.map(|(_, x)| x)) {
                budget.tick().ok()?;
                if image.identical(least) || value::cmp(image, least, budget).is_ok() {
                    continue;
                }
                let told = of(image, least, budget)?;
                if found.as_ref().is_some_and(|f| *f != told) {
                    return None;
                }
                found = Some(told);
            }
        }
    }
    found
}

/// `v` with each model value replaced as `p` maps it
fn permute(v: &Value, p: Permutation<'_>, budget: Budget<'_>) -> R<Value> {
    Ok(moved(v, p, budget)?.unwrap_or_else(|| v.clone()))
}

/// The value [`permute`] makes of `v`, `None` where no part of it changed. TLC's `permute`
/// then gives `v` itself, which keeps the source it has, and a changed value has none
fn moved(v: &Value, p: Permutation<'_>, budget: Budget<'_>) -> R<Option<Value>> {
    // a part without a model value is its own image, however large
    if !v.has_model() {
        return Ok(None);
    }
    let changed = Cell::new(false);
    let part = |x: &Value| {
        let image = moved(x, p, budget)?;
        changed.set(changed.get() || image.is_some());
        Ok(image.unwrap_or_else(|| x.clone()))
    };
    let image = match v {
        Value::Model(a) => {
            return Ok(p.image(a).filter(|image| *image != v).cloned());
        }
        Value::Bool(_) | Value::Int(_) | Value::Str(_) => return Ok(None),
        Value::Set(xs) => {
            let xs = budget.try_collect(xs.iter().map(part))?;
            if !changed.get() {
                return Ok(None);
            }
            Value::set(xs, budget, false)?
        }
        // a permutation keeps the form a function's domain was built in, as TLC's does
        Value::Seq(xs, dom) => {
            let xs = budget.try_collect(xs.iter().map(part))?;
            if !changed.get() {
                return Ok(None);
            }
            Value::Seq(budget.items(xs)?, *dom)
        }
        Value::Rec(fs, form) => {
            let fields = fs.iter().map(|(n, x)| Ok((n.clone(), part(x)?)));
            let fields = budget.try_collect(fields)?;
            if !changed.get() {
                return Ok(None);
            }
            Value::Rec(budget.items(fields)?, *form)
        }
        Value::Fun(kv, dom) => {
            let kv = budget.try_collect(kv.iter().map(|(k, x)| Ok((part(k)?, part(x)?))))?;
            if !changed.get() {
                return Ok(None);
            }
            Value::fun(kv, *dom, budget)?
        }
        Value::LazyFun(id) => {
            let mat = budget.lazy_eval()?.fun_materialize(*id)?;
            permute(&mat, p, budget)?
        }
        // an interval holds no model value, and a state keeps it as written
        Value::Lazy(l) if matches!(**l, Lazy::Interval(..)) => return Ok(None),
        // TLC permutes the set enumeration it lists any other set to
        Value::Lazy(_) => {
            let xs = fingerprint::listed_members(v, budget)?;
            permute(&Value::set_sorted(xs), p, budget)?
        }
    };
    Ok(Some(image.with_source(false)))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn permute_reorders_sets_of_model_values() {
        let i = crate::value::Interner::default();
        let (a, b) = (i.atom("a"), i.atom("b"));
        let swap = Moves::from([(a.clone(), b.clone()), (b.clone(), a.clone())]);
        let group = Permutations::of(&[swap]);
        let p = group.iter().next().unwrap();
        let budget = Budget::TLC32_TEST;
        let s = Value::seq(vec![Value::Model(a.clone()), Value::Int(1)], budget).unwrap();
        let q = permute(&s, p, budget).unwrap();
        assert_eq!(
            q,
            Value::seq(vec![Value::Model(b), Value::Int(1)], budget).unwrap()
        );
        let _ = crate::value::eq(&q, &s, budget).unwrap();
        let f = Value::fun(
            vec![(Value::Str(i.atom("0")), Value::Model(a))],
            crate::value::Dom::Listed,
            budget,
        )
        .unwrap();
        assert_eq!(permute(&f, p, budget).unwrap().to_string(), r#"("0" :> b)"#);
    }

    /// A value of model values the group fixes is its own image, so an orbit never rebuilds it
    #[test]
    fn permutations_move_only_the_atoms_of_the_group() {
        let i = crate::value::Interner::default();
        let atoms = ["fixed", "a", "between", "b", "last"].map(|n| i.atom(n));
        let [fixed, a, between, b, last] = atoms.each_ref();
        let swap = Moves::from([(a.clone(), b.clone()), (b.clone(), a.clone())]);
        let whole = Permutations::of(&[swap]);
        let p = whole.iter().next().unwrap();
        for unmoved in [fixed, between, last] {
            assert_eq!(p.image(unmoved), None);
        }
        assert_eq!(p.image(a), Some(&Value::Model(b.clone())));
        assert_eq!(whole.moves().collect::<Vec<_>>(), [[(a, b), (b, a)]]);

        let budget = Budget::TLC32_TEST;
        let set = |xs: &[&Atom]| {
            let members = xs.iter().map(|&x| Value::Model(x.clone())).collect();
            Value::set(members, budget, false).unwrap()
        };
        let (still, moving) = (set(&[fixed, between]), set(&[fixed, b]));
        assert!(!whole.may_move(&still) && whole.may_move(&moving));
        let state = List::try_from_slice(&[still.clone(), moving]).unwrap();
        let orbit = min_orbit(&state, &whole, budget).unwrap();
        assert_eq!(orbit.moved, [false, true]);
        assert_eq!(orbit.state[..], [still, set(&[fixed, a])]);
        assert!(Permutations::default().is_empty() && !whole.is_empty());
    }

    #[test]
    fn min_orbit_picks_tlc_least_representative_and_errors_on_incomparable() {
        let i = crate::value::Interner::default();
        let (b1, u) = (i.atom("b_1"), i.atom("u"));
        let (a1, a2, a3) = (i.atom("a_1"), i.atom("a_2"), i.atom("a_3"));
        let (p1, p2, p3) = (i.atom("p1"), i.atom("p2"), i.atom("p3"));
        let (fk, fp) = (i.atom("k"), i.atom("peer"));
        let budget = Budget::TLC32_TEST;

        let perm = |x: &Atom, y: &Atom, z: &Atom| -> Moves {
            Moves::from([
                (p1.clone(), x.clone()),
                (p2.clone(), y.clone()),
                (p3.clone(), z.clone()),
            ])
        };
        let perms = group(
            vec![
                perm(&p1, &p2, &p3),
                perm(&p1, &p3, &p2),
                perm(&p2, &p1, &p3),
                perm(&p2, &p3, &p1),
                perm(&p3, &p1, &p2),
                perm(&p3, &p2, &p1),
            ],
            &|| false,
        )
        .unwrap();
        assert_eq!(perms.iter().count(), 5);

        let fun3 = |v1: Value, v2: Value, v3: Value| -> List<Value> {
            let f = Value::fun(
                vec![
                    (Value::Model(p1.clone()), v1),
                    (Value::Model(p2.clone()), v2),
                    (Value::Model(p3.clone()), v3),
                ],
                crate::value::Dom::Listed,
                budget,
            )
            .unwrap();
            List::try_from_slice(&[f]).unwrap()
        };

        // Comparable integers: every orbit member picks (p1 :> 1 @@ p2 :> 2 @@ p3 :> 3)
        let int_min = fun3(Value::Int(1), Value::Int(2), Value::Int(3));
        let o = min_orbit(&int_min, &perms, budget).unwrap();
        assert_eq!((o.state, o.changed), (int_min.clone(), false));
        for state in [
            fun3(Value::Int(2), Value::Int(3), Value::Int(1)),
            fun3(Value::Int(3), Value::Int(1), Value::Int(2)),
        ] {
            let o = min_orbit(&state, &perms, budget).unwrap();
            assert_eq!((o.state, o.changed), (int_min.clone(), true));
        }

        // Comparable same-type model values
        let mod_min = fun3(
            Value::Model(a1.clone()),
            Value::Model(a2.clone()),
            Value::Model(a3.clone()),
        );
        for (state, want_changed) in [
            (mod_min.clone(), false),
            (
                fun3(
                    Value::Model(a2.clone()),
                    Value::Model(a3.clone()),
                    Value::Model(a1.clone()),
                ),
                true,
            ),
            (
                fun3(Value::Model(a3), Value::Model(a1), Value::Model(a2)),
                true,
            ),
        ] {
            let o = min_orbit(&state, &perms, budget).unwrap();
            assert_eq!((o.state, o.changed), (mod_min.clone(), want_changed));
        }

        // Comparable records under cyclic ring permutations
        let rec = |k: i64, peer: &Atom| {
            Value::rec(
                vec![
                    (fk.clone(), Value::Int(k)),
                    (fp.clone(), Value::Model(peer.clone())),
                ],
                budget,
            )
            .unwrap()
        };
        let rec_min = fun3(rec(1, &p2), rec(2, &p3), rec(3, &p1));
        for (state, want_changed) in [
            (rec_min.clone(), false),
            (fun3(rec(3, &p2), rec(1, &p3), rec(2, &p1)), true),
            (fun3(rec(2, &p2), rec(3, &p3), rec(1, &p1)), true),
        ] {
            let o = min_orbit(&state, &perms, budget).unwrap();
            assert_eq!((o.state, o.changed), (rec_min.clone(), want_changed));
        }

        // Different-sized functions compare by cardinality first (F1 < F3 < F2)
        let f1 = Value::fun(
            vec![(Value::Bool(false), Value::Int(1))],
            crate::value::Dom::Listed,
            budget,
        )
        .unwrap();
        let f2 = Value::fun(
            vec![
                (Value::Int(0), Value::Int(1)),
                (Value::Int(1), Value::Int(1)),
            ],
            crate::value::Dom::Listed,
            budget,
        )
        .unwrap();
        let f3 = Value::fun(
            vec![
                (Value::Int(-1), Value::Int(1)),
                (Value::Int(2), Value::Int(1)),
            ],
            crate::value::Dom::Listed,
            budget,
        )
        .unwrap();
        let fun_min = fun3(f1.clone(), f3.clone(), f2.clone());
        for state in [
            fun3(f1.clone(), f2.clone(), f3.clone()),
            fun3(f2.clone(), f3.clone(), f1.clone()),
            fun3(f3, f1.clone(), f2),
        ] {
            assert_eq!(min_orbit(&state, &perms, budget).unwrap().state, fun_min);
        }

        // Incomparable scalar cycle (u, FALSE, b_1) fails with TLC eval error
        let bad_scalar = fun3(Value::Model(u), Value::Bool(false), Value::Model(b1));
        assert!(
            matches!(min_orbit(&bad_scalar, &perms, budget), Err(Fault::Eval(_))),
            "expected Fault::Eval for incomparable scalar cycle"
        );

        // Equal-sized incomparable function domains fail with TLC eval error
        let g2 = Value::fun(
            vec![(Value::Int(0), Value::Int(1))],
            crate::value::Dom::Listed,
            budget,
        )
        .unwrap();
        let g3 = Value::fun(
            vec![(
                Value::set(vec![Value::Int(0)], budget, false).unwrap(),
                Value::Int(1),
            )],
            crate::value::Dom::Listed,
            budget,
        )
        .unwrap();
        let bad_fun = fun3(f1, g2, g3);
        assert!(
            matches!(min_orbit(&bad_fun, &perms, budget), Err(Fault::Eval(_))),
            "expected Fault::Eval for equal-sized incomparable function domains"
        );
    }
}
