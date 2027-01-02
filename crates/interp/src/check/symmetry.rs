//! The SYMMETRY's permutations, and the least of a state's images under them

use std::cell::OnceCell;
use std::cmp::Ordering;
use std::collections::{BTreeMap, HashSet};

use warpspec_sema::hir::OpDef;
use warpspec_sema::symmetry::{FactorSupport, MAX_GROUP, SymmetryError, SymmetryGroup};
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

/// The index of an atom no permutation moves
const STAYS: u32 = u32::MAX;

/// Flat permutation lookup table for either one factor or the expanded whole group
#[derive(Clone)]
struct PermTable {
    /// The atoms moved by this table, in rank order
    atoms: Vec<Atom>,
    /// By an atom's rank, its index in `atoms`, or [`STAYS`]
    index: Vec<u32>,
    /// Row-major images: `members * atoms.len()` entries of `Value::Model`
    images: Vec<Value>,
}

impl PermTable {
    fn from_indexed(atoms: Vec<Atom>, members: &[Box<[u16]>]) -> Self {
        let max_rank = atoms.iter().map(Atom::rank).max().map_or(0, |r| r + 1);
        let mut index = vec![STAYS; max_rank];
        for (i, a) in atoms.iter().enumerate() {
            index[a.rank()] = i as u32;
        }
        let atom_vals: Vec<Value> = atoms.iter().cloned().map(Value::Model).collect();
        let mut images = Vec::with_capacity(members.len() * atoms.len());
        for m in members {
            for &img in m.iter() {
                images.push(atom_vals[usize::from(img)].clone());
            }
        }
        Self {
            atoms,
            index,
            images,
        }
    }

    fn iter(&self) -> impl Iterator<Item = TablePerm<'_>> {
        let width = self.atoms.len().max(1);
        self.images.chunks_exact(width).map(|images| TablePerm {
            table: self,
            images,
        })
    }

    fn lookup(&self, a: &Atom) -> Option<usize> {
        let i = *self.index.get(a.rank())? as usize;
        self.atoms.get(i).is_some_and(|b| a == b).then_some(i)
    }
}

/// One permutation row in a [`PermTable`]
#[derive(Clone, Copy)]
struct TablePerm<'a> {
    table: &'a PermTable,
    images: &'a [Value],
}

impl TablePerm<'_> {
    fn image(&self, a: &Atom) -> Option<&Value> {
        self.table.lookup(a).map(|i| &self.images[i])
    }
}

/// The SYMMETRY's group, owned by [`SymmetryGroup`] and decomposed into independent factors.
///
/// Separable states are canonicalized factor-by-factor (using `factors`); coupled states or
/// states requiring exact whole-group behavior expand and cache `whole` when the exact group
/// order is at most [`MAX_GROUP`], or refuse with [`SymmetryError::CoupledGroupTooLarge`].
#[derive(Clone, Default)]
pub(crate) struct Permutations {
    group: SymmetryGroup<Atom>,
    /// By an atom's rank, its factor index, or [`STAYS`]
    atom_factor: Vec<u32>,
    /// Lookup table per factor
    factors: Vec<PermTable>,
    /// Lazily expanded whole-group table (populated only when `group.fits_whole()` needs it)
    whole: OnceCell<PermTable>,
    /// Whether some permutation maps a model value to another model type
    type_changing: bool,
}

impl Permutations {
    pub(crate) fn from_group(group: SymmetryGroup<Atom>) -> Self {
        let max_rank = group
            .factors()
            .iter()
            .flat_map(|f| f.atoms().iter())
            .map(Atom::rank)
            .max()
            .map_or(0, |r| r + 1);
        let mut atom_factor = vec![STAYS; max_rank];
        let mut factors = Vec::with_capacity(group.factors().len());
        let mut type_changing = false;
        for (fi, factor) in group.factors().iter().enumerate() {
            for a in factor.atoms() {
                atom_factor[a.rank()] = fi as u32;
            }
            if !type_changing {
                let atoms = factor.atoms();
                type_changing = factor.members().iter().any(|m| {
                    m.iter().enumerate().any(|(i, &j)| {
                        i != usize::from(j)
                            && value::model_type(&atoms[i])
                                != value::model_type(&atoms[usize::from(j)])
                    })
                });
            }
            factors.push(PermTable::from_indexed(
                factor.atoms().to_vec(),
                factor.members(),
            ));
        }
        Self {
            group,
            atom_factor,
            factors,
            whole: OnceCell::new(),
            type_changing,
        }
    }

    /// The single-owner factored group
    pub(crate) fn group(&self) -> &SymmetryGroup<Atom> {
        &self.group
    }

    /// Whether the check has no symmetry
    pub(crate) fn is_empty(&self) -> bool {
        self.group.is_empty()
    }

    /// Whole-group non-identity member count when the whole group fits within [`MAX_GROUP`]
    #[cfg(test)]
    pub(crate) fn whole_non_identity_len(&self) -> Option<usize> {
        self.group.whole_non_identity_len()
    }

    /// Expanded whole-group lookup table (valid only when `self.group.fits_whole()`)
    fn whole_table(&self) -> &PermTable {
        if self.factors.len() == 1 {
            return &self.factors[0];
        }
        self.whole.get_or_init(|| {
            let (atoms, members) = self
                .group
                .expand_whole()
                .expect("whole_table called only when group.fits_whole()");
            PermTable::from_indexed(atoms, &members)
        })
    }

    /// Which factor moves `a`, if any
    fn factor_of(&self, a: &Atom) -> Option<usize> {
        let fi = *self.atom_factor.get(a.rank())? as usize;
        let factor = self.factors.get(fi)?;
        factor.lookup(a).map(|_| fi)
    }

    /// Whether some permutation may give `v` another image. A lazy value's image is of what it
    /// lists, so taking it can raise or list the value even where no permutation moves a member
    fn may_move(&self, v: &Value) -> bool {
        v.has_model()
            && match v {
                Value::Model(a) => self.factor_of(a).is_some(),
                Value::Bool(_) | Value::Int(_) | Value::Str(_) => false,
                Value::Set(xs) => xs.iter().any(|x| self.may_move(x)),
                Value::Seq(xs, _) => xs.iter().any(|x| self.may_move(x)),
                Value::Rec(fs, _) => fs.iter().any(|(_, x)| self.may_move(x)),
                Value::Fun(kv, _) => kv.iter().any(|(k, x)| self.may_move(k) || self.may_move(x)),
                Value::Lazy(_) | Value::LazyFun(_) => true,
            }
    }

    /// Computes the exact [`FactorSupport`] of `v` using the single-owner rules in
    /// [`warpspec_sema::symmetry::FactorSupport`]. Materializes non-interval lazy sets/functions
    /// once and returns the materialized value when needed so factored minimization does not
    /// re-list them per permutation.
    fn value_support(&self, v: &Value, budget: Budget<'_>) -> R<FactorSupport> {
        if !v.has_model() {
            return Ok(FactorSupport::None);
        }
        Ok(match v {
            Value::Model(a) => FactorSupport::atom(self.factor_of(a)),
            Value::Bool(_) | Value::Int(_) | Value::Str(_) => FactorSupport::None,
            Value::Set(xs) => {
                let mut sups = Vec::with_capacity(xs.len());
                for x in xs.iter() {
                    sups.push(self.value_support(x, budget)?);
                }
                FactorSupport::set(sups)
            }
            Value::Seq(xs, _) => {
                let mut sups = Vec::with_capacity(xs.len());
                for x in xs.iter() {
                    sups.push(self.value_support(x, budget)?);
                }
                FactorSupport::product(sups)
            }
            Value::Rec(fs, _) => {
                let mut sups = Vec::with_capacity(fs.len());
                for (_, x) in fs.iter() {
                    sups.push(self.value_support(x, budget)?);
                }
                FactorSupport::product(sups)
            }
            Value::Fun(kv, _) => {
                let mut entries = Vec::with_capacity(kv.len());
                for (k, x) in kv.iter() {
                    entries.push((
                        self.value_support(k, budget)?,
                        self.value_support(x, budget)?,
                    ));
                }
                FactorSupport::function(entries)
            }
            Value::Lazy(l) if matches!(**l, Lazy::Interval(..)) => FactorSupport::None,
            Value::Lazy(_) => {
                let xs = fingerprint::listed_members(v, budget)?;
                let mut sups = Vec::with_capacity(xs.len());
                for x in xs.iter() {
                    sups.push(self.value_support(x, budget)?);
                }
                FactorSupport::set(sups)
            }
            Value::LazyFun(id) => {
                let mat = budget.lazy_eval()?.fun_materialize(*id)?;
                self.value_support(&mat, budget)?
            }
        })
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
/// order is refused rather than silently short-circuited or failed differently from TLC.
///
/// For direct-product groups (`perms.group.is_factored()`), uses sequential factor-by-factor
/// minimization whenever the single-owner [`FactorSupport`] certifies IOF; falls back to
/// whole-group minimization when the group fits within [`MAX_GROUP`], or stops with
/// [`SymmetryError::CoupledGroupTooLarge`] naming the exact group order.
pub(crate) fn min_orbit(
    built: &List<Value>,
    perms: &Permutations,
    exact_reach: bool,
    budget: Budget<'_>,
) -> R<Orbit> {
    if !perms.group.is_factored() {
        return min_orbit_whole(built, perms, budget);
    }
    if perms.group.fits_whole()
        && (exact_reach
            || perms.type_changing
            || built.iter().any(par::value_holds_filter))
    {
        return min_orbit_whole(built, perms, budget);
    }
    if perms.type_changing {
        return Err(Fault::unsupported(format!(
            "a type-changing SYMMETRY whose group has {} permutations, exceeding the whole-group \
             limit of {MAX_GROUP}",
            perms.group.order()
        )));
    }
    let mut var_supports = Vec::with_capacity(built.len());
    for v in built.iter() {
        if perms.may_move(v) {
            var_supports.push(perms.value_support(v, budget)?);
        } else {
            var_supports.push(FactorSupport::None);
        }
    }
    let state_support = FactorSupport::product(var_supports.iter().copied());
    if !state_support.is_separable() {
        if perms.group.fits_whole() {
            return min_orbit_whole(built, perms, budget);
        }
        return Err(Fault::unsupported(
            SymmetryError::CoupledGroupTooLarge {
                order: perms.group.order().clone(),
                limit: MAX_GROUP,
            }
            .to_string(),
        ));
    }
    min_orbit_factored(built, perms, &var_supports, budget)
}

/// Whole-group orbit minimization over `perms.whole_table()`.
pub(crate) fn min_orbit_whole(
    built: &List<Value>,
    perms: &Permutations,
    budget: Budget<'_>,
) -> R<Orbit> {
    let n = built.len();
    let table = perms.whole_table();
    let mut best: Vec<Value> = built.iter().cloned().collect();
    let mut changed = false;
    let mut moved = vec![false; n];
    let mut reached = vec![false; n];
    let mut cmp_err: Option<(usize, Fault)> = None;
    let mut temp: Vec<Value> = Vec::with_capacity(n);
    let may_move: Vec<bool> = built.iter().map(|v| perms.may_move(v)).collect();
    for p in table.iter() {
        temp.clear();
        for i in 0..n {
            temp.push(match may_move[i] {
                true => permute(&built[i], p, budget)?,
                false => built[i].clone(),
            });
        }
        let mut ord = Ordering::Equal;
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
    if moved_count > 0 {
        for (i, &is_moved) in moved.iter().enumerate() {
            if !is_moved || value_orbit_safe(&built[i], perms.type_changing) {
                continue;
            }
            check_pairwise_comparable(&built[i], i, table, budget)?;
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

/// Sequential factor-by-factor orbit minimization for states certified separable by
/// [`FactorSupport`].
fn min_orbit_factored(
    built: &List<Value>,
    perms: &Permutations,
    var_supports: &[FactorSupport],
    budget: Budget<'_>,
) -> R<Orbit> {
    let n = built.len();
    // Materialize non-interval lazy sets/functions once so each factor iterates over concrete
    // values while keeping `built` untouched when no permutation improves on it.
    let mut best: Vec<Value> = Vec::with_capacity(n);
    for (i, v) in built.iter().enumerate() {
        if var_supports[i] == FactorSupport::None {
            best.push(v.clone());
        } else {
            best.push(materialize_for_permute(v, budget)?);
        }
    }
    let mut changed = false;
    let mut moved = vec![false; n];
    let mut reached = vec![false; n];
    let mut cmp_err: Option<(usize, Fault)> = None;
    let mut temp: Vec<Value> = vec![Value::FALSE; n];

    for (fi, factor) in perms.factors.iter().enumerate() {
        let active: Vec<usize> = (0..n)
            .filter(|&i| match var_supports[i] {
                FactorSupport::None => false,
                FactorSupport::Single(fj) => fj == fi,
                FactorSupport::Separable => true,
                FactorSupport::Coupled => unreachable!("checked separable before factored orbit"),
            })
            .collect();
        if active.is_empty() {
            continue;
        }
        let base = best.clone();
        for p in factor.iter() {
            for &i in &active {
                temp[i] = permute(&base[i], p, budget)?;
            }
            let mut ord = Ordering::Equal;
            let (mut leaving, mut last) = (0, 0);
            for &i in &active {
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
            if !changed {
                match leaving {
                    0 => reached.fill(true),
                    1 => reached[last] = true,
                    _ => {}
                }
            }
            if cmp_err.is_none() && ord == Ordering::Less {
                for &i in &active {
                    best[i] = temp[i].clone();
                }
                changed = true;
            }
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
    if moved_count > 0 {
        for (i, &is_moved) in moved.iter().enumerate() {
            if !is_moved || value_orbit_safe(&best[i], perms.type_changing) {
                continue;
            }
            match var_supports[i] {
                FactorSupport::Single(fi) => {
                    check_pairwise_comparable(&best[i], i, &perms.factors[fi], budget)?;
                }
                FactorSupport::Separable => {
                    if perms.group.fits_whole() {
                        check_pairwise_comparable(&built[i], i, perms.whole_table(), budget)?;
                    } else {
                        return Err(Fault::unsupported(format!(
                            "SYMMETRY of {} permutations on heterogeneous variable #{i} across \
                             multiple factors cannot verify pairwise comparability",
                            perms.group.order()
                        )));
                    }
                }
                FactorSupport::None | FactorSupport::Coupled => {}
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

fn check_pairwise_comparable(
    val: &Value,
    var_idx: usize,
    table: &PermTable,
    budget: Budget<'_>,
) -> R<()> {
    let mut distinct_imgs: Vec<Value> = vec![val.clone()];
    for p in table.iter() {
        let v = permute(val, p, budget)?;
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
                        "SYMMETRY on a state whose permuted images of variable #{var_idx} fail \
                         TLC's comparison under another variable or permutation order"
                    )));
                }
            }
        }
        if !seen {
            distinct_imgs.push(v);
        }
    }
    Ok(())
}

fn materialize_for_permute(v: &Value, budget: Budget<'_>) -> R<Value> {
    if !v.has_model() {
        return Ok(v.clone());
    }
    Ok(match v {
        Value::Model(_) | Value::Bool(_) | Value::Int(_) | Value::Str(_) => v.clone(),
        Value::Set(xs) => Value::set(
            budget.try_collect(xs.iter().map(|x| materialize_for_permute(x, budget)))?,
            budget,
            false,
        )?,
        Value::Seq(xs, dom) => Value::Seq(
            budget.items(
                budget.try_collect(xs.iter().map(|x| materialize_for_permute(x, budget)))?,
            )?,
            *dom,
        ),
        Value::Rec(fs, form) => Value::Rec(
            budget.items(budget.try_collect(
                fs.iter()
                    .map(|(n, x)| Ok((n.clone(), materialize_for_permute(x, budget)?))),
            )?)?,
            *form,
        ),
        Value::Fun(kv, dom) => Value::fun(
            budget.try_collect(kv.iter().map(|(k, x)| {
                Ok((
                    materialize_for_permute(k, budget)?,
                    materialize_for_permute(x, budget)?,
                ))
            }))?,
            *dom,
            budget,
        )?,
        Value::LazyFun(id) => {
            let mat = budget.lazy_eval()?.fun_materialize(*id)?;
            materialize_for_permute(&mat, budget)?
        }
        Value::Lazy(l) if matches!(**l, Lazy::Interval(..)) => v.clone(),
        Value::Lazy(_) => {
            let xs = fingerprint::listed_members(v, budget)?;
            materialize_for_permute(&Value::set_sorted(xs), budget)?
        }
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

/// Fast path for an unlisted `Permutations(S)` with `|S| >= 9` so we report the exact group
/// order (`9! = 362880`, etc.) without materializing hundreds of thousands of `Value::Fun`s.
fn try_large_lazy_perms(set: &Value, op: &OpDef) -> Option<R<Vec<Vec<(Atom, Atom)>>>> {
    let Value::Lazy(l) = set else {
        return None;
    };
    let Lazy::Perms(Value::Set(base)) = &**l else {
        return None;
    };
    if base.len() < 9 {
        return None;
    }
    if op.written_operands.is_none() {
        return Some(Err(Fault::unsupported(
            "a SYMMETRY whose definition is not an operator application, such as a LET",
        )));
    }
    let mut atoms = Vec::with_capacity(base.len());
    for elem in base.iter() {
        match elem {
            Value::Model(a) => atoms.push(a.clone()),
            _ => {
                return Some(Err(Fault::unsupported(
                    "a SYMMETRY that permutes values other than model values",
                )));
            }
        }
    }
    let gens = atoms
        .windows(2)
        .map(|w| vec![(w[0].clone(), w[1].clone()), (w[1].clone(), w[0].clone())])
        .collect();
    Some(Ok(gens))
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
    let raw_gens = if let Some(res) = try_large_lazy_perms(&set, op) {
        res?
    } else {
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
        let mut out = Vec::with_capacity(members.len());
        for p in members.iter() {
            let mut pairs = Vec::new();
            let mut domain: HashSet<Atom> = HashSet::new();
            let mut image: HashSet<Atom> = HashSet::new();
            let graph = p
                .graph(m.budget())?
                .expect("a SYMMETRY member is a function");
            for (k, v) in graph.iter() {
                match (k, v) {
                    (Value::Model(a), Value::Model(b)) => {
                        domain.insert(a.clone());
                        image.insert(b.clone());
                        pairs.push((a.clone(), b.clone()));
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
            if image.len() != domain.len() || !image.iter().all(|b| domain.contains(b)) {
                return Err(Fault::unsupported(format!(
                    "a SYMMETRY member, {p}, that is not a permutation of its domain"
                )));
            }
            out.push(pairs);
        }
        out
    };
    let group = SymmetryGroup::from_generators(raw_gens, Atom::rank, || m.past_deadline())
        .map_err(|e| Fault::unsupported(e.to_string()))?;
    Ok(Permutations::from_group(group))
}

/// `v` with each model value replaced as `p` maps it
fn permute(v: &Value, p: TablePerm<'_>, budget: Budget<'_>) -> R<Value> {
    if !v.has_model() {
        return Ok(v.clone());
    }
    Ok(match v {
        Value::Model(a) => p.image(a).cloned().unwrap_or_else(|| v.clone()),
        Value::Bool(_) | Value::Int(_) | Value::Str(_) => v.clone(),
        Value::Set(xs) => Value::set(
            budget.try_collect(xs.iter().map(|x| permute(x, p, budget)))?,
            budget,
            false,
        )?,
        Value::Seq(xs, dom) => Value::Seq(
            budget.items(budget.try_collect(xs.iter().map(|x| permute(x, p, budget)))?)?,
            *dom,
        ),
        Value::Rec(fs, form) => Value::Rec(
            budget.items(
                budget.try_collect(
                    fs.iter()
                        .map(|(n, x)| Ok((n.clone(), permute(x, p, budget)?))),
                )?,
            )?,
            *form,
        ),
        Value::Fun(kv, dom) => Value::fun(
            budget.try_collect(
                kv.iter()
                    .map(|(k, x)| Ok((permute(k, p, budget)?, permute(x, p, budget)?))),
            )?,
            *dom,
            budget,
        )?,
        Value::LazyFun(id) => {
            let mat = budget.lazy_eval()?.fun_materialize(*id)?;
            permute(&mat, p, budget)?
        }
        Value::Lazy(l) if matches!(**l, Lazy::Interval(..)) => v.clone(),
        Value::Lazy(_) => {
            let xs = fingerprint::listed_members(v, budget)?;
            permute(&Value::set_sorted(xs), p, budget)?
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn group_from(gens: Vec<Vec<(Atom, Atom)>>) -> Permutations {
        let g = SymmetryGroup::from_generators(gens, Atom::rank, || false).unwrap();
        Permutations::from_group(g)
    }

    #[test]
    fn permute_reorders_sets_of_model_values() {
        let i = crate::value::Interner::default();
        let (a, b) = (i.atom("a"), i.atom("b"));
        let perms = group_from(vec![vec![(a.clone(), b.clone()), (b.clone(), a.clone())]]);
        let p = perms.whole_table().iter().next().unwrap();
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
        let whole = group_from(vec![vec![(a.clone(), b.clone()), (b.clone(), a.clone())]]);
        let p = whole.whole_table().iter().next().unwrap();
        for unmoved in [fixed, between, last] {
            assert_eq!(p.image(unmoved), None);
        }
        assert_eq!(p.image(a), Some(&Value::Model(b.clone())));
        assert_eq!(
            whole.group().whole_moves().unwrap(),
            vec![vec![(a.clone(), b.clone()), (b.clone(), a.clone())]]
        );

        let budget = Budget::TLC32_TEST;
        let set = |xs: &[&Atom]| {
            let members = xs.iter().map(|&x| Value::Model(x.clone())).collect();
            Value::set(members, budget, false).unwrap()
        };
        let (still, moving) = (set(&[fixed, between]), set(&[fixed, b]));
        assert!(!whole.may_move(&still) && whole.may_move(&moving));
        let state = List::try_from_slice(&[still.clone(), moving]).unwrap();
        let orbit = min_orbit(&state, &whole, false, budget).unwrap();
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

        let perm = |x: &Atom, y: &Atom, z: &Atom| -> Vec<(Atom, Atom)> {
            vec![
                (p1.clone(), x.clone()),
                (p2.clone(), y.clone()),
                (p3.clone(), z.clone()),
            ]
        };
        let perms = group_from(vec![
            perm(&p1, &p2, &p3),
            perm(&p1, &p3, &p2),
            perm(&p2, &p1, &p3),
            perm(&p2, &p3, &p1),
            perm(&p3, &p1, &p2),
            perm(&p3, &p2, &p1),
        ]);
        assert_eq!(perms.whole_non_identity_len(), Some(5));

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

        let int_min = fun3(Value::Int(1), Value::Int(2), Value::Int(3));
        let o = min_orbit(&int_min, &perms, false, budget).unwrap();
        assert_eq!((o.state, o.changed), (int_min.clone(), false));
        for state in [
            fun3(Value::Int(2), Value::Int(3), Value::Int(1)),
            fun3(Value::Int(3), Value::Int(1), Value::Int(2)),
        ] {
            let o = min_orbit(&state, &perms, false, budget).unwrap();
            assert_eq!((o.state, o.changed), (int_min.clone(), true));
        }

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
            let o = min_orbit(&state, &perms, false, budget).unwrap();
            assert_eq!((o.state, o.changed), (mod_min.clone(), want_changed));
        }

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
            let o = min_orbit(&state, &perms, false, budget).unwrap();
            assert_eq!((o.state, o.changed), (rec_min.clone(), want_changed));
        }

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
            assert_eq!(
                min_orbit(&state, &perms, false, budget).unwrap().state,
                fun_min
            );
        }

        let bad_scalar = fun3(Value::Model(u), Value::Bool(false), Value::Model(b1));
        assert!(
            matches!(
                min_orbit(&bad_scalar, &perms, false, budget),
                Err(Fault::Eval(_))
            ),
            "expected Fault::Eval for incomparable scalar cycle"
        );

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
            matches!(
                min_orbit(&bad_fun, &perms, false, budget),
                Err(Fault::Eval(_))
            ),
            "expected Fault::Eval for equal-sized incomparable function domains"
        );
    }

    #[test]
    fn factored_and_whole_orbit_agree_on_separable_interleaved_states() {
        // Interleaved intern order: a1 < b1 < a2 < b2 < a3 < b3
        let i = crate::value::Interner::default();
        let (a1, b1, a2, b2, a3, b3) = (
            i.atom("a1"),
            i.atom("b1"),
            i.atom("a2"),
            i.atom("b2"),
            i.atom("a3"),
            i.atom("b3"),
        );
        let swap = |x: &Atom, y: &Atom| vec![(x.clone(), y.clone()), (y.clone(), x.clone())];
        let perms = group_from(vec![
            swap(&a1, &a2),
            swap(&a2, &a3),
            swap(&b1, &b2),
            swap(&b2, &b3),
        ]);
        assert!(perms.group().is_factored());
        assert_eq!(perms.whole_non_identity_len(), Some(35));

        let budget = Budget::TLC32_TEST;
        // Set of single-factor atoms + sequence of cross-factor pairs
        let s = Value::set(
            vec![Value::Model(a3.clone()), Value::Model(b2.clone())],
            budget,
            false,
        )
        .unwrap();
        let seq = Value::seq(
            vec![
                Value::seq(
                    vec![Value::Model(a2.clone()), Value::Model(b3.clone())],
                    budget,
                )
                .unwrap(),
                Value::seq(vec![Value::Model(a1), Value::Model(b1)], budget).unwrap(),
            ],
            budget,
        )
        .unwrap();
        let state = List::try_from_slice(&[s, seq]).unwrap();
        let whole = min_orbit_whole(&state, &perms, budget).unwrap();
        let factored = min_orbit(&state, &perms, false, budget).unwrap();
        assert_eq!(factored.state, whole.state);
        assert_eq!(factored.changed, whole.changed);
        assert_eq!(factored.moved, whole.moved);
    }
}
