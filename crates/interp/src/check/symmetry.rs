//! The SYMMETRY's permutations, and the least of a state's images under them

use std::cell::{Cell, OnceCell};
use std::cmp::Ordering;
use std::collections::BTreeMap;

use warpspec_sema::hir::{BuiltinId, Expr, ExprKind, OpDef, OpId};
use warpspec_sema::symmetry::{FactorSupport, PermTable, SymmetryGroup, is_permutation};
use warpspec_tlc_value::RuntimeClass;

use crate::error::{Fault, R};
use crate::eval::{Ctx, Machine};
use crate::fingerprint;
use crate::list::List;
use crate::load::Program;
use crate::par;
use crate::uses::Analysis;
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

/// The SYMMETRY's group as states are permuted under it. Every image of a state looks each of its
/// model values up, so the lookup is by index
#[derive(Clone, Default)]
pub(crate) struct Permutations {
    group: SymmetryGroup<Atom>,
    /// The atoms some permutation moves, one factor's after another's
    atoms: Vec<Value>,
    /// By the position of an atom in `atoms`, the factor that moves it
    factor: Vec<usize>,
    /// Where each factor's atoms start in `atoms`
    starts: Vec<usize>,
    /// By an atom's rank, its position in `atoms`, or [`STAYS`]
    index: Vec<u32>,
    /// Every permutation of the whole group, listed for the first state that needs them
    whole: OnceCell<PermTable<Atom>>,
    /// Whether some image is of another model type than its atom
    type_changing: bool,
}

/// The index of an atom no permutation moves
const STAYS: u32 = u32::MAX;

/// One of the [`Permutations`], of the whole group or of one factor
#[derive(Clone, Copy)]
struct Permutation<'a> {
    of: &'a Permutations,
    /// The position of the first atom it may move
    start: usize,
    /// For each atom from there on, the position from there it goes to
    images: &'a [u32],
}

impl Permutations {
    pub(crate) fn new(group: SymmetryGroup<Atom>) -> Self {
        let mut of = Permutations::default();
        for (f, table) in group.factors().iter().enumerate() {
            of.starts.push(of.atoms.len());
            for a in table.atoms() {
                if of.index.len() <= a.rank() {
                    of.index.resize(a.rank() + 1, STAYS);
                }
                of.index[a.rank()] = of.atoms.len() as u32;
                of.atoms.push(Value::Model(a.clone()));
                of.factor.push(f);
            }
            let types: Vec<_> = table.atoms().iter().map(value::model_type).collect();
            of.type_changing |= table.generators().any(|g| {
                let images = g.iter().map(|&to| types[to as usize]);
                !images.eq(types.iter().copied())
            });
        }
        of.group = group;
        of
    }

    /// The group, by the atoms of this machine
    pub(crate) fn group(&self) -> &SymmetryGroup<Atom> {
        &self.group
    }

    /// Whether the check has no symmetry
    pub(crate) fn is_empty(&self) -> bool {
        self.group.is_empty()
    }

    /// The permutations of the whole group less the identity, or none where it is not listed
    fn whole(&self) -> Option<impl Iterator<Item = Permutation<'_>>> {
        if !self.group.fits_whole() {
            return None;
        }
        let list = || self.group.whole().expect("a group that fits is listed");
        Some(self.permutations(0, self.whole.get_or_init(list)))
    }

    /// The permutations of factor `f` less the identity
    fn factor(&self, f: usize) -> impl Iterator<Item = Permutation<'_>> {
        self.permutations(self.starts[f], &self.group.factors()[f])
    }

    fn permutations<'a>(
        &'a self,
        start: usize,
        table: &'a PermTable<Atom>,
    ) -> impl Iterator<Item = Permutation<'a>> {
        table.members().map(move |images| Permutation {
            of: self,
            start,
            images,
        })
    }

    /// Where `a` is in `atoms`, if some permutation moves it
    fn position(&self, a: &Atom) -> Option<usize> {
        let i = *self.index.get(a.rank())? as usize;
        let held = self.atoms.get(i)?;
        matches!(held, Value::Model(b) if a == b).then_some(i)
    }

    /// Whether some permutation may give `v` another image. A lazy value's image is of what it
    /// lists, so taking it can raise or list the value even where no permutation moves a member
    fn may_move(&self, v: &Value) -> bool {
        v.has_model()
            && match v {
                Value::Model(a) => self.position(a).is_some(),
                Value::Bool(_) | Value::Int(_) | Value::Str(_) => false,
                Value::Set(xs) => xs.iter().any(|x| self.may_move(x)),
                Value::Seq(xs, _) => xs.iter().any(|x| self.may_move(x)),
                Value::Rec(fs, _) => fs.stored().iter().any(|(_, x)| self.may_move(x)),
                Value::Fun(kv, _) => kv.iter().any(|(k, x)| self.may_move(k) || self.may_move(x)),
                Value::Lazy(_) | Value::LazyFun(_) => true,
                Value::Misread(m) => m.either(|x| self.may_move(x)),
            }
    }

    /// How the images of `v` depend on the group's factors. A lazy value is listed for it, as its
    /// image is
    fn support(&self, v: &Value, budget: Budget<'_>) -> R<FactorSupport> {
        if !v.has_model() {
            return Ok(FactorSupport::None);
        }
        let of = |x: &Value| self.support(x, budget);
        match v {
            Value::Bool(_) | Value::Int(_) | Value::Str(_) => Ok(FactorSupport::None),
            Value::Model(a) => Ok(FactorSupport::atom(
                self.position(a).map(|i| self.factor[i]),
            )),
            Value::Set(xs) => all_ok(xs.iter().map(of), |xs| FactorSupport::set(xs)),
            Value::Seq(xs, _) => all_ok(xs.iter().map(of), |xs| FactorSupport::product(xs)),
            Value::Rec(fs, _) => {
                let fields = fs.iter().map(|(_, x)| of(x));
                all_ok(fields, |xs| FactorSupport::product(xs))
            }
            Value::Fun(kv, _) => {
                let graph = kv.iter().map(|(k, x)| Ok((of(k)?, of(x)?)));
                all_ok(graph, |xs| FactorSupport::function(xs))
            }
            Value::Lazy(l) if matches!(**l, Lazy::Interval(..)) => Ok(FactorSupport::None),
            Value::Lazy(_) => {
                let xs = fingerprint::listed_members(v, budget)?;
                all_ok(xs.iter().map(of), |xs| FactorSupport::set(xs))
            }
            Value::LazyFun(id) => of(&budget.lazy_eval()?.fun_materialize(*id)?),
            Value::Misread(m) => of(m.look()),
        }
    }
}

/// What `f` makes of `items`, or the first failure among them
fn all_ok<T>(
    items: impl Iterator<Item = R<T>>,
    f: impl FnOnce(&mut dyn Iterator<Item = T>) -> FactorSupport,
) -> R<FactorSupport> {
    let mut failed = None;
    let support = f(&mut items.map_while(|x| x.map_err(|e| failed = Some(e)).ok()));
    failed.map_or(Ok(support), Err)
}

impl Permutation<'_> {
    fn image(&self, a: &Atom) -> Option<&Value> {
        let i = self.of.position(a)?.checked_sub(self.start)?;
        let to = *self.images.get(i)? as usize;
        Some(&self.of.atoms[self.start + to])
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
            Value::Misread(m) => Self::of(m.look()),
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
                let names: Vec<Atom> = fs.stored().iter().map(|(n, _)| n.clone()).collect();
                let fields = fs
                    .stored()
                    .iter()
                    .map(|(n, x)| (n.clone(), Self::of(x)))
                    .collect();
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
        Value::Misread(m) => value_orbit_safe(m.look(), type_changing),
        Value::Set(xs) => !type_changing && !ValShape::all(xs.iter()).bad(),
        Value::Seq(xs, _) => xs.iter().all(|x| value_orbit_safe(x, type_changing)),
        Value::Rec(fs, _) => fs
            .stored()
            .iter()
            .all(|(_, x)| value_orbit_safe(x, type_changing)),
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

/// The permutations a state's least image is looked for under
enum Walk {
    /// Every one of the whole group
    Whole,
    /// Those of one factor after another, each from the least image the last one gave. The
    /// state is separable, with these supports of its variables
    Factors(Vec<FactorSupport>),
}

impl Walk {
    /// How to walk `built`. A group listed whole is walked by factors only where that cannot
    /// change the answer: no image can fail TLC's comparison, and nothing depends on which
    /// images of the whole group leave a variable unread (`reach_matters`)
    fn of(
        built: &List<Value>,
        perms: &Permutations,
        reach_matters: bool,
        budget: Budget<'_>,
    ) -> R<Self> {
        let group = perms.group();
        let whole = group.fits_whole();
        let comparable = |v: &Value| !perms.may_move(v) || value_orbit_safe(v, perms.type_changing);
        if group.factors().len() < 2 || whole && (reach_matters || !built.iter().all(comparable)) {
            return Ok(Self::Whole);
        }
        let mut supports = Vec::with_capacity(built.len());
        for v in built.iter() {
            supports.push(perms.support(v, budget)?);
        }
        if FactorSupport::product(supports.iter().copied()).is_separable() {
            return Ok(Self::Factors(supports));
        }
        if whole {
            return Ok(Self::Whole);
        }
        Err(Fault::unsupported(group.coupled().to_string()))
    }
}

/// The least permutation of state `built` under `perms` in TLC's `compareTo` order
/// (`TLCStateMut.fingerPrint`), checking all variables so an incomparable variable whose
/// reachability depends on SANY's internal `Hashtable` variable order or TLC's permutation
/// order is refused rather than silently short-circuited or failed differently from TLC.
/// `reach_matters` is whether the caller reads [`Orbit::reached`]
pub(crate) fn min_orbit(
    built: &List<Value>,
    perms: &Permutations,
    reach_matters: bool,
    budget: Budget<'_>,
) -> R<Orbit> {
    let walk = Walk::of(built, perms, reach_matters, budget)?;
    least(built, perms, &walk, budget)
}

/// The least image of `built` over the permutations of `walk`
fn least(built: &List<Value>, perms: &Permutations, walk: &Walk, budget: Budget<'_>) -> R<Orbit> {
    let n = built.len();
    let mut search = Least {
        best: built.iter().cloned().collect(),
        temp: built.iter().cloned().collect(),
        changed: false,
        moved: vec![false; n],
        reached: vec![false; n],
        cmp_err: None,
    };
    match walk {
        Walk::Whole => {
            let may_move: Vec<usize> = (0..n).filter(|&i| perms.may_move(&built[i])).collect();
            let whole = perms
                .whole()
                .expect("only a group that is listed is walked whole");
            search.under(whole, &may_move, budget)?;
        }
        Walk::Factors(supports) => {
            for f in 0..perms.group().factors().len() {
                let may_move: Vec<usize> = (0..n)
                    .filter(|&i| match supports[i] {
                        FactorSupport::None => false,
                        FactorSupport::Single(own) => own == f,
                        FactorSupport::Separable | FactorSupport::Coupled => true,
                    })
                    .collect();
                search.under(perms.factor(f), &may_move, budget)?;
            }
        }
    }
    let Least {
        best,
        changed,
        moved,
        reached,
        cmp_err,
        ..
    } = search;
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
    for (i, v) in built.iter().enumerate() {
        if !moved[i] || value_orbit_safe(v, perms.type_changing) {
            continue;
        }
        match walk {
            Walk::Whole => comparable_images(v, i, perms.whole().into_iter().flatten(), budget)?,
            Walk::Factors(supports) => match supports[i] {
                // only its own factor gives the variable other images
                FactorSupport::Single(f) => comparable_images(v, i, perms.factor(f), budget)?,
                FactorSupport::None | FactorSupport::Separable | FactorSupport::Coupled => {
                    return Err(Fault::unsupported(format!(
                        "a SYMMETRY whose group has {} permutations on variable #{i}, whose \
                         images under them may not all compare in TLC",
                        perms.group().order()
                    )));
                }
            },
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

/// The least image of a state so far, with what an [`Orbit`] tells about the images met
struct Least {
    best: Vec<Value>,
    /// An image, whose variables not permuted are never read
    temp: Vec<Value>,
    changed: bool,
    moved: Vec<bool>,
    reached: Vec<bool>,
    cmp_err: Option<(usize, Fault)>,
}

impl Least {
    /// Takes the images of the least one so far under `perms`, which may move the variables
    /// `may_move`
    fn under<'a>(
        &mut self,
        perms: impl Iterator<Item = Permutation<'a>>,
        may_move: &[usize],
        budget: Budget<'_>,
    ) -> R<()> {
        if may_move.is_empty() {
            // each image is the state itself, with every variable permuted
            self.reached.fill(true);
            return Ok(());
        }
        let own: Vec<Value> = may_move.iter().map(|&i| self.best[i].clone()).collect();
        for p in perms {
            for (&i, v) in may_move.iter().zip(&own) {
                self.temp[i] = permute(v, p, budget)?;
            }
            let mut ord = Ordering::Equal;
            // the variables an order may leave this image at, and the last of them
            let (mut leaving, mut last) = (0, 0);
            for &i in may_move {
                let c = if self.temp[i].identical(&self.best[i]) {
                    Ok(Ordering::Equal)
                } else {
                    value::cmp(&self.temp[i], &self.best[i], budget)
                };
                match c {
                    Ok(Ordering::Equal) => {}
                    Ok(o) => {
                        self.moved[i] = true;
                        if o == Ordering::Greater {
                            (leaving, last) = (leaving + 1, i);
                        }
                        if ord == Ordering::Equal {
                            ord = o;
                        }
                    }
                    Err(f) => {
                        self.moved[i] = true;
                        (leaving, last) = (leaving + 1, i);
                        if self.cmp_err.is_none() {
                            self.cmp_err = Some((i, f));
                        }
                    }
                }
            }
            // an order that found a lesser image before this one permuted every variable for it
            if !self.changed {
                match leaving {
                    0 => self.reached.fill(true),
                    1 => self.reached[last] = true,
                    _ => {}
                }
            }
            if self.cmp_err.is_none() && ord == Ordering::Less {
                for &i in may_move {
                    std::mem::swap(&mut self.best[i], &mut self.temp[i]);
                }
                self.changed = true;
            }
        }
        Ok(())
    }
}

/// Refuses variable `var`'s value `v` where TLC fails comparing two of its images under `perms`
fn comparable_images<'a>(
    v: &Value,
    var: usize,
    perms: impl Iterator<Item = Permutation<'a>>,
    budget: Budget<'_>,
) -> R<()> {
    let mut distinct_imgs: Vec<Value> = vec![v.clone()];
    for p in perms {
        let v = permute(v, p, budget)?;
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
                        "SYMMETRY on a state whose permuted images of variable #{var} fail \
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
            value::fingerprinted(v)?;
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
    let members = match too_many_to_list(m, &op.body)? {
        Some(generators) => generators,
        None => {
            let set = m.eval(&op.body, &None, &Ctx::CONSTANT)?;
            let members = symmetry_members(m, &set)?;
            match op.written_operands {
                // TLC crashes casting such a body to an operator application (exit 255)
                None => {
                    return Err(Fault::unsupported(
                        "a SYMMETRY whose definition is not an operator application, such as a \
                         LET",
                    ));
                }
                Some(operands) if operands > 0 && members.len() <= operands => {
                    return Ok(Permutations::default());
                }
                // with no operand to set the set aside by, TLC crashes sizing the group (exit
                // 255)
                Some(_) if members.len() < 2 => {
                    return Err(Fault::unsupported(
                        "a SYMMETRY of fewer than two functions written without operands, such \
                         as {}",
                    ));
                }
                Some(_) => {}
            }
            let moves = members.iter().map(|p| moves(m, p));
            moves.collect::<R<Vec<_>>>()?
        }
    };
    Ok(Permutations::new(closed(m, members)?))
}

/// The atoms of a member's domain, with their images
type Moves = Vec<(Atom, Atom)>;

/// The moves of `p`, a function the SYMMETRY lists
fn moves(m: &Machine<'_>, p: &Value) -> R<Moves> {
    let graph = p
        .graph(m.budget())?
        .expect("a SYMMETRY member is a function");
    let mut pairs = Vec::with_capacity(graph.len());
    for (k, v) in graph.iter() {
        let (Value::Model(a), Value::Model(b)) = (k, v) else {
            return Err(Fault::unsupported(
                "a SYMMETRY that permutes values other than model values",
            ));
        };
        pairs.push((a.clone(), b.clone()));
    }
    // TLC takes a member that merges or leaves its domain as given, and then finds
    // orbits that are not ones, so only a bijection of the domain onto itself is taken
    if !is_permutation(&pairs) {
        return Err(Fault::unsupported(format!(
            "a SYMMETRY member, {p}, that is not a permutation of its domain"
        )));
    }
    Ok(pairs)
}

/// The group `generators` generate
fn closed(m: &Machine<'_>, generators: Vec<Moves>) -> R<SymmetryGroup<Atom>> {
    let group = SymmetryGroup::generated(generators, Atom::rank, || m.past_deadline());
    group.map_err(|e| Fault::unsupported(e.to_string()))
}

/// Why the SYMMETRY that `op` defines stops the check, where startup could not evaluate `part`,
/// one of the definitions its union is written through, and the group is too large whatever
/// `part` holds. TLC would list every permutation
pub(crate) fn too_large(m: &Machine<'_>, op: OpId, part: OpId) -> Option<Fault> {
    let mut named = vec![op];
    let body = &m.prog.hir.ops[op].body;
    union_parts(m, body, &mut named, &mut Vec::new());
    if !named.contains(&part) {
        return None;
    }
    closed(m, too_many_to_list(m, body).ok()??).err()
}

/// The most members of a set whose permutations [`MAX_GROUP`] allows
const MAX_PERMUTED: usize = 8;

/// Members that generate the group of a SYMMETRY body `e` that is a union with the permutations
/// of a set past [`MAX_PERMUTED`] among its parts, or none for any other body. No engine checks
/// under such a group, and its order comes from a swap of each two neighbours instead of every
/// permutation the set has
fn too_many_to_list<'a>(m: &Machine<'a>, e: &'a Expr) -> R<Option<Vec<Moves>>> {
    let mut parts = Vec::new();
    union_parts(m, e, &mut Vec::new(), &mut parts);
    let uses = OnceCell::new();
    let mut permuted = Vec::with_capacity(parts.len());
    for part in &parts {
        let ExprKind::Builtin(BuiltinId::Permutations, args) = &part.kind else {
            permuted.push(None);
            continue;
        };
        let uses = uses.get_or_init(|| Analysis::after_startup(m.prog));
        // what is evaluated here is evaluated again if the union is small enough to list
        let set = match args.as_slice() {
            [set] if uses.expr(set).is_pure() => m.eval(set, &None, &Ctx::CONSTANT).ok(),
            _ => None,
        };
        let members = set.and_then(|s| s.members(m.budget()).ok());
        let atoms = members.and_then(|xs| {
            let atom = |x: &Value| match x {
                Value::Model(a) => Some(a.clone()),
                _ => None,
            };
            xs.iter().map(atom).collect::<Option<Vec<Atom>>>()
        });
        permuted.push(atoms);
    }
    if !permuted.iter().flatten().any(|s| s.len() > MAX_PERMUTED) {
        return Ok(None);
    }
    let mut generators = Vec::new();
    for (part, permuted) in parts.into_iter().zip(permuted) {
        if let Some(atoms) = permuted {
            let swap =
                |w: &[Atom]| vec![(w[0].clone(), w[1].clone()), (w[1].clone(), w[0].clone())];
            generators.extend(atoms.windows(2).map(swap));
            continue;
        }
        let set = m.eval(part, &None, &Ctx::CONSTANT)?;
        for p in symmetry_members(m, &set)?.iter() {
            generators.push(moves(m, p)?);
        }
    }
    Ok(Some(generators))
}

/// Adds to `parts` the expressions `e` is the union of, through the definitions it names, which
/// go to `named`
fn union_parts<'a>(m: &Machine<'a>, e: &'a Expr, named: &mut Vec<OpId>, parts: &mut Vec<&'a Expr>) {
    match &e.kind {
        ExprKind::Builtin(BuiltinId::Union, sides) => {
            for side in sides {
                union_parts(m, side, named, parts);
            }
        }
        ExprKind::Call(op, args) if args.is_empty() => {
            let def = &m.prog.hir.ops[*op];
            if def.recursive {
                return parts.push(e);
            }
            named.push(*op);
            union_parts(m, &def.body, named, parts);
        }
        ExprKind::Label(x) => union_parts(m, x, named, parts),
        _ => parts.push(e),
    }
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
        let images = perms.whole()?.map(|p| permute(v, p, budget));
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
        Value::Misread(m) => return permute(m.look(), p, budget).map(Some),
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

    fn group_from(gens: Vec<Vec<(Atom, Atom)>>) -> Permutations {
        Permutations::new(SymmetryGroup::generated(gens, Atom::rank, || false).unwrap())
    }

    #[test]
    fn permute_reorders_sets_of_model_values() {
        let i = crate::value::Interner::default();
        let (a, b) = (i.atom("a"), i.atom("b"));
        let perms = group_from(vec![vec![(a.clone(), b.clone()), (b.clone(), a.clone())]]);
        let p = perms.whole().unwrap().next().unwrap();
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
        let p = whole.whole().unwrap().next().unwrap();
        for unmoved in [fixed, between, last] {
            assert_eq!(p.image(unmoved), None);
        }
        assert_eq!(p.image(a), Some(&Value::Model(b.clone())));
        let moves: Vec<_> = whole.group().factors()[0].moves().collect();
        assert_eq!(moves, [[(a, b), (b, a)]]);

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
        assert_eq!(perms.whole().unwrap().count(), 5);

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

    /// The interleaved atoms of two factors of three, which no name order keeps apart
    fn two_threes(i: &crate::value::Interner) -> ([Atom; 6], Permutations) {
        let atoms = ["a1", "b1", "a2", "b2", "a3", "b3"].map(|n| i.atom(n));
        let swap = |x: usize, y: usize| {
            let (x, y) = (&atoms[x], &atoms[y]);
            vec![(x.clone(), y.clone()), (y.clone(), x.clone())]
        };
        let perms = group_from(vec![swap(0, 2), swap(2, 4), swap(1, 3), swap(3, 5)]);
        assert_eq!(perms.group().factors().len(), 2);
        assert_eq!(perms.whole().unwrap().count(), 35);
        (atoms, perms)
    }

    /// The form of a value, so the members of one set compare
    enum Form {
        Atom,
        Number,
        Set(Box<Form>),
        Seq(Vec<Form>),
        Fun(Box<Form>, Box<Form>),
    }

    struct Values<'a> {
        seed: u64,
        atoms: &'a [Atom],
        budget: Budget<'a>,
    }

    impl Values<'_> {
        fn below(&mut self, n: usize) -> usize {
            self.seed ^= self.seed << 13;
            self.seed ^= self.seed >> 7;
            self.seed ^= self.seed << 17;
            (self.seed >> 16) as usize % n
        }

        fn form(&mut self, depth: usize) -> Form {
            match self.below(if depth == 0 { 2 } else { 6 }) {
                0 => Form::Atom,
                1 => Form::Number,
                2 | 3 => Form::Set(self.form(depth - 1).into()),
                4 => {
                    let parts = 1 + self.below(3);
                    Form::Seq((0..parts).map(|_| self.form(depth - 1)).collect())
                }
                _ => Form::Fun(self.form(depth - 1).into(), self.form(depth - 1).into()),
            }
        }

        fn value(&mut self, form: &Form) -> Value {
            let count = self.below(5);
            match form {
                Form::Atom => {
                    let i = self.below(self.atoms.len());
                    Value::Model(self.atoms[i].clone())
                }
                Form::Number => Value::Int(self.below(3) as i64),
                Form::Set(of) => {
                    let members = (0..count).map(|_| self.value(of)).collect();
                    Value::set(members, self.budget, false).unwrap()
                }
                Form::Seq(parts) => {
                    let parts = parts.iter().map(|f| self.value(f)).collect();
                    Value::seq(parts, self.budget).unwrap()
                }
                Form::Fun(key, value) => {
                    let keys = (0..count).map(|_| self.value(key)).collect();
                    let keys = Value::set(keys, self.budget, false).unwrap();
                    let keys = keys.members(self.budget).unwrap();
                    let graph = keys
                        .iter()
                        .map(|k| (k.clone(), self.value(value)))
                        .collect();
                    Value::fun(graph, crate::value::Dom::Listed, self.budget).unwrap()
                }
            }
        }
    }

    /// Every state whose support is separable has the least image of the whole group factor by
    /// factor, and what an orbit tells beside it. The states hold sets, tuples and functions of
    /// both factors' atoms, of a fixed one and of numbers, nested two deep
    #[test]
    fn a_separable_state_has_one_least_image_either_way() {
        let i = crate::value::Interner::default();
        let (atoms, perms) = two_threes(&i);
        let mut held = atoms.to_vec();
        held.push(i.atom("fixed"));
        let budget = Budget::TLC32_TEST;
        let mut values = Values {
            seed: 0x9e37_79b9_7f4a_7c15,
            atoms: &held,
            budget,
        };
        let (mut apart, mut of_both, mut coupled, mut differ) = (0, 0, 0, 0);
        for _ in 0..6000 {
            let vars = 1 + values.below(2);
            let state: Vec<Value> = (0..vars)
                .map(|_| {
                    let form = values.form(3);
                    values.value(&form)
                })
                .collect();
            let supports: Vec<_> = state
                .iter()
                .map(|v| perms.support(v, budget).unwrap())
                .collect();
            let support = FactorSupport::product(supports.iter().copied());
            let state = List::try_from_slice(&state).unwrap();
            let whole = least(&state, &perms, &Walk::Whole, budget);
            let parts = least(&state, &perms, &Walk::Factors(supports), budget);
            let (Ok(whole), Ok(parts)) = (&whole, &parts) else {
                // values of several kinds under moved keys: a failure of the whole group's
                // comparisons is one of the factors' too
                assert!(whole.is_ok() || parts.is_err(), "{state:?}");
                continue;
            };
            if !support.is_separable() {
                coupled += 1;
                differ += usize::from(parts.state != whole.state);
                continue;
            }
            apart += 1;
            of_both += usize::from(support == FactorSupport::Separable);
            assert_eq!(parts.state, whole.state, "{state:?}");
            assert_eq!(parts.changed, whole.changed, "{state:?}");
            assert_eq!(parts.moved, whole.moved, "{state:?}");
        }
        assert!(apart > 3000 && of_both > 500, "{apart} {of_both}");
        // the condition is needed: some coupled states have another result factor by factor
        assert!(coupled > 200 && differ > 0, "{coupled} {differ}");
    }

    /// One relation between two sets under two names: factor by factor it would have two keys,
    /// so it is taken through the whole group, and refused with the order of one not listed
    #[test]
    fn a_relation_between_factors_takes_the_whole_group() {
        let i = crate::value::Interner::default();
        let (atoms, perms) = two_threes(&i);
        let budget = Budget::TLC32_TEST;
        let relation = |pairs: [(usize, usize); 3]| {
            let pair = |(a, b): (usize, usize)| {
                let parts = [a, b].map(|k| Value::Model(atoms[k].clone()));
                Value::seq(parts.to_vec(), budget).unwrap()
            };
            let set = Value::set(pairs.map(pair).to_vec(), budget, false).unwrap();
            List::try_from_slice(&[set]).unwrap()
        };
        // {<<a1, b1>>, <<a1, b2>>, <<a2, b3>>} and {<<a1, b2>>, <<a1, b3>>, <<a2, b1>>}
        let one = relation([(0, 1), (0, 3), (2, 5)]);
        let other = relation([(0, 3), (0, 5), (2, 1)]);
        let orbit = |s| min_orbit(s, &perms, false, budget).unwrap().state;
        assert_eq!(orbit(&one), orbit(&other));
        let parts = |s: &List<Value>| {
            let walk = Walk::Factors(vec![FactorSupport::Coupled]);
            least(s, &perms, &walk, budget).unwrap().state
        };
        assert_ne!(parts(&one), parts(&other));

        // beside enough other sets the group is past the limit
        let mut gens: Vec<Moves> = Vec::new();
        for pair in atoms.chunks(2) {
            let (a, b) = (pair[0].clone(), pair[1].clone());
            gens.push(vec![(a.clone(), b.clone()), (b, a)]);
        }
        for n in 0..61 {
            let (a, b) = (i.atom(&format!("x{n}")), i.atom(&format!("y{n}")));
            gens.push(vec![(a.clone(), b.clone()), (b, a)]);
        }
        let many = group_from(gens);
        let refused = min_orbit(&one, &many, false, budget);
        assert!(
            matches!(&refused, Err(Fault::Unsupported(why))
                if why.contains("group has 18446744073709551616 permutations")),
            "{refused:?}"
        );
    }
}
