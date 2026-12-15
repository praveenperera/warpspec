//! `v' \in S` as TLC enumerates `S`: it evaluates `S` once, then walks the enumerator of the
//! value it got. A set it builds (a SetEnumValue or IntervalValue, `Reducible`) yields its
//! members sorted, each once. A union it leaves unbuilt (a SetCupValue) yields its operands'
//! members in turn, repeats kept, and each repeat is one more successor. A filter over a
//! non-Reducible set stays a `SetPredValue`, evaluating its predicate lazily only when
//! enumeration or `member` asks for that candidate — after sibling union operands and
//! interleaved with each member's action continuation.
//!
//! `Gen::held` evaluates `S` once, operand by operand, preserving TLC's lazy set tree (`Held`)
//! instead of flattening or eagerly filtering it. Static shape analysis (`Gen::set_shape`)
//! keeps uncertainty explicit (`Opaque`, `Normalized`), memoizes operator calls, and skips
//! unreachable arms of constant conditions.

use super::{Cont, Cx, Env, Gen, V, Walk, has_conj};
use crate::stage::{
    AssignedHeld, AssignedSet, Bind, BuiltOrder, Kind, OriginTree, SetX, SharedBuilt, SharedSet,
    ViewNorm, bind, is_const, lookup, norm, op_scope_id, sort_stops,
};
use crate::stage::{PredRaise, Raise};
use crate::univ::Staged;
use crate::univ::{
    CapSide, Lazy, R, TlcEnumerableClass, UNDECIDED_ORDER, Value, cap_enumerated_side,
};
use std::cmp::Ordering;
use std::collections::{BTreeSet, HashMap};
use std::rc::Rc;
use warpspec_syntax::lower::{Ast, Bound};

/// The nesting depth `Gen::set_shape` looks through before returning `SetShape::Opaque`
const MAX_FORM_DEPTH: u32 = 64;

/// Maximum total elements across a constant `UNION` expanded to prove strict TLC ordering
const MAX_UNION_ORDER_ELEMS: u128 = 16_384;

/// The refusal for enumerating a `Held::Undecided` set
const UNDECIDED_ENUMERATION: &str = "enumerating a set combined from one whose TLC representation (built or lazy) is decided only at run time: TLC enumerates a built set sorted, each member once, and an unbuilt union, intersection or difference in operand order, keeping repeats";

/// Static TLC representation of one element of `UNION inner` when it enumerates once in TLC order
#[derive(Clone, Copy, PartialEq, Eq)]
enum UnionElem {
    SetEnum,
    NonSetEnum,
    /// An `IF` or `CASE` whose arms differ: `SetEnum` for some values of the names it reads and
    /// `NonSetEnum` for others, which `Gen::union_class` decides for the constant set's members
    Mixed,
}

/// How TLC holds and enumerates a set expression, statically inferred before staging.
/// Uncertainty is explicit (`Normalized` / `Opaque`), never collapsed to a flat form
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum SetShape {
    /// A `Reducible` set (`SetEnumValue` or `IntervalValue`) whose construction needs no lazy
    /// walk: `ev_branch` produces its members sorted, each once
    BuiltFlat,
    /// A `Reducible` set whose construction involves a lazy filter or structured set in an
    /// operand (such as `{a} \cap {t \in cup : P(t)}`): `held` walks it so membership tests
    /// only candidates
    BuiltWalk,
    /// A non-`Reducible` set proven to yield each member once in value order with no lazy
    /// filter predicates (such as a product, funcset, recset or SUBSET of clean sets)
    LazyFlat,
    /// A non-`Reducible` set that `held` walks (unbuilt union, lazy filter, or product/cap/diff
    /// over one)
    LazyWalk,
    /// A set already normalized by TLC's state fingerprinting (sorted, each member once, no
    /// lazy filters), whose `Reducible` class is known only at run time
    Normalized,
    /// A filter over a `Normalized` set (`{x \in s : P}` for a fingerprinted `s`): TLC builds
    /// it eagerly where `s` is `Reducible` and keeps a lazy `SetPredValue` where it is not,
    /// which agree only where the predicate raises no error and runs no TLC runtime operator.
    /// `held` walks it to prove that, after which it enumerates as `Normalized` does
    NormalizedWalk,
    /// A set combining a `NormalizedWalk` set with a built or normalized one (such as
    /// `{x \in s : P} \cup {y}`), whose TLC form only the run decides: a built set merged
    /// without repeats, or an unbuilt union, intersection or difference keeping them. `held`
    /// walks it to check its filters; assigning it records `AssignedSet::Opaque` and
    /// enumerating it refuses
    UndecidedWalk,
    /// An `IF` or `CASE` whose arms are all walkable sets (`Built*`, `Lazy*`, `Normalized`,
    /// `BranchWalk`) with differing shapes, so `held` forks on its condition before combining
    BranchWalk,
    /// An `IF` or `CASE` with at least one `Opaque` or `NotSet` arm: `assign_member` still
    /// walks it (so dead arms or deep IF chains stay accurate), while `assign_eq` stages it
    /// with `ev_branch` directly
    OpaqueBranch,
    /// Definitely not a set literal (number, string, boolean, tuple, record, function, lambda)
    NotSet,
    /// Unknown or unfingerprinted set form (depth limit, recursive call not proven built,
    /// fresh function application, opaque expression): cannot prove order or repeats
    Opaque,
}

impl SetShape {
    /// Whether evaluating this set must go through `Gen::held` rather than `held_whole`
    fn needs_walk(self) -> bool {
        matches!(
            self,
            SetShape::BuiltWalk
                | SetShape::LazyWalk
                | SetShape::BranchWalk
                | SetShape::NormalizedWalk
                | SetShape::UndecidedWalk
                | SetShape::OpaqueBranch
                | SetShape::Opaque
        )
    }

    /// Whether this set holds a filter over a set whose `Reducible` class only the run
    /// decides (`NormalizedWalk` or `UndecidedWalk`), which `held` must walk to check
    fn checks_filter(self) -> bool {
        matches!(self, SetShape::NormalizedWalk | SetShape::UndecidedWalk)
    }

    /// Whether this set is known `Reducible` (`BuiltFlat` or `BuiltWalk`)
    pub(crate) fn is_built(self) -> bool {
        matches!(self, SetShape::BuiltFlat | SetShape::BuiltWalk)
    }

    /// Whether this set is known non-`Reducible` (`LazyFlat` or `LazyWalk`)
    pub(crate) fn is_lazy(self) -> bool {
        matches!(self, SetShape::LazyFlat | SetShape::LazyWalk)
    }

    /// Whether this set is proven flat (no lazy filters, no repeats, no unwalked branches)
    fn is_clean_flat(self) -> bool {
        matches!(
            self,
            SetShape::BuiltFlat | SetShape::LazyFlat | SetShape::Normalized
        )
    }
}

/// What a value parameter of a user operator carries in static shape analysis
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ArgVal {
    Bool(bool),
    Shape(SetShape),
}

/// Key for memoizing operator shape analysis across repeated calls
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct MemoKey {
    body: usize,
    scope: u64,
    args: Vec<ArgVal>,
}

/// Persistent parameter-shape environment layered over `Env` during shape analysis
#[derive(Clone)]
struct FormFrame {
    name: String,
    val: ArgVal,
    up: FormEnv,
}

type FormEnv = Option<Rc<FormFrame>>;

fn fbind(env: &FormEnv, name: &str, val: ArgVal) -> FormEnv {
    Some(Rc::new(FormFrame {
        name: name.to_string(),
        val,
        up: env.clone(),
    }))
}

fn flookup(env: &FormEnv, name: &str) -> Option<ArgVal> {
    let mut cur = env.as_ref();
    while let Some(f) = cur {
        if f.name == name {
            return Some(f.val);
        }
        cur = f.up.as_ref();
    }
    None
}

/// The induction hypothesis of a recursive operator's `BuiltFlat` proof: a call of the body at
/// `body` whose arguments have the forms `args` returns `BuiltFlat`. A recursive call whose
/// argument form differs from the assumed one (`drift`) is outside the hypothesis, so the proof
/// runs again with that parameter assumed `Opaque`
struct RecAssume {
    body: usize,
    args: Vec<ArgVal>,
    drift: Vec<bool>,
}

impl RecAssume {
    /// Whether a recursive call whose argument `i` has form `actual` stays inside the
    /// hypothesis: the same form, or any form where the proof assumed nothing (`Opaque`)
    fn covers(&self, i: usize, actual: ArgVal) -> bool {
        self.args[i] == actual || self.args[i] == ArgVal::Shape(SetShape::Opaque)
    }
}

/// Shared state for one `Gen::set_shape` call: memo table, active call stack for cycle
/// detection, and whether an active recursive operator is being checked inductively for `BuiltFlat`
struct FormCtx<'b> {
    br: &'b Cx,
    memo: HashMap<MemoKey, SetShape>,
    active: Vec<MemoKey>,
    /// The recursive operator being checked inductively under the assumption that it returns
    /// `BuiltFlat` for arguments of the assumed forms
    assume_built_rec: Option<RecAssume>,
    /// Set when a sub-walk hit `MAX_FORM_DEPTH` or a cycle, so intermediate results are not
    /// cached globally as depth-independent
    tainted: bool,
    /// State variables assumed `Normalized` via `Gen::view_flat_vars` during this shape walk
    view_vars: BTreeSet<String>,
    /// Set when the walk classified a filter whose base has a `Reducible` class only the run
    /// decides (`SetShape::NormalizedWalk`), even where an enclosing form is `Opaque`
    runtime_class_filter: bool,
}

/// What `Gen::set_shape_with_deps` proves about a set expression
struct ShapeInfo {
    shape: SetShape,
    /// The `VIEW`-flat state variables whose `Normalized` assumption the shape relied on
    deps: BTreeSet<String>,
    /// Whether the expression holds a filter over a set whose `Reducible` class only the run
    /// decides, which TLC may evaluate eagerly or lazily (`FormCtx::runtime_class_filter`)
    runtime_class_filter: bool,
}

/// A set TLC evaluated once, held as TLC's lazy value tree (`SetEnumValue`/`IntervalValue`,
/// `SetCupValue`, `SetCapValue`, `SetDiffValue`, `SetPredValue`, `SetOfTuplesValue`)
#[derive(Clone)]
pub(crate) enum Held<'a> {
    /// A `SetEnumValue` or `IntervalValue` (`Reducible`), carrying TLC's shared built-set
    /// object identity (`Rc<SharedBuilt>`) so aliases (`u' = s'`, `u' = {} \cup s'`) share
    /// in-place normalization tracking, placed before a non-Reducible operand of `\cup`
    /// (`Tool.java` `OPCODE_cup`, `val2.cup(val1)`)
    Built(V, Rc<SharedBuilt>),
    /// A non-`Reducible` set proven to yield each member once in value order with no lazy
    /// filter predicates (product, funcset, recset, SUBSET of clean sets)
    Lazy(V),
    /// An already-fingerprinted set (sorted, each member once, no lazy filters) whose
    /// `Reducible` class is known only at run time
    Normalized(V),
    /// A set whose value is known but whose TLC form only the run decides: a built
    /// `SetEnumValue` where an operand is `Reducible`, else an unbuilt `SetCupValue`,
    /// `SetCapValue`, `SetDiffValue` or `SetPredValue` keeping repeats. Membership reads the
    /// value; enumerating it refuses, since its order and repeats follow that form
    Undecided(V),
    /// `SetCupValue(a, b)`: enumerates `a` then `b` keeping repeats; `member` short-circuits
    Cup(Box<Held<'a>>, Box<Held<'a>>),
    /// `SetCapValue(a, b)`: enumerates `a` and tests `b.member` lazily; `member` short-circuits
    Cap(Box<Held<'a>>, Box<Held<'a>>),
    /// `SetDiffValue(a, b)`: enumerates `a` and tests `!b.member` lazily; `member` short-circuits
    Diff(Box<Held<'a>>, Box<Held<'a>>),
    /// `SetPredValue`: `{bound \in base : pred}` over a non-Reducible `base`, testing `pred`
    /// lazily only when enumeration or `member` requests a candidate
    Filter {
        base: Box<Held<'a>>,
        env: Env<'a>,
        bound: &'a Bound,
        pred: &'a Ast,
    },
    /// `SetOfTuplesValue`: `s_1 \X ... \X s_n` where at least one factor is structured
    /// (without lazy filters)
    Product(Vec<Held<'a>>),
    /// The set object a variable assigned earlier in this walk holds, shared with its aliases
    /// and later forks, so a use through any of them is a use of this one
    Shared(Rc<SharedSet>),
}

impl Held<'_> {
    /// TLC's outer `Enumerable` value class for this held set (`val instanceof Enumerable` in
    /// `SetCapValue$Enumerator`), independent of whether inner enumeration succeeds
    fn tlc_enumerable_class(&self) -> TlcEnumerableClass {
        match self {
            Held::Built(v, _) | Held::Lazy(v) | Held::Normalized(v) | Held::Undecided(v) => {
                crate::stage::tlc_enumerable_class(v)
            }
            Held::Cup(..)
            | Held::Cap(..)
            | Held::Diff(..)
            | Held::Filter { .. }
            | Held::Product(_) => TlcEnumerableClass::Enumerable,
            Held::Shared(set) => Held::from_assigned(&set.tree).tlc_enumerable_class(),
        }
    }

    /// Marks every `SharedBuilt` and `SharedSet` referenced by this tree as touched (used when
    /// a tree escapes into an untracked `AssignedSet::Opaque`)
    fn touch_all(&self) {
        match self {
            Held::Built(_, sb) => sb.touch(),
            // its operands were touched as it was formed
            Held::Lazy(_) | Held::Normalized(_) | Held::Undecided(_) => {}
            Held::Cup(a, b) | Held::Cap(a, b) | Held::Diff(a, b) => {
                a.touch_all();
                b.touch_all();
            }
            Held::Filter { base, .. } => base.touch_all(),
            Held::Product(ps) => {
                for p in ps {
                    p.touch_all();
                }
            }
            Held::Shared(set) => set.touch(),
        }
    }
}

impl<'a> Held<'a> {
    /// Whether this tree contains any unevaluated lazy `SetPredValue`
    fn has_filter(&self) -> bool {
        match self {
            // an undecided set's filters were proven free of errors and effects as it was formed
            Held::Built(_, _)
            | Held::Lazy(_)
            | Held::Normalized(_)
            | Held::Undecided(_)
            | Held::Shared(_) => false,
            Held::Filter { .. } => true,
            Held::Cup(a, b) | Held::Cap(a, b) | Held::Diff(a, b) => {
                a.has_filter() || b.has_filter()
            }
            Held::Product(ps) => ps.iter().any(Held::has_filter),
        }
    }

    /// Opens TLC's enumerators (`elements()`) for the enumerated operands of this tree before
    /// any yielded member's continuation can fingerprint a successor state, matching
    /// `SetCupValue$Enumerator` / `SetCapValue$Enumerator` / `SetDiffValue$Enumerator`
    fn open_enumerator(&self) -> R<Held<'a>> {
        match self {
            Held::Built(v, sb) => {
                sb.touch();
                Ok(Held::Built(v.clone(), sb.clone()))
            }
            Held::Lazy(v) => Ok(Held::Lazy(v.clone())),
            Held::Normalized(v) => Ok(Held::Normalized(v.clone())),
            Held::Undecided(_) => Err(UNDECIDED_ENUMERATION.into()),
            Held::Cup(a, b) => Ok(Held::Cup(
                Box::new(a.open_enumerator()?),
                Box::new(b.open_enumerator()?),
            )),
            Held::Cap(a, b) => {
                match cap_enumerated_side(a.tlc_enumerable_class(), b.tlc_enumerable_class())? {
                    CapSide::Left => Ok(Held::Cap(
                        Box::new(a.open_enumerator()?),
                        Box::new((**b).clone()),
                    )),
                    CapSide::Right => Ok(Held::Cap(
                        Box::new((**a).clone()),
                        Box::new(b.open_enumerator()?),
                    )),
                }
            }
            Held::Diff(a, b) => Ok(Held::Diff(
                Box::new(a.open_enumerator()?),
                Box::new((**b).clone()),
            )),
            Held::Filter {
                base,
                env,
                bound,
                pred,
            } => Ok(Held::Filter {
                base: Box::new(base.open_enumerator()?),
                env: env.clone(),
                bound,
                pred,
            }),
            Held::Product(ps) => Ok(Held::Product(
                ps.iter()
                    .map(Held::open_enumerator)
                    .collect::<R<Vec<_>>>()?,
            )),
            Held::Shared(set) => {
                if set.touched() {
                    return Err(
                        "enumerating a set a state variable holds after another use of it, here or through an alias or an earlier disjunct: TLC's object for it may be normalized by then (a successor fingerprinted, a count or comparison), dropping the repeats of its unbuilt unions"
                            .into(),
                    );
                }
                set.touch();
                Held::from_assigned(&set.tree).open_enumerator()
            }
        }
    }

    /// Converts a filter-free `Held` into an owned `AssignedHeld` stored on `Cx`; None for a
    /// tree holding a filter, or a shared set, whose identity a copy would lose
    fn to_assigned(&self) -> Option<AssignedHeld> {
        Some(match self {
            Held::Built(v, sb) => AssignedHeld::Built(v.clone(), sb.clone()),
            Held::Lazy(v) => AssignedHeld::Lazy(v.clone()),
            Held::Normalized(v) => AssignedHeld::Normalized(v.clone()),
            Held::Cup(a, b) => {
                AssignedHeld::Cup(Box::new(a.to_assigned()?), Box::new(b.to_assigned()?))
            }
            Held::Cap(a, b) => {
                AssignedHeld::Cap(Box::new(a.to_assigned()?), Box::new(b.to_assigned()?))
            }
            Held::Diff(a, b) => {
                AssignedHeld::Diff(Box::new(a.to_assigned()?), Box::new(b.to_assigned()?))
            }
            Held::Product(ps) => AssignedHeld::Product(
                ps.iter()
                    .map(Held::to_assigned)
                    .collect::<Option<Vec<_>>>()?,
            ),
            // an undecided set has no TLC form to keep, so whoever holds it holds it opaquely
            Held::Filter { .. } | Held::Shared(_) | Held::Undecided(_) => return None,
        })
    }

    /// Reconstructs a `Held` from an `AssignedHeld` stored on `Cx`
    fn from_assigned(h: &AssignedHeld) -> Self {
        match h {
            AssignedHeld::Built(v, sb) => Held::Built(v.clone(), sb.clone()),
            AssignedHeld::Lazy(v) => Held::Lazy(v.clone()),
            AssignedHeld::Normalized(v) => Held::Normalized(v.clone()),
            AssignedHeld::Cup(a, b) => Held::Cup(
                Box::new(Self::from_assigned(a)),
                Box::new(Self::from_assigned(b)),
            ),
            AssignedHeld::Cap(a, b) => Held::Cap(
                Box::new(Self::from_assigned(a)),
                Box::new(Self::from_assigned(b)),
            ),
            AssignedHeld::Diff(a, b) => Held::Diff(
                Box::new(Self::from_assigned(a)),
                Box::new(Self::from_assigned(b)),
            ),
            AssignedHeld::Product(ps) => {
                Held::Product(ps.iter().map(Self::from_assigned).collect())
            }
        }
    }
}

/// The `AssignedSet` form of each member of `rhs` in `v' \in rhs`, together with any
/// `VIEW`-flat state variables that form relied on
struct ElemForm {
    form: AssignedSet,
    deps: BTreeSet<String>,
}

/// One branch `Gen::held` leaves: the branch and its `Held` set, or `None` where evaluating
/// the set ended the branch at TLC's error
type Walked<'a> = (Cx, Option<Held<'a>>);

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<crate::stage::GenCore<'a>>>
    Gen<'a, B, C>
{
    /// Records which unprimed state variables' `VIEW` flatness assumptions `v`'s assigned set
    /// relied on, both on the branch (for same-step `v'` reads) and in `Gen::view_flat_flow`
    fn record_view_flow(&self, b: &mut Cx, v: &str, aset: &AssignedSet, deps: &BTreeSet<String>) {
        if self.has_view
            && !b.init
            && !deps.is_empty()
            && matches!(
                aset,
                AssignedSet::Built(_) | AssignedSet::LazyFlat | AssignedSet::Normalized
            )
        {
            Rc::make_mut(b.view_assigned_deps.get_or_insert_with(Default::default))
                .insert(v.to_string(), deps.clone());
            if !b.witness {
                self.view_flat_flow
                    .borrow_mut()
                    .entry(v.to_string())
                    .or_default()
                    .extend(deps.iter().cloned());
            }
        } else if let Some(m) = b.view_assigned_deps.as_mut() {
            Rc::make_mut(m).remove(v);
        }
    }

    /// `v = rhs` (in Init) or `v' = rhs` (in Next/ENABLED), tracking how TLC holds the assigned
    /// set in `br.assigned_sets` so a later membership in the same walk preserves its unbuilt
    /// unions and operand order
    pub(super) fn assign_eq(
        &self,
        br: Cx,
        v: &str,
        env: &Env<'a>,
        rhs: &'a Ast,
        cont: &Rc<Cont<'a>>,
    ) -> R<Walk<'a>> {
        let ShapeInfo {
            shape,
            deps,
            runtime_class_filter,
        } = self.set_shape_info(&br, env, rhs);
        // TLC lists a stored filter only where fingerprinting the state normalizes it, so one
        // the VIEW may leave unfingerprinted is staged as it is, for `stored_value` to keep
        // lazy, not walked into a list
        let shape = if matches!(self.set_form(env, rhs), Some(Ast::SetFilter(..)))
            && self.view_norm(v) != ViewNorm::Always
        {
            SetShape::Opaque
        } else {
            shape
        };
        match shape {
            SetShape::BuiltFlat => self.assign_eq_built(br, v, env, rhs, &deps, cont),
            SetShape::LazyFlat
            | SetShape::Normalized
            | SetShape::NotSet
            | SetShape::OpaqueBranch
            | SetShape::Opaque => {
                let mut b = br;
                let ty = self.var_ty(v);
                let mark = (b.checks.len(), b.err_at.len());
                let rt_before = self.rt.mark();
                let staged =
                    crate::stage::assigning(ty.as_ref(), || self.ev_branch(&mut b, env, rhs))?;
                // staging evaluates a filter eagerly, as TLC does only where its base is
                // Reducible: one whose base's class only the run decides agrees with TLC's
                // lazy SetPredValue only where nothing it ran raised an error or an effect
                if runtime_class_filter
                    && (staged.is_none()
                        || b.checks.len() != mark.0
                        || b.err_at.len() != mark.1
                        || self.rt.mark() != rt_before)
                {
                    return Err(
                        "assigning a set holding a filter over a set whose TLC representation is known only at run time, where evaluating it raises errors or runs TLC runtime operators: TLC tests a filter over a built set as it builds it and one over any other set only when the set is enumerated"
                            .into(),
                    );
                }
                let Some(val) = staged else {
                    return Ok(vec![b].into());
                };
                let val = self.store_assigned(&mut b, v, env, rhs, val)?;
                let aset = match shape {
                    SetShape::LazyFlat => AssignedSet::LazyFlat,
                    SetShape::Normalized => AssignedSet::Normalized,
                    _ => AssignedSet::Opaque,
                };
                self.record_view_flow(&mut b, v, &aset, &deps);
                b.assigned_sets.insert(v.to_string(), aset);
                b.assigns.insert(v.to_string(), val);
                self.run_cont(b, cont)
            }
            SetShape::BuiltWalk
            | SetShape::LazyWalk
            | SetShape::BranchWalk
            | SetShape::NormalizedWalk
            | SetShape::UndecidedWalk => self.assign_eq_walk(br, v, env, rhs, cont),
        }
    }

    /// `assign_eq` arm for a `BuiltFlat` set, outlined to keep `assign_eq`'s frame small on deep
    /// action recursion
    #[inline(never)]
    fn assign_eq_built(
        &self,
        br: Cx,
        v: &str,
        env: &Env<'a>,
        rhs: &'a Ast,
        deps: &BTreeSet<String>,
        cont: &Rc<Cont<'a>>,
    ) -> R<Walk<'a>> {
        let ty = self.var_ty(v);
        let (mut b, held) = crate::stage::assigning(ty.as_ref(), || self.held_built(br, env, rhs))?;
        let Some(h) = held else {
            return Ok(vec![b].into());
        };
        let (val, aset) = match h {
            Held::Built(val, sb) => (val, AssignedSet::Built(sb)),
            other => {
                other.touch_all();
                let mark = (b.checks.len(), b.err_at.len());
                match crate::stage::assigning(ty.as_ref(), || self.held_value(&mut b, &other)) {
                    Ok(val) => (
                        val,
                        AssignedSet::Built(SharedBuilt::new(BuiltOrder::Unknown)),
                    ),
                    Err(m) => {
                        self.fail_branch(&mut b, mark, m)?;
                        return Ok(vec![b].into());
                    }
                }
            }
        };
        let val = self.store_assigned(&mut b, v, env, rhs, val)?;
        self.record_view_flow(&mut b, v, &aset, deps);
        b.assigned_sets.insert(v.to_string(), aset);
        b.assigns.insert(v.to_string(), val);
        self.run_cont(b, cont)
    }

    /// The value `val` that `v = rhs` stages, as the state variable stores it, with what the
    /// branch keeps unchanged and which cached function bindings it stores noted on `b`
    fn store_assigned(&self, b: &mut Cx, v: &str, env: &Env<'a>, rhs: &'a Ast, val: V) -> R<V> {
        if !b.init && self.is_unmodified_var_read(b, env, rhs, v) {
            b.keeps.insert(v.to_string());
        }
        let rhs_orig = std::mem::take(&mut b.fn_origins);
        self.record_stored(b, v, &rhs_orig.flatten())?;
        Ok(self.stored_value(v, env, rhs, val))
    }

    /// `assign_eq` arm for a set whose TLC form needs walking, outlined to keep `assign_eq`'s
    /// frame small on deep action recursion
    #[inline(never)]
    fn assign_eq_walk(
        &self,
        br: Cx,
        v: &str,
        env: &Env<'a>,
        rhs: &'a Ast,
        cont: &Rc<Cont<'a>>,
    ) -> R<Walk<'a>> {
        let ty = self.var_ty(v);
        let mut out = Vec::new();
        let mut walk_deps = BTreeSet::new();
        let walked =
            crate::stage::assigning(ty.as_ref(), || self.held(br, env, rhs, &mut walk_deps))?;
        let n = walked.len();
        for (i, (mut b, held)) in walked.into_iter().enumerate() {
            let Some(h) = held else {
                out.push(b);
                continue;
            };
            let mark = (b.checks.len(), b.err_at.len());
            let rt_before = self.rt.mark();
            let val = crate::stage::assigning(ty.as_ref(), || self.held_value(&mut b, &h));
            if h.has_filter()
                && (val.is_err()
                    || b.checks.len() != mark.0
                    || b.err_at.len() != mark.1
                    || self.rt.mark() != rt_before)
            {
                return Err(
                    "assigning a lazy filter whose predicate raises errors or runs TLC runtime operators to a state variable is not supported"
                        .into(),
                );
            }
            let val = match val {
                Ok(val) => val,
                Err(m) => {
                    self.fail_branch(&mut b, mark, m)?;
                    out.push(b);
                    continue;
                }
            };
            let val = self.store_assigned(&mut b, v, env, rhs, val)?;
            let aset = match &h {
                Held::Built(_, sb) => AssignedSet::Built(sb.clone()),
                Held::Lazy(_) => AssignedSet::LazyFlat,
                Held::Normalized(_) => AssignedSet::Normalized,
                // `a' = s'` or `a' = {} \cup s'`: the one object both name
                Held::Shared(set) => AssignedSet::Held(set.clone()),
                _ => match h.to_assigned() {
                    Some(ah) => AssignedSet::Held(Rc::new(SharedSet::new(ah))),
                    None => {
                        h.touch_all();
                        AssignedSet::Opaque
                    }
                },
            };
            self.record_view_flow(&mut b, v, &aset, &walk_deps);
            b.assigned_sets.insert(v.to_string(), aset);
            b.assigns.insert(v.to_string(), val);
            let w = self.run_cont(b, cont)?;
            if i + 1 == n {
                return Ok(Walk::after(out, w));
            }
            out.extend(self.force(w)?);
        }
        Ok(out.into())
    }

    /// `v' \in rhs`, one branch per member TLC's enumerator yields, in its order, running `cont`
    /// after each member before pulling the next from any lazy filter
    pub(super) fn assign_member(
        &self,
        e: &'a Ast,
        br: Cx,
        v: &str,
        env: &Env<'a>,
        rhs: &'a Ast,
        cont: &Rc<Cont<'a>>,
    ) -> R<Walk<'a>> {
        let mut elem_deps = BTreeSet::new();
        let elem = ElemForm {
            form: self.elem_assigned_set(&br, env, rhs, 0, &mut elem_deps),
            deps: elem_deps,
        };
        let mut out = Vec::new();
        let mut enum_deps = BTreeSet::new();
        let walked = self.held(br, env, rhs, &mut enum_deps)?;
        if !enum_deps.is_empty() {
            self.view_flat_deps.borrow_mut().extend(enum_deps);
        }
        let n = walked.len();
        for (i, (b, held)) in walked.into_iter().enumerate() {
            let Some(h) = held else {
                out.push(b);
                continue;
            };
            let w = self.assign_held(e, b, (v, env, rhs), h, &elem, cont)?;
            if i + 1 == n {
                return Ok(Walk::after(out, w));
            }
            out.extend(self.force(w)?);
            self.within_cap(&out)?;
        }
        Ok(out.into())
    }

    /// Enumerates `h` into `v` (assigned from `rhs` in `env`), running `cont` depth-first for
    /// each yielded member
    fn assign_held(
        &self,
        e: &'a Ast,
        mut b0: Cx,
        (v, env, rhs): (&str, &Env<'a>, &'a Ast),
        h: Held<'a>,
        elem: &ElemForm,
        cont: &Rc<Cont<'a>>,
    ) -> R<Walk<'a>> {
        // the set is moved rather than copied, as an Init may range over millions of members
        match h {
            Held::Built(s, sb) => {
                sb.touch();
                self.assign_value(e, b0, (v, env, rhs), s, elem, cont)
            }
            Held::Lazy(s) | Held::Normalized(s) => {
                self.assign_value(e, b0, (v, env, rhs), s, elem, cont)
            }
            h => {
                // TLC runs the conjuncts after `v' \in S` before it tests a lazy filter's next
                // candidate, which a walk that does not carry them cannot order
                if h.has_filter() && self.cont.get() {
                    return Err(
                        "a lazy set filter enumerated in an action whose later conjuncts the walk does not carry (such as the body of \\E over a runtime domain): TLC tests each candidate only after the conjuncts after it ran for the one before"
                            .into(),
                    );
                }
                let opened = h.open_enumerator()?;
                // which member holds a cached function is not known
                let cond = std::mem::take(&mut b0.fn_origins).flatten_conditional();
                self.record_fn_norm(&mut b0, &cond)?;
                self.record_stored(&mut b0, v, &cond)?;
                let mut produced = Vec::new();
                let mut any_member = false;
                let res = self.walk_held(b0.clone(), &opened, &mut |mut b, m| {
                    any_member = true;
                    b.label.push(format!("{v}'={m}"));
                    self.record_view_flow(&mut b, v, &elem.form, &elem.deps);
                    b.assigned_sets.insert(v.to_string(), elem.form.clone());
                    let m = self.stored_member(v, env, rhs, V::C(m));
                    b.assigns.insert(v.to_string(), m);
                    // the next candidate is tested only after this member's conjuncts ran
                    self.force(self.run_cont(b, cont)?)
                })?;
                produced.extend(res);
                // as for an \E, an empty set keeps any errors or effects raised computing it
                if !any_member && produced.is_empty() {
                    let dead: Vec<Cx> = self
                        .guard(b0, V::C(Value::Bool(false)))?
                        .into_iter()
                        .collect();
                    return self.run_cont_all(dead, cont);
                }
                Ok(produced.into())
            }
        }
    }

    /// `v' \in s` for a staged set `s` TLC meets each member of once, in TLC's value order
    fn assign_value(
        &self,
        e: &'a Ast,
        mut b0: Cx,
        (v, env, rhs): (&str, &Env<'a>, &'a Ast),
        s: V,
        elem: &ElemForm,
        cont: &Rc<Cont<'a>>,
    ) -> R<Walk<'a>> {
        let s_orig = std::mem::take(&mut b0.fn_origins);
        if let V::H(h) = &s {
            // which interned member holds a cached function is not known
            let cond = s_orig.flatten_conditional();
            self.record_fn_norm(&mut b0, &cond)?;
            self.record_stored(&mut b0, v, &cond)?;
            let witness = b0.witness;
            let outer = b0.family.len();
            let mut brs = self.assign_h_member(e, b0, v, h)?;
            let new: Vec<usize> = brs
                .iter()
                .flat_map(|b| b.family[outer..].iter().map(|l| l.id))
                .collect();
            for b in &mut brs {
                self.record_view_flow(b, v, &elem.form, &elem.deps);
                if !matches!(elem.form, AssignedSet::Opaque) || b.assigned_sets.contains_key(v) {
                    b.assigned_sets.insert(v.to_string(), elem.form.clone());
                }
            }
            if witness || new.is_empty() || !has_conj(cont) {
                return self.run_cont_all(brs, cont);
            }
            let out = self.force(self.run_cont_all(brs, cont)?)?;
            let split = new.iter().any(|&id| {
                out.iter()
                    .filter(|b| b.family.iter().any(|l| l.id == id))
                    .count()
                    > 1
            });
            if split || out.iter().any(|b| b.collapsed || b.failed.is_some()) {
                return Err(format!(
                    "{v}' \\in S over a set of interned values cannot be kept as a loop here without reordering successors"
                ).into());
            }
            return Ok(out.into());
        }
        let mark = (b0.checks.len(), b0.err_at.len());
        if let Some(mut out) = self.pick_sparse(&mut b0, v, env, rhs, &s, &s_orig)? {
            for b in &mut out {
                self.record_view_flow(b, v, &elem.form, &elem.deps);
                if !matches!(elem.form, AssignedSet::Opaque) || b.assigned_sets.contains_key(v) {
                    b.assigned_sets.insert(v.to_string(), elem.form.clone());
                }
            }
            return self.run_cont_all(out, cont);
        }
        // TLC walks a lazy set an `x' \in` ranges over with no `ValueVec`, so one past
        // -maxSetSize is walked as it would be listed
        let unlisted = |v: &V| match v {
            V::C(Value::Lazy(sym)) if let Lazy::Held(_, inner) = &**sym => Some(inner.clone()),
            _ => None,
        };
        let s = match s {
            ref v if let Some(inner) = unlisted(v) => V::C(inner),
            // a lazy filter walks the members it keeps, held past the bound unlisted
            V::X(ref sx)
                if let SetX::Filter(_, kept) = &**sx
                    && let Some(inner) = unlisted(kept) =>
            {
                V::C(inner)
            }
            s => s,
        };
        // an Init's last conjunct over a filter TLC keeps lazy over a constant base ranges
        // over the members it keeps in value order, as listing them does: they are taken as
        // the listed set below takes its own rather than copied and sorted again
        let s = match s {
            V::X(sx)
                if b0.init
                    && !self.cont.get()
                    && !has_conj(cont)
                    && let SetX::Filter(_, kept) = &*sx
                    && matches!(&**kept, V::C(Value::Set(xs)) if xs.len() > 1) =>
            {
                let SetX::Filter(_, kept) = *sx else {
                    unreachable!()
                };
                *kept
            }
            s => s,
        };
        // a listed set's members are taken as they are, not copied, unless TLC lists them in
        // another order (compact huge-Init representation)
        let s = match s {
            V::C(Value::Set(xs))
                if b0.init && !self.cont.get() && !has_conj(cont) && xs.len() > 1 =>
            {
                let xs = if self.in_tlc_order(xs.iter()) {
                    xs.to_vec()
                } else {
                    let keys: Vec<&Value> = xs.iter().collect();
                    let order = self.order.members(&keys).ok_or_else(|| {
                        "ranging over a set holding strings or model values in an order that depends on when TLC interned them, which is not known".to_string()
                    })?;
                    order.into_iter().map(|i| xs[i].clone()).collect()
                };
                if !matches!(elem.form, AssignedSet::Opaque) || b0.assigned_sets.contains_key(v) {
                    b0.assigned_sets.insert(v.to_string(), elem.form.clone());
                }
                self.record_members_stored(&mut b0, v, env, rhs, &s_orig, &xs)?;
                return self.run_cont(self.init_members(b0, v.to_string(), env, rhs, xs), cont);
            }
            s => s,
        };
        let dom = match self.domain_of(&mut b0, &s) {
            Ok(d) => d,
            Err(m) => {
                self.fail_branch(&mut b0, mark, m)?;
                return Ok(vec![b0].into());
            }
        };
        let dom = self.tlc_sorted(dom)?;
        if dom.is_empty() {
            let dead: Vec<Cx> = self
                .guard(b0, V::C(Value::Bool(false)))?
                .into_iter()
                .collect();
            return self.run_cont_all(dead, cont);
        }
        let empty = self.empty_member_repr(&s);
        // an empty function with a form of its own is assigned as that form, which a listed
        // member cannot carry
        if empty.is_none()
            && b0.init
            && !self.cont.get()
            && !has_conj(cont)
            && dom.len() > 1
            && dom
                .iter()
                .all(|(_, g)| matches!(g, V::C(Value::Bool(true))))
        {
            let members: Vec<Value> = dom.into_iter().map(|(x, _)| x).collect();
            if !matches!(elem.form, AssignedSet::Opaque) || b0.assigned_sets.contains_key(v) {
                b0.assigned_sets.insert(v.to_string(), elem.form.clone());
            }
            self.record_members_stored(&mut b0, v, env, rhs, &s_orig, &members)?;
            return self.run_cont(
                self.init_members(b0, v.to_string(), env, rhs, members),
                cont,
            );
        }
        // an eager membership walk holds a context per candidate before later
        // actions can be staged. Account for that storage before copying members
        let branch_bytes = (dom.len() as u64).saturating_mul(size_of::<Cx>() as u64);
        self.branch_memory.admit_value_growth(branch_bytes, || {
            format!("staging {} branches for {v}", dom.len())
        })?;
        let members: Vec<Option<Value>> = dom.iter().map(|(x, _)| Some(x.clone())).collect();
        let held = self.member_fn_origins(&b0, env, rhs, &s_orig, &members);
        // TLC sorts the set as it ranges over it, before any member's state exists
        self.record_fn_norm(&mut b0, &held.sorted)?;
        self.record_fn_norm(&mut b0, &held.maybe)?;
        let mut out = warpspec_value::BudgetedVec::new();
        let staging = || format!("staging assignments to {v}");
        let n = dom.len();
        for (i, ((x, g), origins)) in dom.into_iter().zip(held.per).enumerate() {
            let Some(mut b) = self.guard(b0.clone(), g)? else {
                continue;
            };
            if b.dead {
                out.push(b, Some(&self.branch_memory), staging)?;
                continue;
            }
            self.record_stored(&mut b, v, &origins.flatten())?;
            b.label.push(format!("{v}'={x}"));
            self.record_view_flow(&mut b, v, &elem.form, &elem.deps);
            if !matches!(elem.form, AssignedSet::Opaque) || b.assigned_sets.contains_key(v) {
                b.assigned_sets.insert(v.to_string(), elem.form.clone());
            }
            let val = match &empty {
                Some(r) if matches!(&x, Value::Seq(xs, _) if xs.is_empty()) => {
                    crate::stage::empty_fcn(r.clone())
                }
                _ => self.stored_member(v, env, rhs, V::C(x)),
            };
            b.assigns.insert(v.to_string(), val);
            let w = self.run_cont(b, cont)?;
            if i + 1 == n {
                if out.is_empty() {
                    return Ok(w);
                }
                out.append(w.done, &self.branch_memory, staging)?;
                return Ok(Walk {
                    done: out.into_inner(),
                    tail: w.tail,
                });
            }
            out.append(self.force(w)?, &self.branch_memory, staging)?;
            self.within_cap(&out)?;
        }
        Ok(out.into_inner().into())
    }

    /// Streams each member of `h` lazily in TLC's exact enumeration order, invoking `on_member`
    /// for each member as soon as it is accepted so continuations and register writes
    /// interleave with subsequent lazy filter predicates
    fn walk_held(
        &self,
        mut b0: Cx,
        h: &Held<'a>,
        on_member: &mut dyn FnMut(Cx, Value) -> R<Vec<Cx>>,
    ) -> R<Vec<Cx>> {
        match h {
            Held::Built(v, sb) => {
                sb.touch();
                let mark = (b0.checks.len(), b0.err_at.len());
                let dom = match self.domain_of(&mut b0, v) {
                    Ok(d) => self.tlc_sorted(d)?,
                    Err(m) => {
                        self.fail_branch(&mut b0, mark, m)?;
                        return Ok(vec![b0]);
                    }
                };
                let mut out = Vec::new();
                for (m, g) in dom {
                    let Some(b) = self.guard(b0.clone(), g)? else {
                        continue;
                    };
                    if b.dead {
                        out.push(b);
                        continue;
                    }
                    out.extend(on_member(b, m)?);
                }
                Ok(out)
            }
            Held::Normalized(v) => {
                let mark = (b0.checks.len(), b0.err_at.len());
                let dom = match self.domain_of(&mut b0, v) {
                    Ok(d) => self.tlc_sorted(d)?,
                    Err(m) => {
                        self.fail_branch(&mut b0, mark, m)?;
                        return Ok(vec![b0]);
                    }
                };
                let mut out = Vec::new();
                for (m, g) in dom {
                    let Some(b) = self.guard(b0.clone(), g)? else {
                        continue;
                    };
                    if b.dead {
                        out.push(b);
                        continue;
                    }
                    out.extend(on_member(b, m)?);
                }
                Ok(out)
            }
            Held::Lazy(v) => {
                let mark = (b0.checks.len(), b0.err_at.len());
                let dom = match self.domain_of(&mut b0, v) {
                    Ok(d) => self.tlc_sorted(d)?,
                    Err(m) => {
                        self.fail_branch(&mut b0, mark, m)?;
                        return Ok(vec![b0]);
                    }
                };
                let mut out = Vec::new();
                for (m, g) in dom {
                    let Some(b) = self.guard(b0.clone(), g)? else {
                        continue;
                    };
                    if b.dead {
                        out.push(b);
                        continue;
                    }
                    out.extend(on_member(b, m)?);
                }
                Ok(out)
            }
            Held::Undecided(_) => Err(UNDECIDED_ENUMERATION.into()),
            Held::Cup(a, b) => {
                let mut out = self.walk_held(b0.clone(), a, on_member)?;
                out.extend(self.walk_held(b0, b, on_member)?);
                Ok(out)
            }
            Held::Filter {
                base,
                env,
                bound,
                pred,
            } => self.walk_held(b0, base, &mut |mut b, m| {
                let mark = (b.checks.len(), b.err_at.len());
                let env2 = match self.bound_to(env, bound, &m) {
                    Ok(e) => e,
                    Err(err) => {
                        self.fail_branch(&mut b, mark, err)?;
                        return Ok(vec![b]);
                    }
                };
                let outer = std::mem::replace(&mut b.used_prime, false);
                let Some(p) = self.ev_branch(&mut b, &env2, pred)? else {
                    b.used_prime |= outer;
                    return Ok(vec![b]);
                };
                if !matches!(p, V::C(Value::Bool(_)) | V::B(_)) {
                    let err = crate::univ::eval_error(format!(
                        "Evaluating predicate of set filter yielded non-Boolean value: {p:?}"
                    ));
                    self.fail_branch(&mut b, mark, err)?;
                    b.used_prime |= outer;
                    return Ok(vec![b]);
                }
                let Some(mut b) = self.guard(b, p)? else {
                    return Ok(Vec::new());
                };
                b.used_prime |= outer;
                if b.dead {
                    return Ok(vec![b]);
                }
                on_member(b, m)
            }),
            // TLC's SetCapValue$Enumerator chooses the enumerated side by the outer operand's
            // `Enumerable` class (`if (set1 instanceof Enumerable) ... else if (set2 instanceof
            // Enumerable) ...`), never switching to `b_set` to avoid an inner error on `a`
            Held::Cap(a, b_set) => {
                let (listed, tested) = match cap_enumerated_side(
                    a.tlc_enumerable_class(),
                    b_set.tlc_enumerable_class(),
                )? {
                    CapSide::Left => (a, b_set),
                    CapSide::Right => (b_set, a),
                };
                self.walk_held(b0, listed, &mut |mut b, m| {
                    let mark = (b.checks.len(), b.err_at.len());
                    let outer = std::mem::replace(&mut b.used_prime, false);
                    let hit = match self.held_member(&mut b, &m, &V::C(Value::Bool(true)), tested) {
                        Ok(v) => v,
                        Err(err) => {
                            self.fail_branch(&mut b, mark, err)?;
                            b.used_prime |= outer;
                            return Ok(vec![b]);
                        }
                    };
                    let Some(mut b) = self.guard(b, hit)? else {
                        return Ok(Vec::new());
                    };
                    b.used_prime |= outer;
                    if b.dead {
                        return Ok(vec![b]);
                    }
                    on_member(b, m)
                })
            }
            Held::Diff(a, b_set) => self.walk_held(b0, a, &mut |mut b, m| {
                let mark = (b.checks.len(), b.err_at.len());
                let outer = std::mem::replace(&mut b.used_prime, false);
                let miss = match self
                    .held_member(&mut b, &m, &V::C(Value::Bool(true)), b_set)
                    .and_then(|hit| self.not(&mut b, hit))
                {
                    Ok(v) => v,
                    Err(err) => {
                        self.fail_branch(&mut b, mark, err)?;
                        b.used_prime |= outer;
                        return Ok(vec![b]);
                    }
                };
                let Some(mut b) = self.guard(b, miss)? else {
                    return Ok(Vec::new());
                };
                b.used_prime |= outer;
                if b.dead {
                    return Ok(vec![b]);
                }
                on_member(b, m)
            }),
            Held::Product(ps) => {
                let mut acc = Vec::with_capacity(ps.len());
                self.walk_product(b0, ps, &mut acc, on_member)
            }
            Held::Shared(set) => {
                if set.touched() {
                    return Err(
                        "enumerating a set a state variable holds after another use of it, here or through an alias or an earlier disjunct: TLC's object for it may be normalized by then (a successor fingerprinted, a count or comparison), dropping the repeats of its unbuilt unions"
                            .into(),
                    );
                }
                set.touch();
                self.walk_held(b0, &Held::from_assigned(&set.tree), on_member)
            }
        }
    }

    /// Walks Cartesian product factors `ps` in TLC's odometer order (last factor varies fastest)
    fn walk_product(
        &self,
        b0: Cx,
        ps: &[Held<'a>],
        acc: &mut Vec<Value>,
        on_member: &mut dyn FnMut(Cx, Value) -> R<Vec<Cx>>,
    ) -> R<Vec<Cx>> {
        let Some((first, rest)) = ps.split_first() else {
            return on_member(b0, Value::tuple_entries(acc.clone()));
        };
        self.walk_held(b0, first, &mut |b, m| {
            acc.push(m);
            let r = self.walk_product(b, rest, acc, on_member);
            acc.pop();
            r
        })
    }

    /// Tests `m \in h` lazily under reachability condition `reach`, matching TLC's short-circuit
    /// `member()` methods (`SetCupValue`, `SetCapValue`, `SetDiffValue`, `SetPredValue`,
    /// `SetOfTuplesValue`) so a lazy filter predicate runs only when `m` is in its base set
    fn held_member(&self, cx: &mut Cx, m: &Value, reach: &V, h: &Held<'a>) -> R<V> {
        if matches!(reach, V::C(Value::Bool(false))) {
            return Ok(V::C(Value::Bool(false)));
        }
        match h {
            Held::Built(v, _) | Held::Lazy(v) | Held::Normalized(v) | Held::Undecided(v) => {
                self.mem_under(cx, reach, m, v)
            }
            // membership reads no enumeration, so a normalized object answers the same
            Held::Shared(set) => self.held_member(cx, m, reach, &Held::from_assigned(&set.tree)),
            Held::Cup(a, b) => {
                let in_a = self.held_member(cx, m, reach, a)?;
                if matches!(in_a, V::C(Value::Bool(true))) {
                    return Ok(V::C(Value::Bool(true)));
                }
                let not_a = self.not(cx, in_a.clone())?;
                let reach_b = self.and(cx, reach.clone(), not_a)?;
                let in_b = self.held_member(cx, m, &reach_b, b)?;
                self.or(cx, in_a, in_b)
            }
            Held::Cap(a, b) => {
                let in_a = self.held_member(cx, m, reach, a)?;
                if matches!(in_a, V::C(Value::Bool(false))) {
                    return Ok(V::C(Value::Bool(false)));
                }
                let reach_b = self.and(cx, reach.clone(), in_a.clone())?;
                let in_b = self.held_member(cx, m, &reach_b, b)?;
                self.and(cx, in_a, in_b)
            }
            Held::Diff(a, b) => {
                let in_a = self.held_member(cx, m, reach, a)?;
                if matches!(in_a, V::C(Value::Bool(false))) {
                    return Ok(V::C(Value::Bool(false)));
                }
                let reach_b = self.and(cx, reach.clone(), in_a.clone())?;
                let in_b = self.held_member(cx, m, &reach_b, b)?;
                let not_b = self.not(cx, in_b)?;
                self.and(cx, in_a, not_b)
            }
            Held::Filter {
                base,
                env,
                bound,
                pred,
            } => cx.in_pred_scope(PredRaise::Member, |cx| {
                // `SetPredValue.member` raises an `EvalException` its base or predicate meets
                // as its own core error
                let in_base = self
                    .held_member(cx, m, reach, base)
                    .map_err(crate::stage::as_core_error)?;
                if matches!(in_base, V::C(Value::Bool(false))) {
                    return Ok(V::C(Value::Bool(false)));
                }
                let reach_p = self.and(cx, reach.clone(), in_base.clone())?;
                let env2 = match self.bound_to(env, bound, m) {
                    Ok(e) => e,
                    Err(err) => return self.raise_under(cx, &reach_p, err),
                };
                let Some(p) = self.filter_pred_ev(cx, &env2, &reach_p, pred, PredRaise::Member)?
                else {
                    return Ok(V::C(Value::Bool(false)));
                };
                self.and(cx, in_base, p)
            }),
            Held::Product(ps) => {
                // TLC's SetOfTuplesValue.member: a non-tuple is outside or TLC's error
                let Value::Seq(xs, _) = m else {
                    return match m.outside_product() {
                        Ok(hit) => Ok(V::C(Value::Bool(hit))),
                        Err(err) => self.raise_under(cx, reach, err),
                    };
                };
                if xs.len() != ps.len() {
                    return Ok(V::C(Value::Bool(false)));
                }
                let mut acc = V::C(Value::Bool(true));
                for (x, p) in xs.iter().zip(ps) {
                    let cur_reach = self.and(cx, reach.clone(), acc.clone())?;
                    let hit = self.held_member(cx, x, &cur_reach, p)?;
                    acc = self.and(cx, acc, hit)?;
                    if matches!(acc, V::C(Value::Bool(false))) {
                        return Ok(V::C(Value::Bool(false)));
                    }
                }
                Ok(acc)
            }
        }
    }

    /// TLC's evaluation error `err`, raised where reachability condition `reach` holds, as a
    /// membership test that stopped there; any other error stays fatal
    fn raise_under(&self, cx: &mut Cx, reach: &V, err: crate::univ::Fault) -> R<V> {
        if !err.is_tlc_error() {
            return Err(err);
        }
        match reach {
            V::C(Value::Bool(false)) => Ok(V::C(Value::Bool(false))),
            V::B(c) => {
                let ok = self.not(cx, V::B(c.clone()))?;
                let V::B(ok_c) = ok else { unreachable!() };
                self.check(cx, ok_c, Kind::Error(Raise::Core));
                Ok(V::C(Value::Bool(false)))
            }
            _ => Err(err),
        }
    }

    /// Tests `m \in v` under reachability condition `reach`
    fn mem_under(&self, cx: &mut Cx, reach: &V, m: &Value, v: &V) -> R<V> {
        match reach {
            V::C(Value::Bool(false)) => Ok(V::C(Value::Bool(false))),
            V::B(c) => Self::under(cx, c, true, |cx| self.mem(cx, &V::C(m.clone()), v)),
            _ => self.mem(cx, &V::C(m.clone()), v),
        }
    }

    /// The set `s` evaluated once in branch `br`, held as TLC holds it: one branch for each
    /// arm an IF or CASE whose condition only the run decides may take
    fn held(
        &self,
        br: Cx,
        env: &Env<'a>,
        s: &'a Ast,
        view_deps: &mut BTreeSet<String>,
    ) -> R<Vec<Walked<'a>>> {
        let (shape, deps) = self.set_shape_with_deps(&br, env, s);
        if !shape.needs_walk() {
            view_deps.extend(deps);
            return self.held_whole(br, env, s, shape).map(|w| vec![w]);
        }
        match s {
            Ast::Bin(op @ ("\\cup" | "\\cap"), a, b) => {
                let mut out = Vec::new();
                for (cx, x) in self.held(br, env, a, view_deps)? {
                    let Some(x) = x else {
                        out.push((cx, None));
                        continue;
                    };
                    for (mut cx, y) in self.held(cx, env, b, view_deps)? {
                        let Some(y) = y else {
                            out.push((cx, None));
                            continue;
                        };
                        let mark = (cx.checks.len(), cx.err_at.len());
                        let r = if *op == "\\cup" {
                            self.held_cup(&mut cx, x.clone(), y)
                        } else {
                            self.held_cap(&mut cx, x.clone(), y)
                        };
                        out.push(self.settle(cx, mark, r)?);
                    }
                }
                Ok(out)
            }
            Ast::Bin("\\", a, b) => {
                let mut out = Vec::new();
                for (cx, x) in self.held(br, env, a, view_deps)? {
                    let Some(x) = x else {
                        out.push((cx, None));
                        continue;
                    };
                    for (mut cx, y) in self.held(cx, env, b, view_deps)? {
                        let Some(y) = y else {
                            out.push((cx, None));
                            continue;
                        };
                        let mark = (cx.checks.len(), cx.err_at.len());
                        let r = self.held_diff(&mut cx, x.clone(), y);
                        out.push(self.settle(cx, mark, r)?);
                    }
                }
                Ok(out)
            }
            Ast::SetFilter(bound, pred) => {
                // a large constant SUBSET filter whose predicate is pure still uses subset_filter
                if matches!(bound.set, Ast::Prefix("SUBSET", _)) {
                    let mut probe = br.clone();
                    let (res, used_rt) = self.pure_probe(|g| {
                        let mark = (probe.checks.len(), probe.err_at.len());
                        let v = g.subset_filter(&mut probe, env, bound, pred);
                        (v, probe.checks.len() == mark.0 && probe.err_at.len() == mark.1)
                    });
                    if !used_rt && let (Ok(Some(_)), true) = res {
                        let mut b = br;
                        let v = self.subset_filter(&mut b, env, bound, pred)?.unwrap();
                        return Ok(vec![(b, Some(Held::Lazy(v)))]);
                    }
                }
                let mut out = Vec::new();
                for (mut cx, x) in self.held(br, env, &bound.set, view_deps)? {
                    let Some(x) = x else {
                        out.push((cx, None));
                        continue;
                    };
                    let mark = (cx.checks.len(), cx.err_at.len());
                    let r = self.held_filter(&mut cx, env, s, bound, pred, x);
                    out.push(self.settle(cx, mark, r)?);
                }
                Ok(out)
            }
            Ast::Product(ps) => self.held_product(br, env, ps, view_deps),
            Ast::If(c, a, b) => self.held_if(br, env, c, a, b, view_deps),
            Ast::Case(arms, other) => self.held_case(br, env, arms, other, view_deps),
            Ast::Let(defs, body) => self.held(br, &self.bind_let(env, defs), body, view_deps),
            Ast::Intrinsic(..) => {
                let (result, _) = self.pure_probe(|g| g.ev(&mut br.clone(), env, s));
                if let Err(e) = result
                    && !e.is_tlc_error()
                    && !matches!(e, crate::univ::Fault::EffectRequired)
                {
                    return Err(e);
                }
                Err("cannot prove the enumeration order of the standard operator result".into())
            }
            Ast::Apply(n, args) => {
                let Some((body, e2)) = self.called(env, n, args) else {
                    // preserve specific generation errors (such as Java overrides) before
                    // falling back to the generic set-form refusal
                    let (ev_res, _) = self.pure_probe(|g| {
                        let mut probe = br.clone();
                        g.ev(&mut probe, env, s)
                    });
                    if let Err(m) = ev_res
                        && !m.is_tlc_error()
                        && !matches!(m, crate::univ::Fault::EffectRequired)
                    {
                        return Err(m);
                    }
                    return Err(format!(
                        "{n}: cannot determine TLC's enumeration order and duplicate multiplicity through this operator call"
                    ).into());
                };
                self.nested(n, || {
                    self.rt.enter(n);
                    let r = self.held_scoped(br, &e2, body, view_deps);
                    self.rt.leave();
                    r
                })
            }
            Ast::Prime(inner) => match inner.as_ref() {
                Ast::Ident(v) if self.is_var(v) && lookup(env, v).is_none() => {
                    self.held_assigned_var(br, v, view_deps)
                }
                _ => {
                    let mut b = br;
                    let was = b.primed;
                    b.primed = true;
                    let mut out = self.held(b, env, inner, view_deps)?;
                    for (cx, _) in &mut out {
                        cx.primed = was;
                    }
                    Ok(out)
                }
            },
            Ast::Ident(n) => {
                // a variable assigned earlier in this Init/Next/ENABLED walk carries its Held
                if lookup(env, n).is_none() && self.is_var(n) && (br.init || br.primed) {
                    return self.held_assigned_var(br, n, view_deps);
                }
                if lookup(env, n).is_none() && self.is_var(n) {
                    return Err(format!(
                        "enumerating state variable {n} where TLC's normalization cannot be guaranteed (under VIEW or \\cdot)"
                    ).into());
                }
                // TLC evaluates a definition, LET or argument once and shares the value between
                // its uses, so one that compares, counts or fingerprints it builds the union for
                // the others (SetCupValue.convertAndCache); a definition no use may build is
                // enumerated as it is written, each time
                if lookup(env, n).is_none()
                    && let Some(def) = self.spec_def(n)
                    && self.shared_sets.only_enumerated(&def.name)
                {
                    return self.nested(n, || {
                        self.rt.enter(n);
                        let r = self.held_scoped(br, &None, &def.body, view_deps);
                        self.rt.leave();
                        r
                    });
                }
                Err(format!(
                    "a set TLC may hold unbuilt or lazy, named by {n}, whose uses share it: TLC enumerates an unbuilt union with repeats until a use compares or counts it, and sorted, each member once, after"
                ).into())
            }
            // a member of a tuple or record literal TLC builds before it selects one, each
            // other member evaluated for its errors alone
            Ast::App(f, args) if let Some((at, elems)) = crate::stage::picked(f, args) => {
                let mut b = br;
                for x in &elems[..at] {
                    self.ev_unforced(&mut b, env, x)?;
                }
                let mut out = self.held(b, env, elems[at], view_deps)?;
                for (cx, _) in &mut out {
                    for x in &elems[at + 1..] {
                        self.ev_unforced(cx, env, x)?;
                    }
                }
                Ok(out)
            }
            _ => Err(
                "cannot prove TLC's enumeration order and duplicate multiplicity for this set expression"
                    .into(),
            ),
        }
    }

    /// Reads a variable assigned earlier in this same `Init`, `Next`, or `ENABLED` walk: a
    /// structured set as the object TLC shares between the variable, its aliases and later
    /// forks (`Held::Shared`), which a walk may enumerate only before another use of it
    fn held_assigned_var(
        &self,
        mut br: Cx,
        v: &str,
        view_deps: &mut BTreeSet<String>,
    ) -> R<Vec<Walked<'a>>> {
        if !br.assigns.contains_key(v) {
            if br.witness {
                return Err(crate::univ::Fault::eval(format!(
                    "{v} read before it is assigned"
                )));
            }
            return Err(format!("{v} read before it is assigned").into());
        }
        if let Some(d) = br.view_assigned_deps.as_ref().and_then(|m| m.get(v)) {
            view_deps.extend(d.iter().cloned());
        }
        match br.assigned_sets.get(v).cloned() {
            Some(AssignedSet::Held(set)) => {
                br.used_prime |= !br.init;
                Ok(vec![(br, Some(Held::Shared(set)))])
            }
            Some(AssignedSet::Built(sb)) => {
                br.used_prime |= !br.init;
                let val = br.assigns.get(v).cloned().unwrap();
                Ok(vec![(br, Some(Held::Built(val, sb)))])
            }
            Some(AssignedSet::LazyFlat) => {
                br.used_prime |= !br.init;
                let val = br.assigns.get(v).cloned().unwrap();
                Ok(vec![(br, Some(Held::Lazy(val)))])
            }
            Some(AssignedSet::Normalized) => {
                br.used_prime |= !br.init;
                let val = br.assigns.get(v).cloned().unwrap();
                Ok(vec![(br, Some(Held::Normalized(val)))])
            }
            Some(AssignedSet::Opaque) | None => {
                // a non-set constant still raises TLC's evaluation error rather than refusing
                if let Some(val) = br.assigns.get(v).cloned()
                    && matches!(&val, V::C(c) if !matches!(c, Value::Set(_) | Value::Lazy(_)))
                {
                    br.used_prime |= !br.init;
                    return Ok(vec![(
                        br,
                        Some(Held::Built(val, SharedBuilt::new(BuiltOrder::Unknown))),
                    )]);
                }
                Err(format!(
                    "enumerating partially-assigned variable {v} whose unbuilt set form or sharing cannot be proven"
                ).into())
            }
        }
    }

    /// `held` of `s_1 \X ... \X s_n`, evaluating each factor once left to right
    fn held_product(
        &self,
        br: Cx,
        env: &Env<'a>,
        ps: &'a [Ast],
        view_deps: &mut BTreeSet<String>,
    ) -> R<Vec<Walked<'a>>> {
        let mut states: Vec<(Cx, Option<Vec<Held<'a>>>)> =
            vec![(br, Some(Vec::with_capacity(ps.len())))];
        for p in ps {
            let mut next = Vec::new();
            for (cx, parts) in states {
                let Some(parts) = parts else {
                    next.push((cx, None));
                    continue;
                };
                for (cx2, h) in self.held(cx, env, p, view_deps)? {
                    let Some(h) = h else {
                        next.push((cx2, None));
                        continue;
                    };
                    if h.has_filter() {
                        return Err(
                            "a Cartesian product with a lazy filter factor is not supported: TLC checks emptiness and resets factor enumerators across iterations"
                                .into(),
                        );
                    }
                    let mut p2 = parts.clone();
                    p2.push(h);
                    next.push((cx2, Some(p2)));
                }
            }
            states = next;
        }
        Ok(states
            .into_iter()
            .map(|(cx, parts)| (cx, parts.map(Held::Product)))
            .collect())
    }

    /// `held` of an operator's body `s`, narrowing and restoring `fresh`
    fn held_scoped(
        &self,
        mut br: Cx,
        env: &Env<'a>,
        s: &'a Ast,
        view_deps: &mut BTreeSet<String>,
    ) -> R<Vec<Walked<'a>>> {
        if br.fresh.is_none() {
            return self.held(br, env, s, view_deps);
        }
        let was = br.fresh.clone();
        br.fresh = self.narrowed(&was, s);
        let mut out = self.held(br, env, s, view_deps)?;
        for (cx, _) in &mut out {
            cx.fresh = was.clone();
        }
        Ok(out)
    }

    /// Evaluates a flat set `s` as a whole, tagging it with its proven TLC form
    fn held_whole(&self, mut br: Cx, env: &Env<'a>, s: &'a Ast, shape: SetShape) -> R<Walked<'a>> {
        if shape == SetShape::BuiltFlat {
            return self.held_built(br, env, s);
        }
        let Some(v) = self.ev_branch(&mut br, env, s)? else {
            return Ok((br, None));
        };
        let held = match shape {
            SetShape::NotSet => Held::Built(v, SharedBuilt::new(BuiltOrder::Unknown)),
            SetShape::LazyFlat => Held::Lazy(v),
            SetShape::Normalized => Held::Normalized(v),
            _ => unreachable!("walk shapes do not enter held_whole"),
        };
        Ok((br, Some(held)))
    }

    /// Evaluates a `BuiltFlat` set while preserving its TLC `SetEnumValue`/`IntervalValue`
    /// stored `ValueVec` element order and duplicate multiplicity (`BuiltOrder`)
    fn held_built(&self, mut br: Cx, env: &Env<'a>, s: &'a Ast) -> R<Walked<'a>> {
        match s {
            Ast::SetEnum(xs) => self.held_set_enum(br, env, xs),
            Ast::Bin("..", ..) | Ast::SetFilter(..) => {
                self.held_ev(br, env, s, BuiltOrder::Normalized)
            }
            Ast::Prefix("DOMAIN", f) if matches!(f.as_ref(), Ast::Record(_) | Ast::Tuple(_)) => {
                self.held_ev(br, env, s, BuiltOrder::Normalized)
            }
            Ast::Ident(n) if n == "BOOLEAN" && lookup(env, n).is_none() => {
                self.held_ev(br, env, s, BuiltOrder::Normalized)
            }
            Ast::Bin(op @ ("\\cup" | "\\cap" | "\\"), a, b) => self.held_set_op(br, env, op, a, b),
            // the arm a constant condition picks, as `shape_at` classified it, keeps the order
            // TLC stores it in
            Ast::If(..) | Ast::Case(..) if let Some(arm) = self.const_arm(env, s) => {
                self.held_built(br, env, arm)
            }
            Ast::Let(defs, body) => self.held_built(br, &self.bind_let(env, defs), body),
            Ast::Prime(inner) => match inner.as_ref() {
                Ast::Ident(v) if self.is_var(v) && lookup(env, v).is_none() => {
                    let mut unused = BTreeSet::new();
                    let mut ws = self.held_assigned_var(br, v, &mut unused)?;
                    Ok(ws.pop().expect("held_assigned_var returns one branch"))
                }
                _ => {
                    let was = br.primed;
                    br.primed = true;
                    let (mut br, h) = self.held_built(br, env, inner)?;
                    br.primed = was;
                    Ok((br, h))
                }
            },
            Ast::Ident(v)
                if lookup(env, v).is_none() && self.is_var(v) && (br.init || br.primed) =>
            {
                let mut unused = BTreeSet::new();
                let mut ws = self.held_assigned_var(br, v, &mut unused)?;
                Ok(ws.pop().expect("held_assigned_var returns one branch"))
            }
            _ => self.held_ev(br, env, s, BuiltOrder::Unknown),
        }
    }

    /// `s` evaluated as one built set whose members TLC holds in order `order`
    #[inline(never)]
    fn held_ev(&self, mut br: Cx, env: &Env<'a>, s: &'a Ast, order: BuiltOrder) -> R<Walked<'a>> {
        let Some(v) = self.ev_branch(&mut br, env, s)? else {
            return Ok((br, None));
        };
        Ok((br, Some(Held::Built(v, SharedBuilt::new(order)))))
    }

    /// A set enumeration `{xs}`, its members in the order written, duplicates kept
    #[inline(never)]
    fn held_set_enum(&self, mut br: Cx, env: &Env<'a>, xs: &'a [Ast]) -> R<Walked<'a>> {
        let mut vals = Vec::with_capacity(xs.len());
        // each member's cached functions, as `ev_set_enum` keeps them, so the action
        // that stores the set or one of its members records what TLC normalizes
        let mut elems = Vec::with_capacity(xs.len());
        for x in xs {
            let Some(v) = self.ev_branch(&mut br, env, x)? else {
                return Ok((br, None));
            };
            elems.push((self.const_cv(&v), std::mem::take(&mut br.fn_origins)));
            vals.push(v);
        }
        if elems.iter().any(|(_, o)| !o.is_empty()) {
            br.fn_origins = OriginTree {
                elems,
                ..Default::default()
            };
        }
        if vals.iter().all(|v| matches!(v, V::C(_))) {
            let cs: Vec<Value> = vals
                .into_iter()
                .map(|v| match v {
                    V::C(c) => c,
                    _ => unreachable!(),
                })
                .collect();
            let exact = cs
                .iter()
                .cloned()
                .map(|c| (c, V::C(Value::Bool(true))))
                .collect();
            return Ok((
                br,
                Some(Held::Built(
                    V::C(Value::stage_set(cs)),
                    SharedBuilt::new(BuiltOrder::Exact(exact)),
                )),
            ));
        }
        Ok((
            br,
            Some(Held::Built(
                norm(V::Elems(vals)),
                SharedBuilt::new(BuiltOrder::Unknown),
            )),
        ))
    }

    /// `a \cup b`, `a \cap b` or `a \ b` as TLC builds it from its held operands
    #[inline(never)]
    fn held_set_op(
        &self,
        br: Cx,
        env: &Env<'a>,
        op: &str,
        a: &'a Ast,
        b: &'a Ast,
    ) -> R<Walked<'a>> {
        if op == "\\cup" {
            let (br, x) = self.held_built(br, env, a)?;
            let Some(x) = x else {
                return Ok((br, None));
            };
            let (mut br, y) = self.held_built(br, env, b)?;
            let Some(y) = y else {
                return Ok((br, None));
            };
            let mark = (br.checks.len(), br.err_at.len());
            let r = self.held_cup(&mut br, x, y);
            return self.settle(br, mark, r);
        }
        let sa = self.set_shape(&br, env, a);
        let sb = self.set_shape(&br, env, b);
        // operands of `\cap` or `\` may hold members outside the assigned variable's universe
        // that the intersection or difference drops before storing
        crate::stage::without_store_univ(|| {
            let (br, x) = self.held_whole(br, env, a, sa)?;
            let Some(x) = x else {
                return Ok((br, None));
            };
            let (mut br, y) = self.held_whole(br, env, b, sb)?;
            let Some(y) = y else {
                return Ok((br, None));
            };
            let mark = (br.checks.len(), br.err_at.len());
            let r = if op == "\\cap" {
                self.held_cap(&mut br, x, y)
            } else {
                self.held_diff(&mut br, x, y)
            };
            self.settle(br, mark, r)
        })
    }

    /// IF `c` THEN `a` ELSE `b` as a set: evaluates `c` once, then walks the arm(s) taken
    fn held_if(
        &self,
        br: Cx,
        env: &Env<'a>,
        c: &'a Ast,
        a: &'a Ast,
        b: &'a Ast,
        view_deps: &mut BTreeSet<String>,
    ) -> R<Vec<Walked<'a>>> {
        let mut b0 = br;
        let outer = std::mem::replace(&mut b0.used_prime, false);
        let cut_from = b0.cut.len();
        let (cv, seen) = crate::stage::without_store_univ(|| self.ev_watching(&mut b0, env, c))?;
        let Some(cv) = cv else {
            b0.used_prime |= outer;
            return Ok(vec![(b0, None)]);
        };
        let Some(cv) = self.branch_bool(&mut b0, cv)? else {
            b0.used_prime |= outer;
            return Ok(vec![(b0, None)]);
        };
        if let V::C(Value::Bool(_)) = cv {
            self.raise_folded_cuts_from(&mut b0, &seen, cut_from);
        }
        match cv {
            V::C(Value::Bool(true)) => {
                b0.used_prime |= outer;
                self.held(b0, env, a, view_deps)
            }
            V::C(Value::Bool(false)) => {
                b0.used_prime |= outer;
                self.held(b0, env, b, view_deps)
            }
            _ => {
                let mut out = Vec::new();
                let used = b0.used_prime;
                if let Some(mut x) = self.guard(b0.clone(), cv.clone())? {
                    x.used_prime = used || outer;
                    out.extend(self.held(x, env, a, view_deps)?);
                }
                let mut b1 = b0;
                let ncv = self.not(&mut b1, cv)?;
                b1.used_prime = used;
                if let Some(mut y) = self.guard(b1, ncv)? {
                    y.used_prime = used || outer;
                    out.extend(self.held(y, env, b, view_deps)?);
                }
                Ok(out)
            }
        }
    }

    /// CASE as a set: evaluates conditions in order and walks each live arm
    fn held_case(
        &self,
        br: Cx,
        env: &Env<'a>,
        arms: &'a [(Ast, Ast)],
        other: &'a Option<Box<Ast>>,
        view_deps: &mut BTreeSet<String>,
    ) -> R<Vec<Walked<'a>>> {
        let mut out = Vec::new();
        let mut rest = Some(br);
        for (c, x) in arms {
            let Some(mut b0) = rest.take() else { break };
            let outer = std::mem::replace(&mut b0.used_prime, false);
            let cut_from = b0.cut.len();
            let (cv, seen) =
                crate::stage::without_store_univ(|| self.ev_watching(&mut b0, env, c))?;
            let Some(cv) = cv else {
                b0.used_prime |= outer;
                out.push((b0, None));
                return Ok(out);
            };
            let Some(cv) = self.branch_bool(&mut b0, cv)? else {
                b0.used_prime |= outer;
                out.push((b0, None));
                return Ok(out);
            };
            if let V::C(Value::Bool(_)) = cv {
                self.raise_folded_cuts_from(&mut b0, &seen, cut_from);
            }
            let used = b0.used_prime;
            if let Some(mut b) = self.guard(b0.clone(), cv.clone())?
                && !b.dead
            {
                b.used_prime = used || outer;
                out.extend(self.held(b, env, x, view_deps)?);
            }
            let ncv = self.not(&mut b0, cv)?;
            b0.used_prime = used;
            rest = self.guard(b0, ncv)?.filter(|b| !b.dead).map(|mut b| {
                b.used_prime = used || outer;
                b
            });
        }
        match (rest, other) {
            (Some(b), Some(o)) => out.extend(self.held(b, env, o, view_deps)?),
            (Some(mut b), None) => {
                let mark = (b.checks.len(), b.err_at.len());
                self.fail_branch(
                    &mut b,
                    mark,
                    crate::univ::eval_error("CASE had no true arm".into()),
                )?;
                out.push((b, None));
            }
            (None, _) => {}
        }
        Ok(out)
    }

    /// Settles `r` in branch `cx`: TLC's evaluation errors end the branch, generation errors fail
    fn settle(&self, mut cx: Cx, mark: (usize, usize), r: R<Held<'a>>) -> R<Walked<'a>> {
        match r {
            Ok(h) => Ok((cx, Some(h))),
            Err(m) => {
                self.fail_branch(&mut cx, mark, m)?;
                Ok((cx, None))
            }
        }
    }

    /// Materializes `h` into a staged `V` (used when storing an assigned set in `Cx::assigns`)
    fn held_value(&self, cx: &mut Cx, h: &Held<'a>) -> R<V> {
        match h {
            Held::Built(v, _) | Held::Lazy(v) | Held::Normalized(v) | Held::Undecided(v) => {
                Ok(v.clone())
            }
            Held::Shared(set) => self.held_value(cx, &Held::from_assigned(&set.tree)),
            Held::Cup(a, b) => {
                let (va, vb) = (self.held_value(cx, a)?, self.held_value(cx, b)?);
                self.set_op(cx, "\\cup", va, vb)
            }
            Held::Cap(a, b) => crate::stage::without_store_univ(|| {
                let (va, vb) = (self.held_value(cx, a)?, self.held_value(cx, b)?);
                Ok(V::X(Box::new(SetX::Cap(Box::new(va), Box::new(vb)))))
            }),
            Held::Diff(a, b) => crate::stage::without_store_univ(|| {
                let (va, vb) = (self.held_value(cx, a)?, self.held_value(cx, b)?);
                Ok(V::X(Box::new(SetX::Diff(Box::new(va), Box::new(vb)))))
            }),
            Held::Product(ps) => {
                let mut vs = Vec::with_capacity(ps.len());
                for p in ps {
                    vs.push(self.held_value(cx, p)?);
                }
                if vs.iter().all(is_const) {
                    Ok(V::C(Value::lazy_set(Lazy::Product(
                        vs.into_iter()
                            .map(|v| if let V::C(c) = v { c } else { unreachable!() })
                            .collect(),
                    ))))
                } else {
                    Ok(V::X(Box::new(SetX::Product(vs))))
                }
            }
            Held::Filter {
                base,
                env,
                bound,
                pred,
            } => {
                let bv = self.held_value(cx, base)?;
                let ms = self.domain_of(cx, &bv)?;
                let mut kept = Vec::new();
                for (m, g) in ms {
                    let env2 = self.bound_to(env, bound, &m)?;
                    let Some(p) = self.member_bool(cx, &env2, &g, pred)? else {
                        continue;
                    };
                    let g = self.and(cx, g, p)?;
                    if !matches!(g, V::C(Value::Bool(false))) {
                        kept.push((m, g));
                    }
                }
                self.members_set(cx, kept)
            }
        }
    }

    /// The set of members `ms`, each in it where its condition holds
    fn members_set(&self, cx: &mut Cx, ms: Vec<(Value, V)>) -> R<V> {
        if ms.iter().all(|(_, g)| matches!(g, V::C(Value::Bool(_)))) {
            return Ok(V::C(Value::stage_set(
                ms.into_iter()
                    .filter(|(_, g)| matches!(g, V::C(Value::Bool(true))))
                    .map(|(x, _)| x)
                    .collect(),
            )));
        }
        self.dom_to_set(cx, ms)
    }

    /// `x \cup y` as `Tool.java` `OPCODE_cup` holds it: built when both are built, else a
    /// `SetCupValue` placing a built operand first (without enumerating either operand yet).
    /// With an operand whose `Reducible` class only the run decides it is `Held::Undecided`
    /// where the other is built or of such a class too, since TLC then merges them or not as
    /// the run decides
    fn held_cup(&self, cx: &mut Cx, x: Held<'a>, y: Held<'a>) -> R<Held<'a>> {
        use Held::{Built, Normalized, Undecided};
        let undecided = |h: &Held<'a>| matches!(h, Normalized(_) | Undecided(_));
        let flat = |h: &Held<'a>| matches!(h, Built(..) | Normalized(_) | Undecided(_));
        match (x, y) {
            (Built(a, sa), Built(b, sb)) => {
                // TLC's SetEnumValue.cup / IntervalValue.cup returns `b` directly (preserving
                // object identity without normalizing) when `a` is empty; otherwise it copies
                // `a.elems` in stored order and calls `b.elements()`, which normalizes `b` in
                // place, and returns a new SetEnumValue
                if matches!(&a, V::C(Value::Set(xs)) if xs.is_empty()) {
                    return Ok(Built(b, sb));
                }
                sb.touch();
                let order = if let (V::C(ca), V::C(_)) = (&a, &b) {
                    let a_elems = match sa.order() {
                        BuiltOrder::Exact(xs)
                            if xs.iter().all(|(_, g)| matches!(g, V::C(Value::Bool(true)))) =>
                        {
                            Some(xs)
                        }
                        BuiltOrder::Normalized => {
                            let dom = self.tlc_sorted(self.domain_of(cx, &a)?)?;
                            if dom.iter().all(|(_, g)| matches!(g, V::C(Value::Bool(true)))) {
                                Some(dom)
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some(mut out) = a_elems {
                        let b_elems = self.tlc_sorted(self.domain_of(cx, &b)?)?;
                        if b_elems
                            .iter()
                            .all(|(_, g)| matches!(g, V::C(Value::Bool(true))))
                        {
                            for (e, g) in b_elems {
                                if !e.member(ca, &self.order)? {
                                    out.push((e, g));
                                }
                            }
                            BuiltOrder::Exact(out)
                        } else {
                            BuiltOrder::Unknown
                        }
                    } else {
                        BuiltOrder::Unknown
                    }
                } else {
                    BuiltOrder::Unknown
                };
                Ok(Built(
                    self.set_op(cx, "\\cup", a, b)?,
                    SharedBuilt::new(order),
                ))
            }
            // TLC's Tool.java calls `reducible.cup(other)`, which returns `other` directly when
            // `reducible` is empty (`{} \cup s'` and `s' \cup {}` both alias `s'`)
            (Built(a, _), b) | (b, Built(a, _))
                if matches!(&a, V::C(Value::Set(xs)) if xs.is_empty()) =>
            {
                Ok(b)
            }
            // `a.cup(b)` merging the two where either is Reducible (normalizing a built operand
            // in place as it enumerates it), else a SetCupValue keeping repeats
            (x, y) if (undecided(&x) && flat(&y)) || (flat(&x) && undecided(&y)) => {
                x.touch_all();
                y.touch_all();
                let (va, vb) = (self.held_value(cx, &x)?, self.held_value(cx, &y)?);
                Ok(Undecided(self.set_op(cx, "\\cup", va, vb)?))
            }
            // a first operand ahead of an unbuilt one stays first whichever class it has:
            // `a.cup(b)` of a Reducible `a` and a SetCupValue(a, b) otherwise
            (a @ (Built(..) | Normalized(_) | Undecided(_)), b) | (b, a @ Built(_, _)) => {
                Ok(Held::Cup(Box::new(a), Box::new(b)))
            }
            (_, Normalized(_) | Undecided(_)) => Err(
                "a union of an unbuilt set with a later operand whose TLC representation (built or lazy) is decided only at run time: TLC puts a built operand before an unbuilt one, so which it enumerates first is decided only at run time"
                    .into(),
            ),
            (a, b) => Ok(Held::Cup(Box::new(a), Box::new(b))),
        }
    }

    /// Evaluates `a.cap(other)` (`keep_in == true`) or `a.diff(other)` (`keep_in == false`) for
    /// a `Reducible` set `a` (`SetEnumValue`/`IntervalValue`) with shared identity `sa`,
    /// iterating `a` in TLC's exact stored `ValueVec` order and duplicate multiplicity when known,
    /// or refusing if `sa`'s order is `Unknown` (or invalidated mid-loop) and `other` is an
    /// effectful or error-raising lazy filter
    fn held_reducible_filter(
        &self,
        cx: &mut Cx,
        keep_in: bool,
        a: V,
        sa: &Rc<SharedBuilt>,
        other: &Held<'a>,
    ) -> R<Held<'a>> {
        if matches!(&a, V::C(Value::Set(xs)) if xs.is_empty()) {
            return Ok(Held::Built(
                a,
                SharedBuilt::new(BuiltOrder::Exact(Vec::new())),
            ));
        }
        let (dom, was_exact, was_normalized, unknown) = match sa.order() {
            BuiltOrder::Exact(xs) => (xs, true, false, false),
            BuiltOrder::Normalized => (
                self.tlc_sorted(self.domain_of(cx, &a)?)?,
                false,
                true,
                false,
            ),
            BuiltOrder::Unknown => (
                self.tlc_sorted(self.domain_of(cx, &a)?)?,
                false,
                false,
                true,
            ),
        };
        let sensitive = unknown && other.has_filter();
        let before = (
            cx.checks.len(),
            cx.err_at.len(),
            cx.raised,
            cx.unlogged,
            self.rt.uses(),
            self.rt.reads(),
            self.rt.sets(),
            cx.effects.run().len(),
            cx.effects.start().len(),
        );
        let mut kept = Vec::new();
        for (m, g) in dom {
            let hit = match self.held_member(cx, &m, &g, other) {
                Ok(v) => v,
                Err(e) if sensitive && e.is_tlc_error() => {
                    return Err(
                        "cannot prove TLC's element order and duplicate multiplicity for a built set intersected with or subtracted by a lazy filter whose predicate raises errors or runs TLC runtime operators"
                            .into(),
                    );
                }
                Err(e) => return Err(e),
            };
            if was_exact && sa.touched() && other.has_filter() {
                return Err(
                    "cannot prove TLC's element order and duplicate multiplicity for a built set mutated by its own lazy filter predicate"
                        .into(),
                );
            }
            let cond = if keep_in { hit } else { self.not(cx, hit)? };
            let ok = self.and(cx, g, cond)?;
            if !matches!(ok, V::C(Value::Bool(false))) {
                kept.push((m, ok));
            }
        }
        if sensitive {
            let after = (
                cx.checks.len(),
                cx.err_at.len(),
                cx.raised,
                cx.unlogged,
                self.rt.uses(),
                self.rt.reads(),
                self.rt.sets(),
                cx.effects.run().len(),
                cx.effects.start().len(),
            );
            if after != before {
                return Err(
                    "cannot prove TLC's element order and duplicate multiplicity for a built set intersected with or subtracted by a lazy filter whose predicate raises errors or runs TLC runtime operators"
                        .into(),
                );
            }
        }
        let all_const_true = kept
            .iter()
            .all(|(_, g)| matches!(g, V::C(Value::Bool(true))));
        let out_order = if was_exact && all_const_true {
            BuiltOrder::Exact(kept.clone())
        } else if was_normalized {
            BuiltOrder::Normalized
        } else {
            BuiltOrder::Unknown
        };
        // deduplicate duplicate elements before building a runtime bitset so dom_to_set sees
        // each member once with the disjunction of its guards
        let unique = if all_const_true {
            kept
        } else {
            let mut dedup: Vec<(Value, V)> = Vec::with_capacity(kept.len());
            for (m, g) in kept {
                if let Some((_, prev)) = dedup.iter_mut().find(|(k, _)| *k == m) {
                    *prev = self.or(cx, prev.clone(), g)?;
                } else {
                    dedup.push((m, g));
                }
            }
            dedup
        };
        Ok(Held::Built(
            self.members_set(cx, unique)?,
            SharedBuilt::new(out_order),
        ))
    }

    /// `x \cap y` as `Tool.java` `OPCODE_cap` holds it: built when either is built (testing
    /// `other.member(elem)` on each element of the built set without enumerating `other`),
    /// else a lazy `SetCapValue(x, y)`
    fn held_cap(&self, cx: &mut Cx, x: Held<'a>, y: Held<'a>) -> R<Held<'a>> {
        use Held::{Built, Lazy, Normalized, Undecided};
        match (x, y) {
            (Built(a, sa), Built(b, _) | Lazy(b) | Normalized(b) | Undecided(b))
            | (Lazy(b), Built(a, sa)) => {
                if let BuiltOrder::Exact(_) = sa.order()
                    && matches!((&a, &b), (V::C(_), V::C(_)))
                {
                    return self.held_reducible_filter(cx, true, a, &sa, &Lazy(b));
                }
                let out_order = match sa.order() {
                    BuiltOrder::Normalized => BuiltOrder::Normalized,
                    _ => BuiltOrder::Unknown,
                };
                Ok(Built(
                    self.set_op(cx, "\\cap", a, b)?,
                    SharedBuilt::new(out_order),
                ))
            }
            // `cap` iterates the first operand where the run finds it Reducible, and `a`
            // otherwise, so the result is stored in an order known only where both agree
            (first @ (Normalized(_) | Undecided(_)), Built(a, sa)) => {
                let out_order = match (&first, sa.order()) {
                    (Normalized(_), BuiltOrder::Normalized) => BuiltOrder::Normalized,
                    _ => BuiltOrder::Unknown,
                };
                let b = self.held_value(cx, &first)?;
                Ok(Built(
                    self.set_op(cx, "\\cap", a, b)?,
                    SharedBuilt::new(out_order),
                ))
            }
            (Built(a, sa), other) | (other, Built(a, sa)) => {
                // TLC's Reducible.cap iterates only `a`'s members in stored order and calls
                // `other.member(m)`
                self.held_reducible_filter(cx, true, a, &sa, &other)
            }
            (Normalized(a), Normalized(b)) => Ok(Normalized(self.set_op(cx, "\\cap", a, b)?)),
            // built over whichever operand is Reducible, else a SetCapValue enumerating one
            // that may repeat members
            (Undecided(a), Undecided(b) | Normalized(b) | Lazy(b))
            | (Normalized(a) | Lazy(a), Undecided(b)) => {
                Ok(Undecided(self.set_op(cx, "\\cap", a, b)?))
            }
            (Normalized(_) | Undecided(_), _) | (_, Normalized(_) | Undecided(_)) => Err(
                "an intersection of a set whose TLC representation is known only at run time and an unbuilt set: TLC preserves repeats only when neither operand is built"
                    .into(),
            ),
            (a, b) => Ok(Held::Cap(Box::new(a), Box::new(b))),
        }
    }

    /// `x \ y` as `Tool.java` `OPCODE_setdiff` holds it: built when `x` is built (testing
    /// `!y.member(elem)` on each member of `x` without enumerating `y`), else a lazy
    /// `SetDiffValue(x, y)`
    fn held_diff(&self, cx: &mut Cx, x: Held<'a>, y: Held<'a>) -> R<Held<'a>> {
        use Held::{Built, Lazy, Normalized, Undecided};
        match (x, y) {
            (Built(a, sa), Built(b, _) | Lazy(b) | Normalized(b) | Undecided(b)) => {
                if let BuiltOrder::Exact(_) = sa.order()
                    && matches!((&a, &b), (V::C(_), V::C(_)))
                {
                    return self.held_reducible_filter(cx, false, a, &sa, &Lazy(b));
                }
                let out_order = match sa.order() {
                    BuiltOrder::Normalized => BuiltOrder::Normalized,
                    _ => BuiltOrder::Unknown,
                };
                Ok(Built(
                    self.set_op(cx, "\\", a, b)?,
                    SharedBuilt::new(out_order),
                ))
            }
            (Built(a, sa), other) => self.held_reducible_filter(cx, false, a, &sa, &other),
            (Normalized(a), Built(b, _) | Lazy(b) | Normalized(b) | Undecided(b)) => {
                Ok(Normalized(self.set_op(cx, "\\", a, b)?))
            }
            // built where its left operand is Reducible, else a SetDiffValue enumerating it
            (Undecided(a), Built(b, _) | Lazy(b) | Normalized(b) | Undecided(b)) => {
                Ok(Undecided(self.set_op(cx, "\\", a, b)?))
            }
            (Normalized(_) | Undecided(_), _) => Err(
                "a set difference whose left operand's TLC representation is known only at run time and whose right operand is a lazy filter or unbuilt set"
                    .into(),
            ),
            (a, b) => Ok(Held::Diff(Box::new(a), Box::new(b))),
        }
    }

    /// `{bound \in x : pred}` as `Tool.java` `OPCODE_sso` holds it: eagerly builds a
    /// `SetEnumValue` when `x` is `Built`, and leaves a lazy `Held::Filter` (`SetPredValue`)
    /// when `x` is non-`Built`
    fn held_filter(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        whole: &'a Ast,
        bound: &'a Bound,
        pred: &'a Ast,
        x: Held<'a>,
    ) -> R<Held<'a>> {
        let reads_before = self.state_reads.get();
        match x {
            Held::Built(v, sb) => {
                sb.touch();
                if matches!(v, V::Sparse(..) | V::H(..)) {
                    return Ok(Held::Built(
                        self.ev(cx, env, whole)?,
                        SharedBuilt::new(BuiltOrder::Normalized),
                    ));
                }
                let ms = self.tlc_sorted(self.domain_of(cx, &v)?)?;
                let mut kept = Vec::new();
                for (m, g) in ms {
                    let env2 = self.bound_to(env, bound, &m)?;
                    let Some(p) = self.member_bool(cx, &env2, &g, pred)? else {
                        continue;
                    };
                    let g = self.and(cx, g, p)?;
                    if !matches!(g, V::C(Value::Bool(false))) {
                        kept.push((m, g));
                    }
                }
                Ok(Held::Built(
                    self.members_set(cx, kept)?,
                    SharedBuilt::new(BuiltOrder::Normalized),
                ))
            }
            Held::Normalized(v) => Ok(Held::Normalized(
                self.filter_runtime_class(cx, env, whole, bound, pred, v)?,
            )),
            Held::Undecided(v) => Ok(Held::Undecided(
                self.filter_runtime_class(cx, env, whole, bound, pred, v)?,
            )),
            Held::Lazy(V::Sparse(..) | V::H(..)) => {
                let mark = (cx.checks.len(), cx.err_at.len());
                let rt_before = self.rt.mark();
                let out_v = self.ev(cx, env, whole)?;
                if cx.checks.len() != mark.0
                    || cx.err_at.len() != mark.1
                    || self.rt.mark() != rt_before
                {
                    return Err(
                        "filtering an interned or sparse lazy set with a predicate that raises checks or touches TLC runtime operators"
                            .into(),
                    );
                }
                Ok(Held::Lazy(out_v))
            }
            // a SetPredValue over a constant set yielding each member once in value order, with
            // a predicate that holds no error or effect for any member, yields the filtered set
            // in that order whenever its predicate runs. Over a base TLC keeps lazy its value is
            // that SetPredValue holding the constant members it keeps, taken as it is: an Init
            // ranging over millions of records would otherwise walk the base again, testing
            // the predicate on each member once more. A predicate reading a TLC register keeps
            // the walk, since TLC tests each member only when the walk reaches it, after what
            // ran before then may have set the register
            Held::Lazy(V::C(_))
                if let Some(out) = self.probe_const(cx, env, whole)
                    && Self::const_filtered(&out)
                    && (matches!(out, V::C(_)) || self.state_reads.get() == reads_before) =>
            {
                Ok(Held::Lazy(out))
            }
            base => Ok(Held::Filter {
                base: Box::new(base),
                env: env.clone(),
                bound,
                pred,
            }),
        }
    }

    /// `{bound \in v : pred}` over a set `v` whose `Reducible` class only the run decides:
    /// TLC filters it eagerly where it is Reducible and keeps a lazy `SetPredValue` where it
    /// is not, which agree only where the predicate raises no error and runs no TLC runtime
    /// operator, so any other predicate refuses
    fn filter_runtime_class(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        whole: &'a Ast,
        bound: &'a Bound,
        pred: &'a Ast,
        v: V,
    ) -> R<V> {
        const MAY_RAISE: &str = "filtering a set whose TLC representation is known only at run time with a predicate that may raise an evaluation error: eager and lazy filters disagree on when the error runs";
        // a fingerprinted set may be Reducible (eager filter) or non-Reducible (lazy
        // filter) at run time; both agree only when the predicate has no errors or effects,
        // so an error raised evaluating it, even on members known here, is never TLC's yet
        let mark = (cx.checks.len(), cx.err_at.len());
        let rt_before = self.rt.mark();
        let out_v = if matches!(v, V::Sparse(..) | V::H(..)) {
            self.ev(cx, env, whole).map_err(|e| {
                if e.is_tlc_error() {
                    crate::univ::Fault::maybe_eval(MAY_RAISE)
                } else {
                    e
                }
            })?
        } else {
            let ms = self.tlc_sorted(self.domain_of(cx, &v)?)?;
            let mut kept = Vec::new();
            for (m, g) in ms {
                let env2 = self.bound_to(env, bound, &m)?;
                let p = match self.member_bool(cx, &env2, &g, pred) {
                    Ok(Some(p)) => p,
                    Ok(None) => return Err(crate::univ::Fault::maybe_eval(MAY_RAISE)),
                    Err(e) if e.is_tlc_error() => {
                        return Err(crate::univ::Fault::maybe_eval(MAY_RAISE));
                    }
                    Err(e) => return Err(e),
                };
                let g = self.and(cx, g, p)?;
                if !matches!(g, V::C(Value::Bool(false))) {
                    kept.push((m, g));
                }
            }
            self.members_set(cx, kept)?
        };
        if cx.checks.len() != mark.0 || cx.err_at.len() != mark.1 || self.rt.mark() != rt_before {
            return Err(
                "filtering a set whose TLC representation is known only at run time with a predicate that raises checks or touches TLC runtime operators"
                    .into(),
            );
        }
        Ok(out_v)
    }

    /// Whether a filter evaluated to `v` holds only constant members: a constant set, or the
    /// SetPredValue over a lazy base whose kept members are constant
    fn const_filtered(v: &V) -> bool {
        match v {
            V::C(_) => true,
            V::X(sx) => matches!(&**sx, SetX::Filter(_, kept) if matches!(**kept, V::C(_))),
            _ => false,
        }
    }

    /// `env` with the names of `bound` bound to the member `m`, taken apart for a tuple
    fn bound_to(&self, env: &Env<'a>, bound: &'a Bound, m: &Value) -> R<Env<'a>> {
        if !bound.tuple {
            return Ok(bind(env, &bound.names[0], Bind::Val(V::C(m.clone()))));
        }
        match m {
            Value::Seq(xs, _) if xs.len() == bound.names.len() => {
                let mut e2 = env.clone();
                for (n, x) in bound.names.iter().zip(xs) {
                    e2 = bind(&e2, n, Bind::Val(V::C(x.clone())));
                }
                Ok(e2)
            }
            _ => Err(crate::univ::eval_error(format!(
                "Attempted to check if the value:\n{m}\nis an element of a set of {}-tuples.",
                bound.names.len()
            ))),
        }
    }

    /// Static TLC set-form classification, memoized across operator calls and pruning
    /// unreachable arms of constant conditions
    pub(crate) fn set_shape(&self, br: &Cx, env: &Env<'a>, s: &'a Ast) -> SetShape {
        self.set_shape_info(br, env, s).shape
    }

    /// Like `set_shape`, also returning the `VIEW`-flat state variables whose `Normalized`
    /// assumption contributed to the classification
    fn set_shape_with_deps(
        &self,
        br: &Cx,
        env: &Env<'a>,
        s: &'a Ast,
    ) -> (SetShape, BTreeSet<String>) {
        let info = self.set_shape_info(br, env, s);
        (info.shape, info.deps)
    }

    /// Everything `shape_at` proves about `s`
    fn set_shape_info(&self, br: &Cx, env: &Env<'a>, s: &'a Ast) -> ShapeInfo {
        let mut ctx = FormCtx {
            br,
            memo: HashMap::new(),
            active: Vec::new(),
            assume_built_rec: None,
            tainted: false,
            view_vars: BTreeSet::new(),
            runtime_class_filter: false,
        };
        let shape = self.shape_at(&mut ctx, env, &None, s, 0);
        ShapeInfo {
            shape,
            deps: ctx.view_vars,
            runtime_class_filter: ctx.runtime_class_filter,
        }
    }

    /// The arm an `IF` or `CASE` takes where its conditions fold as `const_bool` folds them,
    /// the first of a `CASE`'s whose condition holds after only ones that fail
    fn const_arm(&self, env: &Env<'a>, s: &'a Ast) -> Option<&'a Ast> {
        match s {
            Ast::If(c, a, b) => Some(if self.const_bool(env, &None, c)? {
                a
            } else {
                b
            }),
            Ast::Case(arms, other) => {
                for (c, x) in arms {
                    if self.const_bool(env, &None, c)? {
                        return Some(x);
                    }
                }
                other.as_deref()
            }
            _ => None,
        }
    }

    /// Evaluates a syntactically constant boolean condition without side effects: a literal,
    /// a negation, or a name bound to one, whether an operator argument, a LET definition, a
    /// cfg constant (`Prune = TRUE`) or a definition without parameters, after the cfg's
    /// substitutions
    fn const_bool(&self, env: &Env<'a>, fenv: &FormEnv, c: &'a Ast) -> Option<bool> {
        self.const_bool_at(env, fenv, c, MAX_FORM_DEPTH)
    }

    fn const_bool_at(&self, env: &Env<'a>, fenv: &FormEnv, c: &'a Ast, depth: u32) -> Option<bool> {
        let depth = depth.checked_sub(1)?;
        match c {
            Ast::Bool(b) => Some(*b),
            Ast::Not(x) => self.const_bool_at(env, fenv, x, depth).map(|b| !b),
            Ast::Ident(n) => match flookup(fenv, n) {
                Some(ArgVal::Bool(b)) => Some(b),
                Some(_) => None,
                None => match lookup(env, n) {
                    Some(Bind::Val(V::C(Value::Bool(b)))) => Some(*b),
                    Some(Bind::Lazy(a, e2, _)) => self.const_bool_at(e2, &None, a, depth),
                    Some(Bind::Op([], _, body, e2)) => self.const_bool_at(e2, &None, body, depth),
                    Some(_) => None,
                    None if self.is_var(n) => None,
                    None => match self.consts.get(n.as_str()) {
                        Some(Value::Bool(b)) => Some(*b),
                        Some(_) => None,
                        None => {
                            let def = self.spec_def(n)?;
                            self.const_bool_at(&None, &None, &def.body, depth)
                        }
                    },
                },
            },
            _ => None,
        }
    }

    /// Whether `e` is derived purely from fingerprinted state variables or cfg constants
    fn is_fingerprinted(&self, br: &Cx, env: &Env<'a>, e: &'a Ast, depth: u32) -> bool {
        if depth > MAX_FORM_DEPTH {
            return false;
        }
        let d = depth + 1;
        match e {
            Ast::Ident(n) => match lookup(env, n) {
                Some(Bind::Lazy(a, e2, _)) => self.is_fingerprinted(br, e2, a, d),
                Some(_) => false,
                None if self.is_var(n) => {
                    if br.init || br.primed {
                        matches!(
                            br.assigned_sets.get(n),
                            Some(AssignedSet::Built(_) | AssignedSet::Normalized)
                        )
                    } else {
                        !br.cdot_second && !self.has_view
                    }
                }
                None if self.consts.contains_key(n) => true,
                None => self
                    .spec_def(n)
                    .is_some_and(|def| self.is_fingerprinted(br, &None, &def.body, d)),
            },
            Ast::App(f, _) | Ast::Field(f, _) => self.is_fingerprinted(br, env, f, d),
            Ast::Let(defs, body) => self.is_fingerprinted(br, &self.bind_let(env, defs), body, d),
            Ast::If(c, a, b) => match c.as_ref() {
                Ast::Bool(true) => self.is_fingerprinted(br, env, a, d),
                Ast::Bool(false) => self.is_fingerprinted(br, env, b, d),
                _ => self.is_fingerprinted(br, env, a, d) && self.is_fingerprinted(br, env, b, d),
            },
            _ => false,
        }
    }

    /// What `AssignedSet` each member of `rhs` has when `v \in rhs` assigns `v`
    fn elem_assigned_set(
        &self,
        br: &Cx,
        env: &Env<'a>,
        rhs: &'a Ast,
        depth: u32,
        deps: &mut BTreeSet<String>,
    ) -> AssignedSet {
        if depth > MAX_FORM_DEPTH {
            return AssignedSet::Opaque;
        }
        let d = depth + 1;
        match rhs {
            // every member of SUBSET T in TLC is a SetEnumValue
            Ast::Prefix("SUBSET", _) => AssignedSet::Built(SharedBuilt::new(BuiltOrder::Unknown)),
            Ast::SetEnum(xs) => {
                if xs.is_empty() {
                    return AssignedSet::Built(SharedBuilt::new(BuiltOrder::Unknown));
                }
                let (first, first_deps) = self.set_shape_with_deps(br, env, &xs[0]);
                let mut all_deps = first_deps;
                let mut same = true;
                for x in &xs[1..] {
                    let (sh, xd) = self.set_shape_with_deps(br, env, x);
                    if sh != first {
                        same = false;
                        break;
                    }
                    all_deps.extend(xd);
                }
                if same {
                    match first {
                        SetShape::BuiltFlat => {
                            deps.extend(all_deps);
                            AssignedSet::Built(SharedBuilt::new(BuiltOrder::Unknown))
                        }
                        SetShape::LazyFlat => {
                            deps.extend(all_deps);
                            AssignedSet::LazyFlat
                        }
                        SetShape::Normalized => {
                            deps.extend(all_deps);
                            AssignedSet::Normalized
                        }
                        _ => AssignedSet::Opaque,
                    }
                } else {
                    AssignedSet::Opaque
                }
            }
            Ast::If(c, a, b) => match c.as_ref() {
                Ast::Bool(true) => self.elem_assigned_set(br, env, a, d, deps),
                Ast::Bool(false) => self.elem_assigned_set(br, env, b, d, deps),
                _ => {
                    let mut da = BTreeSet::new();
                    let mut db = BTreeSet::new();
                    let fa = self.elem_assigned_set(br, env, a, d, &mut da);
                    let fb = self.elem_assigned_set(br, env, b, d, &mut db);
                    match (fa, fb) {
                        (AssignedSet::Built(_), AssignedSet::Built(_)) => {
                            deps.extend(da);
                            deps.extend(db);
                            AssignedSet::Built(SharedBuilt::new(BuiltOrder::Unknown))
                        }
                        (AssignedSet::LazyFlat, AssignedSet::LazyFlat) => {
                            deps.extend(da);
                            deps.extend(db);
                            AssignedSet::LazyFlat
                        }
                        (AssignedSet::Normalized, AssignedSet::Normalized) => {
                            deps.extend(da);
                            deps.extend(db);
                            AssignedSet::Normalized
                        }
                        _ => AssignedSet::Opaque,
                    }
                }
            },
            Ast::Let(defs, body) => {
                self.elem_assigned_set(br, &self.bind_let(env, defs), body, d, deps)
            }
            _ if self.is_fingerprinted(br, env, rhs, 0) => AssignedSet::Normalized,
            _ => AssignedSet::Opaque,
        }
    }

    /// Whether a set operation on operands of shapes `x` and `y` that no rule proves must still
    /// be walked rather than staged as `Opaque`: one of them holds a filter whose base class
    /// only the run decides, and neither is opaque, so `held` checks that filter's predicate
    /// before it builds the result or refuses
    fn walks_checked(x: SetShape, y: SetShape) -> bool {
        use SetShape::*;
        (x.checks_filter() || y.checks_filter())
            && !matches!(x, Opaque | OpaqueBranch | NotSet)
            && !matches!(y, Opaque | OpaqueBranch | NotSet)
    }

    fn join_arms(arms: &[SetShape]) -> SetShape {
        use SetShape::*;
        let Some(&first) = arms.first() else {
            return Opaque;
        };
        if arms.iter().all(|&s| s == first) {
            return first;
        }
        if arms.iter().all(|s| s.is_built()) {
            return BuiltWalk;
        }
        if arms.iter().all(|s| s.is_lazy()) {
            return LazyWalk;
        }
        if arms
            .iter()
            .any(|s| matches!(s, Opaque | OpaqueBranch | NotSet))
        {
            return OpaqueBranch;
        }
        BranchWalk
    }

    fn shape_at(
        &self,
        ctx: &mut FormCtx<'_>,
        env: &Env<'a>,
        fenv: &FormEnv,
        s: &'a Ast,
        depth: u32,
    ) -> SetShape {
        use SetShape::*;
        if depth > MAX_FORM_DEPTH {
            ctx.tainted = true;
            return Opaque;
        }
        let d = depth + 1;
        match s {
            Ast::Num(_)
            | Ast::Str(_)
            | Ast::Bool(_)
            | Ast::Tuple(_)
            | Ast::Record(_)
            | Ast::FuncCons(..)
            | Ast::Lambda(..) => NotSet,
            Ast::SetEnum(_) | Ast::Bin("..", ..) | Ast::SetMap(..) => BuiltFlat,
            Ast::SetFilter(b, _) => match self.shape_at(ctx, env, fenv, &b.set, d) {
                BuiltFlat => BuiltFlat,
                BuiltWalk => BuiltWalk,
                LazyFlat | LazyWalk => LazyWalk,
                BranchWalk => BranchWalk,
                Normalized | NormalizedWalk => {
                    ctx.runtime_class_filter = true;
                    NormalizedWalk
                }
                UndecidedWalk => {
                    ctx.runtime_class_filter = true;
                    UndecidedWalk
                }
                NotSet => NotSet,
                Opaque | OpaqueBranch => Opaque,
            },
            Ast::Product(ps) => {
                let mut any_walk = false;
                for p in ps {
                    match self.shape_at(ctx, env, fenv, p, d) {
                        BuiltFlat | LazyFlat | Normalized => {}
                        BuiltWalk | LazyWalk | BranchWalk | NormalizedWalk | UndecidedWalk => {
                            any_walk = true
                        }
                        NotSet | Opaque | OpaqueBranch => return Opaque,
                    }
                }
                if any_walk { LazyWalk } else { LazyFlat }
            }
            Ast::FuncSet(dom, cod) => {
                let sd = self.shape_at(ctx, env, fenv, dom, d);
                let sc = self.shape_at(ctx, env, fenv, cod, d);
                if sd.is_clean_flat() && sc.is_clean_flat() {
                    LazyFlat
                } else {
                    Opaque
                }
            }
            Ast::RecordSet(fs) => {
                if fs
                    .iter()
                    .all(|(_, x)| self.shape_at(ctx, env, fenv, x, d).is_clean_flat())
                {
                    LazyFlat
                } else {
                    Opaque
                }
            }
            Ast::Prefix("SUBSET", inner) => {
                if self.shape_at(ctx, env, fenv, inner, d).is_clean_flat() {
                    LazyFlat
                } else {
                    Opaque
                }
            }
            Ast::Prefix("UNION", inner) => {
                if self.union_is_built_set_enum(ctx, env, fenv, inner, d) {
                    BuiltFlat
                } else if let Some(sh) = self.union_lazy_flat_shape(ctx, env, fenv, inner, d) {
                    sh
                } else {
                    Opaque
                }
            }
            Ast::Prefix("DOMAIN", f) => match f.as_ref() {
                Ast::Record(_) | Ast::Tuple(_) => BuiltFlat,
                Ast::FuncCons(bs, _)
                    if bs
                        .iter()
                        .all(|b| self.shape_at(ctx, env, fenv, &b.set, d) == BuiltFlat) =>
                {
                    BuiltFlat
                }
                _ if self.is_fingerprinted(ctx.br, env, f, 0) => Normalized,
                _ => Opaque,
            },
            Ast::Bin("\\cup", a, b) => {
                let sa = self.shape_at(ctx, env, fenv, a, d);
                let sb = self.shape_at(ctx, env, fenv, b, d);
                match (sa, sb) {
                    (BuiltFlat, BuiltFlat) => BuiltFlat,
                    (BuiltFlat | BuiltWalk, BuiltFlat | BuiltWalk) => BuiltWalk,
                    (BuiltFlat | BuiltWalk | LazyFlat | LazyWalk, LazyFlat | LazyWalk)
                    | (LazyFlat | LazyWalk, BuiltFlat | BuiltWalk) => LazyWalk,
                    // merged or kept unbuilt as the run decides (`Gen::held_cup`)
                    (
                        NormalizedWalk | UndecidedWalk,
                        BuiltFlat | BuiltWalk | Normalized | NormalizedWalk | UndecidedWalk,
                    )
                    | (BuiltFlat | BuiltWalk | Normalized, NormalizedWalk | UndecidedWalk) => {
                        UndecidedWalk
                    }
                    // an unbuilt union with it first, whatever class the run gives it
                    (NormalizedWalk | UndecidedWalk, LazyFlat | LazyWalk) => LazyWalk,
                    (BranchWalk, x) | (x, BranchWalk)
                        if !matches!(x, Opaque | OpaqueBranch | Normalized | NotSet) =>
                    {
                        BranchWalk
                    }
                    // walked so its filters are checked, then refused where TLC's operand
                    // order is decided only at run time
                    (x, y) if Self::walks_checked(x, y) => UndecidedWalk,
                    _ => Opaque,
                }
            }
            Ast::Bin("\\cap", a, b) => {
                let sa = self.shape_at(ctx, env, fenv, a, d);
                let sb = self.shape_at(ctx, env, fenv, b, d);
                match (sa, sb) {
                    (BuiltFlat, BuiltFlat | LazyFlat | Normalized)
                    | (LazyFlat | Normalized, BuiltFlat) => BuiltFlat,
                    (BuiltFlat | BuiltWalk, BuiltWalk | LazyWalk | BranchWalk)
                    | (BuiltWalk | LazyWalk | BranchWalk, BuiltFlat | BuiltWalk)
                    | (BuiltWalk, LazyFlat | Normalized)
                    | (LazyFlat | Normalized, BuiltWalk)
                    | (BuiltFlat | BuiltWalk, NormalizedWalk | UndecidedWalk)
                    | (NormalizedWalk | UndecidedWalk, BuiltFlat | BuiltWalk) => BuiltWalk,
                    (LazyFlat, LazyFlat) => LazyFlat,
                    (LazyFlat | LazyWalk, LazyWalk) | (LazyWalk, LazyFlat) => LazyWalk,
                    (Normalized, Normalized) => Normalized,
                    (Normalized | NormalizedWalk, NormalizedWalk)
                    | (NormalizedWalk, Normalized) => NormalizedWalk,
                    (BranchWalk, x) | (x, BranchWalk)
                        if !matches!(x, Opaque | OpaqueBranch | NotSet) =>
                    {
                        BranchWalk
                    }
                    (x, y) if Self::walks_checked(x, y) => UndecidedWalk,
                    _ => Opaque,
                }
            }
            Ast::Bin("\\", a, b) => {
                let sa = self.shape_at(ctx, env, fenv, a, d);
                let sb = self.shape_at(ctx, env, fenv, b, d);
                match sb {
                    Opaque | OpaqueBranch | NotSet => Opaque,
                    BuiltFlat | LazyFlat | Normalized => sa,
                    BuiltWalk | LazyWalk | BranchWalk | NormalizedWalk | UndecidedWalk => {
                        match sa {
                            BuiltFlat | BuiltWalk => BuiltWalk,
                            LazyFlat | LazyWalk => LazyWalk,
                            BranchWalk => BranchWalk,
                            // TLC's `diff` keeps its left operand's order whichever class it has
                            Normalized | NormalizedWalk
                                if matches!(sb, BuiltWalk | NormalizedWalk | UndecidedWalk) =>
                            {
                                NormalizedWalk
                            }
                            UndecidedWalk
                                if matches!(sb, BuiltWalk | NormalizedWalk | UndecidedWalk) =>
                            {
                                UndecidedWalk
                            }
                            x if Self::walks_checked(x, sb) => UndecidedWalk,
                            _ => Opaque,
                        }
                    }
                }
            }
            Ast::If(c, a, b) => match self.const_bool(env, fenv, c) {
                Some(true) => self.shape_at(ctx, env, fenv, a, d),
                Some(false) => self.shape_at(ctx, env, fenv, b, d),
                None => {
                    let sa = self.shape_at(ctx, env, fenv, a, d);
                    let sb = self.shape_at(ctx, env, fenv, b, d);
                    Self::join_arms(&[sa, sb])
                }
            },
            Ast::Case(arms, other) => {
                let mut shapes = Vec::new();
                let mut definite = false;
                for (c, x) in arms {
                    match self.const_bool(env, fenv, c) {
                        Some(false) => continue,
                        Some(true) => {
                            shapes.push(self.shape_at(ctx, env, fenv, x, d));
                            definite = true;
                            break;
                        }
                        None => shapes.push(self.shape_at(ctx, env, fenv, x, d)),
                    }
                }
                if !definite && let Some(o) = other {
                    shapes.push(self.shape_at(ctx, env, fenv, o, d));
                }
                Self::join_arms(&shapes)
            }
            Ast::Let(defs, body) => {
                let env2 = self.bind_let(env, defs);
                self.shape_at(ctx, &env2, fenv, body, d)
            }
            Ast::Prime(inner) => match inner.as_ref() {
                Ast::Ident(v) if self.is_var(v) && lookup(env, v).is_none() => {
                    self.assigned_var_shape(ctx, v)
                }
                _ => Opaque,
            },
            Ast::Ident(n) => {
                if let Some(av) = flookup(fenv, n) {
                    return match av {
                        ArgVal::Bool(_) => NotSet,
                        ArgVal::Shape(sh) => sh,
                    };
                }
                match lookup(env, n) {
                    Some(Bind::Lazy(a, e2, _)) => self.shape_at(ctx, e2, &None, a, d),
                    Some(Bind::Val(v)) => {
                        if matches!(v, V::C(c) if !matches!(c, Value::Set(_) | Value::Lazy(_))) {
                            NotSet
                        } else {
                            Opaque
                        }
                    }
                    Some(_) => Opaque,
                    None if self.is_var(n) => {
                        if ctx.br.init || ctx.br.primed {
                            self.assigned_var_shape(ctx, n)
                        } else if !ctx.br.cdot_second && !self.has_view {
                            Normalized
                        } else if !ctx.br.cdot_second && self.view_flat_vars.borrow().contains(n) {
                            ctx.view_vars.insert(n.to_string());
                            Normalized
                        } else {
                            Opaque
                        }
                    }
                    None if n == "BOOLEAN" => BuiltFlat,
                    // a cfg `Nat <- MCNat` replaces the built-in set with the definition
                    None if self.subst.get(n.as_str()).is_some_and(|r| r != n) => {
                        self.def_shape(ctx, n, d)
                    }
                    None if matches!(n.as_str(), "Nat" | "Int" | "Real" | "STRING") => LazyFlat,
                    None if matches!(self.consts.get(n), Some(Value::Set(_))) => BuiltFlat,
                    None if self.consts.contains_key(n) => NotSet,
                    None => self.def_shape(ctx, n, d),
                }
            }
            Ast::Apply(n, args) => self.shape_apply(ctx, env, fenv, n, args, d),
            Ast::App(f, _) => {
                if self.is_fingerprinted(ctx.br, env, f, 0) {
                    return Normalized;
                }
                if let Ast::FuncCons(_, body) = f.as_ref()
                    && self.shape_at(ctx, env, fenv, body, d) == BuiltFlat
                {
                    return BuiltFlat;
                }
                if let Ast::Tuple(xs) = f.as_ref()
                    && xs
                        .iter()
                        .all(|x| self.shape_at(ctx, env, fenv, x, d) == BuiltFlat)
                {
                    return BuiltFlat;
                }
                Opaque
            }
            Ast::Field(r, field) => {
                if self.is_fingerprinted(ctx.br, env, r, 0) {
                    return Normalized;
                }
                if let Ast::Record(fs) = r.as_ref()
                    && let Some((_, x)) = fs.iter().find(|(k, _)| k == field)
                    && self.shape_at(ctx, env, fenv, x, d) == BuiltFlat
                {
                    return BuiltFlat;
                }
                Opaque
            }
            Ast::Choose(bound, _) => match &bound.set {
                Ast::Prefix("SUBSET", _) => BuiltFlat,
                Ast::SetEnum(xs)
                    if !xs.is_empty()
                        && xs
                            .iter()
                            .all(|x| self.shape_at(ctx, env, fenv, x, d) == BuiltFlat) =>
                {
                    BuiltFlat
                }
                _ if self.is_fingerprinted(ctx.br, env, &bound.set, 0) => Normalized,
                _ => Opaque,
            },
            _ => Opaque,
        }
    }

    /// Shape of the definition without parameters `n` names, after the cfg's substitutions.
    /// TLC evaluates it once and shares the value between its uses, so a set that needs a walk
    /// is `Opaque` unless no use may build it in place (`SharedSetUses`)
    fn def_shape(&self, ctx: &mut FormCtx<'_>, n: &str, d: u32) -> SetShape {
        let Some(def) = self.spec_def(n) else {
            return SetShape::Opaque;
        };
        let key = MemoKey {
            body: &def.body as *const Ast as usize,
            scope: 0,
            args: Vec::new(),
        };
        let shape = self.shape_memo(ctx, key, &None, &None, &def.body, d);
        if shape.needs_walk() && !self.shared_sets.only_enumerated(&def.name) {
            SetShape::Opaque
        } else {
            shape
        }
    }

    /// Shape of a variable assigned earlier in this same `Init` / `Next` / `ENABLED` walk
    fn assigned_var_shape(&self, ctx: &mut FormCtx<'_>, v: &str) -> SetShape {
        if let Some(d) = ctx.br.view_assigned_deps.as_ref().and_then(|m| m.get(v)) {
            ctx.view_vars.extend(d.iter().cloned());
        }
        match ctx.br.assigned_sets.get(v) {
            Some(AssignedSet::Built(_)) => SetShape::BuiltFlat,
            Some(AssignedSet::LazyFlat) => SetShape::LazyFlat,
            Some(AssignedSet::Normalized) => SetShape::Normalized,
            Some(AssignedSet::Held(_)) => SetShape::LazyWalk,
            Some(AssignedSet::Opaque) | None => {
                if matches!(ctx.br.assigns.get(v), Some(V::C(c)) if !matches!(c, Value::Set(_) | Value::Lazy(_)))
                {
                    SetShape::NotSet
                } else {
                    SetShape::Opaque
                }
            }
        }
    }

    /// Shape of `n(args)`, memoizing non-recursive user operators by `(body, scope, arg_vals)`
    /// and checking recursive operators inductively for `BuiltFlat`
    fn shape_apply(
        &self,
        ctx: &mut FormCtx<'_>,
        env: &Env<'a>,
        fenv: &FormEnv,
        n: &'a str,
        args: &'a [Ast],
        depth: u32,
    ) -> SetShape {
        use SetShape::*;
        let Some(Bind::Op(ps, ar, body, def_env)) = self.op_named(env, n) else {
            return if n.strip_prefix(crate::stage::STANDARD).unwrap_or(n) == "Seq" {
                LazyFlat
            } else {
                Opaque
            };
        };
        if ps.len() != args.len() {
            return Opaque;
        }
        let body_ptr = body as *const Ast as usize;
        if ctx
            .assume_built_rec
            .as_ref()
            .is_some_and(|r| r.body == body_ptr)
        {
            // the hypothesis covers this call only where its arguments keep the assumed forms
            for (i, a) in args.iter().enumerate() {
                let av = self.arg_val(ctx, env, fenv, a, depth);
                let rec = ctx.assume_built_rec.as_mut().expect("checked above");
                if !rec.covers(i, av) {
                    rec.drift[i] = true;
                }
            }
            return BuiltFlat;
        }
        if self.is_recursive_name(env, n) {
            // inductively check if every return path builds a BuiltFlat set assuming recursive
            // calls return BuiltFlat (e.g. `R(n) == IF n = 0 THEN {} ELSE R(n-1) \cup {n}`),
            // with each parameter whose form a recursive call changes assumed `Opaque`, so
            // `R(n, S) == IF n = 0 THEN S ELSE R(n-1, {2} \X {0})` is no proof from a built `S`
            let mut assumed: Vec<ArgVal> = args
                .iter()
                .map(|a| self.arg_val(ctx, env, fenv, a, depth))
                .collect();
            loop {
                let mut sub = FormCtx {
                    br: ctx.br,
                    memo: HashMap::new(),
                    active: Vec::new(),
                    assume_built_rec: Some(RecAssume {
                        body: body_ptr,
                        args: assumed.clone(),
                        drift: vec![false; assumed.len()],
                    }),
                    tainted: false,
                    view_vars: BTreeSet::new(),
                    runtime_class_filter: false,
                };
                let mut sub_fenv = None;
                for (p, av) in ps.iter().zip(&assumed) {
                    sub_fenv = fbind(&sub_fenv, p, *av);
                }
                let shape = self.shape_at(&mut sub, &def_env, &sub_fenv, body, depth);
                ctx.runtime_class_filter |= sub.runtime_class_filter;
                if shape != BuiltFlat || sub.tainted {
                    return Opaque;
                }
                let drift = sub.assume_built_rec.map(|r| r.drift).unwrap_or_default();
                if !drift.contains(&true) {
                    ctx.view_vars.extend(sub.view_vars);
                    return BuiltFlat;
                }
                // each round assumes at least one more parameter Opaque, so this ends
                for (a, d) in assumed.iter_mut().zip(drift) {
                    if d {
                        *a = ArgVal::Shape(Opaque);
                    }
                }
            }
        }
        // higher-order operator arguments cannot be keyed by ArgVal alone
        let has_op_param = ar.is_some_and(|xs| xs.iter().any(|&k| k > 0));
        if has_op_param {
            return match self.called(env, n, args) {
                Some((b, e2)) => self.shape_at(ctx, &e2, &None, b, depth),
                None => Opaque,
            };
        }
        let mut arg_vals = Vec::with_capacity(args.len());
        let mut fenv2 = None;
        for (p, a) in ps.iter().zip(args) {
            let av = self.arg_val(ctx, env, fenv, a, depth);
            arg_vals.push(av);
            fenv2 = fbind(&fenv2, p, av);
        }
        let key = MemoKey {
            body: body_ptr,
            scope: op_scope_id(body, &def_env),
            args: arg_vals,
        };
        self.shape_memo(ctx, key, &def_env, &fenv2, body, depth)
    }

    /// The form an operator argument `a` gives its parameter in shape analysis
    fn arg_val(
        &self,
        ctx: &mut FormCtx<'_>,
        env: &Env<'a>,
        fenv: &FormEnv,
        a: &'a Ast,
        depth: u32,
    ) -> ArgVal {
        match self.const_bool(env, fenv, a) {
            Some(b) => ArgVal::Bool(b),
            None => ArgVal::Shape(self.shape_at(ctx, env, fenv, a, depth)),
        }
    }

    /// Evaluates `body` under `key` with cycle detection and memoization
    fn shape_memo(
        &self,
        ctx: &mut FormCtx<'_>,
        key: MemoKey,
        env: &Env<'a>,
        fenv: &FormEnv,
        body: &'a Ast,
        depth: u32,
    ) -> SetShape {
        if ctx.active.contains(&key) {
            ctx.tainted = true;
            return SetShape::Opaque;
        }
        if let Some(&cached) = ctx.memo.get(&key) {
            return cached;
        }
        let outer_tainted = ctx.tainted;
        ctx.tainted = false;
        ctx.active.push(key.clone());
        let res = self.shape_at(ctx, env, fenv, body, depth);
        ctx.active.pop();
        if !ctx.tainted {
            ctx.memo.insert(key, res);
        }
        ctx.tainted |= outer_tainted;
        res
    }

    /// The body of the user operator call `n(args)` and the scope it sees, where it is no
    /// recursive operator
    fn called(&self, env: &Env<'a>, n: &str, args: &'a [Ast]) -> Option<(&'a Ast, Env<'a>)> {
        if self.is_recursive_name(env, n) {
            return None;
        }
        self.user_call(env, n, args).ok().flatten()
    }

    /// Binds `SetMap` bound variables in `fenv` so inner names shadow outer parameters
    fn bind_set_map_fenv(fenv: &FormEnv, bounds: &'a [Bound]) -> FormEnv {
        let mut out = fenv.clone();
        for b in bounds {
            let elem =
                if !b.tuple && b.names.len() == 1 && matches!(b.set, Ast::Prefix("SUBSET", _)) {
                    ArgVal::Shape(SetShape::BuiltFlat)
                } else {
                    ArgVal::Shape(SetShape::Opaque)
                };
            for name in &b.names {
                out = fbind(&out, name, elem);
            }
        }
        out
    }

    /// Whether `s` is guaranteed to evaluate in TLC to a `SetEnumValue` (never `IntervalValue`
    /// or a lazy set) with no lazy filters (`UnionValue.union` only combines `SetEnumValue`s)
    fn is_built_set_enum(
        &self,
        ctx: &mut FormCtx<'_>,
        env: &Env<'a>,
        fenv: &FormEnv,
        s: &'a Ast,
        depth: u32,
    ) -> bool {
        if depth > MAX_FORM_DEPTH {
            ctx.tainted = true;
            return false;
        }
        let d = depth + 1;
        match s {
            Ast::SetEnum(_) => true,
            Ast::SetMap(_, bounds) => bounds
                .iter()
                .all(|b| self.shape_at(ctx, env, fenv, &b.set, d).is_clean_flat()),
            Ast::SetFilter(b, _) => self.shape_at(ctx, env, fenv, &b.set, d) == SetShape::BuiltFlat,
            Ast::Bin("\\", a, b) => {
                self.shape_at(ctx, env, fenv, a, d) == SetShape::BuiltFlat
                    && self.shape_at(ctx, env, fenv, b, d).is_clean_flat()
            }
            Ast::Bin("\\cap", a, b) => {
                let sa = self.shape_at(ctx, env, fenv, a, d);
                let sb = self.shape_at(ctx, env, fenv, b, d);
                (sa == SetShape::BuiltFlat && sb.is_clean_flat())
                    || (sb == SetShape::BuiltFlat && sa.is_clean_flat())
            }
            Ast::Prefix("UNION", inner) => self.union_is_built_set_enum(ctx, env, fenv, inner, d),
            Ast::Let(defs, body) => {
                let env2 = self.bind_let(env, defs);
                self.is_built_set_enum(ctx, &env2, fenv, body, d)
            }
            Ast::If(c, a, b) => match self.const_bool(env, fenv, c) {
                Some(true) => self.is_built_set_enum(ctx, env, fenv, a, d),
                Some(false) => self.is_built_set_enum(ctx, env, fenv, b, d),
                None => {
                    self.is_built_set_enum(ctx, env, fenv, a, d)
                        && self.is_built_set_enum(ctx, env, fenv, b, d)
                }
            },
            Ast::Case(arms, other) => {
                for (c, x) in arms {
                    match self.const_bool(env, fenv, c) {
                        Some(false) => continue,
                        Some(true) => return self.is_built_set_enum(ctx, env, fenv, x, d),
                        None => {
                            if !self.is_built_set_enum(ctx, env, fenv, x, d) {
                                return false;
                            }
                        }
                    }
                }
                other
                    .as_ref()
                    .is_some_and(|o| self.is_built_set_enum(ctx, env, fenv, o, d))
            }
            Ast::App(f, _) => {
                if let Ast::FuncCons(bs, body) = f.as_ref() {
                    let fenv2 = Self::bind_set_map_fenv(fenv, bs);
                    self.is_built_set_enum(ctx, env, &fenv2, body, d)
                } else {
                    false
                }
            }
            Ast::Field(r, field) => {
                if let Ast::Record(fs) = r.as_ref()
                    && let Some((_, x)) = fs.iter().find(|(k, _)| k == field)
                {
                    self.is_built_set_enum(ctx, env, fenv, x, d)
                } else {
                    false
                }
            }
            Ast::Ident(n) => {
                if flookup(fenv, n).is_some() {
                    return false;
                }
                match lookup(env, n) {
                    Some(Bind::Lazy(a, e2, _)) => self.is_built_set_enum(ctx, e2, &None, a, d),
                    Some(_) => false,
                    None if n == "BOOLEAN" => true,
                    None if matches!(self.consts.get(n), Some(Value::Set(_))) => true,
                    None => self
                        .spec_def(n)
                        .is_some_and(|def| self.is_built_set_enum(ctx, &None, &None, &def.body, d)),
                }
            }
            _ => false,
        }
    }

    /// Whether `UNION inner` is guaranteed to reduce eagerly in `UnionValue.union` to a
    /// `SetEnumValue`: `inner` is a `SetEnumValue` whose every element is a `SetEnumValue`
    fn union_is_built_set_enum(
        &self,
        ctx: &mut FormCtx<'_>,
        env: &Env<'a>,
        fenv: &FormEnv,
        inner: &'a Ast,
        depth: u32,
    ) -> bool {
        if depth > MAX_FORM_DEPTH {
            ctx.tainted = true;
            return false;
        }
        let d = depth + 1;
        match inner {
            Ast::SetEnum(xs) => xs
                .iter()
                .all(|x| self.is_built_set_enum(ctx, env, fenv, x, d)),
            Ast::SetMap(body, bounds) => {
                if !bounds
                    .iter()
                    .all(|b| self.shape_at(ctx, env, fenv, &b.set, d).is_clean_flat())
                {
                    return false;
                }
                let fenv2 = Self::bind_set_map_fenv(fenv, bounds);
                self.is_built_set_enum(ctx, env, &fenv2, body, d)
            }
            Ast::Let(defs, body) => {
                let env2 = self.bind_let(env, defs);
                self.union_is_built_set_enum(ctx, &env2, fenv, body, d)
            }
            Ast::If(c, a, b) => match self.const_bool(env, fenv, c) {
                Some(true) => self.union_is_built_set_enum(ctx, env, fenv, a, d),
                Some(false) => self.union_is_built_set_enum(ctx, env, fenv, b, d),
                None => {
                    self.union_is_built_set_enum(ctx, env, fenv, a, d)
                        && self.union_is_built_set_enum(ctx, env, fenv, b, d)
                }
            },
            Ast::Ident(n) => {
                if flookup(fenv, n).is_some() {
                    return false;
                }
                match lookup(env, n) {
                    Some(Bind::Lazy(a, e2, _)) => {
                        self.union_is_built_set_enum(ctx, e2, &None, a, d)
                    }
                    Some(_) => false,
                    None => self.spec_def(n).is_some_and(|def| {
                        self.union_is_built_set_enum(ctx, &None, &None, &def.body, d)
                    }),
                }
            }
            _ => false,
        }
    }

    /// Whether `s` is a clean flat set whose TLC enumerator yields each member once in TLC
    /// value order (excluding e.g. `SUBSET`, which enumerates by bitmask rather than set order)
    fn is_tlc_ordered_flat(
        &self,
        ctx: &mut FormCtx<'_>,
        env: &Env<'a>,
        fenv: &FormEnv,
        s: &'a Ast,
        depth: u32,
    ) -> bool {
        if depth > MAX_FORM_DEPTH {
            ctx.tainted = true;
            return false;
        }
        let d = depth + 1;
        match s {
            Ast::FuncSet(dom, cod) => {
                self.shape_at(ctx, env, fenv, dom, d).is_clean_flat()
                    && self.is_tlc_ordered_flat(ctx, env, fenv, cod, d)
            }
            Ast::Product(ps) => ps
                .iter()
                .all(|p| self.is_tlc_ordered_flat(ctx, env, fenv, p, d)),
            Ast::Let(defs, body) => {
                let env2 = self.bind_let(env, defs);
                self.is_tlc_ordered_flat(ctx, &env2, fenv, body, d)
            }
            Ast::If(c, a, b) => match self.const_bool(env, fenv, c) {
                Some(true) => self.is_tlc_ordered_flat(ctx, env, fenv, a, d),
                Some(false) => self.is_tlc_ordered_flat(ctx, env, fenv, b, d),
                None => {
                    self.is_tlc_ordered_flat(ctx, env, fenv, a, d)
                        && self.is_tlc_ordered_flat(ctx, env, fenv, b, d)
                }
            },
            Ast::Ident(n) => {
                if let Some(av) = flookup(fenv, n) {
                    return matches!(av, ArgVal::Shape(SetShape::BuiltFlat));
                }
                match lookup(env, n) {
                    Some(Bind::Lazy(a, e2, _)) => self.is_tlc_ordered_flat(ctx, e2, &None, a, d),
                    _ => self.shape_at(ctx, env, fenv, s, depth) == SetShape::BuiltFlat,
                }
            }
            _ => self.shape_at(ctx, env, fenv, s, depth) == SetShape::BuiltFlat,
        }
    }

    /// Classifies one component of `UNION inner` when it enumerates once in TLC value order
    fn elem_union_ordered(
        &self,
        ctx: &mut FormCtx<'_>,
        env: &Env<'a>,
        fenv: &FormEnv,
        s: &'a Ast,
        depth: u32,
    ) -> Option<UnionElem> {
        if depth > MAX_FORM_DEPTH {
            ctx.tainted = true;
            return None;
        }
        let d = depth + 1;
        if self.is_built_set_enum(ctx, env, fenv, s, depth) {
            return Some(UnionElem::SetEnum);
        }
        match s {
            Ast::Bin("..", ..) => Some(UnionElem::NonSetEnum),
            Ast::FuncSet(dom, cod)
                if self.shape_at(ctx, env, fenv, dom, d).is_clean_flat()
                    && self.is_tlc_ordered_flat(ctx, env, fenv, cod, d) =>
            {
                Some(UnionElem::NonSetEnum)
            }
            Ast::Product(ps)
                if ps
                    .iter()
                    .all(|p| self.is_tlc_ordered_flat(ctx, env, fenv, p, d)) =>
            {
                Some(UnionElem::NonSetEnum)
            }
            Ast::Let(defs, body) => {
                let env2 = self.bind_let(env, defs);
                self.elem_union_ordered(ctx, &env2, fenv, body, d)
            }
            Ast::If(c, a, b) => match self.const_bool(env, fenv, c) {
                Some(true) => self.elem_union_ordered(ctx, env, fenv, a, d),
                Some(false) => self.elem_union_ordered(ctx, env, fenv, b, d),
                None => {
                    let ea = self.elem_union_ordered(ctx, env, fenv, a, d)?;
                    let eb = self.elem_union_ordered(ctx, env, fenv, b, d)?;
                    Some(if ea == eb { ea } else { UnionElem::Mixed })
                }
            },
            // a call's body with its parameters' forms, as `shape_apply` reads it
            Ast::Apply(n, args) => {
                if self.is_recursive_name(env, n) {
                    return None;
                }
                let Some(Bind::Op(ps, ar, body, def_env)) = self.op_named(env, n) else {
                    return None;
                };
                if ps.len() != args.len() || ar.is_some_and(|xs| xs.iter().any(|&k| k > 0)) {
                    return None;
                }
                let mut fenv2 = None;
                for (p, a) in ps.iter().zip(args) {
                    let av = self.arg_val(ctx, env, fenv, a, d);
                    fenv2 = fbind(&fenv2, p, av);
                }
                self.elem_union_ordered(ctx, &def_env, &fenv2, body, d)
            }
            Ast::Ident(n) => {
                if flookup(fenv, n).is_some() {
                    return None;
                }
                match lookup(env, n) {
                    Some(Bind::Lazy(a, e2, _)) => self.elem_union_ordered(ctx, e2, &None, a, d),
                    Some(_) => None,
                    None => self
                        .spec_def(n)
                        .and_then(|def| self.elem_union_ordered(ctx, &None, &None, &def.body, d)),
                }
            }
            _ => None,
        }
    }

    /// Whether `inner` is a `SetEnumValue` whose components all enumerate once in TLC value order:
    /// `NonSetEnum` where at least one component is non-`SetEnumValue` (so a non-empty
    /// `UNION inner` stays a `UnionValue` in TLC), `Mixed` where that depends on the values an
    /// `IF` reads, and none otherwise
    fn union_inner_ordered(
        &self,
        ctx: &mut FormCtx<'_>,
        env: &Env<'a>,
        fenv: &FormEnv,
        inner: &'a Ast,
        depth: u32,
    ) -> Option<UnionElem> {
        if depth > MAX_FORM_DEPTH {
            ctx.tainted = true;
            return None;
        }
        let d = depth + 1;
        match inner {
            Ast::SetEnum(xs) => {
                let mut any_non_se = false;
                let mut any_mixed = false;
                for x in xs {
                    match self.elem_union_ordered(ctx, env, fenv, x, d)? {
                        UnionElem::NonSetEnum => any_non_se = true,
                        UnionElem::Mixed => any_mixed = true,
                        UnionElem::SetEnum => {}
                    }
                }
                if any_non_se {
                    Some(UnionElem::NonSetEnum)
                } else {
                    any_mixed.then_some(UnionElem::Mixed)
                }
            }
            Ast::SetMap(body, bounds) => {
                if !bounds
                    .iter()
                    .all(|b| self.shape_at(ctx, env, fenv, &b.set, d).is_clean_flat())
                {
                    return None;
                }
                let fenv2 = Self::bind_set_map_fenv(fenv, bounds);
                match self.elem_union_ordered(ctx, env, &fenv2, body, d)? {
                    UnionElem::SetEnum => None,
                    e => Some(e),
                }
            }
            Ast::Let(defs, body) => {
                let env2 = self.bind_let(env, defs);
                self.union_inner_ordered(ctx, &env2, fenv, body, d)
            }
            Ast::If(c, a, b) => match self.const_bool(env, fenv, c) {
                Some(true) => self.union_inner_ordered(ctx, env, fenv, a, d),
                Some(false) => self.union_inner_ordered(ctx, env, fenv, b, d),
                None => {
                    let ea = self.union_inner_ordered(ctx, env, fenv, a, d)?;
                    let eb = self.union_inner_ordered(ctx, env, fenv, b, d)?;
                    Some(if ea == eb { ea } else { UnionElem::Mixed })
                }
            },
            Ast::Ident(n) => {
                if flookup(fenv, n).is_some() {
                    return None;
                }
                match lookup(env, n) {
                    Some(Bind::Lazy(a, e2, _)) => self.union_inner_ordered(ctx, e2, &None, a, d),
                    Some(_) => None,
                    None => self
                        .spec_def(n)
                        .and_then(|def| self.union_inner_ordered(ctx, &None, &None, &def.body, d)),
                }
            }
            _ => None,
        }
    }

    /// For a constant `UNION inner` whose components' TLC classes depend on the values an `IF`
    /// reads (`UnionElem::Mixed`): whether some component is non-`SetEnumValue`, so TLC keeps a
    /// `UnionValue`, with each `IF` decided by evaluating its condition for each member of the
    /// set map's bound; none where that cannot be evaluated without effects
    fn union_class(&self, ctx: &mut FormCtx<'_>, env: &Env<'a>, inner: &'a Ast) -> Option<bool> {
        match inner {
            Ast::SetEnum(xs) => {
                let mut any = false;
                for x in xs {
                    any |= self.union_elem_class(ctx, env, x, 0)? == UnionElem::NonSetEnum;
                }
                Some(any)
            }
            Ast::SetMap(body, bounds) => {
                let [b] = bounds.as_slice() else {
                    return None;
                };
                let [name] = b.names.as_slice() else {
                    return None;
                };
                if b.tuple {
                    return None;
                }
                let V::C(set) = self.probe_const(ctx.br, env, &b.set)? else {
                    return None;
                };
                let mut any = false;
                for m in set.elems().ok()? {
                    let env2 = bind(env, name, Bind::Val(V::C(m)));
                    any |= self.union_elem_class(ctx, &env2, body, 0)? == UnionElem::NonSetEnum;
                }
                Some(any)
            }
            Ast::Let(defs, body) => {
                let env2 = self.bind_let(env, defs);
                self.union_class(ctx, &env2, body)
            }
            Ast::If(c, a, b) => match self.probe_const(ctx.br, env, c)? {
                V::C(Value::Bool(true)) => self.union_class(ctx, env, a),
                V::C(Value::Bool(false)) => self.union_class(ctx, env, b),
                _ => None,
            },
            Ast::Ident(n) => match lookup(env, n) {
                Some(Bind::Lazy(a, e2, _)) => self.union_class(ctx, e2, a),
                Some(_) => None,
                None => self
                    .spec_def(n)
                    .and_then(|def| self.union_class(ctx, &None, &def.body)),
            },
            _ => None,
        }
    }

    /// The TLC class of one component of a constant `UNION`, with every `IF` it takes decided
    /// by evaluating its condition; never `Mixed`
    fn union_elem_class(
        &self,
        ctx: &mut FormCtx<'_>,
        env: &Env<'a>,
        s: &'a Ast,
        depth: u32,
    ) -> Option<UnionElem> {
        if depth > MAX_FORM_DEPTH {
            return None;
        }
        let d = depth + 1;
        let e = match s {
            Ast::If(c, a, b) => match self.probe_const(ctx.br, env, c)? {
                V::C(Value::Bool(true)) => self.union_elem_class(ctx, env, a, d)?,
                V::C(Value::Bool(false)) => self.union_elem_class(ctx, env, b, d)?,
                _ => return None,
            },
            Ast::Let(defs, body) => {
                let env2 = self.bind_let(env, defs);
                self.union_elem_class(ctx, &env2, body, d)?
            }
            Ast::Apply(n, args) => {
                let (body, e2) = self.called(env, n, args)?;
                self.union_elem_class(ctx, &e2, body, d)?
            }
            Ast::Ident(n) => match lookup(env, n) {
                Some(Bind::Lazy(a, e2, _)) => self.union_elem_class(ctx, e2, a, d)?,
                _ => self.elem_union_ordered(ctx, env, &None, s, d)?,
            },
            _ => self.elem_union_ordered(ctx, env, &None, s, d)?,
        };
        (e != UnionElem::Mixed).then_some(e)
    }

    /// `e` evaluated at generation time in a probe of branch `br`: none where it reads the run,
    /// raises, adds checks, or leaves TLC's order of two values undecided
    fn probe_const(&self, br: &Cx, env: &Env<'a>, e: &'a Ast) -> Option<V> {
        let saved_undecided = UNDECIDED_ORDER.with(|u| u.borrow().clone());
        let mut probe = br.clone();
        let mark = (probe.checks.len(), probe.err_at.len());
        let (ev_res, used_rt) = self.pure_probe(|g| g.ev(&mut probe, env, e));
        let probe_undecided = UNDECIDED_ORDER.with(|u| {
            let now = u.borrow().clone();
            if saved_undecided.is_none() && now.is_some() {
                *u.borrow_mut() = None;
                true
            } else {
                false
            }
        });
        if used_rt
            || probe_undecided
            || probe.checks.len() != mark.0
            || probe.err_at.len() != mark.1
        {
            return None;
        }
        ev_res.ok()
    }

    /// Proves without listing members that the components of a `UnionValue` are strictly
    /// separated in TLC's order: each non-empty component holds functions on domains of one size,
    /// distinct components have distinct sizes, and TLC's order of the components (member count,
    /// then members) puts smaller sizes first, since `FcnRcdValue.compareTo` and
    /// `TupleValue.compareTo` compare domain sizes before anything else
    fn separated_by_domain_size(parts: &[Value]) -> bool {
        let mut comps: Vec<(usize, u128, &Value)> = Vec::with_capacity(parts.len());
        for p in parts {
            let Some(n) = p.count() else {
                return false;
            };
            if n == 0 {
                continue;
            }
            let Some(k) = Self::domain_size(p) else {
                return false;
            };
            comps.push((k, n, p));
        }
        // TLC's normalized inner set holds identical components once
        comps.sort_by_key(|c| c.0);
        comps.dedup_by(|later, earlier| later.0 == earlier.0 && later.2 == earlier.2);
        // equal counts compare first members, which differ in domain size first
        comps
            .windows(2)
            .all(|w| w[0].0 < w[1].0 && w[0].1 <= w[1].1)
    }

    /// The one domain size of every function in the non-empty set `p`, if it has one
    fn domain_size(p: &Value) -> Option<usize> {
        match p {
            Value::Lazy(s) => match &**s {
                Lazy::FunSet(dom, _) => usize::try_from(dom.count()?).ok(),
                _ => None,
            },
            Value::Set(xs) => {
                let mut size = None;
                for x in xs {
                    let k = match x {
                        Value::Seq(v, _) => v.len(),
                        Value::Fun(f, _) => f.len(),
                        _ => return None,
                    };
                    if size.is_some_and(|s| s != k) {
                        return None;
                    }
                    size = Some(k);
                }
                size
            }
            _ => None,
        }
    }

    /// Proves whether a constant `UNION inner` either builds an empty `SetEnumValue` (`BuiltFlat`)
    /// or is a `UnionValue` whose components are strictly separated in TLC's order (`LazyFlat`),
    /// so `UnionValue.elements()` yields the exact same members in the exact same order once each
    /// both before and after `UnionValue.convertAndCache()`
    fn union_lazy_flat_shape(
        &self,
        ctx: &mut FormCtx<'_>,
        env: &Env<'a>,
        fenv: &FormEnv,
        inner: &'a Ast,
        depth: u32,
    ) -> Option<SetShape> {
        if fenv.is_some() {
            return None;
        }
        let class = self.union_inner_ordered(ctx, env, fenv, inner, depth)?;
        let Some(V::C(c)) = self.probe_const(ctx.br, env, inner) else {
            return None;
        };
        let Ok(parts) = c.elems() else {
            return None;
        };
        if parts.is_empty() {
            // UnionValue.union({}) returns SetEnumValue({}), which is Reducible
            return Some(SetShape::BuiltFlat);
        }
        // where every component is a SetEnumValue, UnionValue.union builds one in its own order
        if class == UnionElem::Mixed && !self.union_class(ctx, env, inner)? {
            return None;
        }
        if Self::separated_by_domain_size(&parts) {
            return Some(SetShape::LazyFlat);
        }
        let mut total: u128 = 0;
        for p in &parts {
            let n = p.count()?;
            total = total.saturating_add(n);
            if total > MAX_UNION_ORDER_ELEMS {
                return None;
            }
        }
        let mut groups: Vec<Vec<Value>> = Vec::with_capacity(parts.len());
        let mut all_elems: Vec<Value> = Vec::with_capacity(total as usize);
        for p in &parts {
            let es = p.elems().ok()?;
            if es.is_empty() {
                continue;
            }
            let sorted = self.order.sort(&es)?;
            all_elems.extend(sorted.iter().cloned());
            groups.push(sorted);
        }
        if sort_stops(&all_elems, &self.order) {
            return None;
        }
        // ensure every element pair has a known TLC order before sorting component sets
        self.order.sort(&all_elems)?;
        // SetEnumValue.normalize() orders `inner`'s elements by (size, elements) and deduplicates
        let mut cmp_ok = true;
        groups.sort_by(|a, b| {
            a.len().cmp(&b.len()).then_with(|| {
                self.order.cmp_list(a, b).unwrap_or_else(|| {
                    cmp_ok = false;
                    Ordering::Equal
                })
            })
        });
        if !cmp_ok {
            return None;
        }
        groups.dedup();
        // strict separation in TLC order implies both zero repeats and identical enumeration order
        // before and after UnionValue.convertAndCache()
        for w in groups.windows(2) {
            let (Some(last), Some(first)) = (w[0].last(), w[1].first()) else {
                continue;
            };
            if self.order.cmp(last, first) != Some(Ordering::Less) {
                return None;
            }
        }
        Some(SetShape::LazyFlat)
    }
}
