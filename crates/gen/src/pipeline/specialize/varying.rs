//! Values whose shape varies between states
//!
//! No register form holds such a value, so it is held whole, as a handle into the run's arena,
//! whose operations are TLC's on any canonical value: they fail where TLC's do, and refuse what
//! TLC answers by how its heap holds a value. A value goes from a register to the arena and back
//! only by a conversion, which a run stops at where the sort asked for has no such value

use crate::pipeline::DeclineRule;
use std::collections::BTreeSet;
use std::rc::Rc;

use warpspec_abi::FaultCause;
use warpspec_sema::hir::ExprId;
use warpspec_sema::order::model_type;
use warpspec_value::canon::{CanonValue, Node, Tree};

use super::{R, Spec, is_set, sorts, unsupported};
use crate::pipeline::analysis::{ProvenShape, Shape};
use crate::pipeline::core_ir::{
    ArenaOp, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, FaultSiteId, Sort, Stmt,
};
use crate::pipeline::types::TrapReason;

/// Most members a set whose size no stored form bounds may have where TLC may list it, few
/// enough for the pairs of two such sets to stay below TLC's own limit
const LISTED_ROOM: u32 = 512;

/// The error of `Cardinality` for a value that is no set
pub(super) const NO_SET: &str = "Attempted to compute cardinality of a non-set";

/// Most members a set held whole may have for its subsets to be listed
const POWER_ROOM: u32 = 12;

/// Whether some part of the value `v` computes is held whole
pub(super) fn varies(v: &CoreVal) -> bool {
    matches!(v, CoreVal::Dynamic(_, sort) if sorts::has_dynamic(sort))
}

/// Every model value a run of `cfg` may name, none where startup kept one of its
/// constants in no canonical form
pub(super) fn model_values<'t>(
    tree: &Tree,
    cfg: impl Iterator<Item = Option<&'t CanonValue>>,
    made: &[String],
) -> Option<Rc<[CanonValue]>> {
    fn models(v: &CanonValue, out: &mut Vec<CanonValue>) {
        match v.node() {
            Node::Model(_) if out.contains(v) => {}
            Node::Model(_) => out.push(v.clone()),
            Node::Bool(_) | Node::Int(_) | Node::Str(_) => {}
            Node::Set(xs) | Node::Unsorted(xs) | Node::Seq(xs) => {
                xs.iter().for_each(|x| models(x, out))
            }
            Node::Rec(fs) => fs.iter().for_each(|(_, x)| models(x, out)),
            Node::Fun(kv) => kv.iter().for_each(|(k, x)| {
                models(k, out);
                models(x, out);
            }),
        }
    }
    let mut out = Vec::new();
    for v in cfg {
        models(v?, &mut out);
    }
    for name in made {
        models(&tree.model(tree.names().get(name)?).ok()?, &mut out);
    }
    Some(out.into())
}

/// The types of the model values a run may name, which TLC reads from their names. It stops
/// where it compares a typed one with one of another type, or with another kind of value
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ModelTypes {
    Untyped,
    /// One type, beside any untyped model values, which compare with typed ones
    One,
    Several,
}

impl ModelTypes {
    /// The types of `models` where they are known, or else of every name the spec states
    pub(super) fn of<'n>(
        models: Option<&[CanonValue]>,
        names: impl Iterator<Item = &'n String>,
    ) -> Self {
        let types: BTreeSet<char> = match models {
            Some(models) => (models.iter())
                .filter_map(|m| match m.node() {
                    Node::Model(m) => m.model_type(),
                    _ => None,
                })
                .collect(),
            None => names.filter_map(|n| model_type(n)).collect(),
        };
        match types.len() {
            0 => Self::Untyped,
            1 => Self::One,
            _ => Self::Several,
        }
    }

    pub(super) fn typed(self) -> bool {
        self != Self::Untyped
    }

    /// Whether comparing two model values may stop TLC
    pub(super) fn clash(self) -> bool {
        self == Self::Several
    }
}

impl Spec<'_> {
    /// Whether a value may be held whole here: the arena is the CPU runner's, and a VIEW's key
    /// is computed before there is one
    pub(super) fn has_arena(&self) -> bool {
        !self.input.request.target().is_gpu() && !self.raising.is_fingerprint()
    }

    /// How many members a set or sequence known at compile time may have to be listed as data
    pub(super) fn max_listed(&self) -> usize {
        self.facts.options().listed_room()
    }

    /// `v` in the sort `to`, stopping the run at `site` on a value it has no form for
    fn converted(&mut self, value: CoreVal, to: Sort, site: FaultSiteId) -> CoreVal {
        self.bind(CoreExpr::Convert { value, site }, to)
    }

    /// `v` in a register of sort `to`, whose values may be held whole where those of `v` are
    /// not, or the other way
    pub(super) fn convert(&mut self, v: CoreVal, to: &Sort, id: Option<ExprId>) -> CoreVal {
        let CoreVal::Dynamic(_, from) = &v else {
            return v;
        };
        if from == to || !(sorts::has_dynamic(from) || sorts::has_dynamic(to)) {
            return v;
        }
        let site = self.trap(
            TrapReason::OutsideUniverse,
            format!("a value of sort {from:?} as one of {to:?}"),
            id,
        );
        self.converted(v, to.clone(), site)
    }

    /// `v` held whole
    pub(super) fn whole(&mut self, v: CoreVal, id: Option<ExprId>) -> CoreVal {
        self.convert(v, &Sort::Dynamic, id)
    }

    /// The value `v` held whole as one of the kind `to`, TLC's error `label` for another
    pub(super) fn of_kind(
        &mut self,
        v: CoreVal,
        to: Sort,
        (cause, label): (FaultCause, String),
        id: Option<ExprId>,
    ) -> CoreVal {
        let site = self.site(cause, label, id);
        self.converted(v, to, site)
    }

    /// The values `stmts` compute with `v` in the sort `to`
    pub(super) fn arm_as(
        &mut self,
        stmts: Vec<Stmt>,
        v: CoreVal,
        to: &Sort,
    ) -> (Vec<Stmt>, CoreVal) {
        self.open();
        stmts.into_iter().for_each(|s| self.b.push(s));
        let v = self.convert(v, to, None);
        (self.close(), v)
    }

    /// `op` on the values `args`, each held whole but `SubSeq`'s bounds, with the TLC error
    /// cause owned by `op` where it fails
    pub(super) fn on_arena<const N: usize>(
        &mut self,
        op: ArenaOp,
        args: [CoreVal; N],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let error = (op.fault_cause(), format!("{op:?} of values TLC fails on"));
        self.on_arena_as(op, args, error, id)
    }

    /// [`Self::on_arena`] with the TLC error `cause` and `label` where it fails, for an operator
    /// that tests its operand as `op` does and raises an error of its own
    pub(super) fn on_arena_as<const N: usize>(
        &mut self,
        op: ArenaOp,
        args: [CoreVal; N],
        (cause, label): (FaultCause, String),
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if !self.has_arena() {
            return unsupported(
                DeclineRule::VaryingShape,
                format!("{op:?} of values of varying shape on this target"),
            );
        }
        let (wants, result) = op.sorts();
        let args: Vec<CoreVal> = args
            .into_iter()
            .zip(wants)
            .map(|(v, want)| self.convert(v, want, id))
            .collect();
        let site = self.site(cause, label, id);
        let held = self.functions;
        Ok(self.bind(
            CoreExpr::Arena {
                op,
                held,
                args,
                site,
            },
            result,
        ))
    }

    /// [`Self::on_arena`] where TLC may answer a value of another kind rather than fail, so a
    /// failure stops the run
    pub(super) fn on_arena_or_trap<const N: usize>(
        &mut self,
        op: ArenaOp,
        args: [CoreVal; N],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        self.raising(self.raising.entry(), |s| s.on_arena(op, args, id))
    }

    /// Whether the value `v` is a set
    pub(super) fn is_set(&mut self, v: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let known = match v {
            CoreVal::Static(c) => Some(is_set(c)),
            CoreVal::Dynamic(_, Sort::Set(_) | Sort::Bottom) => Some(true),
            CoreVal::Dynamic(
                _,
                Sort::Bool
                | Sort::Int
                | Sort::Str
                | Sort::Symbol
                | Sort::Model
                | Sort::Seq(_)
                | Sort::Tuple(_)
                | Sort::Variants(_)
                | Sort::Record(_)
                | Sort::Function { .. },
            ) => Some(false),
            CoreVal::Dynamic(_, Sort::Dynamic) => {
                let shape = self.shape(v);
                self.holds_sets(shape)
            }
        };
        match known {
            Some(known) => Ok(self.bool(known)),
            None => self.on_arena(ArenaOp::IsSet, [v.clone()], id),
        }
    }

    /// Whether the values of `shape` are sets, none where some may be and others not
    pub(super) fn holds_sets(&mut self, shape: ProvenShape) -> Option<bool> {
        let open = self.shapes.open(shape);
        match self.shapes.get(open) {
            Shape::Set { .. } => Some(true),
            Shape::Value(c) => Some(is_set(c)),
            Shape::Atoms(all) => {
                let sets = all.iter().filter(|c| is_set(c));
                match sets.count() {
                    0 => Some(false),
                    n if n == all.len() => Some(true),
                    _ => None,
                }
            }
            Shape::Int(_)
            | Shape::Seq { .. }
            | Shape::Tuple(_)
            | Shape::Records(_)
            | Shape::Fun { .. }
            | Shape::Map { .. } => Some(false),
            Shape::Bottom | Shape::Dynamic => None,
        }
    }

    /// How many members TLC may list of the set `v`, which a run holding more than the room
    /// for one no stored form bounds stops at
    pub(super) fn listed_most(&mut self, v: &CoreVal, id: Option<ExprId>) -> R<Option<u64>> {
        match self.most(v) {
            Some(n) => Ok(Some(n.into())),
            None if !self.has_arena() => Ok(None),
            None => self
                .no_more_than(v, LISTED_ROOM, id)
                .map(|()| Some(LISTED_ROOM.into())),
        }
    }

    fn no_more_than(&mut self, set: &CoreVal, room: u32, id: Option<ExprId>) -> R<()> {
        let n = match set {
            CoreVal::Dynamic(_, Sort::Set(_)) => {
                self.bind(CoreExpr::Unary(CoreUnOp::Card, set.clone()), Sort::Int)
            }
            CoreVal::Static(_) | CoreVal::Dynamic(..) => {
                self.on_arena(ArenaOp::SetSize, [set.clone()], id)?
            }
        };
        let max = CoreVal::Static(self.tree.int(room as i32));
        let fits = self.compare(CoreBinOp::Le, n, max, id)?;
        self.trap_unless(
            fits,
            TrapReason::SetCharge,
            "a set larger than the room for one of unknown size",
            id,
        )
    }

    /// `Cardinality(set)` of a value known only at run time. TLC raises the error of the module
    /// for a value that is no set, and the error of its comparison for one it fails to sort
    pub(super) fn cardinality(&mut self, set: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        match &set {
            CoreVal::Dynamic(_, Sort::Set(_)) => {
                Ok(self.bind(CoreExpr::Unary(CoreUnOp::Card, set), Sort::Int))
            }
            CoreVal::Static(_) | CoreVal::Dynamic(..) if self.always_sorted(&set) => {
                self.on_arena(ArenaOp::Card, [set], id)
            }
            CoreVal::Static(_) | CoreVal::Dynamic(..) => {
                let is_set = self.is_set(&set, id)?;
                self.check_printed(is_set, &set, NO_SET.into(), id)?;
                self.on_arena(ArenaOp::SetSize, [set], id)
            }
        }
    }

    /// `SUBSET v` of a set held whole
    pub(super) fn whole_power(&mut self, v: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        self.no_more_than(&v, POWER_ROOM, id)?;
        self.on_arena(ArenaOp::Power, [v], id)
    }

    /// Whether the value `x` held whole is a model value, which TLC finds in no set of
    /// integers, functions, tuples or records. One that may be typed stops the check: TLC
    /// fails to compare it
    fn is_model(&mut self, x: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if self.types.typed() {
            return unsupported(
                DeclineRule::IncomparableOperands,
                "a value of varying shape that may be a typed model value",
            );
        }
        let Some(models) = self.models.clone() else {
            return unsupported(
                DeclineRule::IncomparableOperands,
                "a value of varying shape where some constant has no canonical form",
            );
        };
        if models.is_empty() {
            return Ok(self.bool(false));
        }
        let models = self.op(self.tree.set(models.to_vec()), id)?;
        self.on_arena(ArenaOp::In, [x.clone(), CoreVal::Static(models)], id)
    }

    /// Whether `x` passes `test`, which no model value does
    pub(super) fn unless_model(
        &mut self,
        x: &CoreVal,
        id: Option<ExprId>,
        test: impl FnOnce(&mut Self) -> R<CoreVal>,
    ) -> R<CoreVal> {
        let model = self.is_model(x, id)?;
        let other = self.not(model);
        self.short(true, other, test)
    }

    /// `f` with `value` at `key`, which it lacks: a step of building a function over keys no
    /// stored form lists from the empty one
    pub(super) fn merged(
        &mut self,
        f: CoreVal,
        key: CoreVal,
        value: CoreVal,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        let one = self.on_arena(ArenaOp::Single, [key, value], id)?;
        self.on_arena(ArenaOp::Merge, [f, one], id)
    }

    /// `f[k]` where the function `f`, or a key its sort does not decide a register for, is
    /// held whole
    pub(super) fn whole_apply(&mut self, f: CoreVal, k: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        self.on_arena(ArenaOp::Apply, [f, k], id)
    }

    /// The key `k` in a register the function sort `f` takes keys in, none for one that has none
    pub(super) fn key_as(&mut self, f: &Sort, k: CoreVal, id: Option<ExprId>) -> Option<CoreVal> {
        let to = match f {
            Sort::Function { dom, .. } if **dom != Sort::Bottom => (**dom).clone(),
            Sort::Seq(_) | Sort::Tuple(_) => Sort::Int,
            Sort::Record(_) | Sort::Variants(_) => Sort::Str,
            _ => return None,
        };
        Some(self.convert(k, &to, id))
    }

    /// Whether `vs` can only be computed whole: they join to no register form, or to one TLC
    /// may fail to compare the values of
    pub(super) fn needs_arena(&self, vs: &[&CoreVal]) -> bool {
        if !self.has_arena() || all_known(vs) {
            return false;
        }
        let sort = sorts::join_all(vs.iter().map(|v| sorts::of(v)));
        !super::value::comparable(&sort, &sort, self.types)
    }

    /// The static integer `n` as a value
    pub(super) fn int(&self, n: usize) -> R<CoreVal> {
        i32::try_from(n)
            .map(|n| CoreVal::Static(self.tree.int(n)))
            .or_else(|_| unsupported(DeclineRule::LoweringCapacityLimit, "a count past 32 bits"))
    }
}

fn all_known(vs: &[&CoreVal]) -> bool {
    vs.iter().all(|v| matches!(v, CoreVal::Static(_)))
}
