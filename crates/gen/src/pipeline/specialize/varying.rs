//! Values whose shape varies between states
//!
//! No register form holds such a value, so it is held whole, as a handle into the run's arena,
//! whose operations are TLC's on any canonical value: they fail where TLC's do, and refuse what
//! TLC answers by how its heap holds a value. A value goes from a register to the arena and back
//! only by a conversion, which a run stops at where the sort asked for has no such value

use std::collections::BTreeSet;
use std::rc::Rc;

use warpspec_abi::FaultCause;
use warpspec_sema::hir::ExprId;
use warpspec_sema::order::model_type;
use warpspec_value::canon::{CanonValue, Node, Tree};

use super::{R, Raising, Spec, sorts, static_bool, unsupported};
use crate::pipeline::core_ir::{
    ArenaOp, CoreBinOp, CoreExpr, CoreUnOp, CoreVal, FaultSiteId, Sort, Stmt,
};
use crate::pipeline::types::TrapReason;

/// Most members a set whose size no stored form bounds may have where TLC may list it, few
/// enough for the pairs of two such sets to stay below TLC's own limit
const LISTED_ROOM: u32 = 512;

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
            Node::Unlisted(part) => models(part, out),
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

    /// `v` in the sort `to`, stopping the run at `site` on a value it has no form for
    fn converted(&mut self, value: CoreVal, to: Sort, site: FaultSiteId) -> CoreVal {
        let sorted = self.always_sorted(&value);
        let held = self.bind(CoreExpr::Convert { value, site }, to);
        if sorted {
            self.mark_sorted(&held);
        }
        held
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
        let raising = self.raising_on([&v], cause);
        let site = self.raising(raising, |s| s.site(cause, label, id));
        self.converted(v, to, site)
    }

    /// What an error of `cause` on the operands `vs` does. TLC sorts the sets in a value its
    /// message prints, and one it cannot sort raises the evaluator's error in place of a
    /// module's, which the point cannot tell apart at run time
    pub(super) fn raising_on<'v>(
        &mut self,
        vs: impl IntoIterator<Item = &'v CoreVal>,
        cause: FaultCause,
    ) -> Raising {
        let sorts =
            cause != FaultCause::ModuleError || vs.into_iter().all(|v| self.always_sorted(v));
        match sorts {
            true => self.raising,
            false => self.raising.entry(),
        }
    }

    /// The error of `cause` that TLC raises on `v`, or on sorting `v` to print it
    pub(super) fn fail_on<T>(
        &mut self,
        v: &CoreVal,
        cause: FaultCause,
        label: String,
        id: Option<ExprId>,
    ) -> R<T> {
        if cause != FaultCause::ModuleError || self.always_sorted(v) {
            return self.fail(cause, label, id);
        }
        if self.written_union {
            return self.raising(self.raising.entry(), |s| s.fail(cause, label, id));
        }
        self.sort_whole(v)?;
        self.fail(cause, label, id)
    }

    /// Raises [`Self::fail_on`]'s error where `ok` does not hold
    pub(super) fn check_on(
        &mut self,
        v: &CoreVal,
        ok: CoreVal,
        (cause, label): (FaultCause, String),
        id: Option<ExprId>,
    ) -> R<()> {
        if static_bool(&ok) == Some(false) {
            return self.fail_on(v, cause, label, id);
        }
        let raising = self.raising_on([v], cause);
        self.raising(raising, |s| s.check(ok, cause, label, id))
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
        self.on_arena_as(op, args, op.fault_cause(), id)
    }

    /// `f @@ g`, which fails on an operand that is no function as its module does and on two keys
    /// TLC cannot compare as the evaluator does
    pub(super) fn merge_whole(&mut self, [f, g]: [CoreVal; 2], id: Option<ExprId>) -> R<CoreVal> {
        for v in [&f, &g] {
            self.graph(v, id)?;
        }
        self.on_arena_as(ArenaOp::Merge, [f, g], FaultCause::EvalError, id)
    }

    /// `IsInjective(f)`, whose comparisons fail as the evaluator does
    pub(super) fn injective_whole(&mut self, f: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        self.graph(&f, id)?;
        self.on_arena_as(ArenaOp::IsInjective, [f], FaultCause::EvalError, id)
    }

    /// Raises the error of a module's method on `f` where it is no function
    fn graph(&mut self, f: &CoreVal, id: Option<ExprId>) -> R<()> {
        match sorts::of(f).is_function() {
            true => Ok(()),
            false => self
                .on_arena(ArenaOp::ModuleDomain, [f.clone()], id)
                .map(drop),
        }
    }

    fn on_arena_as<const N: usize>(
        &mut self,
        op: ArenaOp,
        args: [CoreVal; N],
        cause: FaultCause,
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        if !self.has_arena() {
            return unsupported(format!("{op:?} of values of varying shape on this target"));
        }
        let label = format!("{op:?} of values TLC fails on");
        if let Some(set) = self.set_for_function(op, &args, id)? {
            return self.fail_on(&set, cause, label, id);
        }
        let raising = self.raising_on(&args, cause);
        let site = self.raising(raising, |s| s.site(cause, label, id));
        Ok(self.on_arena_at(op, args.into(), site, id))
    }

    /// `op` on the values `args`, which goes to `site` where it fails
    fn on_arena_at(
        &mut self,
        op: ArenaOp,
        args: Vec<CoreVal>,
        site: FaultSiteId,
        id: Option<ExprId>,
    ) -> CoreVal {
        let (wants, result) = op.sorts();
        let args = args
            .into_iter()
            .zip(wants)
            .map(|(v, want)| self.convert(v, want, id))
            .collect();
        let held = self.functions;
        self.bind(
            CoreExpr::Arena {
                op,
                held,
                args,
                site,
            },
            result,
        )
    }

    /// The operand of the module method `op` that is a set where `op` takes only a function, once
    /// those TLC tests before it have passed
    fn set_for_function(
        &mut self,
        op: ArenaOp,
        args: &[CoreVal],
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let first = match op {
            ArenaOp::Len
            | ArenaOp::ModuleDomain
            | ArenaOp::Head
            | ArenaOp::Tail
            | ArenaOp::Append
            | ArenaOp::SubSeq
            | ArenaOp::IsInjective => None,
            ArenaOp::Concat => Some(ArenaOp::Len),
            ArenaOp::Merge => Some(ArenaOp::ModuleDomain),
            ArenaOp::Eq { .. }
            | ArenaOp::IsABag
            | ArenaOp::In
            | ArenaOp::SubsetEq
            | ArenaOp::IsEmptySet
            | ArenaOp::Combine(_)
            | ArenaOp::Flatten
            | ArenaOp::Power
            | ArenaOp::Unlisted
            | ArenaOp::SetSize
            | ArenaOp::First
            | ArenaOp::Domain
            | ArenaOp::TupleLen
            | ArenaOp::ProductArity(_)
            | ArenaOp::RecordKey
            | ArenaOp::Apply
            | ArenaOp::Except
            | ArenaOp::InNatSeq
            | ArenaOp::Card
            | ArenaOp::Single => return Ok(None),
        };
        if self.always_a_set(&args[0]) {
            return Ok(Some(args[0].clone()));
        }
        let Some(test) = first.filter(|_| self.always_a_set(&args[1])) else {
            return Ok(None);
        };
        self.on_arena(test, [args[0].clone()], id)?;
        Ok(Some(args[1].clone()))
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

    /// `Cardinality(set)` of a value known only at run time
    pub(super) fn cardinality(&mut self, set: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        match &set {
            CoreVal::Dynamic(_, Sort::Set(_)) => {
                Ok(self.bind(CoreExpr::Unary(CoreUnOp::Card, set), Sort::Int))
            }
            // only the sort of its members can fail on a set
            CoreVal::Static(_) | CoreVal::Dynamic(..) if self.always_a_set(&set) => {
                self.on_arena(ArenaOp::SetSize, [set], id)
            }
            CoreVal::Static(_) | CoreVal::Dynamic(..) => self.on_arena(ArenaOp::Card, [set], id),
        }
    }

    /// `SUBSET v` of a set held whole
    pub(super) fn whole_power(&mut self, v: CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        let raising = match self.always_sorted(&v) {
            true => self.raising,
            false => self.described_raising(),
        };
        self.raising(raising, |s| {
            s.as_written(vec![v.clone()], id, |s| {
                s.no_more_than(&v, POWER_ROOM, id)?;
                s.on_arena(ArenaOp::Power, [v], id)
            })
        })
    }

    /// Whether the value `x` held whole is a model value, which TLC finds in no set of
    /// integers, functions, tuples or records. One that may be typed stops the check: TLC
    /// fails to compare it
    fn is_model(&mut self, x: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if self.types.typed() {
            return unsupported("a value of varying shape that may be a typed model value");
        }
        let Some(models) = self.models.clone() else {
            return unsupported(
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
        // TLC compares no keys here, so two that clash only leave the arena without the function
        let label = "a function on keys with no order".into();
        let site = self.trap(TrapReason::OutsideUniverse, label, id);
        Ok(self.on_arena_at(ArenaOp::Merge, vec![f, one], site, id))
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
            .or_else(|_| unsupported("a count past 32 bits"))
    }
}

fn all_known(vs: &[&CoreVal]) -> bool {
    vs.iter().all(|v| matches!(v, CoreVal::Static(_)))
}
