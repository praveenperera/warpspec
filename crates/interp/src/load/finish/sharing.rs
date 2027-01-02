//! Which definitions build or read a function that other code can see. TLC keeps one object for
//! such a function, whose keys and order the first reader settles, so startup settles it in
//! declaration order before a worker can copy it unsettled
//!
//! [`SharingPlan`] decides this from [`ActiveCode`] alone. A definition nothing runs is not in
//! it, so its use of a function never counts. Whether a settled function can leave its machine
//! is decided per kept value by [`crate::snapshot`]

use std::collections::{HashMap, HashSet};

use warpspec_sema::evaluation::Constructor;
use warpspec_sema::hir::{BuiltinId, Expr, ExprId, ExprKind, OpDef, OpId};
use warpspec_sema::overrides::BagCheck;

use crate::reach::{ActiveCode, Activity, Reader, ops_reaching_expr};

/// What a definition does with functions over domains its text does not list
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sharing {
    /// Any function it builds is only applied to keys, or only its own unread value holds it, so
    /// each use reads its text and startup need not compute it
    Inline,
    /// It builds or reads a function another reader can see, so startup settles it in its place
    SharedLazy,
}

/// The [`Sharing`] of every definition, and what reads its value whole
pub(super) struct SharingPlan {
    sharing: Vec<Sharing>,
    uses: Vec<FunctionUse>,
}

impl SharingPlan {
    /// The plan of the code that runs, where startup computes the definitions `shows` picks in
    /// their place for what else they do
    pub(super) fn of(active: &ActiveCode<'_>, shows: impl Fn(OpId) -> bool) -> Self {
        let ops = active.ops();
        let uses = FunctionUse::of(active);
        let builders = Builders::of(ops, &uses);
        let built = ops_reaching_expr(ops, |e| builders.shares(e, ops));
        let read = active.read(shows);
        // the one object TLC keeps for a definition without parameters. A definition with some
        // builds its function anew for each call
        let kept: Vec<bool> = (ops.iter().zip(built.iter().zip(&read)))
            .map(|(op, (built, read))| *built && *read && op.params.is_empty())
            .collect();
        let reads_kept = ops_reaching_expr(
            ops,
            |e| matches!(e.kind, ExprKind::Call(id, _) | ExprKind::OpRef(id) if kept[id.index()]),
        );
        let sharing = (built.iter().zip(read).zip(reads_kept))
                .map(
                    |((built, read), reads_kept)| match (built, read || reads_kept) {
                        (true, true) => Sharing::SharedLazy,
                        (true, false) | (false, _) => Sharing::Inline,
                    },
                )
                .collect();
        Self { sharing, uses }
    }

    pub(super) fn sharing(&self, id: OpId) -> Sharing {
        self.sharing[id.index()]
    }

    /// The first code found that reads the definition's value whole, so that a function it
    /// holds is one other code can see. None where every use applies it to keys
    pub(super) fn whole_reader(&self, id: OpId) -> Option<Reader> {
        match self.uses[id.index()] {
            FunctionUse::KeysOnly => None,
            FunctionUse::Escapes(reader) => Some(reader),
        }
    }
}

/// How the code that runs uses what a definition without parameters holds
#[derive(Clone, Copy, PartialEq, Eq)]
enum FunctionUse {
    /// Applied to keys wherever it is named, or never named
    KeysOnly,
    /// Read whole by this code, and perhaps by more
    Escapes(Reader),
}

impl FunctionUse {
    /// The use of each definition, by id
    fn of(active: &ActiveCode<'_>) -> Vec<Self> {
        let mut uses: Vec<Self> = (0..active.ops().len())
            .map(|i| match active.activity(OpId::from_index(i)) {
                Activity::Root => Self::Escapes(Reader::Tlc),
                Activity::Used | Activity::Unread => Self::KeysOnly,
            })
            .collect();
        (active.readers()).for_each(|(reader, e)| Self::record(reader, e, &mut uses));
        uses
    }

    fn record(reader: Reader, e: &Expr, uses: &mut [Self]) {
        match &e.kind {
            ExprKind::App(target, keys) if matches!(&target.kind, ExprKind::Call(_, args) if args.is_empty()) =>
            {
                (keys.iter()).for_each(|key| Self::record(reader, key, uses));
            }
            _ => {
                if let ExprKind::Call(id, _) | ExprKind::OpRef(id) = e.kind
                    && let unseen @ Self::KeysOnly = &mut uses[id.index()]
                {
                    *unseen = Self::Escapes(reader);
                }
                e.each_child(&mut |child| Self::record(reader, child, uses));
            }
        }
    }
}

/// The function constructors whose function no other reader sees, or sees as its caller does
struct Builders {
    private: HashSet<ExprId>,
    /// For `Make(S) == [x \in S |-> ...]`, the parameter each call decides the domain by
    by_argument: HashMap<OpId, usize>,
}

impl Builders {
    fn of(ops: &[OpDef], uses: &[FunctionUse]) -> Self {
        let mut private = HashSet::new();
        let mut by_argument = HashMap::new();
        for (index, op) in ops.iter().enumerate() {
            // application alone needs the bound and the entry, not a shared graph. What its
            // bound and entry build is still read: a nested function may escape as a value
            if uses[index] == FunctionUse::KeysOnly
                && op.constant
                && !op.startup_reads_state
                && op.params.is_empty()
                && matches!(op.body.kind, ExprKind::FuncCons(..))
            {
                private.insert(op.body.id());
            }
            // the Java method lists its result, so the source constructor never makes a lambda
            if let ExprKind::Builtin(BuiltinId::BagMethod(BagCheck::Set), args) = &op.body.kind {
                private.insert(args.last().expect("Bags source body").id());
            }
            if let ExprKind::FuncCons(binds, _) = &op.body.kind
                && let [bind] = binds.as_slice()
                && let ExprKind::Local(slot) = bind.set.kind
                && slot.depth == 0
                && op.params.get(slot.idx as usize) == Some(&0)
            {
                private.insert(op.body.id());
                by_argument.insert(OpId::from_index(index), slot.idx as usize);
            }
        }
        Self {
            private,
            by_argument,
        }
    }

    /// Whether `e` itself builds a function another reader can see
    fn shares(&self, e: &Expr, ops: &[OpDef]) -> bool {
        match &e.kind {
            ExprKind::FuncCons(binds, _) => {
                !self.private.contains(&e.id()) && binds.iter().any(|b| !listed_bound(&b.set, ops))
            }
            ExprKind::Call(id, args) => self
                .by_argument
                .get(id)
                .is_some_and(|&index| args.get(index).is_none_or(|set| !listed_bound(set, ops))),
            ExprKind::OpRef(id) => self.by_argument.contains_key(id),
            _ => false,
        }
    }
}

/// A bound that needs no early evaluation, including a named enumeration or interval
fn listed_bound<'a>(mut set: &'a Expr, ops: &'a [OpDef]) -> bool {
    for _ in 0..=ops.len() {
        let ExprKind::Call(id, args) = &set.kind else {
            return Constructor::listed_bound(set);
        };
        let op = &ops[id.index()];
        if !args.is_empty() || op.recursive || op.rec_fn {
            return false;
        }
        set = &op.body;
    }
    false
}
