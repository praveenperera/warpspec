//! What evaluating code may do, for every question an engine asks before it schedules, repeats,
//! reuses or compiles it, each read from the catalog facts of the built-ins the code reaches

use super::{CompilerEffect, Uses};
use crate::hir::{
    BuiltinId, CallFacts, CallHost, Expr, ExprKind, LetDefinitions, OpDef, OpId, Reached, VarId,
};
use std::collections::BTreeSet;

/// Whether computing code once more than TLC does changes a value or leaves something to see
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Repeat {
    always: bool,
    after_file_change: bool,
    draws: bool,
}

/// What a run holds that decides whether a repeated evaluation shows
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RepeatContext {
    /// The run may write a file or start a process, so a file may be read twice as two texts
    pub changes_files: bool,
    /// The run was given a seed, so one more draw shifts every later one
    pub seeded: bool,
    /// The code may make a string, which TLC ranks as it makes it, whatever it draws
    pub makes_strings: bool,
}

impl Repeat {
    /// Whether one more evaluation shows in `run`
    pub fn shows(self, run: RepeatContext) -> bool {
        self.always
            || self.after_file_change && run.changes_files
            || self.draws && (run.seeded || run.makes_strings)
    }
}

/// The ways of executing effects that compiled code would need
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct CompilerNeeds(u8);

impl CompilerNeeds {
    /// Whether the code reaches `effect`. [`CompilerEffect::Pure`] needs nothing
    pub fn has(self, effect: CompilerEffect) -> bool {
        self.0 & effect.bit() != 0
    }

    /// Whether the code reaches no effect at all
    pub fn is_empty(self) -> bool {
        self.0 == 0
    }
}

impl CompilerEffect {
    fn bit(self) -> u8 {
        match self {
            Self::Pure => 0,
            Self::ReadRegister => 1,
            Self::WriteRegister => 1 << 1,
            Self::Print => 1 << 2,
            Self::Draw => 1 << 3,
            Self::Unknown => 1 << 4,
        }
    }
}

/// What evaluating an expression or operator may do
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Reach {
    /// An effect or outside value TLC computes at the code's place in its startup order, so the
    /// code cannot be left to its first use
    pub startup_eager: bool,
    /// Whether an extra evaluation shows
    pub repeat: Repeat,
    /// A value that depends on the running check even where every argument is a constant
    pub per_use: bool,
    /// A write or process after which a file may hold something else
    pub changes_files: bool,
    /// What an engine's runtime must provide or permit
    pub uses: Uses,
    /// The state variables read, primed or not
    pub reads: BTreeSet<VarId>,
    /// An ENABLED or a temporal formula, whose value no single pair of states decides
    pub beyond_step: bool,
    /// A construct no engine evaluates
    pub unsupported: bool,
    /// What compiled code must represent or decline
    pub compiler: CompilerNeeds,
}

impl Reached for Reach {
    fn join(&mut self, other: &Self) {
        // every field is named, so a question added to the struct must be joined here
        let Self {
            startup_eager,
            repeat,
            per_use,
            changes_files,
            uses,
            reads,
            beyond_step,
            unsupported,
            compiler,
        } = other;
        self.startup_eager |= startup_eager;
        self.repeat = Repeat {
            always: self.repeat.always || repeat.always,
            after_file_change: self.repeat.after_file_change || repeat.after_file_change,
            draws: self.repeat.draws || repeat.draws,
        };
        self.per_use |= per_use;
        self.changes_files |= changes_files;
        self.uses = self.uses.with(*uses);
        self.reads.join(reads);
        self.beyond_step |= beyond_step;
        self.unsupported |= unsupported;
        self.compiler.0 |= compiler.0;
    }
}

impl Reach {
    /// What one built-in does by itself, whatever its arguments
    pub fn builtin(b: BuiltinId) -> Self {
        let facts = b.facts();
        let source = b.effect_source();
        let draws = b == BuiltinId::RandomElement;
        Self {
            startup_eager: source.is_some_and(|id| id.startup_eager()),
            repeat: Repeat {
                always: !draws && source.is_some_and(|id| id.shows_when_repeated(false)),
                after_file_change: !draws && source.is_some_and(|id| id.shows_when_repeated(true)),
                // without -seed TLC seeds RandomElement at random per run, so one more draw
                // shows only where a string it makes would be ranked in another place
                draws,
            },
            per_use: source.is_some_and(|id| id.per_use()),
            changes_files: source.is_some_and(|id| id.changes_files()),
            uses: facts.uses(),
            compiler: CompilerNeeds(facts.compiler().bit()),
            ..Self::default()
        }
    }

    /// Adds what every node written in `e` does by itself
    fn gather(&mut self, names: Option<(&crate::hir::Names, &[OpDef])>, e: &Expr) {
        self.join(&Self::of_node_in(names, e));
        e.each_child(&mut |child| self.gather(names, child));
    }

    fn of_node(e: &Expr) -> Self {
        Self::of_node_in(None, e)
    }

    fn of_node_in(names: Option<(&crate::hir::Names, &[OpDef])>, e: &Expr) -> Self {
        match &e.kind {
            ExprKind::Builtin(BuiltinId::TlcGet, _)
                if names.is_some_and(|(table, ops)| {
                    crate::run_constants::expr_is_static_run_constant_tlc_get(e, table, ops)
                }) =>
            {
                Self::default()
            }
            ExprKind::Builtin(b, _) => Self::builtin(*b),
            ExprKind::Var(v) | ExprKind::Primed(v) => Self {
                reads: BTreeSet::from([*v]),
                ..Self::default()
            },
            ExprKind::Enabled(_) | ExprKind::Temporal(..) => Self {
                beyond_step: true,
                ..Self::default()
            },
            ExprKind::Unsupported(_) => Self {
                unsupported: true,
                ..Self::default()
            },
            _ => Self::default(),
        }
    }
}

/// Every operator as written: each LET definition and each operator passed on counts where it is
/// stated, and each reference evaluates the body
#[derive(Clone, Copy, Debug)]
pub struct AsWritten;

impl CallHost for AsWritten {
    type Fact = Reach;

    fn direct(&self, e: &Expr) -> Reach {
        Reach::of_node(e)
    }

    fn unknown(&self) -> Reach {
        Reach::default()
    }

    fn enters(&self, _op: OpId) -> bool {
        true
    }

    fn lets(&self) -> LetDefinitions {
        LetDefinitions::Written
    }
}

/// The code a search evaluates once startup has run: a value startup kept is read and never
/// computed again, a LET definition counts where it is named, and an operator parameter may be
/// any operator the search passes
#[derive(Debug)]
pub struct InSearch<'p, K> {
    /// Name table and ops used to recognize statically-constant `TLCGet` keys as pure
    pub names: Option<(&'p crate::hir::Names, &'p [OpDef])>,
    /// Whether startup kept the operator's value
    pub kept: K,
    /// What the whole search may do, for a call the walk cannot follow
    pub whole: Reach,
}

impl<K: Fn(OpId) -> bool> CallHost for InSearch<'_, K> {
    type Fact = Reach;

    fn direct(&self, e: &Expr) -> Reach {
        Reach::of_node_in(self.names, e)
    }

    fn unknown(&self) -> Reach {
        self.whole.clone()
    }

    fn enters(&self, op: OpId) -> bool {
        !(self.kept)(op)
    }

    fn lets(&self) -> LetDefinitions {
        LetDefinitions::Named
    }
}

impl<'p> CallFacts<'p, AsWritten> {
    /// What each of `ops` may do as written
    pub fn written(ops: &'p [OpDef]) -> Self {
        Self::of(ops, AsWritten)
    }
}

impl<'p, K: Fn(OpId) -> bool> CallFacts<'p, InSearch<'p, K>> {
    /// What each of `ops` may do in a search of `roots`, where `kept` says which values startup
    /// left
    pub fn in_search(ops: &'p [OpDef], roots: &[&Expr], kept: K) -> Self {
        Self::in_search_with(None, ops, roots, kept)
    }

    /// Like [`Self::in_search`], recognizing statically constant run-constant `TLCGet` keys
    /// through `names` as pure.
    pub fn in_search_in(
        names: &'p crate::hir::Names,
        ops: &'p [OpDef],
        roots: &[&Expr],
        kept: K,
    ) -> Self {
        Self::in_search_with(Some((names, ops)), ops, roots, kept)
    }

    fn in_search_with(
        names: Option<(&'p crate::hir::Names, &'p [OpDef])>,
        ops: &'p [OpDef],
        roots: &[&Expr],
        kept: K,
    ) -> Self {
        let reached = crate::hir::reachable(ops, roots.iter().copied(), |op| !kept(op));
        let mut whole = Reach::default();
        roots.iter().for_each(|e| whole.gather(names, e));
        for (i, op) in ops.iter().enumerate() {
            if reached[i] && !kept(OpId::from_index(i)) {
                whole.gather(names, &op.body);
            }
        }
        Self::of(ops, InSearch { names, kept, whole })
    }
}

#[cfg(test)]
mod tests;
