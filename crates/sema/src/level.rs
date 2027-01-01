//! The level of a TLA+ expression, by one set of rules for every engine
//!
//! TLC asks two different questions about a formula's level, and each engine must ask the
//! one TLC asks where TLC asks it ([`LevelSemantics`]):
//!
//! - SANY's level of a syntax node (`SemanticNode.getLevel`), which TLC reads to split the
//!   SPECIFICATION and for `TLCCache`: a LET is the level of its body, and an operator's
//!   argument counts only where the operator's body uses it.
//! - TLC's bound on the level (`SymbolNodeValueLookupProvider.getLevelBound`), which decides
//!   what TLC evaluates once at startup, how `SpecProcessor.processConfigProps` sorts a
//!   PROPERTY's conjuncts and what `Liveness.astToLive` folds to a constant: every LET
//!   definition and every argument counts, a parameter bound in the context counts as its
//!   argument, and `ENABLED`, the action forms and the temporal operators are a fixed level
//!   whatever their operands.
//!
//! The rules live in [`LevelWalk`], once, over [`Form`]: what a node is to them. Each engine
//! only answers what a node is in its own representation ([`LevelHost`]); the lowered syntax
//! tree has one shared walker ([`AstHost`]), which asks its engine only what a name stands
//! for in its scope ([`AstLevelContext`]).

mod ast;
mod java;
mod lexical;
mod walk;

pub use ast::{AstHost, AstLevelContext, AstNode, Resolved, ast_level};
pub use java::{JavaOp, java_min_level, java_min_level_in, sany_ignores, sany_ignores_in};
pub use lexical::{Global, LexScope, ModuleLevels, ModuleNames, module_level};
pub use walk::{Form, LevelHost, LevelWalk, Unfold, level_of, reads_by_args};

use std::hash::Hash;

pub use warpspec_syntax::resolved::Level;

/// Which of TLC's two level questions a walk answers
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LevelSemantics {
    /// SANY's level of a syntax node (`SemanticNode.getLevel`): a LET is its body, a called
    /// operator's parameters stand for the call's arguments, so an argument the body never
    /// reads adds nothing, and `ENABLED`, `[A]_v`, `<<A>>_v`, a prime, `UNCHANGED` and
    /// `\cdot` take the most of their own level and their operands'. A formal parameter of
    /// the scope the walk starts in is a constant, whatever argument a run binds it to
    SanyLexical,
    /// TLC's bound on the level (`getLevelBound`): every LET definition counts, used or not,
    /// and every argument of a call, while the called body reads its parameters as
    /// constants; a parameter the context binds to an argument counts as that argument
    /// (`LazyValue`); `ENABLED` is a state level, the action forms an action level and the
    /// temporal forms a temporal level, without reading their operands; an operator TLC
    /// implements in Java counts at least its declared `minLevel` ([`java_min_level`]),
    /// where SANY reads the operator's TLA+ definition ([`JavaOp`])
    TlcBound,
}

/// How many definitions, arguments and bindings deep a level walk, or the translation of a
/// PROPERTY into TLC's liveness checks, unfolds names before it gives up, shared by every
/// engine so none gives up where another does not
pub const MAX_UNFOLD_DEPTH: u32 = 256;

/// How many definitions deep the split of the SPECIFICATION or a PROPERTY into the parts TLC
/// checks follows names before it refuses: TLC overflows its own stack on a recursive
/// definition there
pub const MAX_SPLIT_DEPTH: u32 = 64;

/// The level whose rank (0 constant, 1 state, 2 action, 3 temporal) is `r`, a rank past 3
/// being temporal
pub const fn from_rank(r: u8) -> Level {
    match r {
        0 => Level::Constant,
        1 => Level::State,
        2 => Level::Action,
        _ => Level::Temporal,
    }
}

/// The rank of `l`: 0 constant, 1 state, 2 action, 3 temporal
pub const fn rank(l: Level) -> u8 {
    match l {
        Level::Constant => 0,
        Level::State => 1,
        Level::Action => 2,
        Level::Temporal => 3,
    }
}

#[cfg(test)]
mod tests;
