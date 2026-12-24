//! Whether an effect may run where it is evaluated, and what defers it

/// Whether a builtin with an effect or a varying value (`Print`, `PrintT`, `TLCSet`,
/// `TLCGet`, `RandomElement`, `JavaTime`) may run
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Effects {
    /// It runs, as TLC runs it there
    Run,
    /// Evaluation TLC defers that the interpreter does in full, so the effect would run at
    /// another time or for values TLC never evaluates
    Deferred(Deferral),
}

/// What TLC evaluates later than the interpreter does
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Deferral {
    /// Checking a compiled witness before accepting its result
    Verification,
    /// The entries of a function built in full, which TLC builds lazily and evaluates only at
    /// the entries it applies, or once it must list them
    FunctionEntries,
    /// The predicate of a filter TLC keeps lazy (`{x \in S : P}` over a set it does not
    /// list), which TLC tests only on the members a later walk or membership test reaches,
    /// in that walk's order
    FilterPredicate,
    /// A liveness atom or a constant part of a temporal formula, which TLC evaluates as it
    /// builds the behavior graph and its tableau, at times the interpreter does not follow
    Liveness,
    /// The search over every state that checks the temporal PROPERTIES under a SYMMETRY once
    /// the search by orbits is done, which TLC never makes
    Unreduced,
}

impl Deferral {
    /// Where the effect stands, for the refusal
    pub fn site(self) -> &'static str {
        match self {
            Deferral::FunctionEntries => {
                "the entries of a function built in full, which TLC evaluates only at the entries it applies"
            }
            Deferral::FilterPredicate => {
                "the predicate of a filter TLC keeps lazy, which TLC tests only on the members a later use reaches"
            }
            Deferral::Liveness => {
                "a liveness atom or temporal formula, which TLC evaluates as it builds the behavior graph"
            }
            Deferral::Verification => "compiled witness verification",
            Deferral::Unreduced => {
                "the search over every state that checks the temporal PROPERTIES under a SYMMETRY, which TLC never makes"
            }
        }
    }
}
