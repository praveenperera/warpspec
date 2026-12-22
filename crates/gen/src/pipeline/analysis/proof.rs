//! What TLC must do with a value before an operation answers, and the one check that the
//! analysis proved TLC does it within `-maxSetSize` and as the compiled value assumes
//!
//! The analysis and the specializer ask this module, never their own rule, whether a compiled
//! use may stand for TLC's: [`constructed`] answers for building a set, and [`require`] for the
//! other work an [`Operation`] names (converting a value as `TLCEval` does, growing a vector),
//! each from the facts the analysis attached to the value. A missing fact, an unknown class or an unproven count fails
//! closed with an [`Unproven`], which each caller turns into a typed decline before it produces
//! an answer: a compiled model never assumes TLC succeeded where nothing proved it

#![deny(clippy::wildcard_enum_match_arm)]

use warpspec_value::value_vec_limit;

use super::facts::{Count, Keys, SetClass, SetFacts};

/// The work an operation makes TLC do with a value
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Operation {
    /// `TLCEval`'s `convert`: `toSetEnum` of a set, `toFcnRcd` of a function. Only a value it
    /// hands back unchanged (a scalar, an enumeration) or converts with no vector it grows (an
    /// interval) is one the compiled value stands for
    Convert,
    /// One vector TLC grows to `entries` entries (`ValueVec.addElement`), such as `@@`'s
    /// merged domain or the elements `SelectSeq` keeps
    Grow(u64),
}

/// Why a compiled use may not stand for TLC's operation
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Unproven {
    /// A vector TLC grows may pass `limit` (`max(10, -maxSetSize)`) with `entries`, or with a
    /// count nothing bounds
    Size { entries: Option<u64>, limit: u64 },
    /// TLC changes the value's form, which the compiled value does not follow
    Form(&'static str),
}

/// What TLC holds after `TLCEval` of a value held as `f` says, where [`require`] proved the
/// conversion: an interval becomes a normalized enumeration, and anything else is unchanged
pub(crate) fn converted(f: &SetFacts) -> SetFacts {
    match f.class {
        SetClass::Interval | SetClass::Reducible => SetFacts {
            class: SetClass::Enumerated,
            ..*f
        },
        SetClass::Enumerated | SetClass::Lazy(_) | SetClass::Unknown => *f,
    }
}

/// The facts of a set TLC builds, where they prove every vector TLC grows building it stays
/// within `max(10, max_set_size)`; no facts proves nothing
pub(crate) fn constructed(
    facts: Option<&SetFacts>,
    max_set_size: u64,
) -> Result<SetFacts, Unproven> {
    let limit = value_vec_limit(max_set_size);
    match facts {
        Some(f) => match f.construction {
            Count::AtMost(n) if n <= limit => Ok(*f),
            Count::AtMost(n) => Err(Unproven::Size {
                entries: Some(n),
                limit,
            }),
            Count::Unknown => Err(Unproven::Size {
                entries: None,
                limit,
            }),
        },
        None => Err(Unproven::Size {
            entries: None,
            limit,
        }),
    }
}

/// Whether TLC does `op` with a value held as `facts` say within `max_set_size` and in the form
/// the compiled value assumes; no facts proves nothing
pub(crate) fn require(
    op: Operation,
    facts: Option<&SetFacts>,
    max_set_size: u64,
) -> Result<(), Unproven> {
    let limit = value_vec_limit(max_set_size);
    let unbounded = |entries: Count| Unproven::Size {
        entries: match entries {
            Count::AtMost(n) => Some(n),
            Count::Unknown => None,
        },
        limit,
    };
    match op {
        Operation::Grow(n) if n <= limit => Ok(()),
        Operation::Grow(n) => Err(unbounded(Count::AtMost(n))),
        Operation::Convert => {
            let Some(f) = facts else {
                return Err(Unproven::Form("TLCEval of a value nothing is known of"));
            };
            if *f == SetFacts::SCALAR {
                return Ok(());
            }
            match (f.class, f.keys) {
                // `SetEnumValue.toSetEnum` is the set itself, and `IntervalValue`'s preallocates
                (SetClass::Enumerated | SetClass::Interval | SetClass::Reducible, _) => Ok(()),
                (SetClass::Lazy(_), _) => Err(Unproven::Form(
                    "TLCEval of a set TLC keeps lazily, which it lists and may cache in place",
                )),
                (SetClass::Unknown, Keys::Listed { .. } | Keys::Unknown) => Err(Unproven::Form(
                    "TLCEval of a value whose class TLC may convert (a lazy set, an unbuilt \
                     function, a record or tuple it rebuilds as a function)",
                )),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pipeline::analysis::domain::Val;
    use warpspec_value::canon::{NameTable, OpError, Store, Tree, ops};

    fn ints(tree: &Tree, xs: &[i32]) -> Val {
        Val::Canon(ops::set::<_, OpError>(tree, xs.iter().map(|&i| tree.int(i)).collect()).unwrap())
    }

    #[test]
    fn missing_or_unknown_facts_fail_closed() {
        assert_eq!(
            constructed(None, 10),
            Err(Unproven::Size {
                entries: None,
                limit: 10
            })
        );
        assert!(require(Operation::Convert, None, 10).is_err());
        assert!(require(Operation::Convert, Some(&SetFacts::UNKNOWN), 10).is_err());
        assert!(constructed(Some(&SetFacts::UNKNOWN), 10).is_err());
    }

    #[test]
    fn vectors_fail_past_the_larger_of_ten_and_max_set_size() {
        // `@@` of a 10-element sequence and a new key 11 grows its domain vector to 11
        assert_eq!(
            require(Operation::Grow(11), None, 10),
            Err(Unproven::Size {
                entries: Some(11),
                limit: 10
            })
        );
        assert_eq!(require(Operation::Grow(10), None, 10), Ok(()));
        assert_eq!(require(Operation::Grow(10), None, 1), Ok(()));
        assert!(require(Operation::Grow(11), None, 1).is_err());
    }

    #[test]
    fn tlceval_stands_only_for_values_it_leaves_unconverted() {
        let tree = Tree::new(NameTable::new([]));
        let s = ints(&tree, &[1, 2]);
        let listed = SetFacts::listed(tree.sorts(), 2, &[], &s);
        assert_eq!(require(Operation::Convert, Some(&listed), 10), Ok(()));
        let interval = SetFacts::interval(&s);
        assert_eq!(require(Operation::Convert, Some(&interval), 10), Ok(()));
        assert_eq!(converted(&interval).class, SetClass::Enumerated);
        assert_eq!(
            require(Operation::Convert, Some(&SetFacts::SCALAR), 10),
            Ok(())
        );
        // a powerset and a lazy union are listed, and TLC may cache the listing in place
        let p = SetFacts::subset(&listed, None, &s);
        assert!(require(Operation::Convert, Some(&p), 10).is_err());
        let cup = SetFacts::union(tree.sorts(), &p, &p, None, &s);
        assert!(require(Operation::Convert, Some(&cup), 10).is_err());
        // a record TLC rebuilds as a function
        assert!(
            require(
                Operation::Convert,
                Some(&SetFacts::built(tree.sorts(), &[listed])),
                10
            )
            .is_err()
        );
    }
}
