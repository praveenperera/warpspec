//! How a claim's state words read as values, and when a value the run built matches them

use std::collections::HashMap;

use warpspec_abi::wire::claim;

use crate::error::{Fault, R};
use crate::value::{self, Atom, Budget, Value};

use crate::check::witness::{WitnessMismatch, check};

/// How a claim's state words read as the run's values
pub(crate) enum StateWords {
    /// One word per variable: a sign-extended TLC integer, or a high half of 1 (Boolean), 2
    /// (string) or 3 (model value) over a low half of 0/1 or the atom's startup rank
    Scalar(Vec<Atom>),
    /// Packed in the compiled layout
    Packed(PackedWords),
}

pub(crate) struct PackedWords {
    /// Every state the claim carries, decoded once when the claim was bound
    pub(crate) states: HashMap<Vec<u64>, Vec<Value>>,
    /// The variables whose words say nothing in a state the constraints drop or raise on
    pub(crate) unbuilt: Vec<u32>,
}

/// What became of a state once the constraints judged it
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Judged {
    Kept,
    /// Dropped, or raised on, which leaves the sets it holds as they are
    Left,
}

impl Judged {
    pub(super) fn of(admission: &claim::Admission) -> Self {
        match admission {
            claim::Admission::New | claim::Admission::Seen { .. } | claim::Admission::Visited => {
                Self::Kept
            }
            claim::Admission::Pruned | claim::Admission::BeforeInsertion => Self::Left,
        }
    }
}

impl StateWords {
    pub(super) fn decode(&self, words: &[u64]) -> R<Vec<Value>> {
        match self {
            Self::Scalar(atoms) => words.iter().map(|&w| word_value(atoms, w)).collect(),
            Self::Packed(packed) => (packed.states)
                .get(words)
                .cloned()
                .ok_or_else(|| WitnessMismatch::UnknownPackedState.into_fault()),
        }
    }

    /// Whether `values` are the complete state `words`, which was `judged`
    pub(super) fn matches<'a>(
        &self,
        budget: Budget<'_>,
        values: impl Iterator<Item = &'a Value>,
        words: &[u64],
        judged: Judged,
    ) -> R<bool> {
        let unbuilt = match (self, judged) {
            (Self::Packed(packed), Judged::Left) => packed.unbuilt.as_slice(),
            (Self::Scalar(_), _) | (_, Judged::Kept) => &[],
        };
        let says = |i: usize| !unbuilt.iter().any(|&u| u as usize == i);
        let decoded = self.decode(words)?;
        let mut count = 0;
        let values = (values.enumerate())
            .inspect(|_| count += 1)
            .filter_map(|(i, v)| says(i).then_some(v));
        let told = (decoded.iter().enumerate()).filter_map(|(i, v)| says(i).then_some(v));
        let same = matches_each(budget, values, told)?;
        Ok(same && count == decoded.len())
    }

    /// Whether `values`, some unassigned, are the incomplete state `state`: word by word for
    /// scalar words; a packed state is read only whole, so an incomplete one never matches
    pub(in crate::check) fn partial_matches(
        &self,
        budget: Budget<'_>,
        values: &[Option<Value>],
        state: &claim::PartialState,
    ) -> R<bool> {
        match self {
            Self::Scalar(atoms) => {
                if values.len() != state.words.len() {
                    return Ok(false);
                }
                for (v, w) in values.iter().zip(&state.words) {
                    if *v != w.map(|n| word_value(atoms, n)).transpose()? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Self::Packed(packed) => {
                let Some(words) = state.words.iter().copied().collect::<Option<Vec<u64>>>() else {
                    return Ok(false);
                };
                let Some(row) = packed.states.get(&words) else {
                    return Ok(false);
                };
                let Some(values) = values
                    .iter()
                    .map(Option::as_ref)
                    .collect::<Option<Vec<_>>>()
                else {
                    return Ok(false);
                };
                // a literal the replay holds in insertion order is still the decoded value
                replay_matches(budget, values.into_iter(), row)
            }
        }
    }
}

fn word_value(atoms: &[Atom], word: u64) -> R<Value> {
    let rank = word & u64::from(u32::MAX);
    let atom = || {
        atoms.get(rank as usize).cloned().ok_or_else(|| {
            WitnessMismatch::AtomRankOutOfBounds {
                rank,
                len: atoms.len(),
            }
            .into_fault()
        })
    };
    match word >> 32 {
        1 if rank <= 1 => Ok(Value::Bool(rank != 0)),
        2 => Ok(Value::Str(atom()?)),
        3 => Ok(Value::Model(atom()?)),
        _ => {
            let n = i64::from_ne_bytes(word.to_ne_bytes());
            check(i32::try_from(n).is_ok(), || {
                WitnessMismatch::ScalarIntOutOfRange { value: n }
            })?;
            Ok(Value::Int(n))
        }
    }
}

/// Replay can see a literal in insertion order before the search lists its members. An error
/// comparing them is no answer TLC gives, so it stops the replay as unsupported with the
/// comparison's own message rather than passing as a mismatch
pub(crate) fn replay_matches<'a>(
    budget: Budget<'_>,
    values: impl Iterator<Item = &'a Value>,
    decoded: &[Value],
) -> R<bool> {
    matches_each(budget, values, decoded.iter())
}

fn matches_each<'a, 'd>(
    budget: Budget<'_>,
    mut values: impl Iterator<Item = &'a Value>,
    decoded: impl Iterator<Item = &'d Value>,
) -> R<bool> {
    for expected in decoded {
        let Some(actual) = values.next() else {
            return Ok(false);
        };
        // the replayed value is a successor TLC has not fingerprinted, whose constraints still read
        // it as its step built it. The comparison lists only its receiver, the decoded value, and
        // the copy's scope undoes each function order it settles on either side
        let graph;
        let actual = if actual.has_opaque_lazy() {
            graph = actual.graph_copy(budget).map_err(|f| {
                Fault::unsupported(format!("a stored function whose conversion fails: {f}"))
            })?;
            &graph
        } else {
            actual
        };
        let same = if actual.needs_fingerprint_norm() {
            expected
                .with_print_copy(budget, |want, b| value::eq(want, actual, b))
                .map_err(|f| {
                    Fault::unsupported(format!(
                        "compiled evidence cannot be compared with the started interpreter: {f}"
                    ))
                })?
        } else {
            actual == expected
        };
        if !same {
            return Ok(false);
        }
    }
    Ok(values.next().is_none())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::{self, Lazy};
    /// Comparing a replayed successor with the compiled evidence leaves a lazy union it holds
    /// unlisted, as TLC has not converted it: a later walk still meets its repeats
    #[test]
    fn replay_compares_without_listing_a_union_in_place() {
        let b = Budget::TLC32_TEST;
        let ints = |xs: &[i64]| Value::set(xs.iter().copied().map(Value::Int).collect(), b, true);
        let cup = Value::Lazy(value::LazySet::new(Lazy::cup(
            ints(&[1, 2]).unwrap(),
            ints(&[2, 3]).unwrap(),
        )));
        let actual = [cup];
        assert!(super::replay_matches(b, actual.iter(), &[ints(&[1, 2, 3]).unwrap()]).unwrap());
        assert!(!super::replay_matches(b, actual.iter(), &[ints(&[1, 2]).unwrap()]).unwrap());
        let Value::Lazy(l) = &actual[0] else {
            panic!("a lazy union")
        };
        assert!(!l.converted());
    }

    /// Comparing leaves the order a step wrote a record in, which the constraints still read
    #[test]
    fn replay_compares_without_settling_a_records_order() {
        let b = Budget::TLC32_TEST;
        let names = value::Interner::with_order(["first", "last"].map(String::from));
        let (first, last) = (names.get("first").unwrap(), names.get("last").unwrap());
        let fields = |n| {
            vec![
                (last.clone(), Value::Int(n)),
                (first.clone(), Value::Int(1)),
            ]
        };
        let actual = [Value::written_record(fields(2), b).unwrap()];
        assert!(actual[0].needs_fingerprint_norm());
        let written = actual[0].fcn_spec();
        let decoded = |n| [Value::rec(fields(n), b).unwrap()];
        assert_ne!(decoded(2)[0].fcn_spec(), written);
        assert!(super::replay_matches(b, actual.iter(), &decoded(2)).unwrap());
        assert!(!super::replay_matches(b, actual.iter(), &decoded(3)).unwrap());
        assert_eq!(actual[0].fcn_spec(), written);
    }

    /// TLC cannot order members of different kinds, so the comparison has no answer to give
    #[test]
    fn replay_refuses_members_it_cannot_compare() {
        let b = Budget::TLC32_TEST;
        let mixed = vec![Value::Int(1), Value::Bool(true)];
        let actual = [Value::enumeration(mixed, b).unwrap()];
        let decoded = [Value::set(vec![Value::Int(1), Value::Int(2)], b, true).unwrap()];
        let r = super::replay_matches(b, actual.iter(), &decoded);
        assert!(matches!(r, Err(Fault::Unsupported(_))), "{r:?}");
    }

    #[test]
    fn replay_checks_the_members_of_unlisted_tuple_sets() {
        let b = Budget::TLC32_TEST;
        let tuple = |i| Value::seq(vec![Value::Int(i)], b).unwrap();
        let actual = [Value::enumeration(vec![tuple(2), tuple(1), tuple(2)], b).unwrap()];
        let listed = |i| Value::set(vec![tuple(1), tuple(i)], b, true).unwrap();
        assert_ne!(actual[0], listed(2));
        assert!(super::replay_matches(b, actual.iter(), &[listed(2)]).unwrap());
        assert!(!super::replay_matches(b, actual.iter(), &[listed(3)]).unwrap());
        assert!(!super::replay_matches(b, actual.iter(), &[]).unwrap());
    }

    #[test]
    fn a_packed_partial_state_matches_a_literal_in_insertion_order() {
        let b = Budget::TLC32_TEST;
        let tuple = |i| Value::seq(vec![Value::Int(i)], b).unwrap();
        let listed = |i| Value::set(vec![tuple(1), tuple(i)], b, true).unwrap();
        let words = super::StateWords::Packed(PackedWords {
            states: HashMap::from([(vec![7u64], vec![listed(2)])]),
            unbuilt: Vec::new(),
        });
        let state = |w: Option<u64>| super::claim::PartialState { words: vec![w] };
        let actual = Value::enumeration(vec![tuple(2), tuple(1), tuple(2)], b).unwrap();
        assert_ne!(actual, listed(2));
        assert!(
            words
                .partial_matches(b, &[Some(actual.clone())], &state(Some(7)))
                .unwrap()
        );
        assert!(
            !words
                .partial_matches(b, &[Some(actual.clone())], &state(Some(8)))
                .unwrap()
        );
        assert!(!words.partial_matches(b, &[None], &state(Some(7))).unwrap());
        assert!(
            !words
                .partial_matches(b, &[Some(actual)], &state(None))
                .unwrap()
        );
        assert!(
            !words
                .partial_matches(b, &[Some(listed(3))], &state(Some(7)))
                .unwrap()
        );
    }
}
