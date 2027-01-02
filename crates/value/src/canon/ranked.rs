//! Record fields in TLC's name order, and the walk TLC's record sets compare them by
//!
//! TLC's `SetOfRcdsValue` evaluates its field sets as written, then sorts the pairs by the
//! `UniqueString` rank of each name. Its `member` converts a candidate to a record, answers
//! FALSE where the field counts differ, and otherwise walks both ranked lists together: at each
//! index it compares the names, and only where they agree tests the field's value, stopping at
//! the first name mismatch, failed test or error. Its `equals` walks two products the same way.
//! A [`RankedFields`] holds one side of that walk, and [`RankedFields::lockstep`] is the plan of
//! the walk itself, which every engine that compiles a record-set test reads

use super::{Name, Read, Reader};

/// Fields keyed by distinct names of one name table, held in the names' rank order
#[derive(Clone, Debug)]
pub struct RankedFields<T> {
    fields: Vec<(Name, T)>,
}

/// Why fields cannot be ranked as TLC ranks them
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RankError {
    /// Two fields share this name
    Duplicate(String),
    /// The names belong to different tables, which no one order ranks
    Tables,
}

impl<T> RankedFields<T> {
    /// `fields`, evaluated in written order, sorted by their names' ranks
    pub fn new(mut fields: Vec<(Name, T)>) -> Result<Self, RankError> {
        if let Some(((first, _), rest)) = fields.split_first()
            && rest.iter().any(|(n, _)| n.table() != first.table())
        {
            return Err(RankError::Tables);
        }
        fields.sort_by(|(a, _), (b, _)| Reader.str_cmp(a, b));
        if let Some(w) = fields.windows(2).find(|w| w[0].0 == w[1].0) {
            return Err(RankError::Duplicate(w[0].0.as_str().to_owned()));
        }
        Ok(RankedFields { fields })
    }

    /// How many fields there are
    pub fn len(&self) -> usize {
        self.fields.len()
    }

    /// Whether there are no fields
    pub fn is_empty(&self) -> bool {
        self.fields.is_empty()
    }

    /// The fields in rank order
    pub fn iter(&self) -> impl Iterator<Item = (&Name, &T)> {
        self.fields.iter().map(|(n, v)| (n, v))
    }

    /// The same names, in the same order, with `f` of each field
    pub fn map<U>(self, mut f: impl FnMut(T) -> U) -> RankedFields<U> {
        let fields = self.fields.into_iter().map(|(n, v)| (n, f(v))).collect();
        RankedFields { fields }
    }

    /// The walk TLC makes testing the fields `candidate` against these, as `SetOfRcdsValue`
    /// does for membership and equality; an error where the two sides' names belong to
    /// different tables, which no one order ranks
    pub fn lockstep<'s, U>(
        &'s self,
        candidate: &'s RankedFields<U>,
    ) -> Result<Lockstep<'s, T, U>, RankError> {
        if let (Some((n, _)), Some((m, _))) = (self.fields.first(), candidate.fields.first())
            && n.table() != m.table()
        {
            return Err(RankError::Tables);
        }
        if self.len() != candidate.len() {
            return Ok(Lockstep::Lengths);
        }
        let mut prefix = Vec::with_capacity(self.len());
        for ((n, want), (m, have)) in self.fields.iter().zip(&candidate.fields) {
            if n != m {
                return Ok(Lockstep::Walk {
                    prefix,
                    end: WalkEnd::NameMismatch,
                });
            }
            prefix.push(Pair {
                name: n,
                want,
                have,
            });
        }
        Ok(Lockstep::Walk {
            prefix,
            end: WalkEnd::Matched,
        })
    }
}

/// One field both sides of a walk hold under the same name
#[derive(Debug)]
pub struct Pair<'s, T, U> {
    pub name: &'s Name,
    /// This side's field, such as the set a record set requires there
    pub want: &'s T,
    /// The candidate's field
    pub have: &'s U,
}

/// TLC's walk over two ranked field lists
#[derive(Debug)]
pub enum Lockstep<'s, T, U> {
    /// The lists differ in length: FALSE before any field is tested
    Lengths,
    /// The lists have the same length. TLC tests each pair of `prefix` in order, stopping
    /// at the first that fails or raises, and then answers as `end` says
    Walk {
        prefix: Vec<Pair<'s, T, U>>,
        end: WalkEnd,
    },
}

/// What a walk answers once every pair of its prefix passed
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WalkEnd {
    /// Every name agreed: TRUE
    Matched,
    /// The names differ right after the prefix: FALSE
    NameMismatch,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::canon::NameTable;

    #[test]
    fn fields_require_order_only_between_distinct_new_names() {
        use crate::canon::{Decline, MadeStrings};
        let t = NameTable::new(["known"]);
        let new = t.name("a1");
        let known = t.name("known");
        let fields = RankedFields::new(vec![(new.clone(), 1), (known.clone(), 2)]).unwrap();
        assert_eq!(fields.iter().next(), Some((&known, &2)));
        assert!(Reader.str_cmp(&new, &new).is_eq());
        assert_eq!(t.made_strings(), Ok(MadeStrings::Some));
        RankedFields::new(vec![(t.name("z1"), 1), (new, 2)]).unwrap();
        assert!(matches!(t.made_strings(), Err(Decline::NameOrder(_))));
    }

    #[test]
    fn a_walk_tests_the_matching_prefix_in_rank_order_then_ends() {
        // "b" is ranked before "a" and "c", as TLC interns them in that order
        let t = NameTable::new(["b", "c", "a"]);
        let n = |s: &str| t.name(s);
        let product = RankedFields::new(vec![(n("a"), 1), (n("b"), 2)]).unwrap();
        assert_eq!(
            product.iter().map(|(n, _)| n.as_str()).collect::<Vec<_>>(),
            ["b", "a"]
        );
        // the candidate's "b" is tested before the names differ at "c" against "a"
        let candidate = RankedFields::new(vec![(n("c"), 'x'), (n("b"), 'y')]).unwrap();
        match product.lockstep(&candidate).unwrap() {
            Lockstep::Walk { prefix, end } => {
                assert_eq!(end, WalkEnd::NameMismatch);
                let tested: Vec<_> = prefix
                    .iter()
                    .map(|p| (p.name.as_str(), *p.want, *p.have))
                    .collect();
                assert_eq!(tested, [("b", 2, 'y')]);
            }
            Lockstep::Lengths => panic!("same lengths"),
        }
        let same = RankedFields::new(vec![(n("a"), 'p'), (n("b"), 'q')]).unwrap();
        match product.lockstep(&same).unwrap() {
            Lockstep::Walk { prefix, end } => {
                assert_eq!(end, WalkEnd::Matched);
                assert_eq!(prefix.len(), 2);
            }
            Lockstep::Lengths => panic!("same lengths"),
        }
        let short = RankedFields::new(vec![(n("b"), 'y')]).unwrap();
        assert!(matches!(product.lockstep(&short), Ok(Lockstep::Lengths)));
    }

    #[test]
    fn duplicate_names_and_names_of_two_tables_are_refused() {
        let t = NameTable::new(["a"]);
        let u = NameTable::new(["b"]);
        assert_eq!(
            RankedFields::new(vec![(t.name("a"), 1), (t.name("a"), 2)]).err(),
            Some(RankError::Duplicate("a".into()))
        );
        assert_eq!(
            RankedFields::new(vec![(t.name("a"), 1), (u.name("b"), 2)]).err(),
            Some(RankError::Tables)
        );
        // each side ranked in its own table: no walk compares them
        let ours = RankedFields::new(vec![(t.name("a"), 1)]).unwrap();
        let theirs = RankedFields::new(vec![(u.name("b"), 'x')]).unwrap();
        assert!(matches!(ours.lockstep(&theirs), Err(RankError::Tables)));
    }
}
