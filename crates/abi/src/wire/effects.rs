//! What a compiled search printed and set, as it proposes them to the check

use core::fmt;
use serde::de::{SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};
use std::string::String;
use std::vec::Vec;

/// One `Print` or `PrintT`: its values, each as TLC's one-line text. The check's printer joins
/// them and breaks them over lines
pub type PrintedValues = Vec<String>;

/// Reads lines with no room to spare in any, since a check holds all of them until it ends
fn exact<'de, D: Deserializer<'de>>(d: D) -> Result<Vec<PrintedValues>, D::Error> {
    struct Lines;

    impl<'de> Visitor<'de> for Lines {
        type Value = Vec<PrintedValues>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("printed lines")
        }

        fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
            let mut lines = Vec::new();
            while let Some(mut line) = seq.next_element::<PrintedValues>()? {
                line.shrink_to_fit();
                lines.push(line);
            }
            Ok(lines)
        }
    }

    d.deserialize_seq(Lines)
}

/// The prints a compiled search made past startup, in the order TLC's one worker makes them.
/// None of them has been shown: the check that accepts the search's claim prints them once
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProposedPrints {
    /// Those TLC makes before it counts the initial states
    #[serde(deserialize_with = "exact")]
    pub initial: Vec<PrintedValues>,
    /// Those it makes after, none for a search that stopped in Init
    pub search: Option<SearchPrints>,
}

/// The prints of a search past Init
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SearchPrints {
    #[serde(deserialize_with = "exact")]
    pub lines: Vec<PrintedValues>,
    /// Where in `lines` each level of a depth-first search starts, by the length in states of
    /// the behaviors it explores
    pub levels: Vec<(u64, u64)>,
}

/// What a compiled search did past startup. It happens once the check accepts the search's
/// claim, and never where it does not
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProposedEffects {
    /// The value the search left in each register it knows, by [`crate::RunRegister::key`] in
    /// ascending order
    pub registers: Vec<(i64, i64)>,
    /// The registers as Init left them, which every one of TLC's workers starts from, none for a
    /// search that stopped in Init
    pub after_init: Option<Vec<(i64, i64)>>,
    pub prints: ProposedPrints,
    pub rows: PathRows,
}

/// What the rows of the claim's path started from
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "snake_case")]
pub enum PathRows {
    /// The search does not say, or its claim has no path
    #[default]
    Unsaid,
    /// The registers Init left: no row calls TLC's runtime operators
    Alike,
    /// Each row, in order
    Each(Vec<RowInputs>),
}

/// What TLC's one worker had done before it expanded a row, as far as the row can tell. A
/// check that walks the claim's path again starts each of its rows from these
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RowInputs {
    /// The value of each register the search knows, by [`crate::RunRegister::key`]
    pub registers: Vec<(i64, i64)>,
    /// The kept successors that the row found first and that come before the path's own, whose
    /// invariants TLC checked in between
    pub earlier: Vec<u64>,
}

impl ProposedPrints {
    pub fn is_empty(&self) -> bool {
        self.initial.is_empty() && self.search.as_ref().is_none_or(|s| s.lines.is_empty())
    }

    /// These prints, of a search that got past Init
    pub fn past_init(mut self) -> Self {
        self.search.get_or_insert_default();
        self
    }
}

#[cfg(test)]
mod tests {
    use super::ProposedPrints;

    #[test]
    fn held_lines_keep_no_spare_room() {
        let text = r#"{"initial":[["1"]],"search":{"lines":[["a","b"],["c"]],"levels":[]}}"#;
        let prints: ProposedPrints = serde_json::from_str(text).unwrap();
        assert_eq!(serde_json::to_string(&prints).unwrap(), text);
        let search = prints.search.unwrap();
        let room = [&prints.initial, &search.lines].map(|lines| {
            lines
                .iter()
                .map(|line| (line.len(), line.capacity()))
                .collect::<std::vec::Vec<_>>()
        });
        assert_eq!(room, [[(1, 1)].to_vec(), [(2, 2), (1, 1)].to_vec()]);
    }
}
