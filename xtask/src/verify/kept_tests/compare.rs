//! Which tests of an earlier commit are gone, no longer run, or expect less

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::slice;

use super::body::{Body, Weaker};
use super::inventory::{Entry, Inventory, TestId};
use crate::verify::release_record::Sha256Digest;

/// A test that does not protect what it did
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Problem {
    pub test: TestId,
    pub change: Change,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Change {
    /// No test is it now
    Deleted {
        /// The code it named that is gone too
        code: BTreeSet<String>,
    },
    /// It is there, under `now`, but something keeps it from running
    NotRun { now: TestId, by: String },
    /// It expects less than it did
    Weakened {
        now: TestId,
        how: Weaker,
        /// The digest of what it expects now
        now_sha256: Sha256Digest,
    },
}

impl fmt::Display for Problem {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let test = &self.test;
        match &self.change {
            Change::Deleted { code } => {
                write!(f, "DELETED {test}")?;
                if !code.is_empty() {
                    let names: Vec<_> = code.iter().map(String::as_str).collect();
                    write!(f, "\n    the code is gone: {}", names.join(", "))?;
                }
                Ok(())
            }
            Change::NotRun { now, by } => write!(f, "NOT RUN {test}: {by}, in {now}"),
            Change::Weakened {
                now,
                how,
                now_sha256,
            } => {
                write!(f, "WEAKENED {test}: ")?;
                let what = match how {
                    Weaker::AnswerBecameRefusal(_) => "an answer became a stop",
                    Weaker::OnlyLostRows { .. } => "it only lost checks",
                    Weaker::OtherRow { .. } => "another answer is tracked",
                };
                write!(f, "{what} (now {now}, {now_sha256})")?;
                match how {
                    Weaker::AnswerBecameRefusal(refused) => {
                        for refused in refused {
                            if !refused.inputs.is_empty() {
                                write!(f, "\n  of {}", refused.inputs.join(", "))?;
                            }
                            changed(f, &refused.gone, &refused.now)?;
                        }
                    }
                    Weaker::OnlyLostRows { gone } => changed(f, gone, &[])?,
                    Weaker::OtherRow { was, now } => {
                        changed(f, slice::from_ref(was), slice::from_ref(now))?;
                    }
                }
                Ok(())
            }
        }
    }
}

fn changed(f: &mut fmt::Formatter<'_>, gone: &[String], now: &[String]) -> fmt::Result {
    for (sign, rows) in [('-', gone), ('+', now)] {
        for row in rows {
            write!(f, "\n    {sign} {}", shorten(row))?;
        }
    }
    Ok(())
}

fn shorten(row: &str) -> String {
    const MOST: usize = 160;
    match row.char_indices().nth(MOST) {
        Some((at, _)) => format!("{}..", &row[..at]),
        None => row.to_owned(),
    }
}

/// Each test of `old` that `new` does not keep. `renamed` names tests whose history shows
/// another name
pub(super) fn problems(
    old: &Inventory,
    new: &Inventory,
    renamed: &BTreeMap<TestId, String>,
) -> Vec<Problem> {
    let pairs = pair(&old.tests, &new.tests, renamed);
    let tests = old.tests.iter().flat_map(|(id, was)| {
        let change = match pairs.get(id) {
            None => vec![Change::Deleted {
                code: (old.code.difference(&new.code))
                    .filter(|name| was.body.mentions(name))
                    .cloned()
                    .collect(),
            }],
            Some(now) => weaker(was, now, &new.tests[now]),
        };
        change.into_iter().map(move |change| (id, change))
    });
    // a helper may go, as the tests that called it are compared themselves
    let helpers = old.helpers.iter().flat_map(|(id, was)| {
        let now = new.helpers.get(id);
        now.and_then(|now| weakened(was, id, now))
            .map(|change| (id, change))
    });
    tests
        .chain(helpers)
        .map(|(test, change)| Problem {
            test: test.clone(),
            change,
        })
        .collect()
}

/// Finds what a test of the earlier commit may be now
type Candidates<'a, 'b> = &'b dyn Fn(&TestId, &Body) -> Vec<&'a TestId>;

fn weaker(was: &Entry, id: &TestId, now: &Entry) -> Vec<Change> {
    let not_run = was.runs.stopped_by(&now.runs).map(|by| Change::NotRun {
        now: id.clone(),
        by,
    });
    not_run.into_iter().chain(weakened(was, id, now)).collect()
}

fn weakened(was: &Entry, id: &TestId, now: &Entry) -> Option<Change> {
    was.body.weaker(&now.body).map(|how| Change::Weakened {
        now: id.clone(),
        how,
        now_sha256: now.body.digest(),
    })
}

/// Which test of `new` each test of `old` is now: the one in its place, else one with its
/// name, else one with the same body, else the one its history shows, else one that is an
/// edit of it
pub(super) fn pair<'a>(
    old: &'a BTreeMap<TestId, Entry>,
    new: &'a BTreeMap<TestId, Entry>,
    renamed: &BTreeMap<TestId, String>,
) -> BTreeMap<&'a TestId, &'a TestId> {
    let mut pairs: BTreeMap<&TestId, &TestId> = BTreeMap::new();
    for id in old.keys() {
        if let Some((now, _)) = new.get_key_value(id) {
            pairs.insert(id, now);
        }
    }
    let mut free: BTreeSet<&TestId> = new.keys().filter(|id| !old.contains_key(id)).collect();
    let mut by_name: BTreeMap<&str, Vec<&TestId>> = BTreeMap::new();
    let mut by_digest: BTreeMap<String, Vec<&TestId>> = BTreeMap::new();
    let mut by_literal: BTreeMap<&str, Vec<&TestId>> = BTreeMap::new();
    for id in &free {
        let body = &new[id].body;
        by_name.entry(id.name()).or_default().push(id);
        by_digest
            .entry(body.digest().to_string())
            .or_default()
            .push(id);
        for literal in body.literals() {
            by_literal.entry(literal).or_default().push(id);
        }
    }
    let none = Vec::new();
    let steps: [Candidates<'a, '_>; 4] = [
        &|id, _| by_name.get(id.name()).unwrap_or(&none).clone(),
        &|_, body| match body.is_empty() {
            true => Vec::new(),
            false => by_digest
                .get(&body.digest().to_string())
                .unwrap_or(&none)
                .clone(),
        },
        &|id, _| {
            renamed
                .get(id)
                .and_then(|name| by_name.get(name.as_str()))
                .unwrap_or(&none)
                .clone()
        },
        &|_, body| {
            let rarest = body.literals().into_iter().min_by_key(|literal| {
                let shared = by_literal.get(literal).map_or(0, Vec::len);
                (shared, literal.len())
            });
            rarest
                .and_then(|literal| by_literal.get(literal))
                .unwrap_or(&none)
                .iter()
                .copied()
                .filter(|now| body.is_edited_into(&new[now].body))
                .collect()
        },
    ];
    for step in steps {
        for (id, was) in old {
            if pairs.contains_key(id) {
                continue;
            }
            let found = step(id, &was.body)
                .into_iter()
                .filter(|now| free.contains(now))
                .max_by_key(|now| (new[now].body == was.body, shared_path(id, now)));
            if let Some(now) = found {
                free.remove(now);
                pairs.insert(id, now);
            }
        }
    }
    pairs
}

/// How much of their paths two tests share
fn shared_path(a: &TestId, b: &TestId) -> usize {
    let (a, b) = (a.to_string(), b.to_string());
    let front = a.split("::").zip(b.split("::")).take_while(|(a, b)| a == b);
    let back = a
        .rsplit("::")
        .zip(b.rsplit("::"))
        .take_while(|(a, b)| a == b);
    front.count() + back.count()
}
