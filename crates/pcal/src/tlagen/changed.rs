//! The variables an action leaves unchanged and the `UNCHANGED` lines that state them

use super::text::nspaces;
use crate::token::jlen;
use std::rc::Rc;

/// `x' = x` for a short name, else `UNCHANGED x`, as `GenIf` and `GenEither` write a single
/// unchanged variable
pub(super) fn single_unchanged(uc: &str) -> String {
    if jlen(uc) > 5 {
        format!("UNCHANGED {uc}")
    } else {
        format!("{uc}' = {uc}")
    }
}

/// pcal.trans's `Changed`: how many times each variable has been assigned so far in a step
#[derive(Clone, Debug)]
pub(super) struct Changed {
    count: Vec<i32>,
    vars: Rc<Vec<String>>,
}

fn wrap_unchanged<'s>(vars: impl Iterator<Item = &'s str>, ch: i32) -> Vec<String> {
    let mut sv = Vec::new();
    let mut s = String::new();
    let mut have_one = false;
    for one in vars {
        if have_one {
            s.push_str(", ");
        } else {
            have_one = true;
        }
        if jlen(&s) + jlen(one) > ch {
            if !s.is_empty() {
                sv.push(std::mem::take(&mut s));
            }
            s = one.to_string();
        } else {
            s.push_str(one);
        }
    }
    if !s.is_empty() {
        sv.push(s);
    }
    sv
}

impl Changed {
    /// `new Changed(vars)`: nothing assigned yet
    pub(super) fn new(vars: Rc<Vec<String>>) -> Self {
        Self {
            count: vec![0; vars.len()],
            vars,
        }
    }

    /// `IsChanged`
    pub(super) fn is_changed(&self, s: &str) -> bool {
        self.vars
            .iter()
            .position(|v| v == s)
            .is_some_and(|i| self.count[i] > 0)
    }

    /// `Merge`: the most assignments either saw
    pub(super) fn merge(&mut self, c: &Changed) {
        for (mine, theirs) in self.count.iter_mut().zip(&c.count) {
            *mine = (*mine).max(*theirs);
        }
    }

    /// `Set`: records an assignment to `v` and returns how many it has had, or 0 if `v` is
    /// not a variable
    pub(super) fn set(&mut self, v: &str) -> i32 {
        match self.vars.iter().position(|x| x == v) {
            Some(i) => {
                self.count[i] += 1;
                self.count[i]
            }
            None => 0,
        }
    }

    /// The variables this step leaves unchanged and, if `other` is given, that `other`
    /// changes
    pub(super) fn unchanged_vars<'s>(
        &'s self,
        other: Option<&'s Changed>,
    ) -> impl Iterator<Item = &'s str> {
        self.vars
            .iter()
            .enumerate()
            .filter(move |(i, _)| self.count[*i] == 0 && other.is_none_or(|c| c.count[*i] > 0))
            .map(|(_, v)| v.as_str())
    }

    /// `Unchanged()`: the unchanged variables, comma-separated
    pub(super) fn unchanged(&self) -> String {
        self.unchanged_vars(None).collect::<Vec<_>>().join(", ")
    }

    /// An IF branch leaves the variables changed only by its sibling unchanged.
    pub(super) fn branch_lines(&self, other: &Self, mut prefix: String, width: i32) -> Vec<String> {
        let vars = self.unchanged_vars(Some(other)).collect::<Vec<_>>();
        match vars.as_slice() {
            [] => Vec::new(),
            [one] => vec![format!("{prefix}{}", single_unchanged(one))],
            _ => {
                prefix.push_str("UNCHANGED << ");
                let indent = jlen(&prefix);
                let mut lines = wrap_unchanged(vars.into_iter(), width - indent);
                lines[0].insert_str(0, &prefix);
                for line in &mut lines[1..] {
                    line.insert_str(0, &nspaces(indent));
                }
                lines
                    .last_mut()
                    .expect("multiple variables")
                    .push_str(" >>");
                lines
            }
        }
    }

    /// `Unchanged(ch)`: the unchanged variables in lines of about `ch` characters. Like
    /// pcal.trans, every line but the last keeps its trailing `, `
    pub(super) fn unchanged_wrapped(&self, ch: i32) -> Vec<String> {
        wrap_unchanged(self.unchanged_vars(None), ch)
    }

    /// `NumUnchanged()`
    pub(super) fn num_unchanged(&self) -> usize {
        self.unchanged_vars(None).count()
    }
}
