//! The action each edge of a liveness graph is named by

use std::collections::HashMap;
use std::num::NonZeroU32;

use crate::action::{Label, LabelArgs};
use crate::error::{Fault, R};
use crate::memory::{BudgetedVec, Gate, ReserveFailed};

/// A label by its place in [`EdgeLabels::distinct`], from 1
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LabelId(NonZeroU32);

/// The label of each edge by its number, none for an implicit stuttering step. Edges named
/// alike share one label, as a graph has far more edges than Next has actions
#[derive(Default)]
pub(crate) struct EdgeLabels {
    of_edge: BudgetedVec<Option<LabelId>>,
    distinct: BudgetedVec<Label>,
    /// The label each action's edges last took
    last: HashMap<u64, LabelId>,
}

impl EdgeLabels {
    pub fn get(&self, edge: usize) -> Option<&Label> {
        self.of_edge[edge].map(|id| self.label(id))
    }

    fn label(&self, LabelId(at): LabelId) -> &Label {
        &self.distinct[at.get() as usize - 1]
    }

    /// The bytes `edges` more edges grow the labels by, but for a label no edge had yet
    pub fn projected_growth(&self, edges: usize) -> u64 {
        self.of_edge.projected_growth(edges)
    }

    pub fn try_reserve_admitted(&mut self, edges: usize, gate: &Gate) -> Result<(), ReserveFailed> {
        self.of_edge.try_reserve_admitted(edges, gate)
    }

    /// Names the next edge
    pub fn push(&mut self, label: Option<Label>, gate: Option<&Gate>) -> R<()> {
        let id = label.map(|label| self.intern(label, gate)).transpose()?;
        self.of_edge
            .push(id, gate, || "liveness step labels".into())
    }

    fn intern(&mut self, label: Label, gate: Option<&Gate>) -> R<LabelId> {
        let split = label.split;
        if let Some(&id) = self.last.get(&split)
            && alike(self.label(id), &label)
        {
            return Ok(id);
        }
        self.distinct
            .push(label, gate, || "liveness step labels".into())?;
        let at = u32::try_from(self.distinct.len())
            .ok()
            .and_then(NonZeroU32::new)
            .ok_or_else(|| Fault::unsupported("a liveness graph of over 2^32 step labels"))?;
        let id = LabelId(at);
        self.last.insert(split, id);
        Ok(id)
    }
}

impl FromIterator<Option<Label>> for EdgeLabels {
    fn from_iter<I: IntoIterator<Item = Option<Label>>>(labels: I) -> Self {
        let mut of = Self::default();
        for label in labels {
            of.push(label, None)
                .expect("no memory gate refuses the label");
        }
        of
    }
}

/// Whether two labels name the same action called with arguments built alike
fn alike(a: &Label, b: &Label) -> bool {
    if a.shared(b) {
        return true;
    }
    let args = match (&a.args, &b.args) {
        (None, None) => true,
        (Some(LabelArgs::Values(a)), Some(LabelArgs::Values(b))) => {
            a.len() == b.len() && a.iter().zip(b.iter()).all(|(a, b)| a.identical(b))
        }
        (Some(LabelArgs::WithOperator(a)), Some(LabelArgs::WithOperator(b))) => a == b,
        (None | Some(LabelArgs::Values(_) | LabelArgs::WithOperator(_)), _) => false,
    };
    args && a.split == b.split && a.name == b.name
}

#[cfg(test)]
mod tests {
    use std::rc::Rc;

    use super::*;
    use crate::action::Called;
    use crate::value::Value;

    fn label(name: &str, args: &[i64], split: u64) -> Label {
        Label::new(Called {
            name: Rc::from(name),
            args: Some(LabelArgs::Values(
                args.iter().map(|&n| Value::Int(n)).collect(),
            )),
            split,
        })
    }

    #[test]
    fn edges_share_a_label_only_where_name_arguments_and_action_agree() {
        let named = [
            Some(label("Send", &[1], 0)),
            Some(label("Send", &[2], 1)),
            None,
            Some(label("Send", &[1], 0)),
            Some(label("Send", &[3], 0)),
            Some(label("Drop", &[3], 0)),
            Some(label("Send", &[2], 1)),
        ];
        let labels: EdgeLabels = named.iter().cloned().collect();
        let calls: Vec<_> = (0..named.len())
            .map(|e| {
                labels
                    .get(e)
                    .map(|l| (l.call().expect("arguments"), l.split))
            })
            .collect();
        let call = |text: &str, split| Some((text.to_string(), split));
        assert_eq!(
            calls,
            [
                call("Send(1)", 0),
                call("Send(2)", 1),
                None,
                call("Send(1)", 0),
                call("Send(3)", 0),
                call("Drop(3)", 0),
                call("Send(2)", 1),
            ]
        );
        assert_eq!(labels.distinct.len(), 4);
    }
}
