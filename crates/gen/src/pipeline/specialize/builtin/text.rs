//! `ToString` of a scalar

use warpspec_sema::hir::{BuiltinId, ExprId};
use warpspec_value::canon::method::ValueMethod;
use warpspec_value::canon::{CanonValue, Node, OpError};

use super::super::{R, Spec, sorts};
use super::{comparison_is_total, unplanned};
use crate::pipeline::Sort;
use crate::pipeline::core_ir::CoreVal;

/// How many results a value known only at run time may have
const TEXTS: usize = 64;

impl<'a> Spec<'a> {
    /// The text of `v`, which may be a string startup never saw: what depends on the order of two
    /// such strings declines. TLC writes a compound value by how it holds it, which the value
    /// does not tell
    pub(super) fn scalar_text(&mut self, v: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let CoreVal::Static(c) = v {
            if !is_scalar(c) {
                return Err(unplanned(BuiltinId::ToString, id));
            }
            let text = self.tree.str(self.tree.names().name(&c.to_string()));
            return self
                .op(text.map_err(OpError::from), id)
                .map(CoreVal::Static);
        }
        let shape = self.shape(v);
        if let Some(values) = self.shapes.list(shape, TEXTS)
            && let Some(text) = self.listed_text(v, values, id)?
        {
            return Ok(text);
        }
        let scalar = matches!(
            sorts::of(v),
            Sort::Bool | Sort::Int | Sort::Str | Sort::Model | Sort::Dynamic
        );
        if !scalar || !self.has_arena() {
            return Err(unplanned(BuiltinId::ToString, id));
        }
        self.value_method(ValueMethod::ToString, v.clone(), id)
    }

    /// The text of `v`, which is one of `values`, none where a table does not tell it or startup
    /// did not see every text. The ranks of strings made here tell no order of TLC's, and a run's
    /// store declines where two strings it made are ordered
    fn listed_text(
        &mut self,
        v: &CoreVal,
        values: Vec<CanonValue>,
        id: Option<ExprId>,
    ) -> R<Option<CoreVal>> {
        let mut texts = Vec::with_capacity(values.len());
        for value in values {
            let Some(text) = self.known_text(&value)? else {
                return Ok(None);
            };
            texts.push((value, text));
        }
        if comparison_is_total(&sorts::of(v), self.types) {
            let table = self.op(self.tree.function(texts), id)?;
            return self.apply(CoreVal::Static(table), v.clone(), id).map(Some);
        }
        // values of several kinds are keys of no one function
        let typed = |v: &CanonValue| matches!(v.node(), Node::Model(m) if m.model_type().is_some());
        if texts.is_empty() || texts.iter().any(|(v, _)| typed(v)) {
            return Ok(None);
        }
        self.text_of(v, &texts, id).map(Some)
    }

    /// The text beside the value of `texts` that `v` is, which is one of them
    fn text_of(
        &mut self,
        v: &CoreVal,
        texts: &[(CanonValue, CanonValue)],
        id: Option<ExprId>,
    ) -> R<CoreVal> {
        match texts {
            [] => Err(unplanned(BuiltinId::ToString, id)),
            [(_, text)] => Ok(CoreVal::Static(text.clone())),
            [(value, text), rest @ ..] => {
                let here = self.eq(v.clone(), CoreVal::Static(value.clone()), id)?;
                self.cond(
                    here,
                    |_| Ok(CoreVal::Static(text.clone())),
                    |s| s.text_of(v, rest, id),
                )
            }
        }
    }

    /// The text TLC writes the scalar `v` as, none where startup saw no such string
    fn known_text(&mut self, v: &CanonValue) -> R<Option<CanonValue>> {
        let known = is_scalar(v).then(|| self.tree.names().get(&v.to_string()));
        let Some(name) = known.flatten() else {
            return Ok(None);
        };
        let text = self.tree.str(name).map_err(OpError::from);
        self.op(text, None).map(Some)
    }
}

/// Whether TLC writes `v` in one way whatever holds it
fn is_scalar(v: &CanonValue) -> bool {
    matches!(
        v.node(),
        Node::Bool(_) | Node::Int(_) | Node::Model(_) | Node::Str(_)
    )
}
