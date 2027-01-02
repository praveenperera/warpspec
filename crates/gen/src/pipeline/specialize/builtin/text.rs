//! `ToString` of a value with few possible results

use warpspec_sema::hir::{BuiltinId, ExprId};
use warpspec_value::canon::{CanonValue, Node, OpError};

use super::super::{R, Spec, sorts};
use super::{comparison_is_total, unplanned};
use crate::pipeline::core_ir::CoreVal;

/// How many results a value known only at run time may have
const TEXTS: usize = 64;

impl<'a> Spec<'a> {
    /// The text of `v`. TLC orders strings by when it first saw each, so every text `v` can have
    /// has to be one startup saw. TLC writes a compound value by how it holds it, which the
    /// value does not tell
    pub(super) fn scalar_text(&mut self, v: &CoreVal, id: Option<ExprId>) -> R<CoreVal> {
        if let CoreVal::Static(c) = v {
            return match self.known_text(c)? {
                Some(text) => Ok(CoreVal::Static(text)),
                None => Err(unplanned(BuiltinId::ToString, id)),
            };
        }
        let shape = self.shape(v);
        let Some(values) = self.shapes.list(shape, TEXTS) else {
            return Err(unplanned(BuiltinId::ToString, id));
        };
        let mut texts = Vec::with_capacity(values.len());
        for value in values {
            let Some(text) = self.known_text(&value)? else {
                return Err(unplanned(BuiltinId::ToString, id));
            };
            texts.push((value, text));
        }
        if comparison_is_total(&sorts::of(v), self.types) {
            let table = self.op(self.tree.function(texts), id)?;
            return self.apply(CoreVal::Static(table), v.clone(), id);
        }
        // values of several kinds are keys of no one function
        let typed = |v: &CanonValue| matches!(v.node(), Node::Model(m) if m.model_type().is_some());
        if texts.iter().any(|(v, _)| typed(v)) {
            return Err(unplanned(BuiltinId::ToString, id));
        }
        self.text_of(v, &texts, id)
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
        match v.node() {
            Node::Bool(_) | Node::Int(_) | Node::Model(_) | Node::Str(_) => {}
            Node::Set(_) | Node::Seq(_) | Node::Rec(_) | Node::Fun(_) => return Ok(None),
        }
        let Some(name) = self.tree.names().get(&v.to_string()) else {
            return Ok(None);
        };
        let text = self.tree.str(name).map_err(OpError::from);
        self.op(text, None).map(Some)
    }
}
