//! What a local name stands for where an analysis reads the program, before any value is known

use std::rc::Rc;

use crate::hir::{Bind, Expr, ExprId, LetDef, LetGroup, LocalSlot};

/// A value a local name or an operator gives to every expression that reads it
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Named {
    within: ExprId,
    part: Part,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Part {
    Result,
    Slot(u32),
}

impl Named {
    /// What the definition or operator with the body `body` gives
    pub fn result(body: &Expr) -> Self {
        Self {
            within: body.id(),
            part: Part::Result,
        }
    }

    /// Parameter `slot` of the operator with the body `body`
    pub fn parameter(body: &Expr, slot: usize) -> Self {
        Self::slot(body.id(), slot as u32)
    }

    /// Name `slot` of the bound `bind`
    pub fn member(bind: &Bind, slot: usize) -> Self {
        Self::slot(bind.set.id(), slot as u32)
    }

    fn slot(within: ExprId, slot: u32) -> Self {
        Self {
            within,
            part: Part::Slot(slot),
        }
    }
}

/// The names one frame binds
#[derive(Clone, Copy)]
pub enum Names<'a> {
    Definitions(&'a LetGroup),
    /// The parameters of the operator with this body, of these arities
    Parameters(&'a Expr, &'a [u32]),
    Members(&'a Bind),
    /// Values the syntax does not tell apart
    Values,
}

/// The frames of local names around an expression, innermost first
#[derive(Clone, Default)]
pub struct Scope<'a>(Option<Rc<(Names<'a>, Scope<'a>)>>);

impl<'a> Scope<'a> {
    /// The frames within `names`
    pub fn push(&self, names: Names<'a>) -> Self {
        Self(Some(Rc::new((names, self.clone()))))
    }

    /// The frames within `frames` more of unknown values
    pub fn values(&self, frames: u32) -> Self {
        (0..frames).fold(self.clone(), |scope, _| scope.push(Names::Values))
    }

    fn at(&self, slot: LocalSlot) -> Option<(Names<'a>, &Self)> {
        let scope = (0..slot.depth).try_fold(self, |s, _| s.0.as_ref().map(|f| &f.1))?;
        scope.0.as_ref().map(|f| (f.0, scope))
    }

    /// The LET definition `slot` names, with the frames its group is the innermost of
    pub fn definition(&self, slot: LocalSlot) -> Option<(&'a LetDef, Self)> {
        match self.at(slot)? {
            (Names::Definitions(group), scope) => {
                let def = group.defs.get(slot.idx as usize)?;
                Some((def, scope.clone()))
            }
            (Names::Parameters(..) | Names::Members(_) | Names::Values, _) => None,
        }
    }

    /// The one value `slot` names wherever it is read, none for an operator and an unknown value
    pub fn named(&self, slot: LocalSlot) -> Option<Named> {
        let i = slot.idx as usize;
        match self.at(slot)?.0 {
            Names::Definitions(group) => {
                let def = group.defs.get(i)?;
                def.params.is_empty().then(|| Named::result(&def.body))
            }
            Names::Parameters(body, arities) => {
                (arities.get(i) == Some(&0)).then(|| Named::parameter(body, i))
            }
            Names::Members(bind) => Some(Named::member(bind, i)),
            Names::Values => None,
        }
    }

    /// Every definition of a LET group in scope
    pub fn definitions(&self) -> impl Iterator<Item = &'a LetDef> {
        std::iter::successors(self.0.as_deref(), |f| f.1.0.as_deref())
            .filter_map(|(names, _)| match names {
                Names::Definitions(group) => Some(group.defs.iter()),
                Names::Parameters(..) | Names::Members(_) | Names::Values => None,
            })
            .flatten()
    }
}
