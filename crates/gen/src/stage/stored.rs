//! The record of how TLC holds the sets each state variable stores
//! (`warpspec_trace::gen_meta::StoredSets`). The generator settles it over the values its
//! staged Init and Next store, and a model reads each variable through it. A printed state
//! lists every set, so an evaluation over one after the check (`--explain-error`,
//! `--eval-alias`) installs the record the model's generation wrote and reads each variable
//! of the state through it, as the model read it: `s = 1..3` printed `{1, 2, 3}` is still the
//! interval TLC tests a model value against

use super::nested::NestedReps;
use super::{Gen, ScalarKind, V, VarSetRep};
use crate::univ::{R, Value};
use std::collections::{BTreeMap, HashSet};
use warpspec_trace::gen_meta::{PlaceKey, Places, ScalarBase, SetForm, StoredSets, VarSets};

/// The record's form of a set held as `rep`: one constant lazy set, which a printed state
/// lists and the record does not carry, is unknown, which a read stops on where TLC's form
/// decides the answer
fn set_form(rep: &VarSetRep) -> SetForm {
    match rep {
        VarSetRep::Empty | VarSetRep::Enum => SetForm::Listed,
        VarSetRep::Interval => SetForm::Interval,
        VarSetRep::EnumOrInterval => SetForm::EnumOrInterval,
        VarSetRep::Subset => SetForm::Subset,
        VarSetRep::EmptyOrSubset => SetForm::EmptyOrSubset,
        VarSetRep::EnumOrSubset(k) => SetForm::EnumOrSubset(match k {
            ScalarKind::Int => ScalarBase::Int,
            ScalarKind::Bool => ScalarBase::Bool,
            ScalarKind::Str => ScalarBase::Str,
            ScalarKind::TypedModel(c) => ScalarBase::TypedModel(*c),
        }),
        VarSetRep::Unknown | VarSetRep::ConstLazy(_) => SetForm::Unknown,
    }
}

/// The rep a set held in `form` is read as
fn var_set_rep(form: SetForm) -> VarSetRep {
    match form {
        SetForm::Listed => VarSetRep::Enum,
        SetForm::Interval => VarSetRep::Interval,
        SetForm::EnumOrInterval => VarSetRep::EnumOrInterval,
        SetForm::Subset => VarSetRep::Subset,
        SetForm::EmptyOrSubset => VarSetRep::EmptyOrSubset,
        SetForm::EnumOrSubset(b) => VarSetRep::EnumOrSubset(match b {
            ScalarBase::Int => ScalarKind::Int,
            ScalarBase::Bool => ScalarKind::Bool,
            ScalarBase::Str => ScalarKind::Str,
            ScalarBase::TypedModel(c) => ScalarKind::TypedModel(c),
        }),
        SetForm::Unknown => VarSetRep::Unknown,
    }
}

/// The record's places inside a variable's value
fn places(reps: &NestedReps) -> Places {
    match reps {
        NestedReps::Unwritten | NestedReps::Listed => Places::Listed,
        NestedReps::Set(r) => Places::Set(set_form(r)),
        NestedReps::Keys(ks) => {
            Places::Keys(ks.iter().map(|(k, r)| (place_key(k), places(r))).collect())
        }
        NestedReps::Unknown => Places::Unknown,
    }
}

/// The record's key for the place at `k`: a scalar as itself, any other value as the TLA+
/// text a state prints it as, which reads back as the same value
fn place_key(k: &Value) -> PlaceKey {
    match k {
        Value::Int(i) => PlaceKey::Int(*i),
        Value::Str(s) => PlaceKey::Str(s.to_string()),
        Value::Bool(b) => PlaceKey::Bool(*b),
        Value::Model(m) => PlaceKey::Model(m.to_string()),
        k => PlaceKey::Value(crate::layout::value(k).to_tla()),
    }
}

/// The nested reps the record's `places` are read as, keys sorted as `NestedReps` finds them
/// and read back with the cfg's model values `models`; a key that does not read back leaves
/// the places it keys unknown, which a read stops on
fn nested_reps(order: &super::TlcOrder, p: &Places, models: &HashSet<String>) -> NestedReps {
    match p {
        Places::Listed => NestedReps::Listed,
        Places::Set(form) => NestedReps::Set(var_set_rep(*form)),
        Places::Keys(ks) => {
            let read = ks
                .iter()
                .map(|(k, r)| {
                    let k = match k {
                        PlaceKey::Int(i) => Value::Int(*i),
                        PlaceKey::Str(s) => order.string(s.clone()),
                        PlaceKey::Bool(b) => Value::Bool(*b),
                        PlaceKey::Model(m) => order.model(m.clone()),
                        PlaceKey::Value(text) => {
                            crate::alias::parse_value(order, text, models).ok()?
                        }
                    };
                    Some((k, nested_reps(order, r, models)))
                })
                .collect::<Option<Vec<_>>>();
            match read {
                Some(mut ks) => {
                    ks.sort_by(|a, b| a.0.cmp(&b.0));
                    NestedReps::Keys(ks)
                }
                None => NestedReps::Unknown,
            }
        }
        Places::Unknown => NestedReps::Unknown,
    }
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// How TLC holds the sets each state variable stores, as the settled reps say, for every
    /// variable that does not hold only listed sets
    pub(crate) fn stored_sets(&self) -> StoredSets {
        self.vars
            .iter()
            .filter_map(|v| {
                let set = self.var_set_rep(v);
                let nested = self.var_nested_reps(v);
                if matches!(set, VarSetRep::Empty | VarSetRep::Enum) && nested.is_listed() {
                    return None;
                }
                let held = VarSets {
                    set: set_form(&set),
                    places: places(&nested),
                };
                Some((v.clone(), held))
            })
            .collect()
    }

    /// Reads each state variable as `sets`, the record the model's generation wrote, says
    /// TLC holds its sets
    pub(crate) fn hold_stored_sets(&self, sets: &StoredSets, models: &HashSet<String>) {
        let mut tops = self.var_set_reps.borrow_mut();
        let mut nested = self.var_nested_reps.borrow_mut();
        for (var, held) in sets {
            tops.insert(var.clone(), var_set_rep(held.set));
            nested.insert(var.clone(), nested_reps(&self.order, &held.places, models));
        }
    }

    /// State variable `var`'s value `cv`, as a printed state gives it, read as the model
    /// reads the variable: its sets tagged with how TLC holds them
    pub(crate) fn read_printed(&self, var: &str, cv: Value) -> R<V> {
        let x = self.tag_state_set(var, V::C(cv));
        self.tag_nested_sets(var, x)
    }

    /// The variables of a printed state `state`, each read as [`Gen::read_printed`] does, and
    /// those that cannot be, with why: the model stops only where it reads one, so an
    /// evaluation refuses only where it does
    pub(crate) fn read_printed_state<'s>(
        &self,
        state: impl IntoIterator<Item = (&'s String, &'s Value)>,
    ) -> Over {
        let mut out = Over::default();
        for (var, cv) in state {
            match self.read_printed(var, cv.clone()) {
                Ok(x) => {
                    out.vals.insert(var.clone(), x);
                }
                Err(why) => {
                    out.unreadable.insert(var.clone(), why);
                }
            }
        }
        out
    }
}

/// A known unprimed state staged as constants (from a printed state or the first action of
/// `\cdot`), with any variables that cannot be read as the model holds them left out of
/// `vals` and recorded in `unreadable` so reading one refuses
#[derive(Clone, Debug, Default)]
pub struct Over {
    pub vals: BTreeMap<String, V>,
    pub unreadable: BTreeMap<String, crate::univ::Fault>,
}

impl Over {
    /// A known state whose every variable is readable
    pub(crate) fn vals(vals: BTreeMap<String, V>) -> Self {
        Self {
            vals,
            unreadable: BTreeMap::new(),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::univ::Staged;
    use super::*;

    #[test]
    fn places_read_back_as_the_reps_they_record() {
        let reps = NestedReps::Keys(vec![
            (Value::Int(2), NestedReps::Set(VarSetRep::Interval)),
            (
                crate::stage::TlcOrder::default().string("a".into()),
                NestedReps::Set(VarSetRep::Subset),
            ),
        ]);
        let recorded = places(&reps);
        assert_eq!(
            recorded,
            Places::Keys(vec![
                (PlaceKey::Int(2), Places::Set(SetForm::Interval)),
                (PlaceKey::Str("a".into()), Places::Set(SetForm::Subset)),
            ])
        );
        assert!(nested_reps(&Default::default(), &recorded, &HashSet::new()).reads_as(&reps));
        // a place keyed by a set is carried as its text, which reads back as the set
        let keyed = NestedReps::Keys(vec![(
            Value::set_entries(vec![Value::Int(1)]),
            NestedReps::Set(VarSetRep::Subset),
        )]);
        let recorded = places(&keyed);
        assert_eq!(
            recorded,
            Places::Keys(vec![(
                PlaceKey::Value("{1}".into()),
                Places::Set(SetForm::Subset)
            )])
        );
        assert!(nested_reps(&Default::default(), &recorded, &HashSet::new()).reads_as(&keyed));
        // one constant lazy set is not carried, and reads as unknown
        assert_eq!(
            set_form(&VarSetRep::ConstLazy(Box::new(V::C(Value::set_entries(
                vec![]
            ))))),
            SetForm::Unknown
        );
    }
}
