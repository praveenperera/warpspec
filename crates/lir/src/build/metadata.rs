//! The constants and liveness hooks that repeat a module's [`Meta`], checked against it

use super::error::{BuildError, BuildResult};
use super::names::is_non_live_model_hook;
use crate::ir::{Const, ConstVal, Int, Live, Meta, Ty};
use crate::meta::LiveEntry;

/// Validates that `live_state` and `live_step` exist inside `live.funcs` with the expected
/// liveness runner signatures.
pub(super) fn validate_live_hooks(live: &Live, words: u64) -> BuildResult<()> {
    for f in &live.funcs {
        if is_non_live_model_hook(&f.name) {
            return Err(BuildError::InvalidLiveness(format!(
                "liveness function `{}` may not use a safety/model hook name",
                f.name
            )));
        }
    }
    for entry in LiveEntry::ALL {
        let name = entry.name();
        let Some(f) = entry.of(live) else {
            return Err(BuildError::InvalidLiveness(format!(
                "lowered liveness module is missing `{name}`"
            )));
        };
        if !entry.matches(f, live, words) {
            return Err(BuildError::InvalidLiveness(format!(
                "`{name}` does not match the liveness runner signature"
            )));
        }
    }
    Ok(())
}

/// Validates that `val` matches `ty` recursively, including integer ranges and aggregate shapes.
pub fn const_val_matches_ty(val: &ConstVal, ty: &Ty) -> bool {
    match (val, ty) {
        (ConstVal::Int(v), Ty::Int(i)) => i.wrap(*v) == *v,
        (ConstVal::Bool(_), Ty::Bool) => true,
        (ConstVal::Array(vs), Ty::Array(elem, n)) => {
            vs.len() as u64 == *n && vs.iter().all(|v| const_val_matches_ty(v, elem))
        }
        (ConstVal::Tuple(vs), Ty::Tuple(ts)) => {
            vs.len() == ts.len() && vs.iter().zip(ts).all(|(v, t)| const_val_matches_ty(v, t))
        }
        _ => false,
    }
}

/// Validates that any explicit module constant mirroring a [`Meta`] field agrees with `meta`.
///
/// Returns `Err((const_name, const_ty))` on the first mismatch.
pub(crate) fn validate_meta_consts(consts: &[Const], meta: &Meta) -> Result<(), (String, Ty)> {
    for c in consts {
        let mismatch = match (c.name.as_str(), &c.value) {
            ("W", ConstVal::Int(v)) if meta.words > 0 => {
                c.ty != Ty::Int(Int::U64) || *v != i128::from(meta.words)
            }
            ("W", _) if meta.words > 0 => true,
            ("INIT_GENERATED", ConstVal::Int(v)) => {
                c.ty != Ty::Int(Int::U64) || *v != i128::from(meta.init_generated)
            }
            ("INIT_GENERATED", _) => true,
            // `INIT`, `INIT_PRUNED`, `INIT_AT`, `INVARIANT_NAMES`, `INIT_EVAL_ERROR`, and
            // `INIT_CONSTRAINT_ERROR` are owned by `Meta`, not `Module::consts` (and are not
            // registered as addressable constants).
            (
                "INIT"
                | "INIT_PRUNED"
                | "INIT_AT"
                | "INVARIANT_NAMES"
                | "INIT_EVAL_ERROR"
                | "INIT_GENERATION"
                | "INIT_CONSTRAINT_ERROR",
                _,
            ) => true,
            ("CHECK_DEADLOCK", ConstVal::Bool(b)) => *b != meta.check_deadlock,
            ("CHECK_DEADLOCK", _) => true,
            ("INV_EVAL_ERROR", ConstVal::Int(v)) => {
                c.ty != Ty::Int(Int::U32) || *v != i128::from(meta.inv_eval_error)
            }
            ("INV_EVAL_ERROR", _) => true,
            ("INV_OVERFLOW", ConstVal::Int(v)) => {
                c.ty != Ty::Int(Int::U32) || *v != i128::from(meta.inv_overflow)
            }
            ("INV_OVERFLOW", _) => true,
            ("VIEW", ConstVal::Bool(b)) => *b != meta.view,
            ("VIEW", _) => true,
            ("INIT_ERROR", ConstVal::Bool(b)) => *b != meta.view_init_error(),
            ("INIT_ERROR", _) => true,
            ("INV_ONE_CODE", ConstVal::Bool(b)) => *b != meta.inv_one_code,
            ("INV_ONE_CODE", _) => true,
            ("DENSE_KEY_BITS", ConstVal::Int(v)) => {
                c.ty != Ty::Int(Int::U32) || *v != i128::from(meta.dense_key_bits)
            }
            ("DENSE_KEY_BITS", _) => true,
            ("HAS_PRUNED_CHECKS", ConstVal::Bool(b)) => *b != meta.pruned_checks,
            ("HAS_PRUNED_CHECKS", _) => true,
            ("PRUNED_PROPERTY", ConstVal::Int(v)) if meta.pruned_lowered => {
                c.ty != Ty::Int(Int::U32) || *v != i128::from(meta.pruned_property)
            }
            ("PRUNED_PROPERTY", _) if meta.pruned_lowered => true,
            ("PRUNED_TRUNCATED", ConstVal::Int(v)) if meta.pruned_lowered => {
                c.ty != Ty::Int(Int::U32) || *v != i128::from(meta.pruned_truncated)
            }
            ("PRUNED_TRUNCATED", _) if meta.pruned_lowered => true,
            ("RT_ONE_WORKER", ConstVal::Bool(b)) => *b != meta.one_worker,
            ("RT_ONE_WORKER", _) => true,
            ("RT_PRINTS", ConstVal::Bool(b)) => *b != meta.prints,
            ("RT_PRINTS", _) => true,
            _ => false,
        };
        if mismatch {
            return Err((c.name.clone(), c.ty.clone()));
        }
    }
    Ok(())
}

pub(super) const SITE_COUNT: &str = "FAULT_SITE_COUNT";

pub(super) const ACTION_IDS: &str = "SLOT_ACTION_IDS";

pub(crate) fn declares_runner(consts: &[Const]) -> bool {
    consts
        .iter()
        .any(|c| matches!(c.name.as_str(), SITE_COUNT | ACTION_IDS))
}

pub(crate) fn runner_metadata(meta: &Meta) -> [Const; 2] {
    [
        Const {
            name: SITE_COUNT.into(),
            ty: Ty::Int(Int::U64),
            value: ConstVal::Int(meta.sites.len() as i128),
        },
        Const {
            name: ACTION_IDS.into(),
            ty: Ty::Array(
                Box::new(Ty::Int(Int::U32)),
                meta.tlc_action_ids.len() as u64,
            ),
            value: ConstVal::Array(
                meta.tlc_action_ids
                    .iter()
                    .map(|&id| ConstVal::Int(id.into()))
                    .collect(),
            ),
        },
    ]
}
