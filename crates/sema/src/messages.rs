//! TLC's wording for the errors more than one engine raises

/// TLC's `TLC_STATE_NOT_COMPLETELY_SPECIFIED_LIVE`: an ENABLED search for `<<A>>_v` read
/// `variable` in `v` though A leaves it unassigned
pub fn subscript_unassigned(variable: &str) -> String {
    format!(
        "The action formula A appearing in a WF_v(A) or SF_v(A) operator does not specify the primed value of the variable {variable} occurring in the state formula v."
    )
}
