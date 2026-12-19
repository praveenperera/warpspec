//! Runner models emitted with the ordered trace walk, each beside the spec and cfg it came
//! from; `ordered_family` is listed under a claim's string name, as a standalone runner lists
//! the model a claim request names
warpspec_host::models! {
    ordered_family as "1:0123abcd" => "ordered/ordered_family.rs",
    ordered_family_inv => "ordered/ordered_family_inv.rs",
    ordered_family_cut => "ordered/ordered_family_cut.rs",
    ordered_cut => "ordered/ordered_cut.rs",
    ordered_div => "ordered/ordered_div.rs",
    ordered_constraint_fault => "ordered/ordered_constraint_fault.rs",
    ordered_overflow => "ordered/ordered_overflow.rs",
}
