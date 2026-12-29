//! Startup can leave constructors for the operation that consumes them.

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, Decline, End};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn captured_record_with_an_interval_function() {
    Case::new(
        "Capture",
        r#"EXTENDS Naturals
VARIABLE x
R == [k : 1..2]
Init == x = 0
Next == \E a \in [v : [1..2 -> 1..2]] : x' = a.v[1]
Inv == x = 0 \/ [k |-> x] \in R"#,
        CFG,
    )
    .compiles(End::Pass, (3, 13, 2));
}

#[test]
fn walk_a_product_and_test_record_and_function_membership() {
    Case::new(
        "Pairs",
        r#"EXTENDS Naturals
VARIABLE x
PairsSet == (1..2) \X (1..2)
Rows == [k : PairsSet]
Maps == [1..2 -> 1..2]
Init == x = <<1, 1>>
Next == x' \in PairsSet
Inv == [k |-> x] \in Rows /\ x \in Maps"#,
        CFG,
    )
    .compiles(End::Pass, (4, 17, 2));
}

#[test]
fn the_last_product_coordinate_varies_first() {
    Case::new(
        "Ordered",
        r#"EXTENDS Naturals
VARIABLE x
Pairs == (1..2) \X (1..2)
Init == x = <<1, 1>>
Next == x' \in Pairs
Inv == x[2] = 1"#,
        CFG,
    )
    .compiles(parity::violated("Inv"), (2, 3, 2));
}

#[test]
fn listed_string_function_in_a_tuple() {
    Case::new(
        "Capacity",
        r#"EXTENDS TLC
VARIABLE x
Sizes == "a" :> 1 @@ "b" :> 2
Tables == <<Sizes>>
Init == x = 1
Next == x' = Tables[1]["b"]
Inv == x \in {1, 2}"#,
        CFG,
    )
    .compiles(End::Pass, (2, 3, 2));
}

#[test]
fn a_startup_print_cannot_be_replayed() {
    Case::new(
        "PrintOnce",
        r#"EXTENDS TLC, Naturals
VARIABLE x
Rows == [k : Print(1, 1..2)]
Init == x = 1
Next == x' = x
Inv == [k |-> x] \in Rows"#,
        CFG,
    )
    .declines(End::Pass, (1, 2, 1), Decline::Startup);
}

#[test]
fn a_record_set_must_not_force_a_nested_filter() {
    // Only <<2, 1>> is tested. Enumerating the field set would divide by zero.
    Case::new(
        "Deferred",
        r#"EXTENDS Naturals
VARIABLE x
Rows == [k : {p \in (1..2) \X (1..2) : 1 \div (p[1] - 1) = 1}]
Init == x = <<2, 1>>
Next == x' = x
Inv == [k |-> x] \in Rows"#,
        CFG,
    )
    .compile_only()
    .expect("the field membership can be tested directly")
    .checks(End::Pass, (1, 2, 1));
}

#[test]
fn a_shared_union_walk_may_repeat_members() {
    // TLC generates nine states here. A canonical walk would generate only five.
    let case = Case::new(
        "SharedWalk",
        r#"EXTENDS Naturals
VARIABLE x
R == [k : 1..2]
U == R \cup R
Init == x = [k |-> 1]
Next == x' \in U
Inv == x \in R"#,
        CFG,
    );
    assert_eq!(case.compile_only().err(), Some(Decline::Identity));
}

#[test]
fn listed_keys_do_not_prove_an_interval_capture() {
    Case::new(
        "ListedKeys",
        r#"VARIABLE x
Init == x = 1
Next == \E a \in [{1} -> {1, 2}] : x' = a[1]
Inv == x \in {1, 2}"#,
        CFG,
    )
    .declines(End::Pass, (2, 5, 2), Decline::Startup);
}
