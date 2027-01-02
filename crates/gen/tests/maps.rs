//! Functions, records and maps on the pipeline: constructors, `DOMAIN`, `EXCEPT`, `@@`, bags
//! and values that are functions themselves
//!
//! The state layout stores a function whose domain changes from state to state by the keys it
//! may have, so a check whose keys are not all known, or that builds one with an operator the
//! compiler does not read, is declined with a typed reason and the interpreter gives TLC's
//! answer

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, Decline, End, invariant_error, rustc_agrees, violated};
use warpspec_gen::pipeline::TrapReason;
use warpspec_gen::pipeline::types::VarRepr;

const CHECKED: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn functions_on_a_growing_interval() {
    Case::regress("MapZSeq", "MapZSeq").declines(End::Pass, (547, 667, 5), Decline::Identity);
    Case::regress("MapZSeq", "MapZSeqTrace").declines(
        violated("Bad"),
        (277, 280, 3),
        Decline::Identity,
    );
}

#[test]
fn an_empty_bag_has_an_empty_domain() {
    Case::new(
        "EmptyBags",
        r"EXTENDS Integers, Bags
VARIABLE net
Init == net = [i \in 0..1 |-> IF i = 0 THEN EmptyBag ELSE SetToBag(2..1)]
Next == net' = net
Inv == DOMAIN net[0] = {} /\ DOMAIN net[1] = {}",
        CHECKED,
    )
    .compiles(End::Pass, (1, 2, 1));
}

#[test]
fn bags_take_keys_from_next() {
    // its keys are records, and its bag can empty into the `<<>>` a record does not compare with
    Case::regress("MapBag", "MapBag").declines(End::Pass, (85, 277, 7), Decline::Identity);
    Case::regress("MapBagArith", "MapBagArith").compiles(End::Pass, (36, 85, 9));
}

#[test]
fn a_choice_among_functions_with_a_state_domain() {
    Case::new(
        "MapChoose",
        r"EXTENDS Integers
VARIABLE d
Init == d \in {{0}, {0, 1}}
Next == d' = d
Inv == (CHOOSE g \in {[x \in d |-> k] : k \in d} : TRUE) /= <<>>",
        CHECKED,
    )
    .compiles(End::Pass, (2, 4, 1));
}

#[test]
fn symmetry_over_functions_of_different_ranges() {
    Case::new(
        "SymVals",
        r"EXTENDS Integers, TLC
CONSTANTS a, b
VARIABLE f
P(x, y) == [k \in {a, b} |-> IF k = a THEN x ELSE y]
Init == f \in {P([i \in {0} |-> 1], [i \in {0} |-> 2]), P([i \in {0} |-> 2], [i \in {0} |-> 1]),
               P([i \in {0, 1} |-> 0], [i \in {0, 1} |-> 65]), P([i \in {1} |-> 64], [i \in {1} |-> 1])}
Next == UNCHANGED f
Sym == Permutations({a, b})",
        "CONSTANTS a = a\n b = b\nINIT Init\nNEXT Next\nSYMMETRY Sym\n",
    )
    .declines(End::Pass, (3, 7, 1), Decline::Identity);
}

/// With d = {1, 2} one member of the set errors on g[99] and the other decides the
/// quantifier, so the member TLC takes first gives the answer
#[test]
fn quantifier_errors_follow_the_member_taken_first() {
    Case::regress("MapQuant", "MapQuantAll").compiles(End::Pass, (2, 4, 1));
    Case::regress("MapQuant", "MapQuantSome").compiles(End::Pass, (2, 4, 1));
    Case::regress("MapQuant", "MapQuantOrder").compiles(invariant_error("Order"), (2, 2, 1));
    // bfs::search counts both initial states before checking Err on the first
    let err = Case::regress("MapQuant", "MapQuantErr").run();
    assert_eq!(err.reference.end, invariant_error("Err"));
    assert_eq!(err.reference.counts, Some((1, 1, 1)));
    err.compiled
        .expect("MapQuantErr snapshot")
        .expect("MapQuantErr compiles")
        .checks(invariant_error("Err"), (1, 2, 1));
}

/// TLC tests a lazy union's parts as written: a part that holds `(0 :> 4)` decides it before
/// `Nat`, which TLC stops on, and `Nat` written first stops it
#[test]
fn errors_follow_the_part_tested_first() {
    Case::regress("MapStop", "MapStopUnion").declines(End::Pass, (3, 6, 1), Decline::Identity);
    Case::regress("MapStop", "MapStopUnionStop").declines(
        invariant_error("UnionStop"),
        (2, 3, 1),
        Decline::Identity,
    );
    Case::regress("MapStop", "MapStopExceptEmpty").refused(Decline::Identity);
    Case::regress("MapStop", "MapStopFieldOrder").declines(End::Pass, (3, 6, 1), Decline::Identity);
    Case::regress("MapStop", "MapStopKeyOrder").declines(End::Pass, (3, 6, 1), Decline::Identity);
}

/// Comparisons and sorts that stop TLC only for the pair of keys it compares first
#[test]
fn comparisons_of_unlike_keys() {
    Case::regress("MapTypedKeys", "MapTypedKeysOther").declines(
        invariant_error("Other"),
        (2, 2, 1),
        Decline::Identity,
    );
    Case::regress("MapTupleModel", "MapTupleModelConst").stops(
        invariant_error("Const"),
        Some((1, 1, 1)),
        None,
    );
    Case::regress("MapSortShapes", "MapSortShapesMixed").stops(
        End::NextError,
        Some((2, 2, 1)),
        Some(TrapReason::SetCharge),
    );
    Case::regress("MapTupleSource", "MapTupleSourceSet").stops(End::Pass, Some((2, 4, 1)), None);
    Case::regress("MapSortInterval", "MapSortIntervalInt").compiles(End::Pass, (3, 5, 2));
    Case::regress("MapSortInterval", "MapSortIntervalModel").stops(
        End::NextError,
        Some((2, 3, 1)),
        Some(TrapReason::SetCharge),
    );
}

/// 600 initial states over an unordered constant, a Boolean and an integer past one word
fn merged(name: &str, invariant: &str) -> Case {
    Case::new(
        name,
        &format!(
            r"EXTENDS Integers, Sequences, TLC
CONSTANT P
VARIABLES s, m, k, n, b
Init == s = <<>> /\ m = <<>> /\ k \in P /\ n \in 0..99 /\ b \in BOOLEAN
Next == /\ s' = IF Len(s) < 2 THEN Append(s, 1) ELSE <<>>
        /\ m' = (k :> 2) @@ m
        /\ k' \in P
        /\ n' = (n + 1) % 100
        /\ b' = ~b
Inv == {invariant}"
        ),
        "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
}

/// The same initial states, which no step changes, so the layout holds every variable
fn fixed(name: &str, invariant: &str) -> Case {
    Case::new(
        name,
        &format!(
            r"EXTENDS Integers, Sequences, TLC
CONSTANT P
VARIABLES s, k, n, b
Init == s = <<>> /\ k \in P /\ n \in 0..99 /\ b \in BOOLEAN
Next == UNCHANGED <<s, k, n, b>>
Inv == {invariant}"
        ),
        "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
    )
}

const ONE_HOT: &str = r"/\ DOMAIN (k :> 4) = {k} /\ (k :> 4)[k] = 4
       /\ DOMAIN (b :> 1) = {b} /\ (b :> 1)[b] = 1
       /\ DOMAIN (n :> 4) = {n} /\ (n :> 4)[n] = 4";

#[test]
fn a_singleton_function_holds_its_key() {
    fixed("OneHotFixed", ONE_HOT).compiles(End::Pass, (600, 1200, 1));
    merged("OneHot", ONE_HOT).compiles(End::Pass, (13200, 40200, 6));
}

#[test]
fn merges_compare_the_keys_tlc_compares() {
    fixed("MergeIntsFixed", r"((n :> 1) @@ (7 :> 2))[7] \in {1, 2}")
        .compiles(End::Pass, (600, 1200, 1));
    merged("MergeInts", r"((n :> 1) @@ (7 :> 2))[7] \in {1, 2}")
        .compiles(End::Pass, (13200, 40200, 6));
    // TLC compares 7 with the Boolean key before the lookup
    fixed("MergeMixedFixed", r"((b :> 1) @@ (7 :> 2))[7] \in {1, 2}").stops(
        invariant_error("Inv"),
        Some((1, 1, 1)),
        Some(TrapReason::OutsideUniverse),
    );
    merged("MergeMixed", r"((b :> 1) @@ (7 :> 2))[7] \in {1, 2}").stops(
        invariant_error("Inv"),
        Some((1, 1, 1)),
        Some(TrapReason::OutsideUniverse),
    );
    fixed(
        "EmptyMergeFixed",
        r"Len(<<>> @@ s) = Len(s) /\ Len(s @@ <<>>) = Len(s)",
    )
    .compiles(End::Pass, (600, 1200, 1));
    merged(
        "EmptyMerge",
        r"/\ DOMAIN (<<>> @@ m) = DOMAIN m /\ DOMAIN (m @@ <<>>) = DOMAIN m
       /\ (<<>> @@ m) = (m @@ <<>>)",
    )
    .compiles(End::Pass, (13200, 40200, 6));
}

/// A check over records and functions of fixed keys, which the layout packs
fn packed(name: &str, body: &str) -> Case {
    Case::new(
        name,
        &format!("EXTENDS Integers, Sequences\n{body}"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
}

#[test]
fn records_and_functions_update_by_key() {
    let models = [
        packed(
            "RecordExcept",
            r"VARIABLE r
Init == r = [a |-> 0, b |-> [c |-> FALSE, d |-> 5]]
Next == \/ r.a < 2 /\ r' = [r EXCEPT !.a = @ + 1, !.b.c = ~@]
        \/ r.b.d > 3 /\ r' = [r EXCEPT !.b = [@ EXCEPT !.d = @ - 1]]
Inv == r.b.c = (r.a = 1) /\ r.b.d \in 3..5",
        )
        .compiles(End::Pass, (9, 13, 5)),
        packed(
            "FunctionExcept",
            r"VARIABLE f
Init == f = [i \in 1..3 |-> i]
Next == \E i \in 1..3 : f[i] < 4 /\ f' = [f EXCEPT ![i] = @ + 1]
Inv == \A i \in 1..3 : f[i] >= i",
        )
        .compiles(End::Pass, (24, 47, 7)),
        packed(
            "NestedExcept",
            r"VARIABLE f
Init == f = [i \in 1..2 |-> [n |-> i, on |-> FALSE]]
Next == \E i \in 1..2 : f' = [f EXCEPT ![i].n = f[3 - i].n, ![i].on = ~@]
Inv == \E i \in 1..2 : f[i].n \in 1..2",
        )
        .compiles(End::Pass, (9, 19, 4)),
        packed(
            "SparseKeys",
            r"VARIABLE f
Init == f = [i \in {-1, 5} |-> 0]
Next == f[5] < 3 /\ f' = [f EXCEPT ![5] = @ + 1, ![-1] = @ - 1]
Inv == f[-1] + f[5] = 0",
        )
        .compiles(End::Pass, (4, 4, 4)),
    ];
    rustc_agrees(&models.iter().collect::<Vec<_>>());
}

#[test]
fn a_domain_is_the_set_of_keys() {
    packed(
        "FunctionDomain",
        r"VARIABLE f
Init == f = [i \in 0..2 |-> 0]
Next == \E i \in DOMAIN f : f[i] = 0 /\ f' = [f EXCEPT ![i] = 1]
Inv == \A i \in DOMAIN f : i \in 0..2",
    )
    .compiles(End::Pass, (8, 13, 4));
    packed(
        "DomainEquals",
        r"VARIABLE f
Init == f = [i \in 0..2 |-> 0]
Next == \E i \in 0..2 : f[i] = 0 /\ f' = [f EXCEPT ![i] = 1]
Inv == DOMAIN f = 0..2",
    )
    .compiles(End::Pass, (8, 13, 4));
    packed(
        "RecordDomain",
        r#"VARIABLE r
Init == r = [a |-> 0, b |-> 1]
Next == r' = [a |-> r.b, b |-> r.a]
Inv == DOMAIN r = {"a", "b"}"#,
    )
    .compiles(End::Pass, (2, 3, 2));
    packed(
        "SequenceDomain",
        r"VARIABLE s
Init == s = <<>>
Next == Len(s) < 3 /\ s' = Append(s, Len(s))
Inv == DOMAIN s = 1..Len(s) /\ \A i \in DOMAIN s : s[i] = i - 1",
    )
    .compiles(End::Pass, (4, 4, 4));
}

/// A later update of one key wins, and `@` reads the update before it
#[test]
fn updates_apply_left_to_right() {
    packed(
        "ExceptTwice",
        r"VARIABLE f
Init == f = [i \in 0..1 |-> 0]
Next == f[0] < 6 /\ f' = [f EXCEPT ![0] = @ + 1, ![0] = @ + 2]
Inv == f[0] % 3 = 0",
    )
    .compiles(End::Pass, (3, 3, 3));
}

#[test]
fn a_constant_replaced_by_the_cfg_is_the_function_it_names() {
    Case::new(
        "OverrideFunction",
        r"EXTENDS Integers
CONSTANT Weight
VARIABLES i, sum
Heavy == [k \in 1..3 |-> k * k]
Get(k) == k
Doubled(k) == 2 * k
Init == i = 1 /\ sum = 0
Next == i <= 3 /\ sum' = sum + Weight[i] + Get(i) /\ i' = i + 1
Inv == sum <= 26",
        "CONSTANT Weight <- Heavy\nCONSTANT Get <- Doubled\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (4, 4, 4));
}

/// A key outside the domain changes nothing, and one the operator argument picks is used
#[test]
fn updates_through_operators_and_absent_keys() {
    Case::new(
        "HigherOrderUpdate",
        r"EXTENDS Integers
VARIABLE f
Map(Op(_), g) == [i \in DOMAIN g |-> Op(g[i])]
Put(g, k, v) == [g EXCEPT ![k] = v]
Init == f = [i \in 0..2 |-> i]
Next == \/ f' = Map(LAMBDA n : (n + 1) % 3, f)
        \/ f' = Put(f, 7, 1)
        \/ f' = Put(f, f[0], f[1])
Inv == DOMAIN f = 0..2 /\ \A i \in DOMAIN f : f[i] \in 0..2",
        CHECKED,
    )
    .compiles(End::Pass, (12, 37, 6));
}

#[test]
fn a_key_outside_the_domain_is_an_error() {
    Case::new(
        "ApplyOutside",
        r"EXTENDS Integers
VARIABLES f, i
Init == f = [k \in 0..2 |-> k] /\ i = 0
Next == i < 4 /\ i' = i + 1 /\ UNCHANGED f
Inv == f[i] = i",
        CHECKED,
    )
    .compiles(invariant_error("Inv"), (4, 4, 4));
}

#[test]
fn signed_record_keys_reach_four_states() {
    Case::new(
        "SignedKeys",
        r"EXTENDS Integers, TLC
VARIABLES c, b
Init == /\ c = 0
        /\ b \in {<<>>, ([q |-> 0] :> 1)}
Next == \/ /\ c > -2
           /\ c' = c - 1
           /\ b' = ([q |-> c - 1] :> 1)
        \/ \E k \in DOMAIN b : /\ k.q = c
                                /\ UNCHANGED <<c, b>>",
        "INIT Init\nNEXT Next\n",
    )
    .compiles(End::Pass, (4, 8, 3));
}

/// A record whose fields vary, against values TLC does not compare it with
#[test]
fn records_of_varying_fields() {
    let varying = |name: &str, inv: &str| {
        Case::new(
            name,
            &format!(
                r#"EXTENDS Naturals, TLC
CONSTANT P
VARIABLES m, d
TypeOK == m \in [q : Nat] \cup [who : P]
Init == m = [q |-> 0] /\ d = {{"q"}}
Next == m' = [who |-> CHOOSE p \in P : TRUE] /\ d' = d
Inv == {inv}"#
            ),
            "CONSTANT P = {p1, p2}\nINIT Init\nNEXT Next\nINVARIANT TypeOK\nINVARIANT Inv\n",
        )
    };
    varying("VaryingPass", r"m \notin [other : P]").compiles(End::Pass, (2, 3, 2));
    varying("VaryingInt", "m /= 0").compiles(invariant_error("Inv"), (1, 1, 1));
    varying("VaryingNat", r"m \notin Nat").compiles(invariant_error("Inv"), (1, 1, 1));
    varying("VaryingFuncSet", r"m \in [d -> Nat] \/ m.who \in P").compiles(End::Pass, (2, 3, 2));
    varying("VaryingBool", "m # (d = {})").compiles(invariant_error("Inv"), (1, 1, 1));
    Case::new(
        "UnionOfRecords",
        "EXTENDS Naturals\nVARIABLE m\nMsg == [t : {\"a\"}] \\cup [t : {\"b\"}, q : Nat]\nInit == m = [t |-> \"a\"]\nNext == m' = IF m.t = \"a\" THEN [t |-> \"b\", q |-> 2] ELSE [t |-> \"a\"]\nTypeOK == m \\in Msg",
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
    )
    .compiles(End::Pass, (2, 3, 2));
}

/// A function set over a state domain, whose members Next ranges over
#[test]
fn function_sets_over_a_state_domain() {
    Case::new(
        "FuncSetOverState",
        r"EXTENDS Naturals
Nodes == 1..2
VARIABLES a, b
Init == a \in SUBSET Nodes /\ b \in SUBSET Nodes
Next == \E f \in {g \in [{v \in a : TRUE} -> b] : \A v \in a : g[v] \in b} :
          \/ (a' = a /\ b' = {f[v] : v \in a})
          \/ (a' = b /\ b' = a)
TypeOK == a \subseteq Nodes /\ b \subseteq Nodes",
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (16, 52, 1));
}

/// SYMMETRY uses handles for varying domains and permutes each fixed tuple key as a whole
#[test]
fn varying_maps_under_symmetry() {
    let non_model = Case::new(
        "SymMapNonModelKeys",
        r"EXTENDS Integers, TLC
CONSTANT P
VARIABLE f
Init == f = [i \in {5} |-> 0]
Next == \/ DOMAIN f = {5} /\ f' = [i \in {5, 7} |-> 0]
        \/ DOMAIN f = {5, 7} /\ f' = [i \in {5} |-> 0]
Sym == Permutations(P)",
        "CONSTANT P = {p1, p2}\nINIT Init\nNEXT Next\nSYMMETRY Sym\n",
    )
    .compiles(End::Pass, (2, 3, 2));
    let model_keys = Case::new(
        "SymMapModelKeys",
        r"EXTENDS Integers, TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLE f
Sym == Permutations(P)
Init == f = [p \in {p1} |-> 0]
Next == \E p \in P :
          \/ p \notin DOMAIN f /\ f' = [k \in DOMAIN f \cup {p} |-> IF k = p THEN 1 ELSE f[k]]
          \/ p \in DOMAIN f /\ DOMAIN f # {p} /\ f' = [k \in DOMAIN f \ {p} |-> f[k]]
          \/ p \in DOMAIN f /\ f[p] < 2 /\ f' = [f EXCEPT ![p] = @ + 1]",
        "CONSTANTS p1 = p1 p2 = p2 p3 = p3 n = n\nINIT Init\nNEXT Next\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (15, 63, 7));
    let model_vals = Case::new(
        "SymMapModelKeysAndVals",
        r"EXTENDS Integers, TLC
CONSTANTS p1, p2, n
P == {p1, p2}
VARIABLE f
Sym == Permutations(P)
Init == f = [p \in {p1} |-> n]
Next == \E p, q \in P :
          \/ p \notin DOMAIN f /\ f' = [k \in DOMAIN f \cup {p} |-> IF k = p THEN q ELSE f[k]]
          \/ p \in DOMAIN f /\ DOMAIN f # {p} /\ f' = [k \in DOMAIN f \ {p} |-> f[k]]
          \/ p \in DOMAIN f /\ f' = [f EXCEPT ![p] = q]",
        "CONSTANTS p1 = p1 p2 = p2 n = n\nINIT Init\nNEXT Next\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (8, 53, 3));
    let compound_varying = Case::new(
        "SymMapCompoundModelKeys",
        r"EXTENDS Integers, TLC
CONSTANTS p1, p2
P == {p1, p2}
VARIABLE f
Init == f = [k \in {<<p1, 1>>} |-> 0]
Next == \E p \in P :
          \/ <<p, 1>> \notin DOMAIN f /\ f' = [k \in DOMAIN f \cup {<<p, 1>>} |-> 0]
          \/ <<p, 1>> \in DOMAIN f /\ DOMAIN f # {<<p, 1>>} /\ f' = [k \in DOMAIN f \ {<<p, 1>>} |-> f[k]]
Sym == Permutations(P)",
        "CONSTANTS p1 = p1 p2 = p2\nINIT Init\nNEXT Next\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (2, 4, 2));
    for m in [&non_model, &model_keys, &model_vals, &compound_varying] {
        assert!(
            matches!(m.package.plan().schema.vars[0].repr, VarRepr::Interned),
            "{:?}",
            m.package.plan().schema.vars[0].repr
        );
        assert!(m.lir().meta.symmetry);
        assert!(m.lir().intern.is_some());
    }

    Case::new(
        "SymFixedCompoundModelKeys",
        r"EXTENDS Integers, TLC
CONSTANTS p1, p2
P == {p1, p2}
VARIABLE f
Init == f = [k \in {<<p1, 1>>, <<p2, 1>>} |-> 0]
Next == \E p \in P : f' = [f EXCEPT ![<<p, 1>>] = 1 - @]
Sym == Permutations(P)",
        "CONSTANTS p1 = p1 p2 = p2\nINIT Init\nNEXT Next\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n",
    )
    .compiles(End::Pass, (3, 7, 3));
}

#[test]
fn union_with_infinite_set_infers_variable_from_init() {
    Case::new(
        "UnionInt",
        "EXTENDS Integers\nVARIABLE b\nInit == b = [i \\in 1..2 |-> \"none\"]\nNext == b' = [b EXCEPT ![1] = \"none\"]\nTypeOK == b \\in [1..2 -> {\"none\"} \\cup Int]",
        "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
    )
    .compiles(End::Pass, (1, 2, 1));
}

#[test]
fn ewd998_pcal_bag_keys_settle() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../corpus/examples/specifications/ewd998");
    if !dir.is_dir() {
        eprintln!("skipped: corpus/examples is not checked out");
        return;
    }
    let compiled = Case::repo(
        "corpus/examples/specifications/ewd998",
        "EWD998PCal",
        "EWD998PCal",
    )
    .compile_only()
    .expect("EWD998PCal must settle and compile");
    let schema = &compiled.package.plan().schema;
    assert!(
        !schema.vars.is_empty(),
        "expected compiled EWD998PCal state schema"
    );
    assert!(schema.state_words > 0, "expected nonzero state words");
    assert!(schema.uses_intern, "expected interned bag arena");
    assert!(compiled.lir().intern.is_some(), "expected LIR intern table");
}
