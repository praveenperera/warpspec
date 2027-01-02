//! Compiled SYMMETRY, alone and under a VIEW, over every state representation: each engine
//! gives TLC's counts and verdict, and a check whose orbits it cannot tell apart as TLC does
//! gives a typed decline
//!
//! The counts are TLC's, from `tla2tools.jar` with one worker

#[path = "support/parity.rs"]
mod parity;

use std::collections::{BTreeSet, HashMap};

use parity::{Case, Decline, End, rustc_agrees, violated};
use warpspec_trace::layout::{Lay, Var};

/// `body` over the model values p1, p2 and p3, permuted as the group `Sym` says
fn case(name: &str, body: &str, checks: &str) -> Case {
    Case::new(
        name,
        body,
        &format!(
            "CONSTANTS p1 = p1 p2 = p2 p3 = p3 n = n\nINIT Init\nNEXT Next\nSYMMETRY Sym\nCHECK_DEADLOCK FALSE\n{checks}\n"
        ),
    )
}

/// Every packed form a variable takes: its images are words of the same layout, built with
/// no arena, so each check runs on a GPU too
#[test]
fn images_of_every_packed_form() {
    let models = [
        case(
            "SymAtom",
            r"EXTENDS TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLE x
Sym == Permutations(P)
Init == x = n
Next == x' \in P \cup {n}",
            "",
        )
        .compiles(End::Pass, (2, 9, 2)),
        case(
            "SymSets",
            r"EXTENDS TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLES s, t
Sym == Permutations(P)
Init == s = {} /\ t = {}
Next == \E p \in P : \/ s' = s \cup {p} /\ t' = t
                     \/ t' = t \cup {p} /\ s' = s
                     \/ p \in t /\ t' = t \ {p} /\ s' = s",
            "",
        )
        .compiles(End::Pass, (20, 151, 7)),
        case(
            "SymFunction",
            r"EXTENDS TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLE f
Sym == Permutations(P)
Init == f = [p \in P |-> n]
Next == \E p, q \in P : f' = [f EXCEPT ![p] = q]",
            "",
        )
        .compiles(End::Pass, (16, 145, 4)),
        case(
            "SymRelation",
            r"EXTENDS TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLE f
Sym == Permutations(P)
Init == f = [p \in P |-> [q \in P |-> FALSE]]
Next == \E p, q \in P : p # q /\ f' = [f EXCEPT ![p][q] = TRUE]",
            "",
        )
        .compiles(End::Pass, (16, 97, 7)),
        case(
            "SymRecord",
            r"EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLE r
Sym == Permutations(P)
Init == r = [who |-> n, pair |-> <<p1, 0>>]
Next == \E p, q \in P : r' = [who |-> p, pair |-> <<q, (r.pair[2] + 1) % 3>>]",
            "",
        )
        .compiles(End::Pass, (7, 64, 4)),
        case(
            "SymPairSet",
            r"EXTENDS FiniteSets, TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLE s
Sym == Permutations(P)
Init == s = {}
Next == \E p, q \in P : p # q /\ s' = s \cup {<<p, q>>}",
            "",
        )
        .compiles(End::Pass, (16, 97, 7)),
        case(
            "SymNestedSets",
            r"EXTENDS FiniteSets, TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLE s
Sym == Permutations(P)
Init == s = {}
Next == \E p, q \in P : p # q /\ s' = s \cup {{p, q}}",
            "",
        )
        .compiles(End::Pass, (4, 25, 4)),
        case(
            "SymSequence",
            r"EXTENDS Naturals, Sequences, TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLE q
Sym == Permutations(P)
Init == q = <<>>
Next == \/ Len(q) < 3 /\ \E p \in P : q' = Append(q, p)
        \/ q # <<>> /\ q' = Tail(q)",
            "",
        )
        .compiles(End::Pass, (9, 21, 4)),
        case(
            "SymSparseSet",
            r"EXTENDS Naturals, FiniteSets, TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLE msgs
Sym == Permutations(P)
Init == msgs = {}
Next == \E p \in P, k \in {0, 7, 4999} :
          Cardinality(msgs) < 3 /\ msgs' = msgs \cup {<<p, k>>}",
            "",
        )
        .compiles(End::Pass, (33, 118, 4)),
        case(
            "SymWideSequence",
            r"EXTENDS Naturals, Sequences, TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLE q
Sym == Permutations(P)
Init == q = <<>>
Next == Len(q) < 16 /\ \E p \in P :
          /\ Len(q) \notin {0, 9} => p = q[Len(q)].who
          /\ q' = Append(q, [who |-> p, v |-> Len(q) % 16])",
            "",
        )
        .compiles(End::Pass, (24, 27, 17)),
    ];
    for m in &models {
        m.runs_on_gpus();
        assert!(m.lir().intern.is_none());
    }
    let [.., sparse, wide] = &models;
    let held = sparse.package.layout().variables();
    assert!(
        matches!(
            held,
            [Var {
                lay: Lay::Members { .. },
                ..
            }]
        ),
        "{held:?}"
    );
    assert!(wide.lir().meta.words > 1);
    rustc_agrees(&models.iter().collect::<Vec<_>>());
}

/// The orbit TLC keeps is the first state it meets in it, whose invariants it checks and
/// whose successors it takes, however the layout orders its images
#[test]
fn the_first_state_of_an_orbit_is_explored() {
    let spec = r"EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLES x, k
Sym == Permutations(P)
Init == x = p3 /\ k = 0
Next == k < 2 /\ k' = k + 1 /\ x' \in P
First == k = 0 \/ x = p1
Second == ~(k = 2 /\ x = p1)";
    let kept = case("SymFirst", spec, "INVARIANT First").compiles(End::Pass, (3, 7, 3));
    let states: Vec<String> = kept
        .states()
        .iter()
        .map(|s| format!("{:?}", s[0].1))
        .collect();
    assert_eq!(states, ["Model(\"p3\")", "Model(\"p1\")", "Model(\"p1\")"]);
    case("SymSecond", spec, "INVARIANT Second").compiles(violated("Second"), (3, 5, 3));
}

/// Permutations of two sets of model values, of typed ones, and a set TLC closes to a group
#[test]
fn every_group_of_model_values() {
    let two = Case::new(
        "SymProduct",
        r"EXTENDS TLC
CONSTANTS a, b, c, d
P == {a, b}
R == {c, d}
VARIABLES f, last
Sym == Permutations(P) \cup Permutations(R)
Init == f = [p \in P |-> c] /\ last = a
Next == \E p \in P, r \in R : f' = [f EXCEPT ![p] = r] /\ last' = p",
        "CONSTANTS a = a b = b c = c d = d\nINIT Init\nNEXT Next\nSYMMETRY Sym",
    )
    .compiles(End::Pass, (2, 9, 2));
    let typed = Case::new(
        "SymTyped",
        r"EXTENDS TLC
CONSTANTS A_1, A_2, u
VARIABLES x, y
Sym == Permutations({A_1, A_2})
Init == x = u /\ y = {}
Next == \/ x' \in {A_1, A_2, u} /\ y' = y
        \/ x' = x /\ y' \in {{A_1}, {A_2}, {A_1, u}}",
        "CONSTANTS A_1 = A_1 A_2 = A_2 u = u\nINIT Init\nNEXT Next\nSYMMETRY Sym",
    )
    .compiles(End::Pass, (8, 49, 3));
    // the states hold atoms of two types, and no image puts one in the place of the other
    let other_type = Case::new(
        "SymOtherType",
        r"EXTENDS TLC
CONSTANTS A_1, A_2, B_1, u
VARIABLES x, y
Sym == Permutations({A_1, A_2})
Init == x = u /\ y = B_1
Next == x' \in {A_1, A_2} /\ y' \in {B_1, u}",
        "CONSTANTS A_1 = A_1 A_2 = A_2 B_1 = B_1 u = u\nINIT Init\nNEXT Next\nSYMMETRY Sym",
    )
    .compiles(End::Pass, (3, 13, 2));
    let rotations = case(
        "SymRotations",
        r"EXTENDS TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLE f
Turn(p) == IF p = p1 THEN p2 ELSE IF p = p2 THEN p3 ELSE p1
Sym == {[p \in P |-> IF same THEN p ELSE Turn(p)] : same \in BOOLEAN}
Init == f = [p \in P |-> n]
Next == \E p, q \in P : f' = [f EXCEPT ![p] = q]",
        "",
    )
    .compiles(End::Pass, (24, 217, 4));
    // one permutation is no reduction to TLC, whatever it maps
    let single = case(
        "SymSingle",
        r"EXTENDS TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLE x
Sym == {[p \in P |-> IF p = p1 THEN p2 ELSE IF p = p2 THEN p1 ELSE p]}
Init == x = p1
Next == x' \in P",
        "",
    )
    .compiles(End::Pass, (3, 10, 2));
    rustc_agrees(&[&two, &typed, &other_type, &rotations, &single]);
}

/// TLC compares a SYMMETRY set's size with the number of arguments its definition's outermost
/// operator is written with, and reduces nothing where the set is no larger
#[test]
fn a_symmetry_no_larger_than_its_arguments_reduces_nothing() {
    for (name, sym, counts, reduces) in [
        (
            "SymWritten",
            "{[p \\in P |-> p], [p \\in P |-> Turn(p)]}",
            (27, 244, 4),
            false,
        ),
        (
            "SymChosen",
            "IF p1 # p2 THEN Pair ELSE {}",
            (27, 244, 4),
            false,
        ),
        (
            "SymChosenAll",
            "IF p1 # p2 THEN Permutations(P) ELSE {}",
            (7, 64, 3),
            true,
        ),
        ("SymJoined", "Pair \\cup Pair", (27, 244, 4), false),
        (
            "SymJoinedMore",
            "Pair \\cup Permutations({p2, p3})",
            (7, 64, 3),
            true,
        ),
        (
            "SymApplied",
            "[i \\in {1} |-> Pair][1]",
            (27, 244, 4),
            false,
        ),
        ("SymAlias", "Pair", (15, 136, 4), true),
        (
            "SymFiltered",
            "{g \\in Permutations(P) : g[p3] = p3}",
            (15, 136, 4),
            true,
        ),
    ] {
        let body = format!(
            r"EXTENDS TLC
CONSTANTS p1, p2, p3, n
P == {{p1, p2, p3}}
Pair == Permutations({{p1, p2}})
Turn(p) == IF p = p1 THEN p2 ELSE IF p = p2 THEN p3 ELSE p1
VARIABLE f
Sym == {sym}
Init == f = [p \in P |-> p1]
Next == \E p, q \in P : f' = [f EXCEPT ![p] = q]"
        );
        let compiled = case(name, &body, "").compiles(End::Pass, counts);
        assert_eq!(compiled.lir().meta.symmetry, reduces, "{name}");
    }
}

/// Under a VIEW alone TLC never normalizes a variable the VIEW leaves out, and a SYMMETRY that
/// resolves to no permutation leaves it so: the test of `<<1, "a">>` still enters the filter,
/// where TLC fails comparing 1 with "a" (exit 75)
#[test]
fn a_view_with_a_symmetry_of_identities_keeps_filters_lazy() {
    for (name, constants, sym) in [
        ("TrivialSymViewFilter", "m", r"{[v \in {m} |-> v]}"),
        ("TwoIdSymViewFilter", "a, b, m", "S"),
    ] {
        let set = match sym {
            "S" => r"S == {[v \in {a} |-> v], [v \in {b} |-> v]}",
            _ => "",
        };
        let body = format!(
            r#"EXTENDS Integers, Sequences, TLC
CONSTANTS {constants}
VARIABLES x, d
{set}
Sym == {sym}
V == x
Init == x = 0 /\ d = {{p \in {{m, "a"}} \X {{1}} : p[1] = m}}
Next == x' = x /\ d' = d
Inv == ~(<<"a", 1>> \in d) /\ ~(<<1, "a">> \in d)
Low == x = 0"#
        );
        let check = |invariant: &str| {
            let given: String = constants
                .split(", ")
                .map(|c| format!("{c} = {c} "))
                .collect();
            Case::new(
                name,
                &body,
                &format!(
                    "CONSTANTS {given}\nINIT Init\nNEXT Next\nVIEW V\nSYMMETRY Sym\nINVARIANT {invariant}\nCHECK_DEADLOCK FALSE\n"
                ),
            )
        };
        check("Inv").refused(Decline::Identity);
        // an invariant that leaves the filter alone compiles, keyed by the VIEW with no orbits
        let compiled = check("Low").compiles(End::Pass, (1, 2, 1));
        let meta = &compiled.lir().meta;
        assert!(meta.view && !meta.symmetry, "{name}");
    }
}

/// A sequence of sequences beside packed variables that move with it
#[test]
fn images_of_nested_sequences_beside_other_variables() {
    let queues = case(
        "SymQueues",
        r"EXTENDS Naturals, Sequences, TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLES owner, q, seen
Sym == Permutations(P)
Init == owner = n /\ q = <<>> /\ seen = {}
Next == \E p \in P :
          \/ Len(q) < 2 /\ q' = Append(q, <<p>>) /\ owner' = p /\ seen' = seen
          \/ q # <<>> /\ q' = Tail(q) /\ owner' = owner /\ seen' = seen \cup {Head(q)[1]}",
        "",
    )
    .compiles(End::Pass, (24, 91, 9));
    queues.runs_on_gpus();
    rustc_agrees(&[&queues]);
}

/// Values of no fixed shape are handles, whose images the arena builds and compares as TLC
/// compares values, beside packed variables that move with them
#[test]
fn images_of_handles_beside_packed_variables() {
    let c = case(
        "SymHandles",
        r"EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLES owner, f, seen
Sym == Permutations(P)
Short == (0 :> 1)
Long == (0 :> 1) @@ (1 :> 1)
None == (p1 :> Short) @@ (p2 :> Short) @@ (p3 :> Short)
First == (p1 :> Long) @@ (p2 :> Short) @@ (p3 :> Short)
Second == (p1 :> Short) @@ (p2 :> Long) @@ (p3 :> Short)
Third == (p1 :> Short) @@ (p2 :> Short) @@ (p3 :> Long)
Init == owner = n /\ f = None /\ seen = {}
Next == \E p \in P : /\ owner' = p
                     /\ f' \in {First, Second, Third}
                     /\ seen' = seen \cup {p}",
        "",
    )
    .compiles(End::Pass, (8, 73, 4));
    assert!(c.lir().intern.is_some());
    let variants = case(
        "SymVariants",
        r"EXTENDS TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLES msg, last
Sym == Permutations(P)
Init == msg = [type |-> 0] /\ last = n
Next == \E p, q \in P : /\ last' = q
                        /\ \/ msg' = [type |-> 1, to |-> p]
                           \/ msg' = [type |-> 2, to |-> p, from |-> q]",
        "",
    )
    .compiles(End::Pass, (5, 91, 2));
    assert!(variants.lir().intern.is_none());
    // records whose fields differ inside another record's field share no packed form
    let nested = case(
        "SymNested",
        r"EXTENDS TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLES msg, last
Sym == Permutations(P)
Init == msg = [type |-> 0] /\ last = n
Next == \E p, q \in P : /\ last' = q
                        /\ \/ msg' = [type |-> 1, body |-> [to |-> p]]
                           \/ msg' = [type |-> 2, body |-> [to |-> p, from |-> q]]",
        "",
    )
    .compiles(End::Pass, (5, 91, 2));
    assert!(nested.lir().intern.is_some());
}

/// Two states of one orbit have one pair of fingerprints, and two states of different orbits
/// have different ones: the generated states of a walk with no SYMMETRY, keyed by the check
/// under it
#[test]
fn an_orbit_has_one_pair_of_fingerprints() {
    let body = r"EXTENDS Naturals, FiniteSets, TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLES s, f, x
Sym == Permutations(P)
Init == /\ s \in {t \in SUBSET (P \X {0, 4999}) : Cardinality(t) <= 2}
        /\ f \in [P -> {n, p1}]
        /\ x \in P
Next == UNCHANGED <<s, f, x>>";
    let c = case("SymKeys", body, "").compiles(End::Pass, (254, 782, 1));
    let mut orbits: HashMap<(u64, u64), BTreeSet<Vec<u64>>> = HashMap::new();
    for (state, key) in c.keyed_initial_states() {
        orbits.entry(key).or_default().insert(state);
    }
    assert_eq!(orbits.len(), 254);
    // no key stands for two orbits, so each holds every image of its states
    assert!(orbits.values().all(|o| [1, 2, 3, 6].contains(&o.len())));
    assert_eq!(orbits.values().map(BTreeSet::len).sum::<usize>(), 528);
}

/// A VIEW is evaluated on the least image of a state, so a view of one moved variable tells
/// its orbits apart as TLC does, and one of several must take all of them or none
#[test]
fn views_of_a_least_image() {
    let mut models = Vec::new();
    for (name, view, counts) in [
        ("ViewAll", "<<x, y>>", (3, 10, 2)),
        ("ViewNone", "c", (3, 7, 3)),
        ("ViewRecord", "[a |-> y, b |-> <<c, x>>]", (5, 10, 3)),
    ] {
        let body = format!(
            r"EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, n
P == {{p1, p2, p3}}
VARIABLES x, y, c
Sym == Permutations(P)
V == {view}
Init == x = p2 /\ y = n /\ c = 0
Next == c < 2 /\ x' \in P /\ y' = x /\ c' = c + 1"
        );
        models.push(case(name, &body, "VIEW V").compiles(End::Pass, counts));
    }
    for (name, view, counts) in [
        ("ViewHead", "x[1]", (1, 10, 1)),
        ("ViewLast", "x[2]", (2, 11, 1)),
        ("ViewSame", "x[1] = x[2]", (2, 11, 1)),
        ("ViewWhole", "<<x>>", (2, 11, 1)),
    ] {
        let body = format!(
            r"EXTENDS TLC
CONSTANTS p1, p2, p3, n
P == {{p1, p2, p3}}
VARIABLE x
Sym == Permutations(P)
V == {view}
Init == x \in P \X P
Next == UNCHANGED x"
        );
        models.push(case(name, &body, "VIEW V").compiles(End::Pass, counts));
    }
    for m in &models {
        m.runs_on_gpus();
    }
    rustc_agrees(&models.iter().collect::<Vec<_>>());
    // the image TLC picks shows in a view of one of two moved variables
    case(
        "ViewOne",
        r"EXTENDS TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLES x, y
Sym == Permutations(P)
V == x
Init == x \in P /\ y \in P
Next == UNCHANGED <<x, y>>",
        "VIEW V",
    )
    .refused(Decline::Identity);
    // a view may name whether TLC listed a filter no state key holds
    case(
        "ViewFilter",
        r"EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, n
P == {p1, p2, p3}
VARIABLES x, d
Sym == Permutations(P)
V == <<x, 3 \in d>>
Init == x \in P /\ d = {t \in 1..2 : t > 1}
Next == UNCHANGED <<x, d>>",
        "VIEW V",
    )
    .compiles(End::Pass, (1, 4, 1));
}

/// Two images TLC cannot order stop it, on a state it reaches: the compiled check stops there
/// too, with no answer, unless the sizes of the values already order them
#[test]
fn symmetry_without_an_order_stops() {
    let body = |second: &str| {
        format!(
            r"EXTENDS Naturals, TLC
CONSTANTS p1, p2, p3, n
VARIABLES f, x
Sym == Permutations({{p1, p2}})
Init == f = (p1 :> (0 :> 1)) @@ (p2 :> {second}) /\ x = p1
Next == UNCHANGED <<f, x>>"
        )
    };
    case("SymUnordered", &body("(TRUE :> 1)"), "").stops(End::Refused, None, None);
    case("SymOrdered", &body("(3 :> 1 @@ 4 :> 1)"), "").compiles(End::Pass, (1, 2, 1));
}

/// `body` under every permutation of each of the sets `S1`, `S2` and so on, which hold as many
/// model values as `sizes` gives and whose union is `S`
fn product(name: &str, sizes: &[usize], body: &str) -> Case {
    let (mut names, mut sets, mut permutations) = (Vec::new(), Vec::new(), Vec::new());
    let mut defined = String::new();
    for (&size, n) in sizes.iter().zip(1..) {
        let members: Vec<_> = (1..=size).map(|k| format!("m{n}_{k}")).collect();
        defined += &format!("S{n} == {{{}}}\n", members.join(", "));
        permutations.push(format!("Permutations(S{n})"));
        sets.push(format!("S{n}"));
        names.extend(members);
    }
    let constants: Vec<_> = names.iter().map(|n| format!("{n} = {n}")).collect();
    Case::new(
        name,
        &format!(
            "EXTENDS FiniteSets, Sequences, Naturals, TLC\nCONSTANTS {}\n{defined}S == {}\n\
             Perms == {}\n{body}",
            names.join(", "),
            sets.join(r" \cup "),
            permutations.join(r" \cup ")
        ),
        &format!(
            "CONSTANTS {}\nINIT Init\nNEXT Next\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n",
            constants.join(" ")
        ),
    )
}

/// The subsets of the union with at most `bound` members
fn subsets(name: &str, sizes: &[usize], bound: usize) -> Case {
    let body = format!(
        r"VARIABLE s
Init == s = {{}}
Next == Cardinality(s) < {bound} /\ \E v \in S \ s : s' = s \cup {{v}}"
    );
    product(name, sizes, &body)
}

/// Groups of more than 40,320 permutations compile where no value of the layout relates two of
/// their factors, and every GPU backend takes the same `canon`. It sorts the members of a set
/// and walks the permutations of each factor for sequences and pairs
#[test]
fn a_large_group_is_taken_by_its_factors() {
    let pairs = r"VARIABLES q, p
Init == q = <<>> /\ p \in S1 \X S2
Next == /\ Len(q) < 2
        /\ \E v \in S : q' = Append(q, v)
        /\ \E v \in S1 : p' = <<v, p[2]>>";
    let models = [
        subsets("Sym553", &[5, 5, 3], 3).compiles(End::Pass, (20, 116, 4)),
        subsets("Sym4443", &[4, 4, 4, 3], 3).compiles(End::Pass, (35, 202, 4)),
        subsets("Sym65", &[6, 5], 3).compiles(End::Pass, (10, 59, 4)),
        subsets("SymPairs", &[2; 16], 2).compiles(End::Pass, (153, 529, 3)),
        product("SymWalked", &[4, 4, 4, 3], pairs).compiles(End::Pass, (47, 436, 3)),
    ];
    for m in &models {
        m.runs_on_gpus();
    }
    rustc_agrees(&models.iter().collect::<Vec<_>>());
}

/// A layout may hold a value that relates two factors where no state does: one set of pairs for
/// pairs of `S1` and for pairs of `S2`. Each state is judged on its own, as the interpreter does
#[test]
fn a_state_is_judged_where_its_layout_may_relate_two_factors() {
    let models = [
        (
            "SymOwnSets",
            r"Next == Cardinality(s) < 2 /\ \E T \in {S1, S2, S3, S4} : \E x, y \in T : s' = s \cup {{x, y}}",
            (52, 514, 3),
        ),
        (
            "SymOwnPairs",
            r"Next == Cardinality(s) < 2 /\ \E T \in {S1, S2, S3, S4} : \E x, y \in T : s' = s \cup {<<x, y>>}",
            (68, 514, 3),
        ),
        (
            "SymOwnFields",
            r"Next == /\ Cardinality(s) < 2
        /\ \E T \in {S1, S2, S3, S4} : \E x, y \in T, n \in 1..1 : s' = s \cup {[id |-> x, to |-> <<y, n>>]}",
            (68, 514, 3),
        ),
    ];
    let set = |(name, next, counts): (&str, &str, _)| {
        let body = format!("VARIABLE s\nInit == s = {{}}\n{next}");
        product(name, &[4, 4, 4, 3], &body).compiles(End::Pass, counts)
    };
    let mut compiled = Vec::from(models.map(set));
    let function = r"VARIABLE f
Init == f = [x \in S |-> {}]
Next == \E T \in {S1, S4} : \E x, y \in T : /\ f[x] = {}
                                           /\ Cardinality({z \in S : f[z] # {}}) < 2
                                           /\ f' = [f EXCEPT ![x] = @ \cup {y}]";
    compiled
        .push(product("SymOwnFunction", &[4, 4, 4, 3], function).compiles(End::Pass, (22, 112, 3)));
    // more factors than a word has bits
    let many = r"VARIABLE s
Init == s = {}
Next == Cardinality(s) < 2 /\ \E T \in {S1, S2, S3, S4} : \E x, y \in T : s' = s \cup {{x, y}}";
    compiled.push(product("SymOwnMany", &[2; 70], many).compiles(End::Pass, (41, 145, 3)));
    for m in &compiled {
        m.runs_on_gpus();
    }
    rustc_agrees(&compiled.iter().collect::<Vec<_>>());
}

/// A state that does relate two factors stops a compiled search as it does the interpreter's,
/// before any state after it is kept
#[test]
fn a_state_that_relates_two_factors_stops() {
    let later = r"VARIABLES s, n
Init == s = {} /\ n = 0
Next == /\ n < 3 /\ n' = n + 1
        /\ \E x \in S1, y \in S2 : s' = IF n < 2 THEN s \cup {<<x, x>>} ELSE s \cup {<<x, y>>}";
    product("SymCoupledLater", &[5, 5, 3], later).stops(End::Refused, None, None);
    let first = r"VARIABLE p
Init == p = {<<m1_1, m2_1>>}
Next == p' = p";
    let refused = product("SymCoupledInit", &[5, 5, 3], first);
    refused.refused(Decline::Feature);
}

/// 64 swapped pairs make a group of 2^64, whose order no `usize` holds
#[test]
fn a_symmetry_past_usize_reports_its_order() {
    use warpspec_sema::startup::{CompileRequest, CompileTarget, EffectGrant};

    let request = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
    subsets("SymOrder", &[2; 64], 1).with_input(request, |input| {
        assert_eq!(input.symmetry.factors().len(), 64);
        assert_eq!(input.symmetry.order().to_string(), "18446744073709551616");
        assert!(!input.symmetry.fits_whole());
    });
}
