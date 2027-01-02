//! Enumerating a union or lazy filter TLC leaves unbuilt: `a \cup b` is a built, sorted set
//! only when both operands are written out, mapped or ranges (`Tool.java` `OPCODE_cup`
//! reduces only `SetEnumValue` or `IntervalValue`). Otherwise `x' \in a \cup b` walks a
//! `SetCupValue`, built operand first then lazy, repeats kept, and each repeat is one more
//! generated successor. A filter over a non-Reducible set stays a `SetPredValue`, running its
//! predicate lazily on demand after sibling union operands and interleaved with each member's
//! continuation, while membership/intersection/difference test only the candidate at hand.
//! Unknown, recursive, or opaque set forms refuse cleanly instead of losing repeats or order

use serde_json::json;

use crate::evaluation_order::{
    Answer, Decline, Refusals, assert_answer, assert_declined, forces_compiled,
};
use crate::harness::{AUTO_COLD, counts};
use crate::support::{BACKENDS, Ends, check, ends_as, modes, write_spec};

const LAZY_UNION: Decline =
    Decline::Identity("an assignment from a union TLC may or may not keep lazily");
const UNBUILT: Decline = Decline::Identity(
    "an assignment from a set TLC may hold unbuilt, which it enumerates with repeats",
);
const SHARED: Decline =
    Decline::Identity("walking a constant definition whose set may repeat members");
const RUNTIME: Decline = Decline::Runner("unsupported builtin in compiled model");

const SHARED_S: Decline = Decline::Runner(
    "walking the constant definition S, an unbuilt union with a member on both sides",
);
const SHARED_R: Decline = Decline::Runner(
    "walking the constant definition R, an unbuilt union with a member on both sides",
);
/// An explicit storage mode forces compilation even on the default backend
fn refused(tla: &std::path::Path, cfg: &std::path::Path, why: Refusals) {
    let name = tla.file_stem().unwrap().to_str().unwrap();
    for backend in crate::gen_error_class::EVERY_BACKEND {
        for mode in modes(tla.parent().unwrap(), name) {
            let (code, v) = check(tla, cfg, backend, &mode);
            let at = format!("{name} {backend} {mode:?}");
            if mode.is_empty() {
                why.assert(&at, code, &v);
            } else if backend == "interp" {
                assert_declined(
                    &at,
                    code,
                    &v,
                    Decline::Runner(
                        "compact tables, spill budgets and fixed frontiers require a compiled CPU search",
                    ),
                );
            } else {
                assert_declined(&at, code, &v, why.compiled);
            }
        }
    }
}

/// Why a compiled search cannot tell which entries a test with effects meets
const UNTOLD_WALK: &str = "a test with effects of each entry of a set TLC may hold unsorted, in an \
                           order the syntax does not tell";

fn verify(tla: &std::path::Path, cfg: &std::path::Path, why: Option<Decline>, want: Answer) {
    verify_storage(tla, cfg, why, why, want);
}

fn verify_storage(
    tla: &std::path::Path,
    cfg: &std::path::Path,
    exact: Option<Decline>,
    compact: Option<Decline>,
    want: Answer,
) {
    let name = tla.file_stem().unwrap().to_str().unwrap();
    for backend in crate::harness::active_backends(&[AUTO_COLD, "interp", "jit", "rustc"]) {
        for (i, mode) in modes(tla.parent().unwrap(), name).iter().enumerate() {
            if i > 0 && backend == "interp" {
                continue;
            }
            let (code, v) = check(tla, cfg, backend, mode);
            let at = format!("{name} mode {i} {backend}");
            let why = if mode.is_empty() { exact } else { compact };
            if let Some(stop) = why.filter(|_| i > 0 || forces_compiled(backend)) {
                assert_declined(&at, code, &v, stop);
            } else {
                assert_answer(&at, code, &v, &want);
            }
        }
    }
}

fn spec(name: &str, vars: &str, defs: &str) -> String {
    format!("---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLES {vars}\n{defs}\n====\n")
}

fn spec_tlc(name: &str, vars: &str, defs: &str) -> String {
    format!("---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLES {vars}\n{defs}\n====\n")
}

/// TLC 2026.11.28's generated and distinct counts across both CPU backends and all three
/// storage modes
#[test]
fn an_unbuilt_union_counts_its_repeats_as_tlc_does() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        // <<1,1>> is in both operands: 4 successors, 1 initial state
        (
            "CupEnum",
            spec(
                "CupEnum",
                "x",
                "Init == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in {<<1,1>>,<<3,3>>} \\cup ((1..2) \\X (1..1))",
            ),
            (4, 5, 2),
        ),
        // two built operands: TLC builds the union, so <<1,1>> is met once
        (
            "CupBuilt",
            spec(
                "CupBuilt",
                "x",
                "Init == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in {<<1,1>>, <<2,1>>} \\cup {<<1,1>>}",
            ),
            (3, 3, 2),
        ),
        // a state variable's set, built or not, stays first ahead of an unbuilt operand:
        // `s.cup(other)` keeps a SetCupValue(s, other) and so does `new SetCupValue(s, other)`,
        // so <<1,1>> is met twice, after <<2,1>>
        (
            "CupVar",
            spec(
                "CupVar",
                "x, s",
                "Init == x = <<0,0>> /\\ s = {<<1,1>>, <<2,1>>}\nNext == x = <<0,0>> /\\ x' \\in s \\cup ((1..1) \\X (1..1)) /\\ UNCHANGED s",
            ),
            (3, 4, 2),
        ),
        // the same from each of two initial states
        (
            "CupVarDynamic",
            spec(
                "CupVarDynamic",
                "x, s",
                "Init == x = <<0,0>> /\\ s \\in {{<<1,1>>, <<2,1>>}, {<<2,1>>}}\nNext == x = <<0,0>> /\\ x' \\in s \\cup ((1..1) \\X (1..1)) /\\ UNCHANGED s",
            ),
            (6, 7, 2),
        ),
    ];
    for (name, tla, want) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in BACKENDS {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                assert_eq!(code, Some(0), "{name} mode {i} {backend}: {v}");
                assert_eq!(counts(&v), want, "{name} mode {i} {backend}: {v}");
            }
        }
    }
}

/// TLC builds a shared union in place when another use needs its members
#[test]
fn shared_unions_observe_when_their_members_are_listed() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        // TLC: 4 generated, as Cardinality builds S before Next enumerates it
        (
            "CupCounted",
            "---- MODULE CupCounted ----\nEXTENDS Naturals, FiniteSets\nVARIABLES x\n\
             S == {<<1,1>>,<<3,3>>} \\cup ((1..2) \\X (1..1))\nInit == x = <<0,0>>\n\
             Next == x = <<0,0>> /\\ x' \\in S\nInv == Cardinality(S) > 0\n====\n"
                .to_string(),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        // TLC: 4 generated, as for CupCounted
        (
            "RcdOverlapCounted",
            "---- MODULE RcdOverlapCounted ----\nEXTENDS Integers, FiniteSets\nVARIABLES x\n\
             R == [a: {0}, b: 0..1] \\cup [a: {0}, b: 1..2]\nInit == x = [a |-> 9, b |-> 9]\n\
             Next == x.a = 9 /\\ x' \\in R\nInv == Cardinality(R) >= 0\n====\n"
                .to_string(),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        // TLC: 6 generated; the union operand may build S, so it stays refused
        (
            "CupSharedNested",
            spec(
                "CupSharedNested",
                "x",
                "S == {<<1,1>>,<<3,3>>} \\cup ((1..2) \\X (1..1))\nInit == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in S \\cup {<<5,5>>}",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        // TLC: 7 initial states, 6 distinct, as F(0) and F(1) share <<0>> and one IF arm is
        // written out while the other is a function set
        (
            "MixedIfOverlap",
            spec(
                "MixedIfOverlap",
                "x",
                "F(n) == IF n = 0 THEN {<<0>>} ELSE [1..n -> 0..1]\nS == UNION {F(n) : n \\in 0..2}\nInit == x \\in S\nNext == UNCHANGED x",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "CupSharedNested",
            spec(
                "CupSharedNested",
                "x",
                "S == {<<1,1>>,<<3,3>>} \\cup ((1..2) \\X (1..1))\nInit == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in S \\cup {<<5,5>>}",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
    ];
    for (name, tla, cfg_src) in cases {
        let (spec, cfg) = write_spec(dir.path(), name, &tla, cfg_src);
        let why = match name {
            "RcdOverlapCounted" => Refusals {
                compiled: Decline::SetOrder,
                ..Refusals::same(SHARED_R)
            },
            "MixedIfOverlap" => {
                let why = "which TLC walks with repeats or out of order until it converts it in place to its sorted listing";
                Refusals {
                    interp: Decline::Runner(why),
                    cold: Decline::Generation(why),
                    compiled: Decline::Identity(
                        "an assignment from a UNION whose order the syntax does not tell",
                    ),
                }
            }
            "CupCounted" | "CupSharedNested" => Refusals {
                compiled: Decline::SetOrder,
                ..Refusals::same(SHARED_S)
            },
            _ => unreachable!(),
        };
        refused(&spec, &cfg, why);
    }
}

/// The interpreter can enumerate unshared unions even when the compiled search cannot
#[test]
fn unshared_unions_preserve_operand_order_and_multiplicity() {
    let dir = tempfile::tempdir().unwrap();
    let cases = [
        // even beside a built literal, a state variable may hold a non-Reducible set at run
        // time, so the compiled check refuses it while tier 0 walks the value it holds
        (
            "CupVarBesideBuilt",
            spec(
                "CupVarBesideBuilt",
                "x, s",
                "Init == x = <<0,0>> /\\ s = ((1..2) \\X (1..1))\nNext == x = <<0,0>> /\\ x' \\in s \\cup {<<1,1>>} /\\ UNCHANGED s",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "NestedWitness",
            spec(
                "NestedWitness",
                "x, s",
                "Init == x = <<0,0>> /\\ s = {<<5,5>>}\nNext == UNCHANGED <<x,s>>\nInv == ENABLED (x' \\in (((0..0) \\X (0..0)) \\cup s) \\cup ((9..9) \\X (9..9))\n                /\\ IF x' = <<0,0>> THEN TRUE ELSE <<TRUE>>[5]\n                /\\ UNCHANGED s)",
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "EnCupLazyUnknown",
            spec(
                "EnCupLazyUnknown",
                "x, s",
                "Init == x = <<0,0>> /\\ s = {<<5,5>>}\nNext == UNCHANGED <<x, s>>\nInv == ENABLED (x' \\in ((0..0) \\X (0..0)) \\cup s /\\ x' = <<0,0>> /\\ UNCHANGED s)",
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "FcnUnion",
            spec(
                "FcnUnion",
                "x",
                "Init == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in ([k \\in {1} |-> {<<1,1>>} \\cup ((1..1) \\X (1..1))])[1]",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "FunctionWitness",
            spec(
                "FunctionWitness",
                "x",
                "Init == x = <<0,0>>\nNext == UNCHANGED x\nInv == ENABLED (x' \\in ([k \\in {1} |-> {<<5,5>>} \\cup ((0..0) \\X (0..0))])[1] /\\ IF x' = <<0,0>> THEN TRUE ELSE <<TRUE>>[5])",
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "RecurUnion",
            spec(
                "RecurUnion",
                "x",
                "RECURSIVE U(_)\nU(n) == IF n = 0 THEN {<<1,1>>} \\cup ((1..1) \\X (1..1)) ELSE U(n - 1)\nInit == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in U(1)",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "RecursiveWitness",
            spec(
                "RecursiveWitness",
                "x",
                "RECURSIVE U(_)\nU(n) == IF n = 0 THEN {<<5,5>>} \\cup ((0..0) \\X (0..0)) ELSE U(n - 1)\nInit == x = <<0,0>>\nNext == UNCHANGED x\nInv == ENABLED (x' \\in U(1) /\\ IF x' = <<0,0>> THEN TRUE ELSE <<TRUE>>[5])",
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
    ];
    for (name, tla, cfg_src) in cases {
        let (spec, cfg) = write_spec(dir.path(), name, &tla, cfg_src);
        let single = [json!({"x":"<<0, 0>>"})];
        let pair = [json!({"x":"<<0, 0>>","s":"{<<5, 5>>}"})];
        let (why, answer) = match name {
            "CupVarBesideBuilt" => (Some(Decline::SetOrder), Answer::passed((3, 4, 2))),
            "FcnUnion" => (Some(Decline::SetOrder), Answer::passed((2, 3, 2))),
            "RecurUnion" => (None, Answer::passed((2, 3, 2))),
            "FunctionWitness" => (
                Some(UNBUILT),
                Answer::invariant_error(75, "Inv", (1, 1, 1), &single),
            ),
            "RecursiveWitness" => (None, Answer::invariant_error(75, "Inv", (1, 1, 1), &single)),
            "NestedWitness" => (None, Answer::invariant_error(75, "Inv", (1, 1, 1), &pair)),
            "EnCupLazyUnknown" => (None, Answer::passed((1, 2, 1))),
            _ => unreachable!(),
        };
        verify(&spec, &cfg, why, answer);
    }
}

/// A definition without parameters whose every use is a membership test or the set a
/// quantifier, CHOOSE, filter or map enumerates is never built in place, so TLC enumerates
/// it as written at each use: repeats of an unbuilt union kept, the operands of a union of
/// function sets with distinct domain sizes in order, and a cfg substitution for `Nat` or
/// `Seq` read before the built-in name. TLC 2026.11.28's generated, distinct and depth
#[test]
fn a_shared_union_only_enumerated_keeps_tlcs_repeats() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let module = |name: &str, extends: &str, vars: &str, defs: &str| {
        format!("---- MODULE {name} ----\nEXTENDS {extends}\nVARIABLES {vars}\n{defs}\n====\n")
    };
    let cases = [
        (
            "CupShared",
            spec(
                "CupShared",
                "x",
                "S == {<<1,1>>,<<3,3>>} \\cup ((1..2) \\X (1..1))\nInit == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in S",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (4, 5, 2),
        ),
        (
            "CupSharedInit",
            spec(
                "CupSharedInit",
                "x",
                "S == {<<1,1>>,<<3,3>>} \\cup ((1..2) \\X (1..1))\nInit == x \\in S\nNext == UNCHANGED x",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (3, 7, 1),
        ),
        (
            "RcdOverlap",
            module(
                "RcdOverlap",
                "Integers",
                "x",
                "R == [a: {0}, b: 0..1] \\cup [a: {0}, b: 1..2]\nInit == x = [a |-> 9, b |-> 9]\nNext == x.a = 9 /\\ x' \\in R",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (4, 5, 2),
        ),
        (
            "ProdUnion",
            module(
                "ProdUnion",
                "Integers",
                "x",
                "Pairs == ((0..1) \\X (0..1)) \\cup ((2..3) \\X (2..3))\nInit == x = <<0, 0>>\nNext == x' \\in Pairs",
            ),
            "INIT Init\nNEXT Next\n",
            (8, 65, 2),
        ),
        (
            "StoreUnion",
            module(
                "StoreUnion",
                "Integers",
                "x, y",
                "S == {<<0, 0>>, <<0, 1>>}\nT == (0..1) \\X (0..1)\nU == T \\cup S\nInit == x = 0 /\\ y = {}\nNext == x = 0 /\\ x' = 1 /\\ y' = U",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (2, 2, 2),
        ),
        (
            "NamedSeqSet",
            module(
                "NamedSeqSet",
                "Integers, Sequences",
                "f",
                "LimitedSeq(S) == UNION {[1..n -> S] : n \\in 1..2}\nCorpus == LimitedSeq(0..1)\nInit == f \\in Corpus\nNext == UNCHANGED f\nTypeOK == f \\in Corpus",
            ),
            "INIT Init\nNEXT Next\nINVARIANT TypeOK\n",
            (6, 12, 1),
        ),
        (
            "SeqNat",
            module(
                "SeqNat",
                "Integers, Sequences",
                "f",
                "MCNat == 0..2\nMCSeq(S) == UNION {[1..n -> S] : n \\in Nat}\nInit == f \\in Seq(Nat)\nNext == UNCHANGED f\nMCConstraint == Len(f) <= 2",
            ),
            "CONSTANT Nat <- MCNat\nCONSTANT Seq <- MCSeq\nINIT Init\nNEXT Next\nCONSTRAINT MCConstraint\n",
            (13, 26, 1),
        ),
        // one IF arm written out, the other a function set, of distinct domain sizes
        (
            "MixedIfApart",
            spec(
                "MixedIfApart",
                "x",
                "F(n) == IF n = 0 THEN {<<>>} ELSE [1..n -> 0..1]\nS == UNION {F(n) : n \\in 0..2}\nInit == x \\in S\nNext == UNCHANGED x",
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (7, 14, 1),
        ),
    ];
    for (name, tla, cfg_src, want) in cases {
        let (tla, cfg) = write_spec(dir.path(), name, &tla, cfg_src);
        // the interpreter does not track which use builds a shared union
        let interp = match name {
            "CupShared" | "CupSharedInit" => Some(SHARED_S),
            "RcdOverlap" => Some(SHARED_R),
            _ => None,
        };
        let answer = Answer::passed(want);
        for backend in BACKENDS {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                assert_answer(&format!("{name} mode {i} {backend}"), code, &v, &answer);
            }
        }
        let (code, v) = check(&tla, &cfg, "interp", &[]);
        match interp {
            Some(stop) => assert_declined(&format!("{name} interp"), code, &v, stop),
            None => assert_answer(&format!("{name} interp"), code, &v, &answer),
        }
    }
}

/// Which uses of a shared definition build it. An ASSUME, a definition or a check that only
/// enumerates S or tests membership leaves it unbuilt, and Init meets {} and {2} twice. Any
/// other use may build it, used by the search or not, and the walk is refused: TLC 2026.11.28
/// gives 6 initial states for each of those here
#[test]
fn a_use_that_may_build_a_shared_union_refuses_its_walk() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let enumerated = Answer::passed((6, 8, 1));
    let cases = [
        ("Exists", r"ASSUME \E y \in S : y = {3}", None),
        ("Forall", r"ASSUME \A y, z \in S : y # {7}", None),
        ("Chosen", r"ASSUME (CHOOSE y \in S : y # {7}) # {8}", None),
        (
            "Mapped",
            r"ASSUME Cardinality({y \cup {5} : y \in S}) > 0",
            None,
        ),
        (
            "Filtered",
            r"ASSUME Cardinality({y \in S : y # {7}}) > 0",
            None,
        ),
        ("Member", r"ASSUME {2} \in S /\ {7} \notin S", None),
        (
            "Domain",
            r"ASSUME [y \in S |-> 1] # [y \in {1} |-> 2]",
            Some(SHARED),
        ),
        (
            "Powerset",
            r"ASSUME Cardinality(SUBSET S) > 0",
            Some(SHARED),
        ),
        ("UnusedCount", r"N == Cardinality(S)", Some(SHARED)),
        ("Alias", "T == S\nASSUME Cardinality(T) > 0", Some(SHARED)),
        (
            "Argument",
            "P(a) == Cardinality(a) > 0\nASSUME P(S)",
            Some(SHARED),
        ),
        (
            "LetBound",
            r"ASSUME LET l == S IN Cardinality(l) > 0",
            Some(SHARED),
        ),
        (
            "Equal",
            "R == [a |-> S]\nASSUME R # [a |-> {1}]",
            Some(SHARED),
        ),
    ];
    for (name, used, why) in cases {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, FiniteSets\nVARIABLE x\n\
             S == (SUBSET {{2, 3}}) \\cup (SUBSET {{1, 2}})\n{used}\n\
             Init == x \\in S\nNext == FALSE /\\ UNCHANGED x\n====\n"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in crate::harness::active_backends(&["jit", "rustc"]) {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} {backend}");
            match why {
                Some(stop) => assert_declined(&at, code, &v, stop),
                None => assert_answer(&at, code, &v, &enumerated),
            }
        }
    }
}

/// Init counts every initial state TLC's getInitStates produces (including repeats from
/// lazy unions and overlapping disjuncts) while keeping distinct states once, and folds
/// guards once all variables are assigned. Checked against TLC 2026.11.28 across exact,
/// `--compact` and `--spill`
#[test]
fn init_over_an_unbuilt_union_matches_tlc_across_storage_modes() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        (
            "InitCup",
            spec(
                "InitCup",
                "x",
                "Init == x \\in {<<1,1>>,<<3,3>>} \\cup ((1..2) \\X (1..1))\nNext == UNCHANGED x",
            ),
            (3, 7, 1),
        ),
        (
            "InitCupRev",
            spec(
                "InitCupRev",
                "x",
                "Init == x \\in ((1..2) \\X (1..1)) \\cup {<<1,1>>,<<3,3>>}\nNext == UNCHANGED x",
            ),
            (3, 7, 1),
        ),
        (
            "InitDisj",
            spec(
                "InitDisj",
                "x",
                "Init == (x \\in 0..1) \\/ (x \\in 1..2)\nNext == UNCHANGED x",
            ),
            (3, 7, 1),
        ),
        (
            "InitGuardAfterAll",
            spec(
                "InitGuardAfterAll",
                "x",
                "Init == x \\in 0..1 /\\ (x = 0 \\/ x = 0)\nNext == UNCHANGED x",
            ),
            (1, 2, 1),
        ),
    ];
    for (name, tla, want) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in BACKENDS {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                assert_eq!(code, Some(0), "{name} mode {i} {backend}: {v}");
                assert_eq!(counts(&v), want, "{name} mode {i} {backend}: {v}");
            }
        }
    }
}

/// TLC's OPCODE_cup puts a built right operand before a lazy left operand (`val2.cup(val1)`),
/// so ENABLED over `((0..0) \X (0..0)) \cup {<<5,5>>,<<6,6>>}` tries `<<5,5>>` first and
/// raises TLC's evaluation error (exit 75). Checked against TLC 2026.11.28 across both CPU
/// backends and all three storage modes
#[test]
fn enabled_over_an_unbuilt_union_follows_tlc_operand_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        (
            "EnCupSwapErr",
            spec(
                "EnCupSwapErr",
                "x",
                "Init == x = <<0,0>>\nNext == UNCHANGED x\nInv == ENABLED (x' \\in ((0..0) \\X (0..0)) \\cup {<<5,5>>,<<6,6>>} /\\ IF x' = <<0,0>> THEN TRUE ELSE <<TRUE>>[5])",
            ),
            75,
            None,
        ),
        (
            "EnCupBuiltFirstHit",
            spec(
                "EnCupBuiltFirstHit",
                "x",
                "Init == x = <<0,0>>\nNext == UNCHANGED x\nInv == ENABLED (x' \\in {<<0,0>>,<<6,6>>} \\cup ((5..5) \\X (5..5)) /\\ IF x' = <<0,0>> THEN TRUE ELSE <<TRUE>>[5])",
            ),
            0,
            Some((1, 2, 1)),
        ),
        (
            "EnCupLazyLazyHit",
            spec(
                "EnCupLazyLazyHit",
                "x",
                "Init == x = <<0,0>>\nNext == UNCHANGED x\nInv == ENABLED (x' \\in ((0..0) \\X (0..0)) \\cup ((5..5) \\X (5..5)) /\\ IF x' = <<0,0>> THEN TRUE ELSE <<TRUE>>[5])",
            ),
            0,
            Some((1, 2, 1)),
        ),
        (
            "EnCupNestedSwapErr",
            spec(
                "EnCupNestedSwapErr",
                "x",
                "Init == x = <<0,0>>\nNext == UNCHANGED x\nInv == ENABLED (x' \\in ({<<1,1>>} \\cup ((2..2) \\X (2..2))) \\cup {<<3,3>>} /\\ IF x' = <<1,1>> THEN TRUE ELSE <<TRUE>>[5])",
            ),
            75,
            None,
        ),
    ];
    for (name, tla, want_exit, want_counts) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla,
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in BACKENDS {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                assert_eq!(code, Some(want_exit), "{name} mode {i} {backend}: {v}");
                if let Some(want) = want_counts {
                    assert_eq!(counts(&v), want, "{name} mode {i} {backend}: {v}");
                }
            }
        }
    }
}

/// TLC evaluates each operand of a union once: the left one reads register 0 before the
/// right one writes it, so `Init` holds `<<0,0>>` and `<<1,0>>`. TLC 2026.11.28: exit 12 with
/// `x = <<0,0>>`, and 2 generated, 1 distinct
#[test]
fn a_union_operand_is_evaluated_once() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let defs = "ASSUME TLCSet(0, 0)\nInit == x \\in {<<TLCGet(0),0>>} \\cup (((IF TLCSet(0,1) THEN 1 ELSE 2)..1) \\X (0..0))";
    let module = |name: &str, init: &str, inv: &str| {
        spec_tlc(
            name,
            "x",
            &format!("{defs}{init}\n{inv}Next == UNCHANGED x"),
        )
    };
    let (tla, cfg) = write_spec(
        dir.path(),
        "InitUnionReplayInvariant",
        &module("InitUnionReplayInvariant", "", "Inv == x # <<0,0>>\n"),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n",
    );
    verify(
        &tla,
        &cfg,
        None,
        Answer::violated_initially("Inv", &[json!({"x":"<<0, 0>>"})]),
    );
    let (tla, cfg) = write_spec(
        dir.path(),
        "InitUnionReplayGuard",
        &module("InitUnionReplayGuard", "\n        /\\ x = <<0,0>>", ""),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    verify(&tla, &cfg, None, Answer::passed((1, 2, 1)));
}

/// `R(0)` is a call whose body is a set written out, which TLC builds, so OPCODE_cup puts it
/// before the set of tuples to its left and Init meets `<<0,0>>` first. TLC 2026.11.28: exit
/// 12 with `x = <<0,0>>`
#[test]
fn a_called_built_operand_comes_first_in_every_storage_mode() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "InitUnknownOrder",
        &spec(
            "InitUnknownOrder",
            "x",
            "R(k) == {<<k,k>>}\nInit == x \\in ((5..5) \\X (5..5)) \\cup R(0)\nInv == x = <<1,1>>\nNext == UNCHANGED x",
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nINVARIANT Inv\n",
    );
    for backend in BACKENDS {
        for (i, mode) in modes(dir.path(), "InitUnknownOrder").iter().enumerate() {
            let (code, v) = check(&tla, &cfg, backend, mode);
            assert_eq!(code, Some(12), "mode {i} {backend}: {v}");
            assert_eq!(
                v["trace"][0]["tla"]["x"], "<<0, 0>>",
                "mode {i} {backend}: {v}"
            );
        }
    }
}

/// A union TLC leaves unbuilt keeps its repeats when a call returns it, an IF takes it, or a
/// filter, difference, or Cartesian product wraps it, and through partial assignments in the
/// same Init, Next, or ENABLED walk. Checked against TLC 2026.11.28 across both CPU backends
/// and all three storage modes
#[test]
fn a_wrapped_unbuilt_union_keeps_its_repeats() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let same = "{<<1,1>>} \\cup ((1..1) \\X (1..1))";
    let next = |set: &str| format!("Init == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in {set}");
    let mut deep = same.to_string();
    for _ in 0..65 {
        deep = format!("(IF x = <<0,0>> THEN {deep} ELSE {{}})");
    }
    let cases = [
        (
            "UnionCall",
            "x",
            format!(
                "S(k) == {{<<k,k>>}} \\cup ((k..k) \\X (k..k))\n{}",
                next("S(1)")
            ),
            (2, 3, 2),
        ),
        (
            "UnionIf",
            "x",
            next("(IF x = <<0,0>> THEN {<<1,1>>} \\cup ((1..1) \\X (1..1)) ELSE {})"),
            (2, 3, 2),
        ),
        (
            "UnionFiltered",
            "x",
            next("{t \\in {<<1,1>>} \\cup ((1..1) \\X (1..1)) : TRUE}"),
            (2, 3, 2),
        ),
        (
            "UnionDiff",
            "x",
            next("(({<<1,1>>} \\cup ((1..1) \\X (1..1))) \\ {<<3,3>>})"),
            (2, 3, 2),
        ),
        (
            "OrderInit",
            "x",
            "S(k) == {<<k,k>>,<<3,3>>} \\cup ((1..2) \\X (1..1))\nInit == x \\in S(1)\nNext == UNCHANGED x"
                .to_string(),
            (3, 7, 1),
        ),
        (
            "ProductUnion",
            "x",
            format!(
                "Init == x = <<<<0,0>>,<<0,0>>>>\nNext == x = <<<<0,0>>,<<0,0>>>> /\\ x' \\in (({same}) \\X {{<<0,0>>}})"
            ),
            (2, 3, 2),
        ),
        ("DeepUnion", "x", next(&deep), (2, 3, 2)),
        (
            "UnknownInit",
            "x, s",
            format!("Init == /\\ s = ({same})\n        /\\ x \\in s \\cup {{<<1,1>>}}\nNext == UNCHANGED <<x,s>>"),
            (1, 4, 1),
        ),
        (
            "UnknownPrimed",
            "x, s",
            format!("Init == x = <<0,0>> /\\ s = {{}}\nNext == /\\ x = <<0,0>>\n        /\\ s' = ({same})\n        /\\ x' \\in s' \\cup {{<<1,1>>}}"),
            (2, 4, 2),
        ),
        (
            "VariableDirect",
            "x, s",
            format!("Init == x = <<0,0>> /\\ s = ({same})\nNext == x = <<0,0>> /\\ x' \\in s /\\ UNCHANGED s"),
            (2, 2, 2),
        ),
    ];
    for (name, vars, defs, want) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(name, vars, &defs),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        let why = match name {
            "UnionIf" | "ProductUnion" | "DeepUnion" | "UnknownPrimed" | "VariableDirect" => {
                Some(Decline::SetOrder)
            }
            "UnknownInit" => Some(LAZY_UNION),
            _ => None,
        };
        verify(&tla, &cfg, why, Answer::passed(want));
    }
}

/// ENABLED must walk the union just assigned to s' before sorting the prospective state
#[test]
fn enabled_lists_a_newly_assigned_union_in_operand_order() {
    let dir = tempfile::tempdir().unwrap();
    let trace = [json!({"s":"{}","x":"<<0, 0>>"})];
    for (name, first, second, want) in [
        (
            "PartialWitness",
            5,
            0,
            Answer::invariant_error(75, "Inv", (1, 1, 1), &trace),
        ),
        ("Reversed", 0, 5, Answer::passed((1, 2, 1))),
    ] {
        let defs = format!(
            "Init == x = <<0,0>> /\\ s = {{}}\nNext == UNCHANGED <<x,s>>\nInv == ENABLED (/\\ s' = ({{<<{first},{first}>>}} \\cup (({second}..{second}) \\X ({second}..{second}))) /\\ x' \\in s' /\\ IF x' = <<0,0>> THEN TRUE ELSE <<TRUE>>[5])"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(name, "x, s", &defs),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        verify(&tla, &cfg, None, want);
    }
}

fn witness_spec(
    dir: &std::path::Path,
    name: &str,
    action: &str,
) -> (std::path::PathBuf, std::path::PathBuf) {
    let defs = format!(
        r"Init == x = <<0,0>> /\ y = <<0,0>> /\ s = {{}}
Next == UNCHANGED <<x,y,s>>
U == {{<<5,5>>}} \cup ((0..0) \X (0..0))
Inv == ENABLED (/\ {action} /\ IF y' = <<0,0>> THEN TRUE ELSE <<TRUE>>[5])"
    );
    write_spec(
        dir,
        name,
        &spec(name, "x, y, s", &defs),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    )
}

const NESTED_WITNESSES: [(&str, &str); 4] = [
    ("WitnessRecord", r"s' = [a |-> U] /\ y' \in s'.a"),
    ("WitnessTuple", r"s' = <<U>> /\ y' \in s'[1]"),
    ("WitnessMember", r"s' \in {U} /\ y' \in s'"),
    ("WitnessPrimed", r"s' = [a |-> U] /\ y' \in (s.a)'"),
];

/// TLC reaches the bad pair first. The interpreter refuses unions retained inside
/// another value, and no compiled mode may report success by sorting that value
#[test]
fn nested_witnesses_do_not_sort_lazy_unions() {
    const KEPT: &str = "the union {<<0, 0>>, <<5, 5>>} kept inside a value or state, which TLC \
                        walks as written and with repeats until it converts it in place";
    let dir = tempfile::tempdir().unwrap();
    for (name, action) in NESTED_WITNESSES {
        let (tla, cfg) = witness_spec(dir.path(), name, action);
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            for mode in modes(dir.path(), name) {
                if backend == "interp" && !mode.is_empty() {
                    continue;
                }
                let (code, v) = check(&tla, &cfg, backend, &mode);
                let why = match backend {
                    "interp" => Decline::Runner(KEPT),
                    AUTO_COLD if mode.is_empty() => Decline::Generation(KEPT),
                    _ => UNBUILT,
                };
                assert_declined(&format!("{name} {backend} {mode:?}"), code, &v, why);
            }
        }
    }
}

/// ENABLED may give a variable a different shape from its stored value. Sorting the
/// witness would try the successful pair first and hide the out-of-bounds lookup
#[test]
fn enabled_uses_the_forms_assigned_on_its_own_path() {
    let dir = tempfile::tempdir().unwrap();
    let trace = [json!({"s":"{}", "x":"<<0, 0>>", "y":"<<0, 0>>"})];
    let error = Answer::invariant_error(75, "Inv", (1, 1, 1), &trace);
    for (name, action, why, want) in [
        (
            "WitnessCopy",
            r"s' = U /\ x' = s' /\ y' \in x'",
            Some(UNBUILT),
            error,
        ),
        (
            "WitnessFilter",
            r"s' = U /\ y' \in {t \in s' : TRUE}",
            Some(Decline::Identity(
                "an assignment from a set TLC may or may not keep lazily",
            )),
            error,
        ),
        (
            "WitnessUnion",
            r"s' = U /\ y' \in (s' \cup {<<7,7>>})",
            Some(LAZY_UNION),
            error,
        ),
        (
            "WitnessConditional",
            r"s' = (IF x = <<0,0>> THEN U ELSE {}) /\ y' \in s'",
            Some(UNBUILT),
            error,
        ),
        (
            "WitnessDifference",
            r"s' = U \ {<<9,9>>} /\ y' \in s'",
            Some(UNBUILT),
            error,
        ),
        (
            "WitnessCase",
            r"s' = (CASE x = <<0,0>> -> U [] OTHER -> {}) /\ y' \in s'",
            Some(UNBUILT),
            error,
        ),
        (
            "WitnessChained",
            r"s' = U /\ x' = s' \cup {<<9,9>>} /\ y' \in x'",
            Some(Decline::Generation(
                "set size: no bound proves a set build stays within TLC's limit of 1000000",
            )),
            error,
        ),
        (
            "WitnessObserved",
            r"s' = {<<5,5>>} \cup ((0..0) \X (0..0)) /\ x' \in s' /\ y' \in s'",
            Some(Decline::Generation(
                "enumerating a lazy union after another use of the witness",
            )),
            error,
        ),
        (
            "WitnessMembership",
            r"s' = U /\ <<5,5>> \in s' /\ y' \in s'",
            Some(Decline::Identity(
                "membership in a set whose lazy TLC form the syntax does not tell",
            )),
            error,
        ),
        (
            "WitnessMembershipPrimed",
            r"s' = U /\ (<<5,5>> \in s)' /\ y' \in s'",
            Some(Decline::Identity(
                "membership in a set whose lazy TLC form the syntax does not tell",
            )),
            error,
        ),
        ("WitnessDirect", r"s' = U /\ y' \in s'", None, error),
        (
            "WitnessShared",
            r"s' = U /\ U # {} /\ y' \in s'",
            Some(SHARED),
            Answer::passed((1, 2, 1)),
        ),
        (
            "WitnessCompared",
            r"s' = U /\ s' # {} /\ y' \in s'",
            Some(Decline::Generation(
                "enumerating a lazy union after another use of the witness",
            )),
            Answer::passed((1, 2, 1)),
        ),
        (
            "WitnessBuilt",
            r"s' = [a |-> {<<5,5>>, <<0,0>>}] /\ y' \in s'.a",
            None,
            Answer::passed((1, 2, 1)),
        ),
    ] {
        let (tla, cfg) = witness_spec(dir.path(), name, action);
        verify(&tla, &cfg, why, want);
    }
}

/// Lazy filters (`SetPredValue`) evaluate predicates on demand after sibling union operands,
/// interleaved with each member's continuation, stopping at the first witness in `ENABLED`,
/// and testing only candidate members in `\cap` and `\`. Checked against TLC 2026.11.28
#[test]
fn lazy_filters_evaluate_on_demand_like_tlc() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cup = "{<<0,0>>} \\cup ((1..1) \\X (1..1))";

    // FilterReadsRightWrite: right union operand sets reg 0 to 1 before lazy filter runs -> exit 12
    let (tla, cfg) = write_spec(
        dir.path(),
        "FilterReadsRightWrite",
        &spec_tlc(
            "FilterReadsRightWrite",
            "x",
            &format!(
                "ASSUME TLCSet(0,0)\nInit == x \\in ({{t \\in {cup} : TLCGet(0) = 1}} \\cup {{<<IF TLCSet(0,1) THEN 2 ELSE 3,2>>}})\nNext == UNCHANGED x\nInv == x = <<2,2>>"
            ),
        ),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    verify(
        &tla,
        &cfg,
        None,
        Answer::violated_initially("Inv", &[json!({"x":"<<0, 0>>"})]),
    );

    // FilterInterleaves: continuation sets reg 0 to 1 after <<0,0>>, so <<1,1>> is rejected
    let (tla, cfg) = write_spec(
        dir.path(),
        "FilterInterleaves",
        &spec_tlc(
            "FilterInterleaves",
            "x",
            &format!(
                "ASSUME TLCSet(0,0)\nInit == /\\ x \\in {{t \\in {cup} : TLCGet(0) = 0}}\n        /\\ TLCSet(0,1)\nNext == UNCHANGED x"
            ),
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    verify(&tla, &cfg, None, Answer::passed((1, 2, 1)));
}

/// A filter TLC keeps lazily reads register 1 when TLC tests a member, which is after the step
/// went on from the member before and wrote it, also as the right operand of a `\cap` or `\`.
/// TLC 2026.11.28 takes `<<2, 0>>` in every case
#[test]
fn a_lazy_set_reads_a_register_as_each_member_is_tested() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let pairs = "({1,2} \\X {0})";
    let late = format!("{{t \\in {pairs} : t = <<1,0>> \\/ TLCGet(1) = 1}}");
    for (form, set) in [
        ("Filter", late.clone()),
        ("FilterOfFilter", format!("{{t \\in {late} : t[2] = 0}}")),
        ("Cap", format!("({pairs} \\cap {late})")),
        (
            "Diff",
            format!("({pairs} \\ {{t \\in {pairs} : t = <<2,0>> /\\ TLCGet(1) = 0}})"),
        ),
    ] {
        let init = format!("Init == x \\in {set} /\\ TLCSet(1, 1)\nNext == UNCHANGED x");
        let next = format!(
            "Init == x = <<0,0>>\nNext == TLCGet(\"level\") = 1 /\\ x' \\in {set} /\\ TLCSet(1, 1)"
        );
        for (walk, body, passed, end) in
            [("Init", init, (2, 4, 1), 1), ("Next", next, (3, 3, 2), 2)]
        {
            let name = format!("{form}In{walk}");
            let defs = format!("ASSUME TLCSet(1, 0)\n{body}\nInv == x # <<2,0>>");
            let source = spec_tlc(&name, "x", &defs);
            let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
            let (tla, conf) = write_spec(dir.path(), &name, &source, cfg);
            verify(&tla, &conf, None, Answer::passed(passed));
            let (tla, conf) =
                write_spec(dir.path(), &name, &source, &format!("{cfg}INVARIANT Inv\n"));
            for backend in crate::gen_error_class::EVERY_BACKEND {
                let (code, v) = check(&tla, &conf, backend, &[]);
                assert_eq!(code, Some(12), "{name} {backend}: {v}");
                let trace = v["trace"].as_array().expect("a trace");
                assert_eq!(trace.len(), end, "{name} {backend}: {v}");
                assert_eq!(
                    trace[end - 1]["tla"]["x"],
                    "<<2, 0>>",
                    "{name} {backend}: {v}"
                );
            }
        }
    }
}

/// TLC evaluates a lazy set or function stored in a variable once the state is complete, after
/// Init's last write, so the state holds both members and entries of 1, where an evaluation in
/// place gives one member and entries of 0. TLC 2026.11.28 passes each invariant. An engine that
/// cannot wait for the write stops
#[test]
fn a_stored_lazy_set_never_reads_a_register_before_a_later_write() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let pairs = "({1,2} \\X {0})";
    let late = format!("{{t \\in {pairs} : t = <<1,0>> \\/ TLCGet(1) = 1}}");
    let register = Decline::Generation(
        "a register Init writes, read in a set or function TLC evaluates later",
    );
    let filter = Decline::Runner("which holds a lazy filter");
    let entries = Decline::Runner("in the entries of a function built in full");
    for (name, value, inv, interp) in [
        ("StoredFilter", late.clone(), "Cardinality(x) = 2", None),
        (
            "StoredInTuple",
            format!("<<{late}>>"),
            "Cardinality(x[1]) = 2",
            None,
        ),
        (
            "StoredCap",
            format!("({pairs} \\cap {late})"),
            "Cardinality(x) = 2",
            None,
        ),
        (
            "StoredCup",
            format!("({late} \\cup {{<<5,5>>}})"),
            "Cardinality(x) = 3",
            Some(filter),
        ),
        (
            "StoredFunction",
            format!("[t \\in {pairs} |-> TLCGet(1)]"),
            "x[<<1,0>>] = 1",
            Some(entries),
        ),
    ] {
        let defs = format!(
            "ASSUME TLCSet(1, 0)\nInit == x = {value} /\\ TLCSet(1, 1)\nNext == UNCHANGED x\nInv == {inv}"
        );
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, TLC, FiniteSets\nVARIABLES x\n{defs}\n====\n"
            ),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in crate::gen_error_class::EVERY_BACKEND {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} {backend}");
            match interp {
                _ if forces_compiled(backend) => assert_declined(&at, code, &v, register),
                None => assert_answer(&at, code, &v, &Answer::passed((1, 2, 1))),
                Some(Decline::Runner(why)) if backend == AUTO_COLD => {
                    assert_declined(&at, code, &v, Decline::Generation(why));
                }
                Some(why) => assert_declined(&at, code, &v, why),
            }
        }
    }
}

/// The predicate prints through an operator it calls. TLC 2026.11.28 tests each member after the
/// rest of the step ran for the member before. The interpreter does not hold such a test back
#[test]
fn a_lazy_filter_prints_through_an_operator() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let (tla, cfg) = write_spec(
        dir.path(),
        "FilterCallsPrint",
        &spec_tlc(
            "FilterCallsPrint",
            "x",
            r#"Test(t) == PrintT(<<"test", t>>)
Init == x = <<1,1>>
Next == x = <<1,1>> /\ x' \in {t \in (1..2) \X (1..1) : Test(t)} /\ PrintT(<<"rest", x'>>)"#,
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in crate::gen_error_class::EVERY_BACKEND {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        if backend == "interp" {
            assert_declined(
                backend,
                code,
                &v,
                Decline::Runner("PrintT in the predicate of a filter TLC keeps lazy"),
            );
            continue;
        }
        let lines = [
            r#"<<"test", <<1, 1>>>>"#,
            r#"<<"rest", <<1, 1>>>>"#,
            r#"<<"test", <<2, 1>>>>"#,
            r#"<<"rest", <<2, 1>>>>"#,
        ];
        let want = Answer::passed((2, 3, 2)).printing(&lines);
        assert_answer(backend, code, &v, &want);
    }
}

#[test]
fn a_lazy_filter_stops_at_the_first_witness() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cup = "{<<0,0>>} \\cup ((1..1) \\X (1..1))";
    let lazy_filter = format!("{{t \\in {cup} : IF t = <<0,0>> THEN TRUE ELSE <<TRUE>>[5]}}");
    // FilterWitness: ENABLED stops at <<0,0>> without testing <<1,1>>
    let (tla, cfg) = write_spec(
        dir.path(),
        "FilterWitness",
        &spec(
            "FilterWitness",
            "x",
            &format!(
                "Init == x = <<0,0>>\nNext == UNCHANGED x\nInv == ENABLED (x' \\in {lazy_filter})"
            ),
        ),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    verify(&tla, &cfg, None, Answer::passed((1, 2, 1)));
}

#[test]
fn a_lazy_filter_tests_only_the_candidate() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cup = "{<<0,0>>} \\cup ((1..1) \\X (1..1))";
    let lazy_filter = format!("{{t \\in {cup} : IF t = <<0,0>> THEN TRUE ELSE <<TRUE>>[5]}}");
    // FilterRightMember: built \cap lazy_filter tests only <<0,0>> in the filter
    let (tla, cfg) = write_spec(
        dir.path(),
        "FilterRightMember",
        &spec(
            "FilterRightMember",
            "x",
            &format!(
                "Init == x = <<9,9>>\nNext == x = <<9,9>> /\\ x' \\in ({{<<0,0>>}} \\cap {lazy_filter})"
            ),
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    // the compiled member test needs only the candidate. The interpreter
    // retains a failed filter without enough information to replay that test
    for backend in crate::gen_error_class::EVERY_BACKEND {
        for mode in modes(dir.path(), "FilterRightMember") {
            if backend == "interp" && !mode.is_empty() {
                continue;
            }
            let (code, v) = check(&tla, &cfg, backend, &mode);
            let at = format!("{backend} {mode:?}");
            if backend == "interp" {
                assert_declined(
                    &at,
                    code,
                    &v,
                    Decline::Runner(
                        r"testing membership in {x \in {<<0, 0>>, <<1, 1>>} : P}, whose predicate fails on a member",
                    ),
                );
            } else {
                assert_answer(&at, code, &v, &Answer::passed((2, 2, 2)));
            }
        }
    }
}

/// Repeated operator calls through constant or non-constant `IF` branches stay linear via
/// constant-condition pruning (`RepeatedCalls23`, `RepeatedCalls28`) and operator-form
/// memoization (`RepeatedCallsMemo28`, where `y = 0` is not syntactically constant so both
/// arms are analyzed)
#[test]
fn repeated_operator_calls_do_not_blow_up_set_form_analysis() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for n in [23usize, 28] {
        let name = format!("RepeatedCalls{n}");
        let mut defs = vec!["F0(k) == {<<k,k>>}".to_string()];
        for i in 1..=n {
            defs.push(format!(
                "F{i}(k) == IF TRUE THEN F{}(k) ELSE F{}(k)",
                i - 1,
                i - 1
            ));
        }
        defs.push("Init == x = <<0,0>>".to_string());
        defs.push(format!("Next == x = <<0,0>> /\\ x' \\in F{n}(1)"));
        let (tla, cfg) = write_spec(
            dir.path(),
            &name,
            &spec(&name, "x", &defs.join("\n")),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        verify(&tla, &cfg, None, Answer::passed((2, 2, 2)));
    }

    // `y = 0` is not syntactically constant, so shape analysis walks both arms of all 28 IFs
    // and relies on memoization to stay linear rather than visiting 2^28 call paths
    let name = "RepeatedCallsMemo28";
    let mut defs = vec!["F0(k) == {<<k,k>>}".to_string()];
    for i in 1..=28 {
        defs.push(format!(
            "F{i}(k) == IF y = 0 THEN F{}(k) ELSE F{}(k)",
            i - 1,
            i - 1
        ));
    }
    defs.push("Init == y = 0 /\\ x \\in F28(1)".to_string());
    defs.push("Next == UNCHANGED <<x, y>>".to_string());
    let (tla, cfg) = write_spec(
        dir.path(),
        name,
        &spec(name, "x, y", &defs.join("\n")),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    verify(&tla, &cfg, None, Answer::passed((1, 2, 1)));
}

/// `UNION` follows `UnionValue.union`: a `SetEnumValue` of `SetEnumValue`s (or empty `{}`)
/// reduces to a `SetEnumValue`, a strictly TLC-ordered `UnionValue` stays non-Reducible so
/// `\cup` with a built set still keeps repeats, and overlapping or interleaving `UnionValue`s
/// refuse instead of disagreeing before/after `convertAndCache()`
#[test]
fn union_reducible_strict_order_and_refusals_follow_tlc() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg_text = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";

    let accepted = [
        // TLC 2026.11.28: 3 distinct, 10 generated, depth 2 (SetEnumValue of SetEnumValues is Reducible)
        (
            "UnionSetEnumCupBuilt",
            "---- MODULE UnionSetEnumCupBuilt ----\nEXTENDS Integers\nVARIABLE x\nZ == UNION {{0, 1}, {1, 2}}\nInit == x = 0\nNext == x' \\in Z \\cup {1}\n====\n",
            (3, 10, 2),
        ),
        // TLC 2026.11.28: 3 distinct, 13 generated, depth 2 (strictly-ordered FuncSet UnionValue stays lazy)
        (
            "UnionFuncSetCupBuilt",
            "---- MODULE UnionFuncSetCupBuilt ----\nEXTENDS Integers\nVARIABLE x\nZ == UNION {[0..(n - 1) -> 0..1] : n \\in 0..1}\nInit == x = <<>>\nNext == x' \\in Z \\cup {<<>>}\n====\n",
            (3, 13, 2),
        ),
        // TLC 2026.11.28: 1 distinct, 2 generated, depth 1 (UnionValue.union({}) is Reducible SetEnumValue)
        (
            "UnionEmptyMapCupBuilt",
            "---- MODULE UnionEmptyMapCupBuilt ----\nEXTENDS Integers\nVARIABLE x\nU == UNION {[0..n -> 0..1] : n \\in {}}\nInit == x = 0\nNext == x' \\in U \\cup {0}\n====\n",
            (1, 2, 1),
        ),
    ];

    for (name, body, want) in accepted {
        let (tla, cfg) = write_spec(dir.path(), name, body, cfg_text);
        let why = (name != "UnionSetEnumCupBuilt").then_some(LAZY_UNION);
        verify(&tla, &cfg, why, Answer::passed(want));
    }

    let refused = [
        // overlapping IntervalValues keep repeats until convertAndCache()
        (
            "UnionOverlapIntervals",
            "---- MODULE UnionOverlapIntervals ----\nEXTENDS Integers\nVARIABLE x\nU == UNION {0..2, 1..3}\nInit == x = 0\nNext == x' \\in U\n====\n",
        ),
        // disjoint but interleaving products flip enumeration order after convertAndCache()
        (
            "UnionInterleaveOrder",
            "---- MODULE UnionInterleaveOrder ----\nEXTENDS Integers\nVARIABLE x\nU == UNION {{1, 3} \\X {0}, {2} \\X {0}}\nInit == x = <<0, 0>>\nNext == x' \\in U\n====\n",
        ),
    ];

    for (name, body) in refused {
        let (tla, cfg) = write_spec(dir.path(), name, body, cfg_text);
        for backend in BACKENDS {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            assert_eq!(code, Some(1), "{name} {backend} should refuse: {v}");
            assert_eq!(
                v["result"], "stopped",
                "{name} {backend} result should be stopped: {v}"
            );
            assert_eq!(
                v["error"]["kind"], "generation",
                "{name} {backend} error kind should be generation: {v}"
            );
        }
    }
}

/// An action-level `\A` walks its instances as conjuncts TLC's `ActionItemList` holds, so a
/// lazy filter in the first instance runs the second instance (which writes register 1)
/// before it tests its next candidate: TLC 2026.11.28 finds the initial state `<<2,0>>` that
/// violates `Inv` (exit 12), and without the invariant reports 2 distinct of 4 generated.
/// `--compact` and `--spill` refuse a model that writes TLC's registers
#[test]
fn a_universal_instance_runs_before_a_filter_tests_its_next_candidate() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let defs = "ASSUME TLCSet(1, 0)\nInit == /\\ \\A i \\in {1,2}:\n              IF i = 1\n              THEN x \\in {t \\in {1,2} \\X {0} : t = <<1,0>> \\/ TLCGet(1) = 1}\n              ELSE TLCSet(1, 1)\n        /\\ y = 0\nNext == UNCHANGED <<x,y>>\nInv == x # <<2,0>>";
    let tla = spec_tlc("ForallFilter", "x, y", defs);
    let second = [json!({"x":"<<2, 0>>","y":"0"})];
    for (name, cfg_src, want) in [
        (
            "ForallFilterInv",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            Answer::violated_initially("Inv", &second),
        ),
        (
            "ForallFilter",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            Answer::passed((2, 4, 1)),
        ),
    ] {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &tla.replace("MODULE ForallFilter ", &format!("MODULE {name} ")),
            cfg_src,
        );
        verify(&tla, &cfg, None, want);
    }
}

/// TLC's `SetOfTuplesValue.member` stops on a non-tuple, which a built `\cap` reaches by
/// testing each of its built operand's members in the product, structured
/// (`({<<0,0>>} \cup ({0} \X {0})) \X {0}`) or flat (`{0} \X {0}`): TLC 2026.11.28 exits 75
/// on the initial state. A tuple of another length is outside, as in TLC (2 generated, 2
/// distinct)
#[test]
fn a_non_tuple_tested_in_a_product_is_tlcs_error() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        (
            "ProductMembership",
            "Init == x = 0\nNext == x = 0 /\\ x' \\in ({1} \\cap (({<<0,0>>} \\cup ({0} \\X {0})) \\X {0}))",
            Some("0"),
        ),
        (
            "FlatProductMembership",
            "Init == x = 0\nNext == x = 0 /\\ x' \\in ({1} \\cap ({0} \\X {0}))",
            Some("0"),
        ),
        (
            "TupleLength",
            "Init == x = <<9>>\nNext == x = <<9>> /\\ x' \\in ({<<0,0>>, <<1>>} \\cap ({0} \\X {0}))",
            None,
        ),
    ];
    for (name, defs, error_at) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(name, "x", defs),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in BACKENDS {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                match error_at {
                    Some(x) => {
                        assert_eq!(code, Some(75), "{name} mode {i} {backend}: {v}");
                        assert_eq!(
                            v["trace"][0]["tla"]["x"], x,
                            "{name} mode {i} {backend}: {v}"
                        );
                    }
                    None => {
                        assert_eq!(code, Some(0), "{name} mode {i} {backend}: {v}");
                        assert_eq!(counts(&v), (2, 2, 2), "{name} mode {i} {backend}: {v}");
                    }
                }
            }
        }
    }
}

/// A recursive set operator is proven built only for arguments of the forms the proof
/// assumed: `R(n, S) == IF n = 0 THEN S ELSE R(n - 1, {2} \X {0})` returns a product once it
/// recurses, whose repeats TLC enumerates (3 generated in TLC 2026.11.28) and whose operand
/// order ENABLED follows (exit 75), so the compiled check refuses both, where tier 0 walks
/// them as TLC does. A recursion that keeps its argument
/// built (`R(n - 1, S \cup {<<n,0>>})`) stays proven: 3 distinct of 4 generated, as in TLC
#[test]
fn a_recursive_set_proof_needs_recursive_arguments_of_the_assumed_form() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let rec = "RECURSIVE R(_, _)\nR(n, S) == IF n = 0 THEN S ELSE R(n - 1, {2} \\X {0})\n";
    let refused = [
        (
            "RecursiveSet",
            format!("{rec}Init == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in (R(1, {{<<2,0>>}}) \\cup {{<<2,0>>}})"),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "RecursiveWitness",
            "RECURSIVE R(_, _)\nR(n, S) == IF n = 0 THEN S ELSE R(n - 1, {0} \\X {0})\nInit == x = <<0,0>>\nNext == UNCHANGED x\nInv == ENABLED (x' \\in (R(1, {<<0,0>>}) \\cup {<<1,0>>})\n                /\\ IF x' = <<0,0>> THEN TRUE ELSE Assert(FALSE, \"built operand first\"))".to_string(),
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
    ];
    for (name, defs, cfg_src) in refused {
        let (tla, cfg) = write_spec(dir.path(), name, &spec_tlc(name, "x", &defs), cfg_src);
        if name == "RecursiveWitness" {
            verify(
                &tla,
                &cfg,
                Some(LAZY_UNION),
                Answer::invariant_error(75, "Inv", (1, 1, 1), &[]),
            );
        } else {
            verify(
                &tla,
                &cfg,
                Some(Decline::SetOrder),
                Answer::passed((2, 3, 2)),
            );
        }
    }
    let name = "RecursivePreserved";
    let (tla, cfg) = write_spec(
        dir.path(),
        name,
        &spec(
            name,
            "x",
            "RECURSIVE R(_, _)\nR(n, S) == IF n = 0 THEN S ELSE R(n - 1, S \\cup {<<n,0>>})\nInit == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in (R(2, {<<2,0>>}) \\cup ({2} \\X {0}))",
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    verify(
        &tla,
        &cfg,
        Some(Decline::SetOrder),
        Answer::passed((3, 4, 2)),
    );
}

/// TLC holds one set object for `s'`, its alias `a' = s'` and every disjunct after the
/// assignment, and converts it once a use counts it (`Cardinality(s')`) or a successor holding
/// it is fingerprinted, after which it enumerates without repeats. warpspec cannot tell from
/// the walk alone whether that happened, so a later walk refuses, where TLC 2026.11.28 reports
/// (2 generated, 2 distinct) and (4, 2). A plain alias walked once keeps the repeats, as in
/// TLC: 2 distinct of 3 generated
#[test]
fn a_set_shared_by_an_alias_or_a_fork_is_walked_once() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let refused = [
        (
            "AssignedPlainAlias",
            "a, s, x",
            "Init == a = {} /\\ s = {} /\\ x = <<0,0>>\nNext == /\\ x = <<0,0>>\n        /\\ s' = ({1} \\X {0}) \\cup {<<1,0>>}\n        /\\ a' = s'\n        /\\ Cardinality(s') = 1\n        /\\ x' \\in a'",
            (2, 2, 2),
        ),
        (
            "SharedAcrossForks",
            "s, x",
            "Init == s = {} /\\ x = <<0,0>>\nNext == /\\ x = <<0,0>>\n        /\\ s' = ({1} \\X {0}) \\cup {<<1,0>>}\n        /\\ (x' \\in s' \\/ x' \\in s')",
            (2, 4, 2),
        ),
    ];
    let with_sets = |name: &str, vars: &str, defs: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, FiniteSets\nVARIABLES {vars}\n{defs}\n====\n"
        )
    };
    for (name, vars, defs, tlc_counts) in refused {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &with_sets(name, vars, defs),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        verify(
            &tla,
            &cfg,
            Some(Decline::SetOrder),
            Answer::passed(tlc_counts),
        );
    }
    let name = "PlainAlias";
    let (tla, cfg) = write_spec(
        dir.path(),
        name,
        &with_sets(
            name,
            "a, s, x",
            "Init == a = {} /\\ s = {} /\\ x = <<0,0>>\nNext == /\\ x = <<0,0>>\n        /\\ s' = ({1} \\X {0}) \\cup {<<1,0>>}\n        /\\ a' = s'\n        /\\ x' \\in a'",
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    verify(
        &tla,
        &cfg,
        Some(Decline::SetOrder),
        Answer::passed((2, 3, 2)),
    );
}

/// TLC's `SetEnumValue.cap` and `SetEnumValue.diff` iterate `this.elems` in stored `ValueVec`
/// order (including duplicates) without normalizing first, whereas `OPCODE_sso` (`{t \in S : P}`)
/// calls `S.elements()` which normalizes `S` before filtering. When the stored order or
/// multiplicity is unknown and the other operand is an effectful lazy filter, warpspec refuses
/// rather than guessing sorted order. Confirmed against TLC 2026.11.28
#[test]
fn built_set_cap_and_diff_preserve_tlc_order_and_multiplicity() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let violations = [
        (
            "CapOrder",
            "ASSUME TLCSet(0, 0)\nInit == x \\in ({<<2,0>>, <<1,0>>} \\cap {t \\in ((1..2) \\X {0}) : IF t = <<2,0>> THEN TLCSet(0, 1) ELSE TLCGet(0) = 1})\nNext == UNCHANGED x\nInv == x = <<2,0>>",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "DiffOrder",
            "ASSUME TLCSet(0, 0)\nInit == x \\in ({<<2,0>>, <<1,0>>} \\ {t \\in ((1..2) \\X {0}) : IF t = <<2,0>> THEN ~TLCSet(0, 1) ELSE TLCGet(0) = 0})\nNext == UNCHANGED x\nInv == x = <<2,0>>",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "CapRightBuilt",
            "ASSUME TLCSet(0, 0)\nInit == x \\in ({t \\in ((1..2) \\X {0}) : IF t = <<2,0>> THEN TLCSet(0, 1) ELSE TLCGet(0) = 1} \\cap {<<2,0>>, <<1,0>>})\nNext == UNCHANGED x\nInv == x = <<2,0>>",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "CapDupOrder",
            "ASSUME TLCSet(0, 0)\nInit == x \\in ({<<1,0>>, <<1,0>>} \\cap {t \\in ((1..2) \\X {0}) : TLCSet(0, TLCGet(0) + 1) /\\ TLCGet(0) = 2})\nNext == UNCHANGED x\nInv == x = <<2,0>>",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "CapCupOrder",
            "ASSUME TLCSet(0, 0)\nInit == x \\in (({<<2,0>>, <<1,0>>} \\cup {<<3,0>>}) \\cap {t \\in ((1..3) \\X {0}) : IF t = <<2,0>> THEN TLCSet(0, 1) ELSE TLCGet(0) = 1})\nNext == UNCHANGED x\nInv == x = <<2,0>>",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "CapOrderNext",
            "ASSUME TLCSet(0, 0)\nInit == x = <<0,0>>\nNext == x = <<0,0>> /\\ x' \\in ({<<2,0>>, <<1,0>>} \\cap {t \\in ((1..2) \\X {0}) : IF t = <<2,0>> THEN TLCSet(0, 1) ELSE TLCGet(0) = 1})\nInv == x # <<1,0>>",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
    ];
    let walked = [json!({"x":"<<0, 0>>"}), json!({"x":"<<1, 0>>"})];
    for (name, defs, cfg_src) in violations {
        let (tla, cfg) = write_spec(dir.path(), name, &spec_tlc(name, "x", defs), cfg_src);
        let want = if name == "CapOrderNext" {
            Answer::violated("Inv", (2, 2, 2), &walked)
        } else {
            Answer::violated_initially("Inv", &walked[1..])
        };
        verify(&tla, &cfg, None, want);
    }

    // `{t \in {<<2,0>>, <<1,0>>} : ...}` normalizes the built set first in TLC (`OPCODE_sso`),
    // so `<<1,0>>` is tested first and fails `TLCGet(0) = 1`, leaving only `x = <<2,0>>` (exit 0)
    let (tla, cfg) = write_spec(
        dir.path(),
        "FilterBuiltOrder",
        &spec_tlc(
            "FilterBuiltOrder",
            "x",
            "ASSUME TLCSet(0, 0)\nInit == x \\in {t \\in {<<2,0>>, <<1,0>>} : IF t = <<2,0>> THEN TLCSet(0, 1) ELSE TLCGet(0) = 1}\nNext == UNCHANGED x\nInv == x = <<2,0>>",
        ),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    verify(&tla, &cfg, None, Answer::passed((1, 2, 1)));

    // TLC lists `{p : p \in S}` in order before the cap enumerates it, so `<<1,0>>` is tested
    // before `<<2,0>>` sets the register
    let (tla, cfg) = write_spec(
        dir.path(),
        "CapUnknownOrder",
        &spec_tlc(
            "CapUnknownOrder",
            "x",
            "ASSUME TLCSet(0, 0)\nInit == x \\in ({p : p \\in {<<2,0>>, <<1,0>>}} \\cap {t \\in ((1..2) \\X {0}) : IF t = <<2,0>> THEN TLCSet(0, 1) ELSE TLCGet(0) = 1})\nNext == UNCHANGED x\nInv == x = <<2,0>>",
        ),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
    );
    verify(
        &tla,
        &cfg,
        Some(Decline::Walk(UNTOLD_WALK)),
        Answer::passed((1, 2, 1)),
    );
}

/// TLC constructs `SetCapValue` (when neither operand is `Reducible`) and `SetDiffValue` (when
/// the left operand is not `Reducible`) lazily without running membership tests until the set is
/// enumerated, compared, or fingerprinted in a surviving state. Dead branches, runtime-guarded
/// dead branches, and dead `ENABLED` actions must therefore pass (exit 0), while surviving states
/// and eager built-operand `\cap`/`\` raise TLC's evaluation error (exit 75). Confirmed against
/// TLC 2026.11.28
#[test]
fn unused_lazy_cap_and_diff_do_not_evaluate_membership_eagerly() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let passing = [
        (
            "UnusedLazyCap",
            "x",
            "Init == x = {}\nNext == (x' = ((SUBSET {0}) \\cap ({0} \\X {0})) /\\ FALSE) \\/ UNCHANGED x",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (1, 2, 1),
        ),
        (
            "UnusedLazyDiff",
            "x",
            "Init == x = {}\nNext == (x' = ((SUBSET {0}) \\ ({0} \\X {0})) /\\ FALSE) \\/ UNCHANGED x",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (1, 2, 1),
        ),
        (
            "InitDeadCap",
            "x",
            "Init == (x = ((SUBSET {0}) \\cap ({0} \\X {0})) /\\ FALSE) \\/ x = {}\nNext == UNCHANGED x",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (1, 2, 1),
        ),
        (
            "GuardedDeadCap",
            "x, y",
            "Init == x = 0 /\\ y = {}\nNext == (y' = ((SUBSET {0}) \\cap ({0} \\X {0})) /\\ x = 1 /\\ x' = 1) \\/ (x' = x /\\ y' = y)",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (1, 2, 1),
        ),
        (
            "EnabledLazyCap",
            "x",
            "Init == x = {}\nNext == UNCHANGED x\nInv == ~ENABLED (x' = ((SUBSET {0}) \\cap ({0} \\X {0})) /\\ FALSE)",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
            (1, 2, 1),
        ),
    ];
    for (name, vars, defs, cfg_src, want) in passing {
        let (tla, cfg) = write_spec(dir.path(), name, &spec(name, vars, defs), cfg_src);
        let op = if name == "UnusedLazyDiff" {
            r"\"
        } else {
            r"\cap"
        };
        verify(
            &tla,
            &cfg,
            Some(Decline::Receiver(op)),
            Answer::passed(want),
        );
    }

    let failing_75 = [
        (
            "KeptLazyCapGuarded",
            "x, y",
            "Init == x = {} /\\ y = 0\nNext == y = 0 /\\ x' = ((SUBSET {0}) \\cap ({0} \\X {0})) /\\ y' = 0",
        ),
        // the successor is kept, so TLC fingerprints it and raises, guard or not
        (
            "KeptLazyCapUnguarded",
            "x",
            "Init == x = {}\nNext == x' = ((SUBSET {0}) \\cap ({0} \\X {0}))",
        ),
        (
            "InitLazyCap",
            "x",
            "Init == x = ((SUBSET {0}) \\cap ({0} \\X {0}))\nNext == UNCHANGED x",
        ),
        (
            "BuiltCapDeadGuarded",
            "x, y",
            "Init == x = {} /\\ y = 0\nNext == (y = 0 /\\ x' = ({{}, {0}} \\cap ({0} \\X {0})) /\\ FALSE /\\ y' = 0) \\/ UNCHANGED <<x, y>>",
        ),
    ];
    for (name, vars, defs) in failing_75 {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec(name, vars, defs),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        let x = [json!({"x":"{}"})];
        let xy = [json!({"x":"{}","y":"0"})];
        let init = [json!({"x":r"{{}, {0}} \cap {<<0, 0>>}"})];
        let why = (name != "BuiltCapDeadGuarded").then_some(Decline::Receiver(r"\cap"));
        let answer = match name {
            "InitLazyCap" => Answer::error(75, "init_evaluation", (0, 1, 1), &init),
            "BuiltCapDeadGuarded" => Answer::error(75, "next_evaluation", (1, 1, 1), &xy),
            "KeptLazyCapUnguarded" => Answer::error(75, "next_evaluation", (1, 2, 1), &x),
            _ => Answer::error(75, "next_evaluation", (1, 2, 1), &xy),
        };
        verify(&tla, &cfg, why, answer);
    }
}

/// `SetCapValue.Enumerator` lists the right operand and tests each member against the left
/// when the left cannot be enumerated (`Int`, `Nat`, `STRING`), as TLC 2026.11.28 does: an
/// empty right operand gives no member and no error, a right operand of ranges gives its own
/// members, and a tuple tested against `Int` raises TLC's error (exit 75)
#[test]
fn a_cap_with_an_unenumerable_left_operand_lists_the_right() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let with_ints = |name: &str, init: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLE x\nInit == {init}\nNext == UNCHANGED x\n====\n"
        )
    };
    let cases = [
        (
            "CapEmptyRight",
            "(x \\in (Int \\cap ({0} \\X {}))) \\/ x = 0",
            Some((1, 2, 1)),
        ),
        (
            "CapRightRanges",
            "x \\in (Int \\cap (UNION {1..2, 3..4}))",
            Some((4, 8, 1)),
        ),
        ("CapRightTuples", "x \\in (Int \\cap ({1} \\X {0}))", None),
    ];
    for (name, init, want) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &with_ints(name, init),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        let why = if name == "CapRightRanges" {
            Decline::Identity(
                "an assignment from a set TLC may or may not keep lazily over a set that repeats members",
            )
        } else {
            Decline::InfiniteSet
        };
        let answer = want.map_or_else(
            || Answer::error(75, "init_evaluation", (0, 0, 0), &[]),
            Answer::passed,
        );
        verify(&tla, &cfg, Some(why), answer);
    }
}

/// TLC's `SetCapValue$Enumerator` selects which operand to enumerate by the outer value's
/// `Enumerable` class (`SetDiffValue`, `SetCapValue` and `SetCupValue` all implement `Enumerable`
/// even when enumerating an inner `Int`/`Nat` fails). Never silently switch to the right operand
/// to skip an inner error, while keeping pruned and direct non-`Enumerable` controls passing.
/// Confirmed against TLC 2026.11.28
#[test]
fn nested_lazy_intersection_respects_outer_enumerable_class() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let refused = [
        (
            "NestedInfinite",
            "VARIABLES x, y\nInit == x = 0 /\\ y = {}\nNext == x = 0 /\\ x' = 1 /\\ y' = (Int \\ {0}) \\cap ({} \\X {})",
        ),
        (
            "NestedInfiniteCap",
            "VARIABLES x, y\nInit == x = 0 /\\ y = {}\nNext == x = 0 /\\ x' = 1 /\\ y' = (Int \\cap Nat) \\cap ({} \\X {})",
        ),
        (
            "NestedAction",
            "VARIABLE x\nInit == x = <<0,0>>\nNext == x' \\in ((Int \\ {0}) \\cap ({} \\X {}))",
        ),
        (
            "DiffCapCapEmpty",
            "VARIABLES x, y\nInit == x = 0 /\\ y = {}\nNext == x = 0 /\\ x' = 1 /\\ y' = (Int \\ {0}) \\cap (({} \\X {}) \\cap ({} \\X {}))",
        ),
        (
            "DiffCapCupEmpty",
            "VARIABLES x, y\nInit == x = 0 /\\ y = {}\nNext == x = 0 /\\ x' = 1 /\\ y' = (Int \\ {0}) \\cap (({} \\X {}) \\cup ({} \\X {}))",
        ),
    ];
    for (name, body) in refused {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!("---- MODULE {name} ----\nEXTENDS Integers\n{body}\n====\n"),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        if name == "NestedAction" {
            verify(
                &tla,
                &cfg,
                Some(Decline::InfiniteSet),
                Answer::error(75, "next_evaluation", (1, 1, 1), &[json!({"x":"<<0, 0>>"})]),
            );
        } else {
            verify(
                &tla,
                &cfg,
                Some(RUNTIME),
                Answer::error(
                    75,
                    "next_evaluation",
                    (1, 2, 1),
                    &[json!({"x":"0","y":"{}"})],
                ),
            );
        }
    }

    let passing = [
        (
            "NestedPruned",
            "VARIABLES x, y\nInit == x = 0 /\\ y = {}\nNext == x = 0 /\\ x' = 1 /\\ y' = (Int \\ {0}) \\cap ({} \\X {})\nKeep == x = 0",
            "INIT Init\nNEXT Next\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE\n",
            (1, 2, 1),
        ),
        (
            "NestedCapPruned",
            "VARIABLES x, y\nInit == x = 0 /\\ y = {}\nNext == x = 0 /\\ x' = 1 /\\ y' = (Int \\cap Nat) \\cap ({} \\X {})\nKeep == x = 0",
            "INIT Init\nNEXT Next\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE\n",
            (1, 2, 1),
        ),
        (
            "DirectIntCap",
            "VARIABLES x, y\nInit == x = 0 /\\ y = {}\nNext == x = 0 /\\ x' = 1 /\\ y' = Int \\cap ({} \\X {})",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (2, 2, 2),
        ),
        (
            "BuiltEmptyCap",
            "VARIABLES x, y\nInit == x = 0 /\\ y = {}\nNext == x = 0 /\\ x' = 1 /\\ y' = (Int \\ {0}) \\cap {}",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
            (2, 2, 2),
        ),
    ];
    for (name, body, cfg_src, want) in passing {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!("---- MODULE {name} ----\nEXTENDS Integers\n{body}\n====\n"),
            cfg_src,
        );
        verify(
            &tla,
            &cfg,
            (name != "BuiltEmptyCap").then_some(RUNTIME),
            Answer::passed(want),
        );
    }
}

/// TLC's `SetEnumValue.cup` returns `b` directly when `a` is empty (`{} \cup s'` aliases `s'`),
/// normalizes `b` in place when `a` is non-empty (`{e} \cup s'`), and copies `a.elems` into a new
/// `SetEnumValue` (`s' \cup {}` does not alias `s'`). Fingerprinting a sibling disjunct's
/// successor also normalizes `s'` in place. A compiled search refuses an effectful filter of a
/// set such a use may have sorted, rather than guess which visits print or write a register
#[test]
fn empty_union_preserves_shared_built_and_lazy_alias_identity() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let aliases = [
        (
            "UnionAliasPrint",
            "VARIABLES x, s, u\nInit == x = <<0,0>> /\\ s = {} /\\ u = {}\nNext == /\\ x = <<0,0>>\n        /\\ s' = {<<2,0>>, <<1,0>>, <<2,0>>}\n        /\\ u' = {} \\cup s'\n        /\\ Cardinality(s') = 2\n        /\\ x' \\in (u' \\cap {m \\in ((1..2) \\X {0}) : PrintT(m)})",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "UnionAliasVerdict",
            "VARIABLES x, s, u\nASSUME TLCSet(0, 0)\nInit == x = <<0,0>> /\\ s = {} /\\ u = {}\nNext == /\\ x = <<0,0>>\n        /\\ s' = {<<2,0>>, <<1,0>>, <<2,0>>}\n        /\\ u' = {} \\cup s'\n        /\\ Cardinality(s') = 2\n        /\\ x' \\in (u' \\cap {m \\in ((1..2) \\X {0}) : TLCSet(0, TLCGet(0) + 1)})\nInv == x = <<0,0>> \\/ TLCGet(0) = 2",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "NonEmptyLeftNormsRight",
            "VARIABLES x, s, u\nInit == x = <<0,0>> /\\ s = {} /\\ u = {}\nNext == /\\ x = <<0,0>>\n        /\\ s' = {<<2,0>>, <<1,0>>, <<2,0>>}\n        /\\ u' = {<<3,0>>} \\cup s'\n        /\\ x' \\in (s' \\cap {m \\in ((1..3) \\X {0}) : PrintT(m)})",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "EmptyCupLazyAlias",
            "VARIABLES x, s, u\nInit == x = <<0,0>> /\\ s = {} /\\ u = {}\nNext == /\\ x = <<0,0>>\n        /\\ s' = {<<2,0>>} \\cup ((1..2) \\X {0})\n        /\\ u' = {} \\cup s'\n        /\\ Cardinality(s') = 2\n        /\\ x' \\in u'",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "LazyCupEmptyAlias",
            "VARIABLES x, s, u\nInit == x = <<0,0>> /\\ s = {} /\\ u = {}\nNext == /\\ x = <<0,0>>\n        /\\ s' = {<<2,0>>} \\cup ((1..2) \\X {0})\n        /\\ u' = s' \\cup {}\n        /\\ Cardinality(s') = 2\n        /\\ x' \\in u'",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "ForkFingerprintTouch",
            "VARIABLES x, s\nInit == x = <<0,0>> /\\ s = {}\nNext == /\\ x = <<0,0>>\n        /\\ s' = {<<2,0>>, <<1,0>>, <<2,0>>}\n        /\\ ( /\\ x' = <<3,0>>\n          \\/ /\\ x' \\in (s' \\cap {m \\in ((1..2) \\X {0}) : PrintT(m)}) )",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
        (
            "ForkLazyFingerprintTouch",
            "VARIABLES x, s\nInit == x = <<0,0>> /\\ s = {}\nNext == /\\ x = <<0,0>>\n        /\\ s' = {<<1,1>>} \\cup ((1..1) \\X (1..1))\n        /\\ (x' = <<3,0>> \\/ x' \\in s')",
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        ),
    ];
    // tier 0 tracks in-place SetCupValue conversion across empty-union aliases and forks,
    // matching TLC's exact (distinct, generated, depth) = (3, 3, 2)
    let listed = ["<<1, 0>>", "<<2, 0>>"];
    let tier0_lazy_aliases = [
        "EmptyCupLazyAlias",
        "LazyCupEmptyAlias",
        "ForkLazyFingerprintTouch",
    ];
    for (name, body, cfg_src) in aliases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!("---- MODULE {name} ----\nEXTENDS Integers, TLC, FiniteSets\n{body}\n====\n"),
            cfg_src,
        );
        if tier0_lazy_aliases.contains(&name) {
            verify(
                &tla,
                &cfg,
                Some(Decline::SetOrder),
                Answer::passed((3, 3, 2)),
            );
        } else {
            let want = match name {
                "UnionAliasVerdict" => Answer::passed((3, 3, 2)),
                "ForkFingerprintTouch" => Answer::passed((4, 4, 2)).printing(&listed),
                _ => Answer::passed((3, 3, 2)).printing(&listed),
            };
            verify(&tla, &cfg, Some(Decline::Walk(UNTOLD_WALK)), want);
        }
    }

    // without normalizing `s'`, `{} \cup s'` keeps `s'`'s exact stored order and repeats; and
    // `s' \cup {}` copies `s'.elems` into a distinct SetEnumValue unaffected by `Cardinality(s')`
    let copies = [
        (
            "UnionAliasNoCard",
            "VARIABLES x, s, u\nInit == x = <<0,0>> /\\ s = {} /\\ u = {}\nNext == /\\ x = <<0,0>>\n        /\\ s' = {<<2,0>>, <<1,0>>, <<2,0>>}\n        /\\ u' = {} \\cup s'\n        /\\ x' \\in (u' \\cap {m \\in ((1..2) \\X {0}) : PrintT(m)})",
        ),
        (
            "RightEmptyCupCopies",
            "VARIABLES x, s, u\nInit == x = <<0,0>> /\\ s = {} /\\ u = {}\nNext == /\\ x = <<0,0>>\n        /\\ s' = {<<2,0>>, <<1,0>>, <<2,0>>}\n        /\\ u' = s' \\cup {}\n        /\\ Cardinality(s') = 2\n        /\\ x' \\in (u' \\cap {m \\in ((1..2) \\X {0}) : PrintT(m)})",
        ),
    ];
    for (name, body) in copies {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!("---- MODULE {name} ----\nEXTENDS Integers, TLC, FiniteSets\n{body}\n====\n"),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        verify(
            &tla,
            &cfg,
            None,
            Answer::passed((3, 3, 2)).printing(&["<<2, 0>>", "<<1, 0>>", "<<2, 0>>"]),
        );
    }
}

/// TLC tests a member against the written members of a set in their order and sorts none of them,
/// so a set of a number and a string serves until a test passes all its numbers. TLC 2026.11.28
/// gives each line and exit code
#[test]
fn a_test_against_a_written_set_never_sorts_it() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for (name, value, line) in [
        ("MixCap", r#"{1} \cap {1, "a"}"#, Some("{1}")),
        ("MixDiff", r#"{1} \ {1, "a"}"#, Some("{}")),
        ("MixSub", r#"{1} \subseteq {1, "a"}"#, Some("TRUE")),
        ("MixCapRun", r#"{x, 2} \cap {x, 2, "a"}"#, Some("{0, 2}")),
        ("MixCapErr", r#"{1, 2} \cap {1, "a"}"#, None),
        ("MixDiffErr", r#"{1, 2} \ {"a", 1}"#, None),
    ] {
        let defs = format!("Init == x = 0\nNext == x = 0 /\\ x' = 1 /\\ PrintT({value})");
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &spec_tlc(name, "x", &defs),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        for backend in crate::gen_error_class::EVERY_BACKEND {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} {backend}: {v}");
            let want = if line.is_some() { 0 } else { 75 };
            assert_eq!(code, Some(want), "{at}");
            assert_eq!(v["prints"], json!(line.as_slice()), "{at}");
            let reached = if line.is_some() { 2 } else { 1 };
            let totals = crate::harness::closing(&v);
            assert_eq!(
                (&totals["distinct"], &totals["generated"]),
                (&json!(reached), &json!(reached)),
                "{at}"
            );
        }
    }
}

/// TLC's `SetEnumValue.cap` and `diff` test the receiver's entries as they are stored, in written
/// order with their repeats, until an operation sorts them in place. TLC 2026.11.28 gives each
/// count and line here. A compiled search answers where the syntax tells the order
#[test]
fn a_combination_tests_a_built_set_as_it_was_written() {
    const TWICE: &str = "{<<2,0>>, <<1,0>>, <<2,0>>}";
    const TEST: &str = "{m \\in ((1..2) \\X {0}) : PrintT(m)}";
    const NONE: &str = "{m \\in ((1..2) \\X {0}) : PrintT(m) /\\ FALSE}";
    let dir = tempfile::tempdir().expect("a temp dir");
    let [one, two] = ["<<1, 0>>", "<<2, 0>>"];
    let written = [two, one, two];
    let once = [two, one];
    let sorted = [one, two];
    let untold = Some(Decline::Walk(UNTOLD_WALK));
    let direct = [
        ("Cap", format!("{TWICE} \\cap {TEST}"), &written[..], None),
        ("Diff", format!("{TWICE} \\ {NONE}"), &written[..], None),
        (
            "RightCap",
            format!("{TEST} \\cap {TWICE}"),
            &written[..],
            None,
        ),
        (
            "Unsorted",
            format!("{{<<2,0>>, <<1,0>>}} \\cap {TEST}"),
            &once[..],
            None,
        ),
        (
            "CupCap",
            format!("({{<<2,0>>}} \\cup {{<<1,0>>, <<2,0>>}}) \\cap {TEST}"),
            &once[..],
            None,
        ),
        (
            "CapCap",
            format!("({TWICE} \\cap {{<<2,0>>, <<1,0>>}}) \\cap {TEST}"),
            &written[..],
            None,
        ),
        (
            "FilterCap",
            format!("{{m \\in {TWICE} : m[1] > 0}} \\cap {TEST}"),
            &sorted[..],
            None,
        ),
        ("StoredCap", format!("s \\cap {TEST}"), &sorted[..], None),
        // startup sorted `D`, as TLC does every constant definition
        ("DefCap", format!("D \\cap {TEST}"), &sorted[..], None),
        (
            "MapCap",
            format!("{{<<3 - i, 0>> : i \\in 1..2}} \\cap {TEST}"),
            &once[..],
            untold,
        ),
        (
            "LetCap",
            format!("LET q == {TWICE} IN q \\cap {TEST}"),
            &written[..],
            untold,
        ),
    ]
    .map(|(name, set, prints, why)| {
        (
            name,
            format!("UNCHANGED s /\\ x' \\in ({set})"),
            prints,
            why,
        )
    });
    let given = [
        ("NextCap", format!("x' \\in (s' \\cap {TEST})"), &written[..], None),
        (
            "UsedAfter",
            format!("x' \\in (s' \\cap {TEST}) /\\ Cardinality(s') = 2"),
            &written[..],
            None,
        ),
        (
            "Member",
            format!("<<1,0>> \\in s' /\\ x' \\in (s' \\cap {TEST})"),
            &written[..],
            untold,
        ),
        (
            "Counted",
            format!("Cardinality(s') = 2 /\\ x' \\in (s' \\cap {TEST})"),
            &sorted[..],
            untold,
        ),
        (
            "SortedByTheTest",
            format!(
                "x' \\in (s' \\cap {{m \\in ((1..2) \\X {{0}}) : PrintT(m) /\\ Cardinality(s') = 2}})"
            ),
            &written[..],
            Some(Decline::SetOrder),
        ),
    ]
    .map(|(name, rest, prints, why)| (name, format!("s' = {TWICE} /\\ {rest}"), prints, why));
    for (name, next, prints, why) in direct.into_iter().chain(given) {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Integers, TLC, FiniteSets\nVARIABLES x, s\n\
                 D == {TWICE}\n\
                 Init == x = <<0,0>> /\\ s = {{<<2,0>>, <<1,0>>}}\n\
                 Next == x = <<0,0>> /\\ {next}\n====\n"
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        verify(&tla, &cfg, why, Answer::passed((3, 3, 2)).printing(prints));
    }
    let (tla, cfg) = write_spec(
        dir.path(),
        "InitCap",
        &format!(
            "---- MODULE InitCap ----\nEXTENDS Integers, TLC, FiniteSets\nVARIABLES x, s\n\
             Init == s = {TWICE} /\\ x \\in (s \\cap {TEST})\n\
             Next == UNCHANGED <<x, s>>\n====\n"
        ),
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    let want = Answer::passed((2, 4, 1)).printing(&written);
    verify(&tla, &cfg, None, want);
}

/// Startup keeps `D` as a filter over an unbuilt product with no test run, and each walk of it
/// tests the members again, the rest of the step between two of them. TLC 2026.11.28 gives these
/// lines
#[test]
fn a_kept_lazy_filter_is_tested_again_at_each_use() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let init_twice = "Init == x \\in D /\\ y \\in D /\\ PrintT(<<\"r\", x[1], y[1]>>)\nNext == UNCHANGED <<x, y>>";
    let next_once = "Init == x = <<0,0>> /\\ y = 9\n\
         Next == y = 9 /\\ y' = 0 /\\ x' \\in D /\\ PrintT(<<\"r\", x'[1]>>)";
    let t = |n: u32| format!("<<\"t\", {n}>>");
    let r = |n: &str| format!("<<\"r\", {n}>>");
    let cases = [
        (
            "KeptInit",
            init_twice,
            (4, 8, 1),
            vec![
                t(1),
                t(1),
                r("1, 1"),
                t(2),
                r("1, 2"),
                t(2),
                t(1),
                r("2, 1"),
                t(2),
                r("2, 2"),
            ],
        ),
        (
            "KeptNext",
            next_once,
            (3, 3, 2),
            vec![t(1), r("1"), t(2), r("2")],
        ),
    ];
    for (name, body, counts, lines) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!(
                "---- MODULE {name} ----\nEXTENDS Naturals, TLC\nVARIABLES x, y\n\
                 D == {{t \\in {{1,2}} \\X {{0}} : PrintT(<<\"t\", t[1]>>)}}\n{body}\n====\n"
            ),
            "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
        );
        let lines = lines.iter().map(String::as_str).collect::<Vec<_>>();
        verify(&tla, &cfg, None, Answer::passed(counts).printing(&lines));
    }
}

/// Under `VIEW`, a state variable omitted from the view is not fingerprinted by TLC. A variable
/// whose every `Init` and `Next` branch holds a flat set may still be enumerated (covered by
/// `SparseMemberOrder` / `SparseViewHold`), whereas one that can hold an unbuilt union — in
/// `Init`, in a `Next` branch, or transitively through `s' = t` — must still be refused so
/// warpspec never drops TLC's duplicate emissions (TLC prints `<<1, 1>>` twice on `ViewInitCup`).
/// The default backend walks the union as TLC does and gives its counts, repeats included
#[test]
fn view_refuses_enumerating_unflat_state_variable() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cases = [
        (
            "ViewInitCup",
            "VARIABLES phase, x, s\n\
             Init == phase = 0 /\\ x = <<0, 0>> /\\ s = {<<1, 1>>} \\cup ((1..1) \\X (1..1))\n\
             Next == phase = 0 /\\ phase' = 1 /\\ x' \\in s /\\ UNCHANGED s\n\
             V == phase\n",
            (2, 3, 2),
        ),
        (
            "ViewNextCup",
            "VARIABLES phase, x, s\n\
             Init == phase = 0 /\\ x = <<0, 0>> /\\ s = {<<1, 1>>}\n\
             Next == \\/ (phase = 0 /\\ phase' = 1 /\\ s' = {<<1, 1>>} \\cup ((1..1) \\X (1..1)) /\\ UNCHANGED x)\n\
                     \\/ (phase = 1 /\\ phase' = 2 /\\ x' \\in s /\\ UNCHANGED s)\n\
             V == phase\n",
            (3, 4, 3),
        ),
        (
            "ViewFlowCup",
            "VARIABLES phase, x, s, t\n\
             Init == phase = 0 /\\ x = <<0, 0>> /\\ s = {<<1, 1>>} /\\ t = {<<1, 1>>}\n\
             Next == \\/ (phase = 0 /\\ phase' = 1 /\\ t' = {<<1, 1>>} \\cup ((1..1) \\X (1..1)) /\\ UNCHANGED <<x, s>>)\n\
                     \\/ (phase = 1 /\\ phase' = 2 /\\ s' = t /\\ UNCHANGED <<x, t>>)\n\
                     \\/ (phase = 2 /\\ phase' = 3 /\\ x' \\in s /\\ UNCHANGED <<s, t>>)\n\
             V == phase\n",
            (4, 5, 4),
        ),
    ];
    for (name, body, want) in cases {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &format!("---- MODULE {name} ----\nEXTENDS Naturals\n{body}====\n"),
            "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n",
        );
        verify_storage(
            &tla,
            &cfg,
            Some(Decline::SetOrder),
            Some(Decline::Generation(
                "--compact under the cfg's VIEW is not supported",
            )),
            Answer::passed(want),
        );
    }
}

#[test]
fn assignment_enumeration_preserves_operator_repeats() {
    let dir = tempfile::tempdir().unwrap();
    let tla = spec(
        "OperatorCup",
        "x",
        r"S(k) == {<<k,k>>} \cup ((k..k) \X (k..k))
Init == x = <<0,0>>
Next == x = <<0,0>> /\ x' \in S(1)",
    );
    let (tla, cfg) = write_spec(
        dir.path(),
        "OperatorCup",
        &tla,
        "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(counts(&v), (2, 3, 2), "{backend}: {v}");
        assert!(v["trace"].is_null(), "{backend}: {v}");
    }
}

/// A lazy `\cap`, `\` or filter of a union that repeats members walks the union, repeats
/// kept, and keeps each entry its test passes: a LET definition is computed again at each
/// use, so with `P == SUBSET {1,2}` and `V == P \cup P` each state has 8 successors. TLC
/// 2026.11.28 (generated 33, distinct 4, depth 2). A constant definition is computed once and
/// shared, so a use such as `Cardinality` that builds it in place leaves TLC walking each
/// member once (17 generated). Whether TLC has built the shared value by the time a walk
/// reaches it depends on its cache, so a backend refuses (exit 1) a walk of a shared repeating
/// union unless it can tell which of the two TLC does
#[test]
fn a_lazy_narrowing_of_a_repeating_union_keeps_tlcs_repeats() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let module = |name: &str, defs: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, FiniteSets\nVARIABLES x\n\
             P == SUBSET {{1, 2}}\n{defs}\n====\n"
        )
    };
    let walked = [
        (
            "CapLet",
            "Init == x = {}\nNext == LET V == P \\cup P IN x' \\in (V \\cap P)",
        ),
        (
            "DiffLet",
            "Init == x = {}\nNext == LET V == P \\cup P IN x' \\in V \\ {{3}}",
        ),
        (
            "FilterLet",
            "Init == x = {}\nNext == LET V == P \\cup P IN x' \\in {y \\in V : TRUE}",
        ),
    ];
    for (name, defs) in walked {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &module(name, defs),
            "INIT Init\nNEXT Next\n",
        );
        for backend in BACKENDS {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                let (code, v) = check(&tla, &cfg, backend, mode);
                let at = format!("{name} mode {i} {backend}: {v}");
                // a storage mode the compiled search cannot run stops before it searches
                if i > 0 && code == Some(1) {
                    assert_eq!(v["result"], "stopped", "{at}");
                    assert!(v["stats"].is_null(), "{at}");
                    continue;
                }
                assert_eq!(code, Some(0), "{at}");
                assert_eq!(counts(&v), (4, 33, 2), "{at}");
            }
        }
    }
    // TLC: 33 generated, 4 distinct, as nothing builds U before Next walks it; the
    // interpreter does not tell that apart from a use that builds U, so it stops
    let name = "SharedWalked";
    let (tla, cfg) = write_spec(
        dir.path(),
        name,
        &module(
            name,
            "U == P \\cup P\nInit == x = {} /\\ {} \\in U /\\ \\E y \\in U : y = {}\nNext == x' \\in U",
        ),
        "INIT Init\nNEXT Next\n",
    );
    for backend in crate::gen_error_class::EVERY_BACKEND {
        for mode in modes(dir.path(), name) {
            let (code, v) = check(&tla, &cfg, backend, &mode);
            let at = format!("{name} {backend} {mode:?}: {v}");
            if backend == "interp" {
                assert_eq!(code, Some(1), "{at}");
                assert_eq!(v["result"], "stopped", "{at}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                assert!(v["stats"].is_null() && v["trace"].is_null(), "{at}");
            } else {
                assert_eq!(code, Some(0), "{at}");
                assert_eq!(counts(&v), (4, 33, 2), "{at}");
            }
        }
    }
    // TLC: 17 generated, as Cardinality, `=` or an ASSUME builds U before Next walks it. The compiled
    // search refuses each; the interpreter tracks whether a shared definition was built, so it
    // and the cold default check give TLC's answer wherever it narrows the built set, and stop
    // where Next walks the union itself
    let built = [
        (
            "SharedCounted",
            "U == P \\cup P\nInit == x = {} /\\ Cardinality(U) = 4\nNext == x' \\in U",
            false,
        ),
        // an ASSUME builds U at startup, before Next walks it
        (
            "SharedAssumed",
            "U == P \\cup P\nASSUME Cardinality(U) = 4\nInit == x = {}\nNext == x' \\in U",
            false,
        ),
        (
            "SharedCapCounted",
            "U == P \\cup P\nInit == x = {} /\\ Cardinality(U) = 4\nNext == x' \\in (U \\cap P)",
            true,
        ),
        (
            "SharedFilterCompared",
            "U == P \\cup P\nInit == x = {} /\\ U = U\nNext == x' \\in {y \\in U : TRUE}",
            true,
        ),
    ];
    for (name, defs, interp_answers) in built {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &module(name, defs),
            "INIT Init\nNEXT Next\n",
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} {backend}: {v}");
            if interp_answers && (backend == AUTO_COLD || backend == "interp") {
                assert_eq!(code, Some(0), "{at}");
                assert_eq!(v["result"], "ok", "{at}");
                assert_eq!(counts(&v), (4, 17, 2), "{at}");
                continue;
            }
            assert_eq!(code, Some(1), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert!(v["stats"].is_null(), "{at}");
        }
    }
}

/// A set an action takes out of a value built in the same step is walked as its operation
/// left it: with `P == SUBSET {1,2}`, `s' \in t` for `t` a field, a tuple element, a CHOOSE
/// or an EXCEPT that holds `P \cup P` meets each repeat, 8 successors a state. TLC 2026.11.28
/// (generated 33, distinct 4, depth 2). `y' \subseteq U` lists `SUBSET U`, which builds the
/// shared `U` in place, so a walk of `U` that follows meets each member once (generated 1281,
/// distinct 64, depth 3). A quantifier normalizes its domain, so `\E t \in` such a set meets
/// each member once (generated 17). Every backend gives TLC's answer or stops
#[test]
fn a_set_taken_out_of_a_built_value_keeps_tlcs_repeats() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let module = |name: &str, vars: &str, defs: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLES {vars}\n\
             P == SUBSET {{1, 2}}\nInit == x = {{}}\n{defs}\n====\n"
        )
    };
    let stops = [
        (
            "TakenChoose",
            "x",
            "Next == LET t == CHOOSE c \\in {P \\cup P} : TRUE IN x' \\in t",
        ),
        (
            "TakenField",
            "x",
            "Next == LET r == [a |-> P \\cup P] IN x' \\in r.a",
        ),
        (
            "TakenElement",
            "x",
            "Next == LET q == <<P \\cup P>> IN x' \\in q[1]",
        ),
        (
            "TakenExcept",
            "x",
            "Next == LET r == [[a |-> {}] EXCEPT !.a = P \\cup P] IN x' \\in r.a",
        ),
        (
            "TakenByOperator",
            "x",
            "Next == LET G(r) == r.a IN x' \\in G([a |-> P \\cup P])",
        ),
        (
            "SubsetBuilds",
            "x, y",
            "U == P \\cup P\nInit2 == Init /\\ y = {}\n\
             A == y' \\subseteq U /\\ UNCHANGED x\nB == x' \\in U /\\ UNCHANGED y\n\
             Next == A \\/ B",
        ),
    ];
    for (name, vars, defs) in stops {
        let init = if vars == "x" { "Init" } else { "Init2" };
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &module(name, vars, defs),
            &format!("INIT {init}\nNEXT Next\n"),
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            assert_eq!(code, Some(1), "{name} {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{name} {backend}: {v}");
            assert!(v["stats"].is_null(), "{name} {backend}: {v}");
        }
    }
    let name = "TakenQuantified";
    let (tla, cfg) = write_spec(
        dir.path(),
        name,
        &module(
            name,
            "x",
            "Next == \\E t \\in (CHOOSE c \\in {P \\cup P} : TRUE) : x' = t",
        ),
        "INIT Init\nNEXT Next\n",
    );
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let (code, v) = check(&tla, &cfg, backend, &[]);
        assert_eq!(code, Some(0), "{name} {backend}: {v}");
        assert_eq!(counts(&v), (4, 17, 2), "{name} {backend}: {v}");
    }
}

/// `z' \subseteq U` assigns `z` wherever its left side names a variable: through an alias
/// (`Alias == z'`), a label, a LET definition or an operator parameter, and in `Init` through
/// `Alias == z`. Each lists `SUBSET U`, which builds the shared `U` in place, so a later walk of
/// `U == (SUBSET {1, 2}) \cup (SUBSET {1, 2})` meets each member once. TLC 2026.11.28: generated
/// 9, distinct 4, depth 2 for each `Next` form (13 if `U` kept its repeats), and generated 17,
/// distinct 4, depth 2 for the `Init` form (33 with repeats). Every backend and storage mode
/// gives TLC's answer or stops
#[test]
fn an_assignment_through_an_alias_builds_the_set_it_lists() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let next = |name: &str, extra: &str, form: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals\nVARIABLES x, z\n\
             U == (SUBSET {{1, 2}}) \\cup (SUBSET {{1, 2}})\n{extra}\n\
             Init == x = {{}} /\\ z = {{}}\n\
             A == {form} /\\ z' = {{}} /\\ UNCHANGED x\n\
             B == x = {{}} /\\ x' \\in U /\\ UNCHANGED z\n\
             Next == A \\/ B\n====\n"
        )
    };
    let cases = [
        (
            "AliasSubset",
            next("AliasSubset", "Alias == z'", "Alias \\subseteq U"),
            (4, 9, 2),
        ),
        (
            "LabelSubset",
            next("LabelSubset", "", "(L:: z') \\subseteq U"),
            (4, 9, 2),
        ),
        (
            "LetSubset",
            next("LetSubset", "", "(LET t == z' IN t \\subseteq U)"),
            (4, 9, 2),
        ),
        (
            "ParamSubset",
            next("ParamSubset", "Put(a) == a \\subseteq U", "Put(z')"),
            (4, 9, 2),
        ),
        (
            "InitAliasSubset",
            "---- MODULE InitAliasSubset ----\nEXTENDS Naturals\nVARIABLES x, z\n\
             U == (SUBSET {1, 2}) \\cup (SUBSET {1, 2})\nAlias == z\n\
             Init == x = {} /\\ Alias \\subseteq U /\\ z = {}\n\
             Next == x' \\in U /\\ UNCHANGED z\n====\n"
                .to_string(),
            (4, 17, 2),
        ),
    ];
    for (name, tla, want) in cases {
        let (tla, cfg) = write_spec(dir.path(), name, &tla, "INIT Init\nNEXT Next\n");
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            for (i, mode) in modes(dir.path(), name).iter().enumerate() {
                let at = format!("{name} mode {i} {backend}");
                let (code, v) = check(&tla, &cfg, backend, mode);
                if v["result"] == "stopped" {
                    assert_eq!(code, Some(1), "{at}: {v}");
                    assert!(v["stats"].is_null(), "{at}: {v}");
                } else {
                    assert_eq!(code, Some(0), "{at}: {v}");
                    assert_eq!(counts(&v), want, "{at}: {v}");
                }
            }
        }
    }
}

/// The domain of a function built in the step is its bound set as TLC holds it
/// (`FcnLambdaValue.getDomain`), and an EXCEPT keeps it, so with `P == SUBSET {1,2}`,
/// `s' \in DOMAIN [t \in P \cup P |-> 1]` meets each repeat, 8 successors a state, directly,
/// under a filter or after an EXCEPT. TLC 2026.11.28 (generated 33, distinct 4, depth 2). As
/// `Init`, it gives 8 initial states, 4 of them distinct (generated 12, distinct 4, depth 1).
/// The compiled backends stop, and the interpreter and the default check give TLC's answer. A
/// function the state holds on `UNION {1..2, 2..3}` lists each key once only because TLC
/// fingerprinted it, which the compiled backends do not follow, so they stop there too
/// (TLC: generated 13, distinct 4, depth 2); a built sequence's domain is an interval, so
/// every backend gives TLC's answer (generated 5, distinct 4, depth 4)
#[test]
fn the_domain_of_a_built_function_keeps_tlcs_repeats() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let module = |name: &str, vars: &str, defs: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Sequences, FiniteSets\n\
             VARIABLES {vars}\nP == SUBSET {{1, 2}}\n{defs}\n====\n"
        )
    };
    let built = [
        (
            "DomainBuilt",
            "Init == x = {}\nNext == x' \\in DOMAIN [t \\in P \\cup P |-> 1]",
            (4, 33, 2),
        ),
        (
            "DomainFiltered",
            "Init == x = {}\nNext == x' \\in {y \\in DOMAIN [t \\in P \\cup P |-> 1] : TRUE}",
            (4, 33, 2),
        ),
        (
            "DomainInit",
            "Init == x \\in DOMAIN [t \\in P \\cup P |-> 1]\nNext == UNCHANGED x",
            (4, 12, 1),
        ),
    ];
    for (name, defs, expected) in built {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &module(name, "x", defs),
            "INIT Init\nNEXT Next\n",
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let at = format!("{name} {backend}: {v}");
            if backend == AUTO_COLD || backend == "interp" {
                assert_eq!(code, Some(0), "{at}");
                assert_eq!(v["result"], "ok", "{at}");
                assert_eq!(counts(&v), expected, "{at}");
                continue;
            }
            assert_eq!(code, Some(1), "{at}");
            assert_eq!(v["result"], "stopped", "{at}");
            assert!(v["stats"].is_null(), "{at}");
        }
    }

    let listed = [
        (
            "DomainHeld",
            "x, f",
            "Init == x = 0 /\\ f = [t \\in UNION {1..2, 2..3} |-> 1]\n\
             Next == x' \\in DOMAIN f /\\ UNCHANGED f",
            (4, 13, 2),
            false,
        ),
        (
            "DomainSequence",
            "x",
            "Init == x = <<>>\n\
             Grow == Len(x) < 3 /\\ x' = Append(x, Cardinality({j * 2 : j \\in DOMAIN Append(x, 1)}))\n\
             Next == Grow \\/ (Len(x) = 3 /\\ UNCHANGED x)",
            (4, 5, 4),
            true,
        ),
    ];
    for (name, vars, defs, expected, compiled) in listed {
        let (tla, cfg) = write_spec(
            dir.path(),
            name,
            &module(name, vars, defs),
            "INIT Init\nNEXT Next\n",
        );
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            if compiled || backend == AUTO_COLD || backend == "interp" {
                assert_eq!(code, Some(0), "{name} {backend}: {v}");
                assert_eq!(counts(&v), expected, "{name} {backend}: {v}");
                continue;
            }
            assert_eq!(code, Some(1), "{name} {backend}: {v}");
            assert_eq!(v["result"], "stopped", "{name} {backend}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{name} {backend}: {v}");
            assert!(v["stats"].is_null(), "{name} {backend}: {v}");
        }
    }
}

/// EXCEPT changes an entry without building the lazy function's domain
#[test]
fn except_preserves_the_bound_sets_repeated_keys() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let module = |name: &str, vars: &str, defs: &str| {
        format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Sequences, FiniteSets\n\
             VARIABLES {vars}\nP == SUBSET {{1, 2}}\n{defs}\n====\n"
        )
    };
    let name = "DomainExcept";
    let (tla, cfg) = write_spec(
        dir.path(),
        name,
        &module(
            name,
            "x",
            "Init == x = {}\nNext == x' \\in DOMAIN [[t \\in P \\cup P |-> 1] EXCEPT ![{}] = 2]",
        ),
        "INIT Init\nNEXT Next\n",
    );
    verify(&tla, &cfg, Some(UNBUILT), Answer::passed((4, 33, 2)));
}

/// A state set reads as its assignment built it only where nothing TLC does to it later can
/// change what a walk meets: `UNION` of two enumerations a state holds is built at once and
/// so lists its members before a lazy operand, on every backend. A lazy union a state holds
/// lists as TLC's fingerprint of the state cached it, alone or as a receiver of another
/// union, which the compiled backends do not follow, so they refuse before searching where
/// the default check gives TLC 2026.11.28's answer. A lazy union a written record, a set
/// literal or a chosen member holds stays lazy too
#[test]
fn a_state_set_reads_as_built_only_where_tlc_cannot_change_it() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let no_inv = "INIT Init\nNEXT Next\n";
    let p = "P == SUBSET {1, 2}\n";
    let cases = [
        // UNION of two normalized enumerations is built, so the literal operand meets 1 again
        // only as a repeat TLC's built union drops
        (
            "HeldUnionBuilt",
            "s, t, x".to_string(),
            "Init == s = {1, 2} /\\ t = {2, 3} /\\ x = 1\n\
             Next == s' = s /\\ t' = t /\\ x' \\in ((UNION {s, t}) \\cup {1})"
                .to_string(),
            no_inv,
            Ends::Passes(3, 10, 2),
            Ends::Passes(3, 10, 2),
        ),
        // the built UNION lists the record before the product compares 0 with "bad"
        (
            "HeldUnionFirst",
            "s, t".to_string(),
            "Init == s = {[b |-> 0, a |-> 1]} /\\ t = {}\nNext == UNCHANGED <<s, t>>\n\
             Inv == [b |-> 0, a |-> 1] \\in ([a : {1}, b : {\"bad\"}] \\cup UNION {s, t})"
                .to_string(),
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            Ends::Passes(1, 2, 1),
            Ends::Passes(1, 2, 1),
        ),
        // u holds the lazy union, so each of its 4 members is met twice
        (
            "HeldUnionLazy",
            "u, x".to_string(),
            format!("{p}Init == u = P \\cup P /\\ x = {{}}\nNext == UNCHANGED u /\\ x' \\in u"),
            no_inv,
            Ends::Passes(4, 17, 2),
            Ends::Stops,
        ),
        (
            "HeldUnionReceiver",
            "u, x".to_string(),
            format!(
                "{p}Init == u = P \\cup P /\\ x = {{}}\n\
                 Next == UNCHANGED u /\\ x' \\in u \\cup {{{{1}}}}"
            ),
            no_inv,
            Ends::Passes(4, 21, 2),
            Ends::Stops,
        ),
        // a record field holds the lazy union as written: TLC generates 33 and finds 4
        (
            "HeldUnionField",
            "s".to_string(),
            format!("{p}R == [a |-> P \\cup P]\nInit == s = {{}}\nNext == s' \\in R.a"),
            no_inv,
            Ends::Stops,
            Ends::Stops,
        ),
        // s' is chosen from a literal holding the lazy union, and y' walks it before the
        // successor is fingerprinted: TLC generates 41 and finds 5
        (
            "HeldUnionChosen",
            "s, y".to_string(),
            format!(
                "{p}Init == s = {{}} /\\ y = {{}}\nNext == s' \\in {{P \\cup P}} /\\ y' \\in s'"
            ),
            no_inv,
            Ends::Stops,
            Ends::Stops,
        ),
    ];
    for (name, vars, defs, cfg, tlc, compiled) in cases {
        let (tla, cfg) = write_spec(dir.path(), name, &spec(name, &vars, &defs), cfg);
        for backend in BACKENDS {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            let want = if backend == AUTO_COLD { tlc } else { compiled };
            ends_as(&format!("{name} on {backend}"), code, &v, want);
        }
    }
}

/// TLC's `SubsetValue.member` and `\subseteq` walk the candidate through `elements()`, which
/// lists an unbuilt union left operand first with no normalizing, and stop at the first
/// member outside the base. So whether a powerset test reaches a member whose comparison is
/// an error depends on that raw order, at any depth: a direct or aliased `SUBSET`, a set of
/// candidates, a record product base, or a powerset inside a function, record, product or
/// union. A quantifier over the same union lists it normalized instead. Each case runs with
/// the union's sets constant, where the startup evaluation settles the invariant, and built
/// from the state, where the compiled backends test it. The default check gives TLC
/// 2026.11.28's answer; the compiled backends give it too or refuse before searching, and
/// none raises TLC's error where TLC has none
#[test]
fn a_powerset_test_walks_an_unbuilt_union_in_tlcs_raw_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    // [zz1 |-> 2, zz3 |-> v] comes first and is outside T, so TLC never compares the
    // function's "bad" fields with T's integers
    let m = "M == {[zz1 |-> 2, zz3 |-> V]} \\cup [{\"zz1\", \"zz2\"} -> {\"bad\"}]\n\
             T == {[zz1 |-> 1, zz2 |-> 0], [zz1 |-> 9, zz4 |-> 0]}\n";
    // [zz1 |-> 2, zz2 |-> v] comes first and is outside R, so TLC never compares the
    // function's zz2 |-> 1 with R's "bad"
    let r = "M == {[zz1 |-> 2, zz2 |-> V]} \\cup [{\"zz1\", \"zz2\"} -> {1}]\n\
             R == [zz1 : {1}, zz2 : {\"bad\"}]\n";
    let m_rev = "M == [{\"zz1\", \"zz2\"} -> {\"bad\"}] \\cup {[zz1 |-> 2, zz3 |-> V]}\n\
                 T == {[zz1 |-> 1, zz2 |-> 0], [zz1 |-> 9, zz4 |-> 0]}\n";
    let passes = Ends::Passes(1, 2, 1);
    let cases = [
        ("SubIn", m, "Inv == M \\notin SUBSET T", passes),
        ("SubInRev", m_rev, "Inv == M \\notin SUBSET T", passes),
        ("SubFamily", m, "Inv == ~({M} \\subseteq SUBSET T)", passes),
        ("SubAliasIn", m, "P == SUBSET T\nInv == M \\notin P", passes),
        (
            "SubAliasFamily",
            m,
            "P == SUBSET T\nInv == ~({M} \\subseteq P)",
            passes,
        ),
        ("SubRec", r, "Inv == M \\notin SUBSET R", passes),
        (
            "SubFcn",
            r,
            "Inv == [k \\in {1} |-> M] \\notin [{1} -> SUBSET R]",
            passes,
        ),
        (
            "SubRecField",
            m,
            "Inv == [a |-> M] \\notin [a : SUBSET T]",
            passes,
        ),
        (
            "SubCup",
            m,
            "Inv == M \\notin (SUBSET T) \\cup {{}}",
            passes,
        ),
        (
            "SubTuple",
            m,
            "Inv == <<M>> \\notin (SUBSET T) \\X {1}",
            passes,
        ),
        // \subseteq walks the same raw order and finds [zz1 |-> 2, zz2 |-> 0] outside R
        (
            "SubsetEqRaw",
            r,
            "Inv == x = 1 \\/ M \\subseteq R",
            Ends::Violates,
        ),
        // a quantifier lists the union normalized, so the function comes first and TLC
        // compares its zz2 |-> 1 with "bad"
        (
            "SubForallNormalized",
            r,
            "Inv == x = 1 \\/ \\A m \\in M : m \\in R",
            Ends::Raises(1, 1, 1),
        ),
    ];
    for (name, sets, inv, tlc) in cases {
        // the constant form's compiled backends give TLC's answer where the startup
        // evaluation settles the invariant, and the state form's refuse. Both leave an error
        // in the initial state to the interpreter, which answers it
        let (constant, state) = match tlc {
            Ends::Passes(..) => (tlc, Ends::Stops),
            Ends::Raises(..) => (tlc, tlc),
            Ends::Fails { .. } | Ends::Violates | Ends::Stops => (Ends::Stops, Ends::Stops),
        };
        for (form, v, compiled) in [("Const", "0", constant), ("State", "x", state)] {
            let name = format!("{name}{form}");
            let defs = format!(
                "{}{inv}\nInit == x = 0\nNext == UNCHANGED x",
                sets.replace('V', v)
            );
            let (tla, cfg) = write_spec(
                dir.path(),
                &name,
                &spec(&name, "x", &defs),
                "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            );
            for backend in BACKENDS {
                let (code, v) = check(&tla, &cfg, backend, &[]);
                let want = if backend == AUTO_COLD { tlc } else { compiled };
                ends_as(&format!("{name} on {backend}"), code, &v, want);
            }
        }
    }
}

/// `TLCEval` converts its argument with `toSetEnum` and keeps every entry the set's walk
/// meets, except where TLC caches the call (`tlcEvalConst`: a constant argument in an empty
/// context), which it then normalizes. TLC's walk of Init and of an action takes a LET's body
/// without its definitions, so a LET there keeps the cache, while a LET in an expression or
/// an ENABLED, a quantifier and an operator's parameter do not. An uncached set enumeration
/// stays as written, repeats and incomparable members included, and a walk TLC never sorts
/// keeps members that do not compare: a union's, a product's, a record set's, a function
/// set's range, a filter's and a difference's. A product, record set or function set walks
/// each part's own walk, repeats included. A function set's domain and a powerset's base are
/// normalized, so members there that do not compare are TLC's error, as is every cached
/// conversion of such members. Each answer is TLC 2026.11.28's at `-maxSetSize 10`; the
/// compiled backends answer only where they compute the set and otherwise stop
#[test]
fn tlceval_converts_as_tlc_does_where_it_caches() {
    let size_limit =
        Decline::Generation("set size: building 11 entries may pass TLC's limit of 10");
    let unknown_size =
        Decline::Generation("set size: no bound proves a set build stays within TLC's limit of 10");
    let init_error = Answer::error(75, "init_evaluation", (0, 0, 0), &[]);
    let boolean_trace = [json!({"x":"FALSE","y":"2"})];
    let set_trace = [json!({"x":"{}","y":"2"})];
    let boolean_error = Answer::error(75, "next_evaluation", (1, 1, 1), &boolean_trace);
    let set_error = Answer::error(75, "next_evaluation", (1, 1, 1), &set_trace);
    let union = "(SUBSET {1, 2}) \\cup (SUBSET {1, 2})";
    let three = "{{3}, {4}, {5}}";
    let cases:Vec<(&str,String,String,Answer,Option<Decline>)>=vec![
        (
            "EnumRepeat",
            "x = {}".into(),
            "x' = TLCEval({y, y, y, y, y, y, y, y, y, y}) \\cup {2}".into(),
            Answer::passed((2, 3, 2)),
            None,
        ),
        (
            "EnumPair",
            "x = {}".into(),
            "x' = TLCEval({y, y}) \\cup {2}".into(),
            Answer::passed((2, 3, 2)),
            None,
        ),
        (
            "EnumMixed",
            "x = FALSE".into(),
            "x' = (1 \\in TLCEval({y, \"a\"}))".into(),
            boolean_error,
            Some(Decline::Incomparable),
        ),
        (
            "RecSetRepeat",
            "x = {}".into(),
            "x' = TLCEval([a : (SUBSET (1..y)) \\cup (SUBSET (1..y))]) \\cup \
             {[a |-> {7}], [a |-> {8}], [a |-> {9}]}"
                .into(),
            set_error,
            Some(unknown_size),
        ),
        (
            "ProductRepeat",
            "x = {}".into(),
            "x' = TLCEval(((SUBSET (1..y)) \\cup (SUBSET (1..y))) \\X {1}) \\cup \
             {<<{7}, 1>>, <<{8}, 1>>, <<{9}, 1>>}"
                .into(),
            set_error,
            Some(unknown_size),
        ),
        (
            "FunSetRepeat",
            "x = {}".into(),
            "x' = TLCEval([{1} -> (SUBSET (1..y)) \\cup (SUBSET (1..y))]) \\cup \
             {[i \\in {1} |-> {7}], [i \\in {1} |-> {8}], [i \\in {1} |-> {9}]}"
                .into(),
            set_error,
            Some(unknown_size),
        ),
        (
            "RecSetDistinct",
            "x = {}".into(),
            "x' = TLCEval([a : SUBSET (1..y)]) \\cup {[a |-> {7}], [a |-> {8}], [a |-> {9}]}"
                .into(),
            Answer::passed((2, 3, 2)),
            None,
        ),
        // a record set inside a union walks its field's repeats, which TLC keeps
        (
            "NestedRecSetRepeat",
            "x = {}".into(),
            "x' = TLCEval([a : (SUBSET {y}) \\cup (SUBSET {y})] \\cup {[a |-> {7}]}) \\cup \
             {[a |-> {8}], [a |-> {9}], [a |-> {10}], [a |-> {11}], [a |-> {12}], [a |-> {13}], \
             [a |-> {14}]}"
                .into(),
            set_error,
            Some(unknown_size),
        ),
        (
            "NestedRecSetDistinct",
            "x = {}".into(),
            "x' = TLCEval([a : SUBSET {y}] \\cup {[a |-> {7}]}) \\cup \
             {[a |-> {8}], [a |-> {9}], [a |-> {10}], [a |-> {11}], [a |-> {12}], [a |-> {13}], \
             [a |-> {14}]}"
                .into(),
            Answer::passed((2, 3, 2)),
            Some(unknown_size),
        ),
        (
            "LetConst",
            "x = {}".into(),
            format!("LET k == 2 IN x' = TLCEval({union}) \\cup {three}"),
            Answer::passed((2, 3, 2)),
            Some(size_limit),
        ),
        (
            "LetUsed",
            "x = {}".into(),
            format!(
                "LET k == 2 IN x' = TLCEval((SUBSET {{1, k}}) \\cup (SUBSET {{1, k}})) \\cup {three}"
            ),
            Answer::passed((2, 3, 2)),
            Some(Decline::Generation("TLC computes a TLCEval of the check once and without a state")),
        ),
        (
            "LetState",
            "x = {}".into(),
            format!("LET k == y IN x' = TLCEval({union}) \\cup {three}"),
            Answer::passed((2, 3, 2)),
            Some(size_limit),
        ),
        (
            "NoContext",
            "x = {}".into(),
            format!("x' = TLCEval({union}) \\cup {three}"),
            Answer::passed((2, 3, 2)),
            Some(size_limit),
        ),
        (
            "ExistsBound",
            "x = {}".into(),
            format!("\\E k \\in {{1}} : x' = TLCEval({union}) \\cup {three}"),
            set_error,
            Some(size_limit),
        ),
        (
            "LetInit",
            format!("x = LET k == 2 IN TLCEval({union}) \\cup {three}"),
            "UNCHANGED x".into(),
            init_error,
            None,
        ),
        (
            "EnabledLet",
            "x = {}".into(),
            format!("x' = {{}} /\\ ENABLED (LET k == 2 IN x' = TLCEval({union}) \\cup {three})"),
            set_error,
            Some(size_limit),
        ),
        (
            "EnabledNoLet",
            "x = {}".into(),
            format!("x' = {{}} /\\ ENABLED (x' = TLCEval({union}) \\cup {three})"),
            Answer::passed((1, 2, 1)),
            Some(size_limit),
        ),
        (
            "CachedRepeat",
            "x = TLCEval({1, 1, 1, 1, 1, 1, 1, 1, 1, 1}) \\cup {2}".into(),
            "UNCHANGED x".into(),
            Answer::passed((1, 2, 1)),
            Some(size_limit),
        ),
        (
            "CachedMixed",
            "x = (1 \\in TLCEval({1, \"a\"}))".into(),
            "UNCHANGED x".into(),
            init_error,
            Some(Decline::Incomparable),
        ),
        // an uncached walk TLC never sorts keeps members that do not compare
        (
            "UnionIncomparable",
            "x = FALSE".into(),
            "x' = (1 \\in TLCEval(UNION (({1..y}) \\cup (SUBSET {1..y}))))".into(),
            Answer::passed((2, 3, 2)),
            Some(Decline::Receiver(r"\cup")),
        ),
        (
            "RecSetIncomparable",
            "x = FALSE".into(),
            "x' = ([a |-> 1] \\in TLCEval([a : UNION (({1..y}) \\cup (SUBSET {1..y}))]))".into(),
            Answer::passed((2, 3, 2)),
            Some(Decline::Receiver(r"\cup")),
        ),
        (
            "CupIncomparable",
            "x = FALSE".into(),
            "x' = (1 \\in TLCEval((1..y) \\cup (SUBSET {y})))".into(),
            Answer::passed((2, 3, 2)),
            Some(Decline::MemberOrder),
        ),
        (
            "ProductIncomparable",
            "x = FALSE".into(),
            "x' = (<<1, 1>> \\in TLCEval((1..y) \\X (UNION (({1..y}) \\cup (SUBSET {1..y})))))".into(),
            Answer::passed((2, 3, 2)),
            Some(Decline::Receiver(r"\cup")),
        ),
        (
            "FunSetRangeIncomparable",
            "x = FALSE".into(),
            "x' = ([i \\in {1} |-> 1] \\in TLCEval([{1} -> UNION (({1..y}) \\cup (SUBSET {1..y}))]))".into(),
            Answer::passed((2, 3, 2)),
            Some(Decline::Receiver(r"\cup")),
        ),
        (
            "DiffIncomparableEmpty",
            "x = FALSE".into(),
            "x' = (1 \\in TLCEval(((1..y) \\cup (SUBSET {y})) \\ {}))".into(),
            Answer::passed((2, 3, 2)),
            Some(Decline::MemberOrder),
        ),
        (
            "FilterIncomparable",
            "x = FALSE".into(),
            "x' = (1 \\in TLCEval({e \\in ((1..y) \\cup (SUBSET {y})) : TRUE}))".into(),
            Answer::passed((2, 3, 2)),
            Some(Decline::MemberOrder),
        ),
        // a function set's domain, a powerset's base and an enumeration TLC walks are
        // normalized, so members there that do not compare are TLC's error
        (
            "FunSetDomainIncomparable",
            "x = FALSE".into(),
            "x' = ([i \\in {1} |-> 1] \\in TLCEval([(UNION (({1..y}) \\cup (SUBSET {1..y}))) -> {1}]))".into(),
            boolean_error,
            Some(Decline::Receiver(r"\cup")),
        ),
        (
            "SubsetIncomparable",
            "x = FALSE".into(),
            "x' = ({1} \\in TLCEval(SUBSET ((1..y) \\cup (SUBSET {y}))))".into(),
            boolean_error,
            Some(Decline::MemberOrder),
        ),
        (
            "EnumInnerIncomparable",
            "x = FALSE".into(),
            "x' = ({2} \\in TLCEval({{1, {y}}} \\cup {{2}}))".into(),
            boolean_error,
            Some(Decline::Incomparable),
        ),
        (
            "EnumOuterIncomparable",
            "x = FALSE".into(),
            "x' = (1 \\in TLCEval({{1, {y}}, 1}))".into(),
            boolean_error,
            Some(Decline::Incomparable),
        ),
        // a cached conversion is normalized, which fails on members that do not compare
        (
            "CachedUnionIncomparable",
            "x = (1 \\in TLCEval(UNION (({1..1}) \\cup (SUBSET {1..1}))))".into(),
            "UNCHANGED x".into(),
            init_error,
            Some(Decline::Receiver(r"\cup")),
        ),
        (
            "CachedCupIncomparable",
            "x = (1 \\in TLCEval((1..1) \\cup (SUBSET {1})))".into(),
            "UNCHANGED x".into(),
            init_error,
            Some(Decline::Receiver(r"\cup")),
        ),
        (
            "CachedEnumIncomparable",
            "x = (1 \\in TLCEval({1, {1}}))".into(),
            "UNCHANGED x".into(),
            init_error,
            Some(Decline::Incomparable),
        ),
        (
            "CachedRecSetIncomparable",
            "x = ([a |-> 1] \\in TLCEval([a : UNION (({1..1}) \\cup (SUBSET {1..1}))]))".into(),
            "UNCHANGED x".into(),
            init_error,
            Some(Decline::Receiver(r"\cup")),
        ),
        (
            "CachedProductIncomparable",
            "x = (<<1, 1>> \\in TLCEval((1..1) \\X UNION (({1..1}) \\cup (SUBSET {1..1}))))".into(),
            "UNCHANGED x".into(),
            init_error,
            Some(Decline::Receiver(r"\cup")),
        ),
        (
            "CachedFunSetIncomparable",
            "x = ([i \\in {1} |-> 1] \\in TLCEval([{1} -> UNION (({1..1}) \\cup (SUBSET {1..1}))]))".into(),
            "UNCHANGED x".into(),
            init_error,
            Some(Decline::Receiver(r"\cup")),
        ),
        // TLC lists `S \\ T` and `S \\cap T` only when it must, where its membership test meets
        // members that do not compare (exit 75); the interpreter lists them as it builds them
        // and refuses where that listing fails, before TLCEval converts the set
        (
            "DiffIncomparable",
            "x = FALSE".into(),
            "x' = (1 \\in TLCEval(((1..y) \\cup (SUBSET {y})) \\ {99}))".into(),
            boolean_error,
            Some(Decline::MemberOrder),
        ),
        (
            "CapIncomparable",
            "x = FALSE".into(),
            "x' = (1 \\in TLCEval(((1..y) \\cup (SUBSET {y})) \\cap ((1..y) \\cup (SUBSET {y}))))"
                .into(),
            boolean_error,
            Some(Decline::MemberOrder),
        ),
    ];
    let dir = tempfile::tempdir().expect("a temp dir");
    let limit = ["--max-set-size".to_owned(), "10".to_owned()];
    let init = "x = TLCEval({1, 1, 1, 1, 1, 1, 1, 1, 1, 1}) \\cup {2}";
    let roomy = format!(
        "---- MODULE Roomy ----\nEXTENDS Integers, TLC\nVARIABLES x, y\n\
         Init == y = 2 /\\ {init}\nNext == UNCHANGED <<x, y>>\n====\n"
    );
    let (tla, cfg) = write_spec(dir.path(), "Roomy", &roomy, "INIT Init\nNEXT Next\n");
    verify(&tla, &cfg, None, Answer::passed((1, 2, 1)));
    for (name, init, next, answer, decline) in cases {
        let text = format!(
            "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLES x, y\n\
             Init == y = 2 /\\ {init}\nNext == UNCHANGED y /\\ {next}\n====\n"
        );
        let (tla, cfg) = write_spec(dir.path(), name, &text, "INIT Init\nNEXT Next\n");
        for backend in BACKENDS.into_iter().chain(["interp"]) {
            let (code, v) = check(&tla, &cfg, backend, &limit);
            let at = format!("{name} {backend}");
            if let Some(why) = decline.filter(|_| forces_compiled(backend)) {
                assert_declined(&at, code, &v, why);
            } else {
                assert_answer(&at, code, &v, &answer);
            }
        }
    }
}
