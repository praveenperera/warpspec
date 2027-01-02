//! Bounded specialization must preserve initial rows and successor multiplicities.

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, on_checker_stack};
use warpspec_cranelift::{CompiledModel, LiveModel, bfs};
use warpspec_gen::pipeline::control::{ControlledError, Unbounded};
use warpspec_gen::pipeline::lower::LowerError;
use warpspec_gen::pipeline::{CompiledPackage, DeclineReason};
use warpspec_lir::budget::NODE_LIMIT;
use warpspec_lir::ir::Liveness;
use warpspec_lir::opt::node_counts;

fn check(case: Case, initial: u64, generated: u64, distinct: u64, depth: u64) -> CompiledPackage {
    let pkg = case.compile_under(&Unbounded).unwrap();
    let lir = pkg.lir().unwrap();
    let (exprs, stmts) = node_counts(lir.module());
    assert!(
        exprs + stmts < 10_000,
        "{exprs} expressions, {stmts} statements"
    );
    assert_eq!(lir.meta.init_generated, initial);
    let jit = CompiledModel::compile(lir).unwrap();
    assert_eq!(
        bfs::search(&jit),
        bfs::Counts {
            generated,
            distinct,
            depth,
            stop: None
        }
    );
    pkg
}

#[test]
fn two_function_spaces_keep_the_temporal_checks() {
    on_checker_stack(|| {
        let case = Case::new(
            "Fan",
            r"EXTENDS Naturals
VARIABLES a, b, p
Nodes == 0..6
vars == <<a,b,p>>
Init == a \in [Nodes -> BOOLEAN] /\ b \in [Nodes -> BOOLEAN] /\ p \in Nodes
Next == UNCHANGED vars
Liveness == []<>(p \in Nodes)
Stable == [][p' = p]_vars
Spec == Init /\ [][Next]_vars",
            "SPECIFICATION Spec\nPROPERTIES Liveness Stable\n",
        );
        // Seven token positions per pair of bit vectors, with only self edges.
        let pkg = check(case, 114_688, 229_376, 114_688, 1);
        let lir = pkg.lir().unwrap();
        let Liveness::Lowered(live) = &lir.live else {
            panic!("missing temporal checks")
        };
        let meta = live.meta().unwrap();
        assert_eq!(meta.checks.len(), 1);
        assert_eq!(meta.checks[0].property, "Liveness");
        assert_eq!(meta.action.len(), 1);
        assert_eq!(meta.action[0].0, "Stable");
        let live = LiveModel::compile(lir).unwrap().unwrap();
        let mut atoms = vec![0; live.state_words()];
        let mut steps = vec![0; live.step_words()];
        for state in lir.meta.init.chunks_exact(lir.meta.words as usize) {
            atoms.fill(0);
            steps.fill(0);
            assert_eq!(live.live_state(state, true, &mut atoms), 0);
            assert_eq!(live.live_step(state, state, true, &mut steps), 0);
            assert_ne!(atoms[0] & 1, 0);
            assert_ne!(steps[0] & 1, 0);
        }
    });
}

#[test]
fn binary_choices_in_each_action_keep_duplicate_successors() {
    on_checker_stack(|| {
        let case = Case::new(
            "Binary",
            r"EXTENDS Naturals
VARIABLES x,y
Nodes == 1..4
Init == x = 1 /\ y = 0
Step(d) == /\ x > 0
           /\ \E i \in {1,2} : \E j \in {1,2} : \E k \in {1,2} :
                \E l \in {1,2} : \E m \in {1,2} : \E n \in {1,2} :
                \E o \in {1,2} : \E p \in {1,2} :
                    /\ x' = ((x + d + i + j + k + l + m + n + o + p) % 4) + 1
                    /\ y' = IF x = d THEN 1 ELSE 0
Next == \E d \in Nodes : Step(d)
Inv == x \in Nodes /\ y \in 0..1",
            "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        );
        // The interpreter generates all 4 * 256 successors of each state.
        check(case, 1, 8_193, 8, 2);
    });
}

#[test]
fn next_retries_keep_the_prime_set_from_init() {
    on_checker_stack(|| {
        let case = Case::new(
            "PrimeSet",
            r"EXTENDS Naturals, FiniteSets
VARIABLES P, x
RECURSIVE Sum(_)
Sum(S) == IF S = {} THEN 0 ELSE LET m == CHOOSE m \in S : TRUE IN m + Sum(S \ {m})
Init == P = {n \in 2..40 : \A d \in 2..20 : d >= n \/ n % d /= 0} /\ x = 0
Next == /\ P' = P
        /\ \E i \in 1..30 : \E j \in 1..30 : \E k \in 1..30 :
             x' = (x + i + j + k + Sum(P)) % 7
Inv == x \in 0..6",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        check(case, 1, 189_001, 7, 2);
    });
}

#[test]
fn a_bounded_inductive_invariant_is_the_initial_predicate() {
    on_checker_stack(|| {
        let case = Case::new(
            "Bounded",
            r"EXTENDS Naturals
VARIABLES a, b, c
Proc == 1..2
TypeOK == a \in [Proc -> 0..3] /\ b \in [Proc -> 0..3] /\ c \in [Proc -> 0..7]
Ordered == \A i \in Proc : a[i] <= b[i] /\ (a[i] = 0 \/ b[i] < c[i])
Inv == TypeOK /\ Ordered
vars == <<a,b,c>>
Next == UNCHANGED vars
ISpec == Inv /\ [][Next]_vars",
            "SPECIFICATION ISpec\nINVARIANT Inv\n",
        );
        // Per process, a = 0 permits all 32 pairs. For positive a, the
        // remaining choices grouped by b give 6 + 10 + 12 more.
        check(case, 3_600, 7_200, 3_600, 1);
    });
}

#[test]
fn a_runaway_dependent_product_stops_before_lir() {
    on_checker_stack(|| {
        let case = Case::new(
            "Runaway",
            r"EXTENDS Naturals
VARIABLES a,b
Init == a \in 1..4096 /\ b \in 1..4096 /\ a < b
Next == UNCHANGED <<a,b>>",
            "INIT Init\nNEXT Next\n",
        );
        let Err(ControlledError::Lower(LowerError::Declined(DeclineReason::Expansion(e)))) =
            case.compile_under(&Unbounded)
        else {
            panic!("expected an expansion stop")
        };
        assert_eq!(e.size, NODE_LIMIT.get() + 1);
    });
}

#[test]
fn a_large_initial_filter_quantifies_over_each_known_member() {
    on_checker_stack(|| {
        let case = Case::new(
            "Graphs",
            r"EXTENDS Naturals, FiniteSets
VARIABLES edges, n
Init == /\ edges \in {E \in SUBSET (SUBSET (1..4)) : \A e \in E : Cardinality(e) = 2}
        /\ n = 0
Next == n < Cardinality(edges) /\ n' = n + 1 /\ UNCHANGED edges
Inv == n <= 6",
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
        );
        // 64 graphs on four nodes among the 65,536 sets of node sets
        check(case, 64, 256, 256, 7);
    });
}

#[test]
fn a_large_initial_filter_with_too_much_work_is_declined() {
    on_checker_stack(|| {
        let case = Case::new(
            "Triples",
            r"EXTENDS Naturals, FiniteSets
VARIABLE edges
Init == edges \in {E \in SUBSET (SUBSET (1..4)) :
                     \A a, b, c \in E : Cardinality(a \cup b \cup c) <= 4}
Next == UNCHANGED edges",
            "INIT Init\nNEXT Next\n",
        );
        let Err(ControlledError::Lower(LowerError::Declined(DeclineReason::UnsupportedFeature {
            why,
        }))) = case.compile_under(&Unbounded)
        else {
            panic!("expected the filter's work to stop the compiler")
        };
        assert_eq!(
            why,
            "a large initial filter with more than 1000000 steps of work"
        );
    });
}

const LAMBDA: &str = r"EXTENDS Naturals
VARIABLE n
D == {0, 1} \X {0, 1} \X {0, 1}
G == [k \in D |-> k[1] + 1]
H == IF n = 0 THEN G ELSE [k \in D |-> n]
Init == n = 0
Next == n' = (n + 1) % 2
Applied == G[n % 2, 1, 1] = n + 1";

#[test]
fn a_function_only_an_unused_definition_shares_compiles() {
    on_checker_stack(|| {
        let cfg = "INIT Init\nNEXT Next\nINVARIANT Applied\n";
        check(Case::new("Unshared", LAMBDA, cfg), 1, 3, 2, 2);
    });
}

#[test]
fn an_enabled_conjunct_guards_its_action() {
    on_checker_stack(|| {
        let case = Case::new(
            "Guards",
            r"EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
B == x < 3 /\ x' = x + 1 /\ y' = y
Up(n) == x < n /\ x' = x + 1
A == /\ y < 3 /\ x < 3 /\ x' = x + 1
     /\ ENABLED B
     /\ y' = IF ENABLED Up(2) THEN y ELSE y + 1
C == \E n \in {1, 3} : ENABLED Up(n) /\ ~ENABLED Up(n - 1) /\ y < 2 /\ y' = y + 1 /\ x' = x
D == (ENABLED (x = 3 /\ x' = 0) \/ ENABLED Up(1)) /\ x' = 0 /\ y' = y
Next == A \/ C \/ D
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(A)
Live == []<>(x = 3) \/ <>[](y = 3)
Inv == x <= 3",
            "SPECIFICATION Spec\nINVARIANT Inv\nPROPERTY Live\nCHECK_DEADLOCK FALSE\n",
        );
        // `A` assigns `x` before it asks whether `B` may assign it
        check(case, 1, 21, 13, 7);
    });
}

/// TLC: 12 states generated, 9 distinct, depth 4. Each ENABLED reads the state it is met in: what
/// Init assigned so far, the successor, the source of the step or its end
#[test]
fn an_enabled_outside_a_stored_state_reads_the_state_it_is_met_in() {
    on_checker_stack(|| {
        let case = Case::new(
            "Met",
            r"EXTENDS Naturals
VARIABLES x, s
vars == <<x, s>>
Up(n) == ENABLED (x < n /\ x' = x + 1 /\ UNCHANGED s)
Has(n) == ENABLED (n \in s /\ s' = s \ {n} /\ UNCHANGED x)
Init == x \in 0..3 /\ s = {x} /\ Up(3)
Next == x < 5 /\ x' = x + 1 /\ s' = s \cup {x'} /\ Has(x)' /\ ~Has(x + 1)'
Con == Up(4) /\ Has(x)
Act == Up(3) /\ Up(4)' /\ ENABLED <<x' \in s /\ s' = {}>>_vars",
            "INIT Init\nNEXT Next\nCONSTRAINT Con\nACTION_CONSTRAINT Act\nCHECK_DEADLOCK FALSE\n",
        );
        check(case, 3, 12, 9, 4);
    });
}
