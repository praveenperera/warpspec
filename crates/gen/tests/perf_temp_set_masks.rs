//! Temporary set forms and pinned TLC verdicts, including the pruned final state.

#[path = "support/parity.rs"]
mod parity;

use std::path::{Path, PathBuf};

use parity::{Case, End, rustc_agrees, violated};
use warpspec_gen::pipeline;
use warpspec_lir::VerifiedModule;
use warpspec_lir::ir::{Block, ConstVal, Int, Stmt, Ty};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
const FIXTURE: &str = "crates/ptx/fixtures";
const EXAMPLES: [(&str, &str, &str, [u64; 3]); 2] = [
    (
        "PaxosHowToWinATuringAward",
        "MCPaxos",
        "MCPaxosSmall",
        [185369, 1361380, 25],
    ),
    (
        "byzpaxos",
        "PConProof",
        "PConProof",
        [1009133, 115774725, 28],
    ),
];

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn assert_pairs(module: &VerifiedModule, n: usize) {
    fn pair_list(ty: &Ty) -> bool {
        let Ty::Tuple(fields) = ty else { return false };
        let [Ty::Int(Int::U64), Ty::Array(item, _)] = fields.as_slice() else {
            return false;
        };
        let Ty::Tuple(pair) = &**item else {
            return false;
        };
        matches!(
            pair.as_slice(),
            [Ty::Int(Int::I64), Ty::Int(Int::U32) | Ty::Bool]
        )
    }
    let column = ConstVal::Array(
        (0..n)
            .flat_map(|i| std::iter::repeat_n(ConstVal::Int(i as i128), 2))
            .collect(),
    );
    assert!(
        module.consts.iter().any(|table| table.ty
            == Ty::Array(Box::new(Ty::Int(Int::I64)), (n * 2) as u64)
            && table.value == column),
        "ordered first column of the pair universe"
    );
    let mask = Ty::Array(Box::new(Ty::Int(Int::U64)), (n * 2).div_ceil(64) as u64);
    let locals = || module.funcs.iter().flat_map(|f| &f.locals);
    assert!(locals().any(|l| l.ty == mask));
    assert!(!locals().any(|l| pair_list(&l.ty)));
    assert!(module.intern.is_none());
}

#[test]
fn choose_prints_the_first_string_pair_in_tlc_order() {
    let model = Case::new(
        "Strings",
        r#"
EXTENDS Naturals, FiniteSets, TLC
VARIABLE x
Init == x = 0
Pairs == {<<s, x = 0>> : s \in {"z","a"}}
Chosen == CHOOSE p \in Pairs : TRUE
Next == x < 2 /\ PrintT(Chosen) /\ x' = x+1
Inv == Cardinality(Pairs) = 2
"#,
        CFG,
    )
    .compiles(End::Pass, (3, 3, 3));
    assert_eq!(
        model.prints().concat(),
        [r#"<<"a", TRUE>>"#, r#"<<"a", FALSE>>"#]
    );
}

#[test]
fn filtered_pairs_keep_the_pruned_counterexample() {
    let model = Case::repo(FIXTURE, "TemporaryMasks", "TemporaryMasks")
        .compiles(violated("Inv"), (3, 4, 3));
    assert_pairs(model.lir(), 3);
    rustc_agrees(&[model.runs_on_gpus()]);
}

#[test]
fn ordered_pairs_and_empty_joins() {
    let model = Case::new(
        "FoldPairs",
        r#"
EXTENDS Naturals, FiniteSets, FiniteSetsExt
VARIABLE x
Init == x = 0
Pairs == {<<i, x = 0>> : i \in 0..2}
Next == x < 2 /\ x' = x+1
Inv == /\ FoldSet(LAMBDA p,a : a * 10 + p[1], 0, Pairs) = 12
       /\ (IF x = 2 THEN {} ELSE Pairs) \subseteq Pairs
       /\ Cardinality(SUBSET Pairs) = 8
       /\ UNION {Pairs, {}} = Pairs
"#,
        CFG,
    )
    .compiles(End::Pass, (3, 3, 3));
    assert_pairs(model.lir(), 3);
    rustc_agrees(&[model.runs_on_gpus()]);
}

#[test]
fn remap_record_rows_into_a_shared_universe() {
    let model = Case::new(
        "Rows",
        r#"
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
A == {[a |-> i, b |-> x = 0] : i \in 0..2}
B == {[a |-> i, c |-> x = 1] : i \in 0..2}
C == {[a |-> i, d |-> x = 2] : i \in 0..2}
Both == A \cup B
Selected == IF x = 1 THEN A ELSE B
S == IF x < 3 THEN {Both} ELSE {A}
Inv == /\ Cardinality(Both) = 6
       /\ Selected \subseteq Both
       /\ Cardinality(Both \ Selected) = 3
       /\ Cardinality(Selected) = 3
       /\ <<A, 1>> # <<Both, 1>>
       /\ [rows |-> Both] # [rows |-> A]
       /\ [rows |-> A] # [rows |-> B]
       /\ <<Both, 1>> # <<B \cup C, 1>>
       /\ <<B \cup C, 1>> # <<Both, 1>>
       /\ <<A>> \in {<<Both>>, <<A>>}
       /\ A \notin S
"#,
        CFG,
    )
    .compiles(End::Pass, (3, 3, 3));
    assert!(model.lir().intern.is_none());
    rustc_agrees(&[model.runs_on_gpus()]);
}

#[test]
fn compare_members_of_a_dynamic_set_of_sets() {
    let model = Case::new(
        "NestedRows",
        r#"
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
A == {[a |-> i, b |-> x = 0] : i \in 0..1}
B == {[a |-> i, c |-> x = 1] : i \in 0..1}
S == IF x < 3 THEN {A, B} ELSE {A}
Inv == A \in S /\ B \in S
"#,
        CFG,
    )
    .compiles(End::Pass, (3, 3, 3));
    assert!(model.lir().intern.is_none());
    rustc_agrees(&[model.runs_on_gpus()]);
}

#[test]
fn three_words_keep_both_sides_of_word_boundaries() {
    let model = Case::new(
        "Wide",
        r#"
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 0
Pairs == {<<i, x = 0>> : i \in 0..64}
Next == x < 2 /\ x' = x+1
Inv == /\ Cardinality(Pairs) = 65
       /\ <<64, x = 0>> \in Pairs
       /\ <<65, x = 0>> \notin Pairs
       /\ <<0, x # 0>> \notin Pairs
       /\ Cardinality(Pairs \ {<<32, x = 0>>}) = 64
"#,
        CFG,
    )
    .compiles(End::Pass, (3, 3, 3));
    assert_pairs(model.lir(), 65);
    rustc_agrees(&[model.runs_on_gpus()]);
}

#[test]
fn paxos_vote_projections_use_one_word() {
    let examples = root().join("corpus/examples/specifications");
    if !examples.is_dir() {
        return;
    }
    for (dir, spec, cfg, _) in EXAMPLES {
        Case::repo(examples.join(dir).to_str().unwrap(), spec, cfg).with_input(
            parity::CPU,
            |input| {
                let package = pipeline::compile(input, Default::default()).unwrap();
                assert_pairs(package.lir().unwrap(), 3);
            },
        );
    }
}

#[test]
#[ignore = "exhaustive LIR interpretation of the full Paxos graphs requires a release build"]
fn interpret_full_paxos_graphs() {
    use std::collections::HashSet;
    use warpspec_lir::interp::{Interp, Sink, Value};

    struct Graph {
        seen: HashSet<Value>,
        frontier: Vec<Value>,
        generated: u64,
    }
    impl Sink for Graph {
        fn generated(&mut self) {
            self.generated += 1;
        }
        fn emit(&mut self, state: Value) {
            if self.seen.insert(state.clone()) {
                self.frontier.push(state);
            }
        }
        fn pruned(&mut self, code: u32) {
            panic!("pruned-state failure {code}");
        }
        fn overflow(&mut self) {
            panic!("encoding overflow");
        }
    }

    let examples = root().join("corpus/examples/specifications");
    if !examples.is_dir() {
        return;
    }
    for (dir, spec, cfg, counts) in EXAMPLES {
        Case::repo(examples.join(dir).to_str().unwrap(), spec, cfg).with_input(
            parity::CPU,
            |input| {
                let package = pipeline::compile(input, Default::default()).unwrap();
                let m = package.lir().unwrap();
                assert_eq!(m.meta.init.len(), m.meta.words as usize);
                assert_eq!(m.meta.init_generated, 1);
                let interpreter = Interp::new(m).unwrap();
                let mut graph = Graph {
                    seen: HashSet::new(),
                    frontier: Vec::new(),
                    generated: 1,
                };
                graph.emit(parity::words(&m.meta.init));
                let mut depth = 0;
                while !graph.frontier.is_empty() {
                    depth += 1;
                    for state in std::mem::take(&mut graph.frontier) {
                        let mut args = [state];
                        assert_eq!(
                            interpreter
                                .call("invariants_hold", &mut args, None)
                                .unwrap()
                                .bits(),
                            Some(0)
                        );
                        let before = graph.generated;
                        interpreter
                            .call("successors", &mut args, Some(&mut graph))
                            .unwrap();
                        assert!(!m.meta.check_deadlock || graph.generated > before);
                    }
                    eprintln!(
                        "{cfg} depth {depth}, {} distinct, {} generated",
                        graph.seen.len(),
                        graph.generated
                    );
                }
                assert_eq!([graph.seen.len() as u64, graph.generated, depth], counts);
            },
        );
    }
}

/// Loops of every function of `m`
fn loops(m: &VerifiedModule) -> usize {
    fn of(b: &Block) -> usize {
        (b.stmts.iter())
            .map(|s| match s {
                Stmt::While { body, .. } | Stmt::Loop { body } => 1 + of(body),
                Stmt::If { then, els, .. } => of(then) + els.as_ref().map_or(0, of),
                Stmt::Block(body) | Stmt::Labeled { body, .. } => of(body),
                Stmt::Switch { arms, .. } => arms.iter().map(|arm| of(&arm.body)).sum(),
                Stmt::Let { .. }
                | Stmt::LetRef { .. }
                | Stmt::Expr(_)
                | Stmt::Assign { .. }
                | Stmt::Break
                | Stmt::Continue
                | Stmt::Return(_)
                | Stmt::Exit { .. } => 0,
            })
            .sum()
    }
    m.all_funcs().map(|f| of(&f.body)).sum()
}

#[test]
fn a_filter_of_operator_arguments_stays_a_mask_however_often_it_is_read() {
    let model = |reads: usize| {
        let body = format!(
            r#"
EXTENDS Naturals
VARIABLE msgs
Msg == [type : {{"a", "b"}}, bal : 0..1, n : 0..23]
Sent(t, b) == {{m \in msgs : m.type = t /\ m.bal = b}}
Init == msgs \in {{{{}}, Msg}}
Next == \E b \in 0..1 :
          /\ Sent("a", b) = {{}}
          /\ msgs' = msgs \cup {{[type |-> "a", bal |-> b, n |-> 0]}}
Inv == /\ msgs \subseteq Msg
       /\ \A i \in 1..{reads} : \A b \in 0..1 : Sent("b", b) = {{}} \/ Sent("a", b) = {{}} \/ msgs = Msg
"#
        );
        Case::new("ReadMasks", &body, CFG).compiles(End::Pass, (5, 6, 3))
    };
    assert_eq!(loops(model(150).lir()), loops(model(1).lir()));
}
