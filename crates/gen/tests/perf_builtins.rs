//! Community module predicates and unions over a locally constructed function.

#[path = "../../../tests/support/reference.rs"]
mod reference;

#[path = "support/parity.rs"]
mod parity;

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::{Value, json};
use warpspec_abi::{FaultStage, TrapReason};
use warpspec_gen::pipeline::{
    SiteCause,
    passes::{analyze, specialize},
    schema::infer_schema,
};

#[test]
fn unsupported_method_retains_the_call_site_and_stage() {
    parity::on_checker_stack(|| {
        let case = parity::Case::new(
            "UnsupportedMethod",
            r#"EXTENDS SequencesExt, Naturals
VARIABLE x
Init == x = 0
Next == /\ x = 0
        /\ Contains(<<x>>, x)
        /\ x' = 1"#,
            "INIT Init\nNEXT Next\n",
        );
        case.with_input(parity::CPU, |input| {
            let facts = analyze(input, Default::default()).unwrap();
            let model = specialize(infer_schema(facts).unwrap()).unwrap();
            assert!(model.program().sites.iter().any(|site| site.expr.is_some()
                && site.cause
                    == SiteCause::Trap {
                        reason: TrapReason::UnsupportedBuiltin,
                        stage: FaultStage::Next
                    }));
        });
    })
}

#[test]
fn malformed_graph_raises_a_module_error_before_reachability() {
    parity::on_checker_stack(|| {
        for graph in [
            "0",
            "[node |-> {0}]",
            "[node |-> 2, edge |-> {}]",
            "[node |-> {x}, edge |-> 2]",
            r"[i \in {2,3} |-> {x}]",
            r"[i \in {1,2} |-> {x}]",
        ] {
            let case = parity::Case::new(
                "BadGraph",
                &format!(
                    "EXTENDS Graphs\nVARIABLE x\nInit == x = 0\nNext == AreConnectedIn(x,x,{graph}) /\\ x' = x"
                ),
                "INIT Init\nNEXT Next\n",
            );
            case.with_input(parity::CPU, |input| {
                let facts = analyze(input, Default::default()).unwrap();
                let model = specialize(infer_schema(facts).unwrap()).unwrap();
                assert!(model.program().sites.iter().any(|site| matches!(
                    site.cause, SiteCause::Fault(kind) if kind.cause() == warpspec_abi::FaultCause::ModuleError && kind.stage() == FaultStage::Next
                )));
            });
            case.compile_only()
                .unwrap()
                .checks(parity::End::NextError, (1, 1, 1));
        }
    })
}

fn cli() -> PathBuf {
    let build = Command::new(env!("CARGO"))
        .args([
            "build",
            "--locked",
            "--bin",
            "warpspec",
            "--message-format=json",
        ])
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    String::from_utf8(build.stdout)
        .unwrap()
        .lines()
        .filter_map(|line| serde_json::from_str::<Value>(line).ok())
        .find_map(|msg| msg["executable"].as_str().map(PathBuf::from))
        .unwrap()
}

#[derive(Clone, Copy)]
enum Compiled {
    Exact,
    MayDecline,
}

fn matrix(binary: &Path, name: &str, body: &str, exit: i32, counts: [u64; 3]) {
    check_matrix(binary, name, body, exit, counts, 0, Compiled::Exact);
}

fn check_matrix(
    binary: &Path,
    name: &str,
    body: &str,
    exit: i32,
    counts: [u64; 3],
    witness: u64,
    compiled: Compiled,
) {
    let dir = tempfile::tempdir().unwrap();
    let tla = format!("{name}.tla");
    fs::write(
        dir.path().join(&tla),
        format!("---- MODULE {name} ----\n{body}\n====\n"),
    )
    .unwrap();
    fs::write(
        dir.path().join(format!("{name}.cfg")),
        "INIT Init\nNEXT Next\n",
    )
    .unwrap();
    for backend in ["jit", "rustc", "auto", "interp"] {
        for storage in ["exact", "compact", "spill"] {
            if backend == "interp" && storage != "exact" {
                continue;
            }
            let mut cmd = Command::new(reference::checker(backend, binary));
            cmd.current_dir(dir.path()).args([
                "check",
                &tla,
                "--cpu",
                "--threads",
                "1",
                "--json",
                "--cpu-backend",
                backend,
            ]);
            if backend == "auto" && storage == "exact" {
                cmd.env("WARPSPEC_CODE_CACHE_MAX", "0");
            }
            if storage != "exact" {
                cmd.args(["--compact", "64"]);
            }
            if storage == "spill" {
                cmd.args(["--spill", &format!("spill-{backend}"), "--spill-ram", "0"]);
            }
            let out = cmd.output().unwrap();
            let report: Value =
                serde_json::from_slice(&out.stdout).unwrap_or_else(|e| panic!("{e}: {out:?}"));
            let context = format!("{name} {backend} {storage} {report}");
            if report["result"] == "stopped"
                && matches!(compiled, Compiled::MayDecline)
                && (matches!(backend, "jit" | "rustc") || storage != "exact")
            {
                assert_eq!(out.status.code(), Some(1), "{context}");
                assert_eq!(report["exit_code"], 1, "{context}");
                assert_eq!(report["error"]["reason"], "unsupported", "{context}");
                for field in ["stats", "trace", "violation"] {
                    assert!(report[field].is_null(), "{context}");
                }
                continue;
            }
            assert_eq!(out.status.code(), Some(exit), "{context}");
            assert_eq!(report["exit_code"], exit, "{context}");
            assert_eq!(
                report["result"],
                match exit {
                    0 => "ok",
                    11 => "deadlock",
                    _ => "error",
                },
                "{context}"
            );
            if backend != "auto" {
                assert_eq!(report["cpu_backend"], backend, "{context}");
            }
            if exit == 11 {
                let trace = report["trace"].as_array().unwrap();
                let states: Vec<_> = trace.iter().map(|state| &state["vars"]).collect();
                assert_eq!(
                    states,
                    [&json!({"x": 0}), &json!({"x": witness})],
                    "{context}"
                );
            }
            if !matches!(exit, 0 | 11) {
                assert_eq!(report["error"]["kind"], "next_evaluation", "{context}");
                assert_eq!(
                    report["trace"][0]["vars"],
                    json!({"x": witness}),
                    "{context}"
                );
            }
            let stats = if exit == 0 {
                &report["stats"]
            } else if report["compiled_bfs"].is_null() {
                &report["stopped_bfs"]
            } else {
                &report["compiled_bfs"]
            };
            assert_eq!(
                json!([stats["generated"], stats["distinct"], stats["depth"]]),
                json!(counts),
                "{context}"
            );
        }
    }
}

#[test]
fn predicates_on_every_cpu_backend_and_storage() {
    let binary = cli();
    matrix(
        &binary,
        "Predicates",
        r#"EXTENDS Naturals, Functions, SequencesExt, Sequences, Graphs
VARIABLE x
G == [node |-> 0..3, edge |-> {<<0,1>>, <<1,2>>, <<2,1>>, <<3,3>>}]
Init == x \in 0..3
Next == /\ IsPrefix(<<>>, <<x>>)
        /\ IsPrefix(<<x>>, <<x,1>>)
        /\ ~IsPrefix(<<x,1>>, <<x>>)
        /\ ~IsPrefix(<<x,1>>, <<x,2>>)
        /\ IsPrefix("ab", "abc")
        /\ IsPrefix(IF x = 1 THEN "ab" ELSE "", "abc")
        /\ ~IsPrefix("ab", IF x = 0 THEN "ac" ELSE "a")
        /\ ~IsPrefix(<<x,TRUE>>, <<4,2>>)
        /\ IsPrefix(IF x = 1 THEN <<x>> ELSE <<>>, <<x,2>>)
        /\ IsInjective(<<>>)
        /\ IsInjective([i \in {} |-> x])
        /\ IsInjective(<<x,4>>)
        /\ ~IsInjective(<<x,4,x>>)
        /\ ~IsInjective([a : {x}, b : {x}])
        /\ IsInjective([a : {x}, b : {4}])
        /\ (IsInjective(IF x = 0 THEN <<>> ELSE <<0,x,2>>) = (x # 2))
        /\ IsInjective([i \in {2,5} |-> x+i])
        /\ ~IsInjective([a |-> x, b |-> x])
        /\ (CHOOSE f \in [1..2 -> {x,4}] : IsInjective(f)) = <<x,4>>
        /\ (AreConnectedIn(x,2,G) = (x # 3))
        /\ (AreConnectedIn(x,0,G) = (x = 0))
        /\ AreConnectedIn(x,x,G)
        /\ ~AreConnectedIn(4,4,G)
        /\ ~AreConnectedIn(x,x,[node |-> {}, edge |-> {}])
        /\ ~AreConnectedIn(x,4,[node |-> {x,4}, edge |-> {<<x,5>>,<<5,4>>}])
        /\ ~AreConnectedIn(x,4,[node |-> {x,4}, edge |-> {}])
        /\ ~AreConnectedIn(x,4,[node |-> {x,4}, edge |-> {1,2}])
        /\ x' = x"#,
        0,
        [8, 4, 1],
    );
    matrix(
        &binary,
        "Undirected",
        r#"EXTENDS Naturals, UndirectedGraphs
VARIABLE x
G == [node |-> 0..3, edge |-> {{0},{0,1},{1,2}}]
ASSUME AreConnectedIn(2,0,[node |-> 0..2, edge |-> {{0,1},{1,2}}])
Init == /\ x \in 0..3
        /\ AreConnectedIn(0,2,G)
Next == /\ (AreConnectedIn(2,x,G) = (x # 3))
        /\ AreConnectedIn(x,x,G)
        /\ x' = x"#,
        0,
        [8, 4, 1],
    );
    matrix(
        &binary,
        "Permuted",
        r#"EXTENDS Naturals, Sequences, FiniteSets
VARIABLE x
Perm(S) == LET p[s \in SUBSET S] ==
                 IF s = {} THEN {<<>>}
                 ELSE LET f == [i \in s |-> {Append(q,i) : q \in p[s \ {i}]}]
                      IN UNION {f[i] : i \in s}
           IN p[S]
Init == x \in SUBSET {1,2,3}
Next == /\ Cardinality(Perm(x)) = (IF Cardinality(x) = 3 THEN 6 ELSE IF Cardinality(x) = 2 THEN 2 ELSE 1)
        /\ x' = x"#,
        0,
        [16, 8, 1],
    );
    for (name, expression, exit) in [
        ("BadPrefix", "IsPrefix(x, <<>>)", 255),
        ("BadSequence", "IsPrefix(<<>>, x)", 255),
        ("BadDomain", r"IsPrefix(<<x>>, [i \in {2} |-> i])", 255),
        ("BadImage", r"IsPrefix(<<x>>, [i \in {2} |-> x])", 255),
        ("MixedSequences", r#"IsPrefix("a", <<x>>)"#, 255),
        ("BadFunction", "IsInjective(x)", 255),
        ("MixedPrefix", r#"IsPrefix(<<x>>, <<"x">>)"#, 75),
    ] {
        matrix(
            &binary,
            name,
            &format!(
                r#"EXTENDS SequencesExt, Functions
VARIABLE x
Init == x = 0
Next == /\ {expression}
        /\ x' = x"#
            ),
            exit,
            [1, 1, 1],
        );
    }

    for (name, expression, exit, compiled) in [
        ("NonRecordSet", "IsInjective({x})", 255, Compiled::Exact),
        (
            "MixedFunction",
            r#"IsInjective(<<x,"x">>)"#,
            75,
            Compiled::Exact,
        ),
        (
            "MixedConstructor",
            r#"~IsInjective([i \in {1,2,3} |-> IF i=3 THEN "a" ELSE 1])"#,
            75,
            Compiled::MayDecline,
        ),
        (
            "MixedTupleMerge",
            r#"~IsInjective(1:>1 @@ 2:>1 @@ 3:>"a")"#,
            75,
            Compiled::MayDecline,
        ),
        (
            "MixedIntMerge",
            r#"~IsInjective(5:>"x" @@ 2:>x @@ 3:>x)"#,
            75,
            Compiled::MayDecline,
        ),
        (
            "MixedStringMerge",
            r#"~IsInjective("b":>x @@ "c":>x @@ "a":>"x")"#,
            0,
            Compiled::MayDecline,
        ),
        (
            "RecordSetLet",
            "LET R == [a : {x}, b : {4}] IN IsInjective(R)",
            0,
            Compiled::Exact,
        ),
    ] {
        check_matrix(
            &binary,
            name,
            &format!(
                "EXTENDS Functions, TLC\nVARIABLE x\nInit == x = 0\nNext == ({expression}) /\\ x' = x"
            ),
            exit,
            [if exit == 0 { 2 } else { 1 }, 1, 1],
            0,
            compiled,
        );
    }
    check_matrix(
        &binary,
        "RecordSetIf",
        "EXTENDS Functions\nVARIABLE x\nInit == x = 0\n\
         Next == IsInjective(IF x=0 THEN [a : {x}, b : {4}] ELSE [a : {x}, b : {x}]) /\\ x' = 1",
        11,
        [2, 2, 2],
        1,
        Compiled::Exact,
    );

    for (name, expression, exit, counts, witness, compiled) in [
        (
            "DynamicPrefix",
            r#"IsPrefix(IF x=0 THEN "a" ELSE <<1>>, IF x=0 THEN "ab" ELSE <<1,2>>)"#,
            0,
            [4, 2, 1],
            0,
            Compiled::MayDecline,
        ),
        (
            "EmptyPrefix",
            r#"IsPrefix(<<>>, IF x=0 THEN <<1>> ELSE "a")"#,
            255,
            [3, 2, 1],
            1,
            Compiled::MayDecline,
        ),
        (
            "EmptyPrefixOnSequences",
            r#"IsPrefix(<<>>, IF x=0 THEN <<1>> ELSE <<TRUE,"a">>)"#,
            0,
            [4, 2, 1],
            0,
            Compiled::MayDecline,
        ),
        (
            "IntegerPrefix",
            "IsPrefix(0, <<1,2>>)",
            255,
            [2, 2, 1],
            0,
            Compiled::Exact,
        ),
    ] {
        check_matrix(
            &binary,
            name,
            &format!(
                "EXTENDS SequencesExt\nVARIABLE x\nInit == x \\in {{0,1}}\nNext == {expression} /\\ x' = x"
            ),
            exit,
            counts,
            witness,
            compiled,
        );
    }

    for (module, edge) in [("Graphs", r#"<<2,"a">>"#), ("UndirectedGraphs", r#"{"a"}"#)] {
        for (index, graph) in [
            "[node |-> {0}]",
            "0",
            r"[i \in {2,3} |-> {x}]",
            r"[i \in {1,2} |-> {x}]",
            "[node |-> 2, edge |-> {}]",
            "[node |-> {0}, edge |-> 2]",
        ]
        .into_iter()
        .enumerate()
        {
            matrix(
                &binary,
                &format!("Malformed{module}{index}"),
                &format!(
                    "EXTENDS {module}\nVARIABLE x\nInit == x = 0\nNext == AreConnectedIn(x,x,{graph}) /\\ x' = x"
                ),
                255,
                [1, 1, 1],
            );
        }
        let graph = format!("[node |-> {{0,1,2}}, edge |-> {{{edge}}}]");
        check_matrix(
            &binary,
            &format!("Unreachable{module}"),
            &format!(
                "EXTENDS {module}\nVARIABLE x\nInit == x = 0\nNext == ~AreConnectedIn(0,1,{graph}) /\\ x' = x"
            ),
            75,
            [1, 1, 1],
            0,
            Compiled::MayDecline,
        );
        matrix(
            &binary,
            &format!("Self{module}"),
            &format!(
                "EXTENDS {module}\nVARIABLE x\nInit == x = 0\nNext == AreConnectedIn(0,0,{graph}) /\\ x' = x"
            ),
            0,
            [2, 1, 1],
        );
    }
}
