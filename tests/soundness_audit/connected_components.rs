//! UndirectedGraphs' `ConnectedComponents` as TLC's Java override reads a graph: it sorts the
//! nodes and the edges, sorts each edge as it counts its endpoints, and looks the endpoints of
//! an edge of one or two elements up among the sorted nodes by `compareTo`. Where every node
//! and endpoint is a scalar of one kind (all integers, Booleans, strings or model values), none
//! of these stops TLC, and warpspec gives its components. A record, function, tuple or set as a
//! node or endpoint, or scalars of two kinds, are refused (exit 1): whether TLC stops on them
//! depends on its intern order, the direction of each comparison and how it normalizes nested
//! values, which warpspec once modelled and answered wrongly both ways. Model values of two
//! types (`A_a` beside `B_a`), or a typed one beside an untyped one, are scalars of two kinds.
//! TLC reads the graph with `toRcd`, which stops on a function with a key that is no string,
//! so such a graph is refused too. Every verdict was checked against TLC 2026.11.28 with
//! CommunityModules

use crate::gen_error_class::{Answer, Decline, assert_verdict_declined, forced};
use crate::harness::AUTO_COLD;
use crate::support::{BACKENDS, Verdict, assert_verdict, check_modes};

/// The Java override no compiled search has a proven operand order for
const COMPONENTS: Decline = Decline::JavaMethod("UndirectedGraphs!ConnectedComponents");

/// The module `M` checking `Inv == inv` on one state, with the model values `m1` and `m2`
fn constant(inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, UndirectedGraphs\nCONSTANTS m1, m2\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {inv}\n====\n"
    )
}

const CONSTANT_CFG: &str =
    "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANTS m1 = m1 m2 = m2\n";

/// The module `M` whose edge set `es` starts empty and takes steps `next`, checking `Inv`,
/// with `defs` defined beside it and the model values `m1`, `m2` and `m3`
fn dynamic(defs: &str, next: &str, inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, FiniteSets, TLC, UndirectedGraphs\nCONSTANTS m1, m2, m3\nVARIABLE es\n{defs}\nInit == es = {{}}\nNext == {next}\nInv == {inv}\n====\n"
    )
}

const DYNAMIC_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANTS m1 = m1 m2 = m2 m3 = m3\n";

/// Asserts checking module `M` with `tla` and `cfg` stops generation (exit 1, a `generation`
/// error) on every backend and storage mode
fn assert_refused(what: &str, tla: &str, cfg: &str) {
    for b in BACKENDS {
        for (at, (code, v)) in check_modes(tla, cfg, &[], b) {
            assert_eq!(code, Some(1), "{what} on {at}: {v}");
            assert_eq!(v["error"]["kind"], "generation", "{what} on {at}: {v}");
        }
    }
}

/// Constant graphs of one scalar kind TLC reads without error: a pair, a self-loop, sets of
/// no or three elements and values that are no set (no edge), and endpoints outside the
/// nodes, over integers, strings, Booleans and model values (exit 0, 1 distinct, 2 generated)
#[test]
fn one_kind_constant_graphs_give_tlcs_components() {
    let inv = [
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{1}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{1, 2}}]) = {{1, 2}}",
        "ConnectedComponents([node |-> {1, 2, 3}, edge |-> {{1, 2, 3}}]) = {{1}, {2}, {3}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {1}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{1, 3}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {}, edge |-> {}]) = {}",
        "ConnectedComponents([node |-> {\"a\", \"b\", \"c\"}, edge |-> {{\"a\", \"b\"}, {\"c\"}, {\"a\", \"b\", \"c\"}, {\"b\", \"d\"}}]) = {{\"a\", \"b\"}, {\"c\"}}",
        "ConnectedComponents([node |-> {TRUE, FALSE}, edge |-> {{TRUE, FALSE}}]) = {{TRUE, FALSE}}",
        "ConnectedComponents([node |-> {m1, m2}, edge |-> {{m1}, {}}]) = {{m1}, {m2}}",
    ]
    .join(" /\\ ");
    assert_verdict(
        "one-kind constant graphs",
        &constant(&inv),
        CONSTANT_CFG,
        &[],
        Verdict::Ok(1, 2),
    );
}

/// Graphs of one scalar kind a state holds, with self-loops and sets of no or three elements,
/// under SYMMETRY, CONSTRAINT and VIEW, give TLC's counts, and a violation stops where TLC's
/// does
#[test]
fn one_kind_graphs_states_hold_give_tlcs_counts() {
    let edges = "Edges == {{a, b} : a \\in Nodes, b \\in Nodes} \\ {{n} : n \\in Nodes}";
    let grow = "\\E e \\in Edges \\ es : es' = es \\cup {e}";
    assert_verdict_declined(
        "integer self-loops and sets of no or three elements",
        &dynamic(
            "",
            "\\E e \\in {{1}, {1, 2, 3}, {}, {2, 3}} : e \\notin es /\\ es' = es \\cup {e}",
            "ConnectedComponents([node |-> {1, 2, 3}, edge |-> es]) # {}",
        ),
        DYNAMIC_CFG,
        &[],
        COMPONENTS,
        Verdict::Ok(16, 33),
        &Answer::new(0, (16, 33, 5)),
    );
    assert_verdict_declined(
        "model-value graphs under SYMMETRY",
        &dynamic(
            "Nodes == {m1, m2, m3}\nEdges == {{a, b} : a \\in Nodes, b \\in Nodes}\nSym == Permutations(Nodes)",
            grow,
            "Cardinality(ConnectedComponents([node |-> Nodes, edge |-> es])) >= 1",
        ),
        &format!("{DYNAMIC_CFG}SYMMETRY Sym\n"),
        &[],
        COMPONENTS,
        Verdict::Ok(20, 61),
        &Answer::new(0, (20, 61, 7)),
    );
    assert_verdict_declined(
        "Boolean graphs under a CONSTRAINT",
        &dynamic(
            "Bound == Cardinality(es) <= 1",
            "\\E e \\in {{TRUE}, {FALSE}, {TRUE, FALSE}} \\ es : es' = es \\cup {e}",
            "ConnectedComponents([node |-> {TRUE, FALSE}, edge |-> es]) # {}",
        ),
        &format!("{DYNAMIC_CFG}CONSTRAINT Bound\n"),
        &[],
        COMPONENTS,
        Verdict::Ok(4, 10),
        &Answer::new(0, (4, 10, 2)),
    );
    // VIEW rules out compact storage before the compiler gets to the Java call
    let view = dynamic(
        &format!(
            "Nodes == {{\"a\", \"b\", \"c\"}}\n{edges}\nV == Cardinality(ConnectedComponents([node |-> Nodes, edge |-> es]))"
        ),
        grow,
        "V >= 1",
    );
    let cfg = format!("{DYNAMIC_CFG}VIEW V\n");
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in check_modes(&view, &cfg, &[], b) {
            if !forced(b) {
                Answer::new(0, (3, 7, 3)).assert(&at, code, &v);
            } else if at.ends_with("exact") {
                COMPONENTS.assert(&at, code, &v);
            } else {
                crate::evaluation_order::assert_declined(
                    &at,
                    code,
                    &v,
                    crate::evaluation_order::Decline::Generation(
                        "--compact under the cfg's VIEW is not supported",
                    ),
                );
            }
        }
    }
    assert_verdict_declined(
        "string graphs that become connected",
        &dynamic(
            &format!("Nodes == {{\"a\", \"b\", \"c\"}}\n{edges}"),
            grow,
            "Cardinality(ConnectedComponents([node |-> Nodes, edge |-> es])) >= 2",
        ),
        &DYNAMIC_CFG.replace("CHECK_DEADLOCK FALSE\n", ""),
        &[],
        COMPONENTS,
        Verdict::Violated(12, "Inv"),
        &Answer::new(12, (5, 5, 3)).trace(&[
            "es = {}",
            r#"es = {{"a", "b"}}"#,
            r#"es = {{"a", "b"}, {"a", "c"}}"#,
        ]),
    );
}

/// A record, function, tuple or set as a node or endpoint is refused, whether TLC compares it
/// without error (a tuple endpoint beside a record node of another size, a function on an
/// integer and an untyped model value beside one on integers), stops on it (fields TLC
/// compares in its intern order), or stops normalizing it (a set or a function domain of an
/// integer and a string, equal to the node)
#[test]
fn compound_nodes_and_endpoints_are_refused() {
    for inv in [
        "ConnectedComponents([node |-> {[a |-> 1]}, edge |-> {{<<1, 2>>}}]) = {{[a |-> 1]}}",
        "ConnectedComponents([node |-> {[k \\in {2, 4} |-> k]}, edge |-> {{[k \\in {1, m1} |-> 1]}}]) = {{[k \\in {2, 4} |-> k]}}",
        "ConnectedComponents([node |-> {{1, \"x\"}}, edge |-> {{{1, \"x\"}}}]) = {{{1, \"x\"}}}",
        "ConnectedComponents([node |-> {[z |-> 1, a |-> 1]}, edge |-> {{[z |-> \"x\", a |-> 2]}}]) = {{[z |-> 1, a |-> 1]}}",
        "ConnectedComponents([node |-> {[a |-> 1], [a |-> 2]}, edge |-> {{[a |-> \"x\"], [a |-> \"y\"]}}]) = {{[a |-> 1]}, {[a |-> 2]}}",
        "ConnectedComponents([node |-> {<<1>>, <<2>>}, edge |-> {{<<1>>, <<2>>}}]) = {{<<1>>, <<2>>}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {<<1, 2>>}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{{1}}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {[a |-> 1]}, edge |-> {}]) = {{[a |-> 1]}}",
    ] {
        assert_refused(inv, &constant(inv), CONSTANT_CFG);
    }
}

/// A mixed function domain fails during construction before the graph is read. The compiled
/// searches have no proven operand order for the Java method, so they decline
#[test]
fn a_mixed_function_domain_fails_before_graph_conversion() {
    let inv = "ConnectedComponents([node |-> {[k \\in {1, \"x\"} |-> 0]}, edge |-> {{[k \\in {1, \"x\"} |-> 0]}}]) = {{[k \\in {1, \"x\"} |-> 0]}}";
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in check_modes(&constant(inv), CONSTANT_CFG, &[], b) {
            if forced(b) {
                COMPONENTS.assert(&at, code, &v);
                continue;
            }
            let answer = Answer::new(75, (1, 1, 1)).trace(&["x = 0"]);
            answer.assert(&at, code, &v);
            assert_eq!(code, Some(75), "{at}: {v}");
            assert_eq!(v["result"], "error", "{at}: {v}");
            assert!(
                v["violation"].is_null() && v["stats"].is_null(),
                "{at}: {v}"
            );
        }
    }
}

/// Scalars of two kinds among the nodes, the endpoints, or the edges themselves are refused,
/// whether TLC compares them (an untyped model value beside an integer) or stops (a string
/// beside an integer)
#[test]
fn scalars_of_two_kinds_are_refused() {
    for inv in [
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{m1, m2}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {m1, m2}, edge |-> {{m1, 1}}]) = {{m1}, {m2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{\"a\", \"b\"}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, \"x\"}, edge |-> {}]) = {{1}, {\"x\"}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{1, \"x\", TRUE}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{1, 2}, 3}]) = {{1, 2}}",
        "ConnectedComponents([node |-> {}, edge |-> {{1}, {\"x\"}}]) = {}",
    ] {
        assert_refused(inv, &constant(inv), CONSTANT_CFG);
    }
}

/// Edges a state may hold that are compound or of another kind than the nodes are refused,
/// whatever state holds them
#[test]
fn compound_or_mixed_edges_states_hold_are_refused() {
    for (next, inv) in [
        (
            "es' = {{<<1, 2>>}}",
            "ConnectedComponents([node |-> {[a |-> 1]}, edge |-> es]) = {{[a |-> 1]}}",
        ),
        (
            "es' = {{[z |-> \"x\", a |-> 2]}}",
            "ConnectedComponents([node |-> {[z |-> 1, a |-> 1]}, edge |-> es]) = {{[z |-> 1, a |-> 1]}}",
        ),
        (
            "\\E e \\in {{1, 2}, {[a |-> 1]}} : e \\notin es /\\ es' = es \\cup {e}",
            "ConnectedComponents([node |-> {1, 2}, edge |-> es]) # {}",
        ),
        (
            "\\E e \\in {{1, 2}, {m1}} : e \\notin es /\\ es' = es \\cup {e}",
            "ConnectedComponents([node |-> {1, 2}, edge |-> es]) # {}",
        ),
    ] {
        assert_refused(inv, &dynamic("", next, inv), DYNAMIC_CFG);
    }
    // TLC lists `es \cup {3}` for the Java and stops comparing 3 with {1, 2} on the second
    // state (exit 76, both states in the trace), which tier 0 meets first; the compiled
    // models refuse it
    let inv = "ConnectedComponents([node |-> {1, 2}, edge |-> es \\cup {3}]) # {}";
    let tla = dynamic(
        "",
        "\\E e \\in {{1, 2}} : e \\notin es /\\ es' = es \\cup {e}",
        inv,
    );
    for b in BACKENDS {
        for (at, (code, v)) in check_modes(&tla, DYNAMIC_CFG, &[], b) {
            if b != AUTO_COLD {
                assert_eq!(code, Some(1), "{inv} on {at}: {v}");
                assert_eq!(v["error"]["kind"], "generation", "{inv} on {at}: {v}");
                continue;
            }
            assert_eq!(code, Some(76), "{inv} on {at}: {v}");
            assert_eq!(v["error"]["kind"], "evaluation", "{inv} on {at}: {v}");
            let trace: Vec<&str> = v["trace"]
                .as_array()
                .expect("a trace")
                .iter()
                .map(|s| s["tla"]["es"].as_str().unwrap_or_default())
                .collect();
            assert_eq!(trace, ["{}", "{{1, 2}}"], "{inv} on {at}: {v}");
        }
    }
}

/// The module `M` checking `Inv == inv` while `x` flips between 0 and 1, with the model values
/// `A_a` and `A_b` of type `A`, `B_a` of type `B` and the untyped `m1`
fn typed(inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, UndirectedGraphs\nCONSTANTS A_a, A_b, B_a, m1\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == {inv}\n====\n"
    )
}

const TYPED_CFG: &str =
    "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS A_a = A_a A_b = A_b B_a = B_a m1 = m1\n";

/// Model values of two types among the nodes, the endpoints, the edges themselves or the
/// edges a state may hold are refused, where TLC stops comparing them (exit 75, or 76 on the
/// state holding the edge) or, for a scalar edge or an untyped value beside a typed one,
/// answers; model values of one type give TLC's components (exit 0, 2 distinct, 3 generated)
#[test]
fn model_values_of_two_types_are_refused() {
    for inv in [
        "ConnectedComponents([node |-> {A_a, B_a}, edge |-> {}]) # {}",
        "ConnectedComponents([node |-> {A_a}, edge |-> {{B_a}}]) # {}",
        "ConnectedComponents([node |-> {A_a}, edge |-> {B_a}]) # {}",
        "ConnectedComponents([node |-> {A_a, A_b}, edge |-> IF x = 0 THEN {} ELSE {{B_a}}]) # {}",
        "ConnectedComponents([node |-> {m1, A_a}, edge |-> {}]) # {}",
    ] {
        assert_refused(inv, &typed(inv), TYPED_CFG);
    }
    let fixed =
        "ConnectedComponents([node |-> {A_a, A_b}, edge |-> {{A_a, A_b}, {A_b}}]) = {{A_a, A_b}}";
    assert_verdict(fixed, &typed(fixed), TYPED_CFG, &[], Verdict::Ok(2, 3));
    let varying = "ConnectedComponents([node |-> {A_a, A_b}, edge |-> IF x = 0 THEN {} ELSE {{A_a, A_b}}]) # {}";
    assert_verdict_declined(
        varying,
        &typed(varying),
        TYPED_CFG,
        &[],
        COMPONENTS,
        Verdict::Ok(2, 3),
        &Answer::new(0, (2, 3, 2)),
    );
}

/// TLC reads the graph with `toRcd`, which stops on a function with a key that is no string
/// (exit 75), so a graph function with a model value among its keys is refused, whether its
/// edges are constant or depend on the state; extra string keys are a record TLC reads
/// (exit 0, 2 distinct, 3 generated)
#[test]
fn graph_functions_with_keys_that_are_no_strings_are_refused() {
    for inv in [
        "ConnectedComponents([k \\in {\"node\", \"edge\", m1} |-> IF k = \"node\" THEN {1, 2} ELSE {}]) # {}",
        "ConnectedComponents([k \\in {\"node\", \"edge\", m1} |-> IF k = \"node\" THEN {1, 2} ELSE IF x = 0 THEN {} ELSE {{1, 2}}]) # {}",
    ] {
        assert_refused(inv, &typed(inv), TYPED_CFG);
    }
    let fixed = "ConnectedComponents([k \\in {\"node\", \"edge\", \"extra\"} |-> IF k = \"node\" THEN {1, 2} ELSE {}]) = {{1}, {2}}";
    assert_verdict(fixed, &typed(fixed), TYPED_CFG, &[], Verdict::Ok(2, 3));
    let varying = "ConnectedComponents([k \\in {\"node\", \"edge\", \"extra\"} |-> IF k = \"node\" THEN {1, 2} ELSE IF x = 0 THEN {} ELSE {{1, 2}}]) # {}";
    assert_verdict_declined(
        varying,
        &typed(varying),
        TYPED_CFG,
        &[],
        COMPONENTS,
        Verdict::Ok(2, 3),
        &Answer::new(0, (2, 3, 2)),
    );
}

/// Graphs' `AreConnectedIn` reads its graph with the same `toRcd` (exit 75 on a model value
/// among the keys), so such a graph function stops or is refused, never answering, while a
/// graph function a state picks the edges of, with an extra string key, answers as TLC does
/// (exit 0, 2 distinct, 3 generated)
#[test]
fn are_connected_in_reads_graph_functions_as_tlc_does() {
    let module = |inv: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals, Graphs\nCONSTANTS m1\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == {inv}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS m1 = m1\n";
    for inv in [
        "AreConnectedIn(1, 2, [k \\in {\"node\", \"edge\", m1} |-> IF k = \"node\" THEN {1, 2} ELSE {}]) \\/ TRUE",
        "AreConnectedIn(1, 2, [k \\in {\"node\", \"edge\", m1} |-> IF k = \"node\" THEN {1, 2} ELSE IF x = 0 THEN {} ELSE {<<1, 2>>}]) \\/ TRUE",
    ] {
        for b in BACKENDS {
            for (at, (code, v)) in check_modes(&module(inv), cfg, &[], b) {
                assert!(matches!(code, Some(1 | 75)), "{inv} on {at}: {v}");
            }
        }
    }
    let inv = "AreConnectedIn(1, 2, [k \\in {\"node\", \"edge\", \"extra\"} |-> IF k = \"node\" THEN {1, 2} ELSE IF x = 0 THEN {} ELSE {<<1, 2>>}]) = (x = 1)";
    assert_verdict(inv, &module(inv), cfg, &[], Verdict::Ok(2, 3));
}

/// TLC checks the full constant graph domain before it reads node and edge. The initial
/// invariant's module argument error closes with one queued state and no trace.
#[test]
fn a_constant_graph_with_a_model_key_cannot_answer() {
    let tla = r#"---- MODULE M ----
EXTENDS Naturals, Graphs, TLC
CONSTANT m
VARIABLE x
G == ("node" :> {1, 2} @@ "edge" :> {} @@ m :> 0)
Init == x = 0
Next == UNCHANGED x
Inv == ~AreConnectedIn(1, 2, G)
====
"#;
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT m = m\n";
    for b in BACKENDS.into_iter().chain(["interp"]) {
        for (at, (code, v)) in check_modes(tla, cfg, &[], b) {
            if matches!(b, "jit" | "rustc") {
                assert_eq!(code, Some(1), "{at}: {v}");
                assert_eq!(v["result"], "stopped", "{at}: {v}");
                assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
                for field in ["stats", "trace", "violation"] {
                    assert!(v[field].is_null(), "{at}: {v}");
                }
            } else {
                assert_eq!(code, Some(75), "{at}: {v}");
                for field in ["generated", "distinct", "depth", "queue"] {
                    assert_eq!(v["stopped_bfs"][field], 1, "{at}: {v}");
                }
                assert_eq!(v["error"]["kind"], "evaluation", "{at}: {v}");
                assert_eq!(v["error"]["invariant"], "Inv", "{at}: {v}");
                assert!(v["trace"].is_null(), "{at}: {v}");
            }
        }
    }
}
