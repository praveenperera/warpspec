//! UndirectedGraphs' `ConnectedComponents` as TLC's Java override reads a graph: it sorts the
//! nodes and the edges, sorts each edge as it counts its endpoints, and looks the endpoints of
//! an edge of one or two elements up among the sorted nodes by `compareTo`, the second only
//! where the first is a node. Each of these stops TLC on values it cannot compare, however
//! deep they differ, where warpspec once compared only the outermost kinds and answered `ok`.
//! Every verdict was checked against TLC 2026.11.28 with CommunityModules

use crate::support::{Verdict, assert_verdict};

/// The module `M` checking `Inv == inv` on one state, with the model values `m1` and `m2`
fn constant(inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, UndirectedGraphs\nCONSTANTS m1, m2\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {inv}\n====\n"
    )
}

const CONSTANT_CFG: &str =
    "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANTS m1 = m1 m2 = m2\n";

/// The module `M` whose edge set `es` starts empty and takes steps `next`, checking `Inv`
fn dynamic(next: &str, inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, FiniteSets, UndirectedGraphs\nVARIABLE es\nInit == es = {{}}\nNext == {next}\nInv == {inv}\n====\n"
    )
}

const DYNAMIC_CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";

/// TLC fails evaluating the invariant on the first state (exit 75) for each constant graph,
/// whose endpoints differ from the nodes they are compared with only inside a record, tuple,
/// set or function, or whose elements TLC cannot sort
#[test]
fn nested_endpoints_tlc_cannot_compare_stop_it() {
    for inv in [
        "ConnectedComponents([node |-> {[a |-> 1], [a |-> 2]}, edge |-> {{[a |-> \"x\"], [a |-> \"y\"]}}]) = {{[a |-> 1]}, {[a |-> 2]}}",
        "ConnectedComponents([node |-> {<<1>>, <<2>>}, edge |-> {{<<\"x\">>, <<\"y\">>}}]) = {{<<1>>}, {<<2>>}}",
        "ConnectedComponents([node |-> {{1}, {2}}, edge |-> {{{\"x\"}, {\"y\"}}}]) = {{{1}}, {{2}}}",
        "ConnectedComponents([node |-> {[a |-> 1]}, edge |-> {{[k \\in {\"a\"} |-> \"x\"]}}]) = {{[a |-> 1]}}",
        // a self-loop whose one endpoint is no node of the same shape
        "ConnectedComponents([node |-> {[a |-> 1]}, edge |-> {{[a |-> \"x\"]}}]) = {{[a |-> 1]}}",
        // an edge of three elements TLC sorts before it counts them
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{1, \"x\", TRUE}}]) = {{1}, {2}}",
    ] {
        assert_verdict(inv, &constant(inv), CONSTANT_CFG, &[], Verdict::Error(75));
    }
}

/// TLC stops on endpoints of another kind than the nodes, on nodes or edges it cannot sort,
/// and on a second endpoint it reaches because the first is a node (exit 75)
#[test]
fn endpoints_and_sets_of_other_kinds_stop_tlc() {
    for inv in [
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{\"a\", \"b\"}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{TRUE}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{{1}}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{<<1>>}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {[a |-> 1]}, edge |-> {{<<1>>}}]) = {{[a |-> 1]}}",
        "ConnectedComponents([node |-> {1, \"x\"}, edge |-> {}]) = {{1}, {\"x\"}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{1, 2}, 3}]) = {{1, 2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{1, 2}, {TRUE}}]) = {{1, 2}}",
        "ConnectedComponents([node |-> {<<1>>, <<1, 2, 3>>}, edge |-> {{<<1>>, <<\"x\", \"y\", \"z\">>}}]) = {{<<1>>}, {<<1, 2, 3>>}}",
    ] {
        assert_verdict(inv, &constant(inv), CONSTANT_CFG, &[], Verdict::Error(75));
    }
}

/// Edges TLC reads without error: a self-loop, a pair, sets of no or three elements and
/// values that are no set (no edge), endpoints outside the nodes, untyped model values beside
/// integers, records against functions on the same strings, sequences against functions on
/// `1..n`, records of other fields, and a first endpoint that is no node, whose second TLC
/// never looks up (exit 0, 1 distinct, 2 generated)
#[test]
fn edges_tlc_reads_give_its_components() {
    let inv = [
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{1}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{1, 2}}]) = {{1, 2}}",
        "ConnectedComponents([node |-> {1, 2, 3}, edge |-> {{1, 2, 3}}]) = {{1}, {2}, {3}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {1}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {<<1, 2>>}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{1, 3}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {1, 2}, edge |-> {{m1, m2}}]) = {{1}, {2}}",
        "ConnectedComponents([node |-> {m1, m2}, edge |-> {{m1, 1}}]) = {{m1}, {m2}}",
        "ConnectedComponents([node |-> {[a |-> 1]}, edge |-> {{[b |-> \"x\"]}}]) = {{[a |-> 1]}}",
        "ConnectedComponents([node |-> {[a |-> 1], [a |-> 2]}, edge |-> {{[k \\in {\"a\"} |-> 1], [k \\in {\"a\"} |-> 2]}}]) = {{[a |-> 1], [a |-> 2]}}",
        "ConnectedComponents([node |-> {<<1>>, <<2>>}, edge |-> {{[k \\in 1..1 |-> 1], [k \\in {1} |-> 2]}}]) = {{<<1>>, <<2>>}}",
        "ConnectedComponents([node |-> {[a |-> 1], [a |-> 2], [a |-> 3]}, edge |-> {{[a |-> 1], [a |-> 3]}}]) = {{[a |-> 1], [a |-> 3]}, {[a |-> 2]}}",
        "ConnectedComponents([node |-> {<<1, 2>>}, edge |-> {{<<1>>, <<\"x\", \"y\">>}}]) = {{<<1, 2>>}}",
    ]
    .join(" /\\ ");
    assert_verdict(
        "edges TLC reads",
        &constant(&inv),
        CONSTANT_CFG,
        &[],
        Verdict::Ok(1, 2),
    );
}

/// An edge a state holds that TLC cannot compare with the nodes, or cannot sort beside the
/// other edges, stops TLC in the state that first holds it (exit 76, with the trace to it)
#[test]
fn a_state_holding_an_edge_tlc_cannot_compare_stops_it() {
    let cases: [(&str, &str, &str, &[&str]); 4] = [
        (
            "es' = {{[a |-> \"x\"], [a |-> \"y\"]}}",
            "ConnectedComponents([node |-> {[a |-> 1], [a |-> 2]}, edge |-> es]) = {{[a |-> 1]}, {[a |-> 2]}}",
            "nested record endpoints",
            &["{}", "{{[a |-> \"x\"], [a |-> \"y\"]}}"],
        ),
        (
            "\\E e \\in {{1, 2}, {[a |-> 1]}} : e \\notin es /\\ es' = es \\cup {e}",
            "ConnectedComponents([node |-> {1, 2}, edge |-> es]) # {}",
            "a record self-loop beside integer nodes",
            &["{}", "{{[a |-> 1]}}"],
        ),
        (
            "\\E e \\in {{1, 2}} : e \\notin es /\\ es' = es \\cup {e}",
            "ConnectedComponents([node |-> {1, 2}, edge |-> es \\cup {3}]) # {}",
            "an integer edge beside a set edge",
            &["{}", "{{1, 2}}"],
        ),
        (
            "es' = {{<<1>>, <<\"x\", \"y\", \"z\">>}}",
            "Cardinality(ConnectedComponents([node |-> {<<1>>, <<1, 2, 3>>}, edge |-> es])) >= 1",
            "a second endpoint looked up",
            &["{}", "{{<<1>>, <<\"x\", \"y\", \"z\">>}}"],
        ),
    ];
    for (next, inv, what, trace) in cases {
        assert_verdict(
            what,
            &dynamic(next, inv),
            DYNAMIC_CFG,
            &[],
            Verdict::ErrorTrace(76, "es", trace),
        );
    }
}

/// Edges a state holds that TLC reads without error: self-loops, sets of no or three
/// elements, and a first endpoint that is no node, whose second endpoint TLC never compares
#[test]
fn edges_states_hold_give_tlcs_components() {
    for (next, inv, what, distinct, generated) in [
        (
            "\\E e \\in {{1}, {1, 2, 3}, {}, {2, 3}} : e \\notin es /\\ es' = es \\cup {e}",
            "ConnectedComponents([node |-> {1, 2, 3}, edge |-> es]) # {}",
            "self-loops and sets of no or three elements",
            16,
            33,
        ),
        (
            "\\E e \\in {{<<1>>, <<\"x\", \"y\">>}, {<<1, 2>>, <<3, 4>>}} : e \\notin es /\\ es' = es \\cup {e}",
            "Cardinality(ConnectedComponents([node |-> {<<1, 2>>, <<3, 4>>}, edge |-> es])) >= 1",
            "a first endpoint that is no node",
            4,
            5,
        ),
    ] {
        assert_verdict(
            what,
            &dynamic(next, inv),
            DYNAMIC_CFG,
            &[],
            Verdict::Ok(distinct, generated),
        );
    }
}

/// The module `M` checking `Inv == inv` on one state, whose text alone decides the order TLC
/// interns the names `z` and `a` in: a record's field names in the order they appear, and
/// the strings `"z"` and `"a"` alone with `a` first, as TLC's own run of each case shows
fn ordered(inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, UndirectedGraphs\nVARIABLE x\nInit == x = 0\nNext == UNCHANGED x\nInv == {inv}\n====\n"
    )
}

/// The module `M` whose edge set `es` stays `init`, checking `Inv == inv`
fn held(init: &str, inv: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Naturals, UndirectedGraphs\nVARIABLE es\nInit == es = {init}\nNext == UNCHANGED es\nInv == {inv}\n====\n"
    )
}

/// TLC compares an endpoint's fields with a node's in the order it interned their names, here
/// `z` first, so it reaches the string against the integer before the integers that differ,
/// and stops (exit 75), whether the endpoint is a record, a function on the same strings, or
/// lies within a set or a tuple, and whether the edges are constant or a state holds them
#[test]
fn endpoint_fields_tlc_compares_first_stop_it() {
    for inv in [
        "ConnectedComponents([node |-> {[z |-> 1, a |-> 1]}, edge |-> {{[z |-> \"x\", a |-> 2]}}]) = {{[z |-> 1, a |-> 1]}}",
        "ConnectedComponents([node |-> {[z |-> 1, a |-> 1]}, edge |-> {{[k \\in {\"z\", \"a\"} |-> IF k = \"z\" THEN \"x\" ELSE 2]}}]) = {{[z |-> 1, a |-> 1]}}",
        "ConnectedComponents([node |-> {{[z |-> 1, a |-> 1]}}, edge |-> {{{[z |-> \"x\", a |-> 2]}}}]) = {{{[z |-> 1, a |-> 1]}}}",
        "ConnectedComponents([node |-> {<<[z |-> 1, a |-> 1]>>}, edge |-> {{<<[z |-> \"x\", a |-> 2]>>}}]) = {{<<[z |-> 1, a |-> 1]>>}}",
    ] {
        assert_verdict(inv, &ordered(inv), DYNAMIC_CFG, &[], Verdict::Error(75));
    }
    for (init, inv) in [
        (
            "{{[z |-> \"x\", a |-> 2]}}",
            "ConnectedComponents([node |-> {[z |-> 1, a |-> 1]}, edge |-> es]) = {{[z |-> 1, a |-> 1]}}",
        ),
        (
            "{{{<<[z |-> \"x\", a |-> 2]>>}}}",
            "ConnectedComponents([node |-> {{<<[z |-> 1, a |-> 1]>>}}, edge |-> es]) = {{{<<[z |-> 1, a |-> 1]>>}}}",
        ),
    ] {
        assert_verdict(inv, &held(init, inv), DYNAMIC_CFG, &[], Verdict::Error(75));
    }
}

/// Where TLC interned `a` first, it finds the integers differ and never compares `z`, so the
/// endpoint is no node and adds no edge (exit 0, 1 distinct, 2 generated)
#[test]
fn endpoint_fields_tlc_compares_later_never_stop_it() {
    for inv in [
        "ConnectedComponents([node |-> {[a |-> 1, z |-> 1]}, edge |-> {{[a |-> 2, z |-> \"x\"]}}]) = {{[a |-> 1, z |-> 1]}}",
        // with no record literal naming them, TLC interns `a` first
        "ConnectedComponents([node |-> {[k \\in {\"z\", \"a\"} |-> 1]}, edge |-> {{[k \\in {\"z\", \"a\"} |-> IF k = \"z\" THEN \"x\" ELSE 2]}}]) = {{[k \\in {\"z\", \"a\"} |-> 1]}}",
    ] {
        assert_verdict(inv, &ordered(inv), DYNAMIC_CFG, &[], Verdict::Ok(1, 2));
    }
}
