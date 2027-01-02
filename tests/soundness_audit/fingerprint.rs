//! A state TLC cannot fingerprint: a set whose members TLC's order cannot compare, such as
//! `{1, TRUE}`, stops TLC with an error where a successor the search keeps holds it, and
//! stops it computing the initial states where an initial state does

use crate::gen_error_class::{Answer, assert_every_answer};
use crate::support::{Verdict, assert_verdict, assert_verdict_past};

/// The module `M` with `vars`, `init` and `next`
fn spec(vars: &str, init: &str, next: &str) -> String {
    format!(
        "---- MODULE M ----\nEXTENDS Integers, TLC, Sequences\nVARIABLE {vars}\nInit == {init}\nNext == {next}\n====\n"
    )
}

const CFG: &str = "INIT Init\nNEXT Next\n";

/// TLC: a successor holding `{1, TRUE}` fails to fingerprint (exit 75), whether the set is
/// written out or chosen as the state reads.
#[test]
fn a_successor_holding_an_unordered_set_is_an_error() {
    assert_every_answer(
        "literal",
        &spec("x", "x = {}", "x' = {1, TRUE}"),
        CFG,
        &Answer::new(75, (1, 2, 1)).trace(&["x = {}"]),
    );
    assert_every_answer(
        "chosen",
        &spec(
            "x, s",
            "x = 0 /\\ s = {}",
            "x' = 1 /\\ s' = IF x = 0 THEN {1, TRUE} ELSE {}",
        ),
        CFG,
        &Answer::new(75, (1, 2, 1)).trace(&["s = {}, x = 0"]),
    );
}

/// TLC: an initial state holding `{1, TRUE}` throws while it computes the initial states
/// (exit 255): tier 0 reproduces TLC's exit 255, and the compiled checks refuse rather than
/// answer
#[test]
fn an_initial_state_holding_an_unordered_set_is_refused() {
    for next in ["x' = x", "UNCHANGED x"] {
        assert_verdict_past(
            next,
            &spec("x", "x = {1, TRUE}", next),
            CFG,
            &[],
            Verdict::Refused,
            Verdict::Error(255),
        );
    }
}

enum ViewResult {
    Empty,
    FingerprintError,
    Constant,
}

crate::support::case_tests! {
    /// TLC evaluates constant-level `VIEW` definitions with `deepNormalize()` at startup and rejects
    /// them as constants (exit 151) only when `deepNormalize()` succeeds. Lazy set constructors with
    /// an empty factor and an unnormalizable sibling (e.g. `{FALSE, 1} \X {}`) fail `deepNormalize()`
    /// so TLC keeps the view as an expression, then enumerate cleanly to `{}` during fingerprinting
    /// (exit 0), whereas unnormalizable views whose runtime fingerprinting also fails stop with exit
    /// 75. Checked against TLC 2.19
    constant_view_deep_normalize_and_fingerprint_match_tlc, check_view;
    empty_right_factor => (r"{FALSE, 1} \X {}", ViewResult::Empty),
    empty_left_factor => (r"{} \X {FALSE, 1}", ViewResult::Empty),
    empty_range => (r"[{FALSE, 1} -> {}]", ViewResult::Empty),
    empty_domain => (r"[{} -> {FALSE, 1}]", ViewResult::Empty),
    empty_record_field => (r"[a: {}, b: {FALSE, 1}]", ViewResult::Empty),
    nested_product => (r"{{FALSE, 1} \X {}}", ViewResult::Empty),
    power_set_of_product => (r"SUBSET ({FALSE, 1} \X {})", ViewResult::Empty),
    union_with_product => (r"({FALSE, 1} \X {}) \cup {}", ViewResult::Empty),
    mixed_set => (r"{FALSE, 1}", ViewResult::FingerprintError),
    mixed_tuples => (r"{<<1>>, <<TRUE>>}", ViewResult::FingerprintError),
    power_set => (r"SUBSET {FALSE, 1}", ViewResult::FingerprintError),
    filter => (r"{y \in {FALSE, 1} : FALSE}", ViewResult::FingerprintError),
    empty_set => (r"{}", ViewResult::Constant),
    product => (r"{1} \X {}", ViewResult::Constant),
    natural_numbers => (r"Nat \X {}", ViewResult::Constant),
    sequences => (r"Seq({})", ViewResult::Constant),
    intersection => (r"{FALSE, 1} \cap {}", ViewResult::Constant),
}

fn check_view((expr, want): (&str, ViewResult)) {
    use crate::harness::{AUTO_COLD, json, run};
    use crate::support::{arg, write_spec};

    let view_spec = |expr: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = x\nV == {expr}\n====\n"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\nVIEW V\n";
    let run_view = |tla: &str, backend: &str, extra: &[&str]| {
        let dir = tempfile::tempdir().expect("temp dir");
        let (spec, conf) = write_spec(dir.path(), "M", tla, cfg);
        let mut args = vec![
            "check",
            arg(&spec),
            arg(&conf),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ];
        args.extend_from_slice(extra);
        let out = run(&args);
        (out.status.code(), json(&out))
    };
    let tla = view_spec(expr);
    let answers = crate::harness::active_backends(&["jit", "rustc", AUTO_COLD, "interp"])
        .into_iter()
        .flat_map(|b| [(b, &[][..]), (b, &["--no-trace"][..])]);
    match want {
        ViewResult::Empty => {
            for (backend, extra) in answers {
                let (code, v) = run_view(&tla, backend, extra);
                let at = format!("{expr} on {backend} {extra:?}");
                Answer::new(0, (1, 2, 1)).assert(&at, code, &v);
                assert_eq!(v["result"], "ok", "{at}: {v}");
            }
        }
        ViewResult::FingerprintError => {
            for (backend, extra) in answers {
                let (code, v) = run_view(&tla, backend, extra);
                let at = format!("{expr} on {backend} {extra:?}");
                let mut answer = Answer::new(75, (0, 1, 1));
                if extra.is_empty() {
                    answer = answer.trace(&["x = 0"]);
                }
                answer.assert_on(backend, &at, code, &v);
                assert_eq!(v["error"]["kind"], "init_evaluation", "{at}: {v}");
                assert!(v["violation"].is_null(), "{at}: {v}");
            }
        }
        ViewResult::Constant => {
            assert_verdict(expr, &tla, cfg, &[], Verdict::Error(151));
        }
    }
}

/// `A` and `B` share TLC's 64-bit fingerprint under `-fp 0`, which the dump names nodes by
const COLLIDING: &str = r#"---- MODULE Collide ----
EXTENDS Naturals
VARIABLE x
A == <<100000, 100000, 100000, 100000>>
B == <<12687265, 11152018, 72803, 100000>>
S == <<0, 0, 0, 0>>
E == <<1, 1, 1, 1>>
Init == x = S
Left == x = S /\ x' = A
Right == x = S /\ x' = B
Join == (x = A \/ x = B) /\ x' = E
Back == x = E /\ x' \in {A, B}
Next == Left \/ Right \/ Join \/ Back
Init2 == x \in {A, B}
Alias == [first |-> x[1]]
====
"#;

/// The body of a DOT graph with its nodes numbered in the order it writes them, since TLC
/// and warpspec fingerprint a state differently, and its rank groups last, as TLC writes them
fn numbered(text: &str) -> String {
    let (_, body) = text.split_once("color=\"white\";\n").expect(text);
    let body = body.trim_end().strip_suffix("\n}\n}").expect(text);
    let mut nodes: Vec<&str> = Vec::new();
    for line in body.lines() {
        if let Some((id, _)) = line.split_once(" [label=\"")
            && !id.contains(" -> ")
            && !nodes.contains(&id)
        {
            nodes.push(id);
        }
    }
    let node = |id: &str| format!("#{}", nodes.iter().position(|n| *n == id).expect(text));
    let (ranks, lines): (Vec<String>, Vec<String>) = body
        .lines()
        .map(|line| {
            if let Some(group) = line.strip_prefix("{rank = same; ") {
                let group = group.strip_suffix(";}").expect(text);
                let group: Vec<String> = group.split(';').map(node).collect();
                return format!("{{rank = same; {};}}", group.join(";"));
            }
            let (head, rest) = line.split_once(" [label=\"").expect(text);
            let head: Vec<String> = head.split(" -> ").map(node).collect();
            format!("{} [label=\"{rest}", head.join(" -> "))
        })
        .partition(|line| line.starts_with('{'));
    [lines, ranks].concat().join("\n")
}

/// The graph `--fp128 --dump-dot` writes of [`COLLIDING`] is TLC's on every backend
fn assert_wide_graph(cfg: &str, counts: (u64, u64, u64), tlc: &str) {
    use crate::support::{BACKENDS, arg, check, write_spec};
    let dir = tempfile::tempdir().expect("a directory");
    let (tla, cfg) = write_spec(dir.path(), "Collide", COLLIDING, cfg);
    let dot = dir.path().join("graph.dot");
    let extra = ["--fp128", "--dump-dot", arg(&dot)].map(String::from);
    let nodes = tlc
        .lines()
        .filter(|l| l.starts_with('#') && !l.contains(" -> "))
        .count();
    let edges = tlc.lines().filter(|l| l.contains(" -> ")).count();
    for backend in BACKENDS.iter().copied().chain(["interp"]) {
        let (code, v) = check(&tla, &cfg, backend, &extra);
        assert_eq!(code, Some(0), "{backend}: {v}");
        assert_eq!(v["result"], "ok", "{backend}: {v}");
        assert_eq!(crate::harness::counts(&v), counts, "{backend}: {v}");
        assert_eq!(v["dump_dot"]["nodes"], nodes, "{backend}: {v}");
        assert_eq!(v["dump_dot"]["edges"], edges, "{backend}: {v}");
        let text = std::fs::read_to_string(&dot).expect("the graph");
        assert_eq!(numbered(&text), tlc, "{backend}: {text}");
    }
}

/// TLC with `-fp 1`, whose fingerprints keep `A` and `B` apart
#[test]
fn a_wide_dump_names_each_state_it_keeps_apart() {
    assert_wide_graph(
        "INIT Init\nNEXT Next\n",
        (4, 7, 3),
        r#"#0 [label="x = <<0, 0, 0, 0>>",style = filled]
#0 -> #1 [label="Left",color="black",fontcolor="black"];
#1 [label="x = <<100000, 100000, 100000, 100000>>",tooltip="x = <<100000, 100000, 100000, 100000>>"];
#0 -> #2 [label="Right",color="black",fontcolor="black"];
#2 [label="x = <<12687265, 11152018, 72803, 100000>>",tooltip="x = <<12687265, 11152018, 72803, 100000>>"];
#1 -> #3 [label="Join",color="black",fontcolor="black"];
#3 [label="x = <<1, 1, 1, 1>>",tooltip="x = <<1, 1, 1, 1>>"];
#2 -> #3 [label="Join",color="black",fontcolor="black"];
#3 -> #1 [label="Back",color="black",fontcolor="black"];
#3 -> #2 [label="Back",color="black",fontcolor="black"];
{rank = same; #0;}
{rank = same; #1;#2;}
{rank = same; #3;}"#,
    );
}

/// TLC with `-fp 1`, whose fingerprints keep `A` and `B` apart
#[test]
fn a_wide_dump_names_each_initial_state_it_keeps_apart() {
    assert_wide_graph(
        "INIT Init2\nNEXT Next\n",
        (3, 6, 2),
        r#"#0 [label="x = <<100000, 100000, 100000, 100000>>",style = filled]
#1 [label="x = <<12687265, 11152018, 72803, 100000>>",style = filled]
#0 -> #2 [label="Join",color="black",fontcolor="black"];
#2 [label="x = <<1, 1, 1, 1>>",tooltip="x = <<1, 1, 1, 1>>"];
#1 -> #2 [label="Join",color="black",fontcolor="black"];
#2 -> #0 [label="Back",color="black",fontcolor="black"];
#2 -> #1 [label="Back",color="black",fontcolor="black"];
{rank = same; #0;#1;}
{rank = same; #2;}"#,
    );
}

/// TLC with `-fp 1`, whose fingerprints keep `A` and `B` apart
#[test]
fn a_wide_dump_under_an_alias_names_each_state_it_keeps_apart() {
    assert_wide_graph(
        "INIT Init\nNEXT Next\nALIAS Alias\n",
        (4, 7, 3),
        r#"#0 [label="first = 0",style = filled]
#0 -> #1 [label="Left",color="black",fontcolor="black"];
#1 [label="first = 100000",tooltip="x = <<100000, 100000, 100000, 100000>>"];
#0 -> #2 [label="Right",color="black",fontcolor="black"];
#2 [label="first = 12687265",tooltip="x = <<12687265, 11152018, 72803, 100000>>"];
#1 -> #3 [label="Join",color="black",fontcolor="black"];
#3 [label="first = 1",tooltip="x = <<1, 1, 1, 1>>"];
#2 -> #3 [label="Join",color="black",fontcolor="black"];
#3 -> #1 [label="Back",color="black",fontcolor="black"];
#3 -> #2 [label="Back",color="black",fontcolor="black"];
{rank = same; #0;}
{rank = same; #1;#2;}
{rank = same; #3;}"#,
    );
}
