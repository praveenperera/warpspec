//! CommunityModules CBOR decoding across CPU engines and storage modes
use crate::evaluation_order::leaves_initial_open;
use crate::gen_error_class::{
    Answer, Decline, EVERY_BACKEND, assert_verdict_declined, forced_run, transcript,
};
use crate::support::{
    Verdict, assert_default_verdict, assert_run, assert_verdict, check_all_modes, check_modes,
    write_spec,
};
use serde_json::Value;

/// TLC rejects the first incomparable pair while checking the initial invariant, and names no
/// state for an error its CBOR decoder raises. The compiled search has no proven operand order
/// for the Java decoder, so asked for by name it declines, and the interpreter finds the error
#[test]
fn incomparable_elements_at_the_timsort_boundary() {
    let tla = "---- MODULE M ----
EXTENDS Naturals, CBOR
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == FromCBOR(<<217,1,2,152,32,0,1,245,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,32,33,34,35,36,37,38,39>>) = {}
====
";
    assert_verdict_declined(
        "FromCBOR on a mixed set",
        tla,
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        &[],
        Decline::JavaMethod("CBOR!FromCBOR"),
        Verdict::Error(75),
        &Answer::new(75, (1, 1, 1)).raised_initially(),
    );

    // the decoder fills a complete array even past TLC's ValueVec growth limit
    let dir = tempfile::tempdir().unwrap();
    write_spec(
        dir.path(),
        "M",
        r"---- MODULE M ----
EXTENDS Naturals, CBOR, FiniteSets
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == Cardinality(FromCBOR(<<217,1,2,139,0,1,2,3,4,5,6,7,8,9,10>>)) = x + 11
====
",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    for backend in EVERY_BACKEND {
        let Some((code, text)) = transcript(dir.path(), backend, &["-maxSetSize", "10", "M"])
        else {
            continue;
        };
        assert_eq!(code, Some(0), "{backend}: {text}");
        assert!(
            text.contains("2 states generated, 1 distinct states found"),
            "{backend}: {text}"
        );
    }
}

/// The decoder accepts the tuple before the longer record. Comparing the record
/// against the tuple again would turn an invariant violation into an evaluation error
#[test]
fn nested_functions_keep_the_normalized_domain() {
    let module = |comparison: &str| {
        format!(
            r"---- MODULE M ----
EXTENDS Naturals, CBOR, Sequences, TLC
VARIABLE x
Init == x \in {{0, 1}}
Next == UNCHANGED x
Bad == [a |-> 1, b |-> 2] :> 0 @@ <<1>> :> 0
F(i) == <<217,128,232,130,130,162,97,97,1,97,98,2,0,130,129,1,i>>
R(i) == <<217,128,232,130,130,129,1,i,130,162,97,97,1,97,98,2,0>>
Inv == x # 0 \/ {comparison}
====
"
        )
    };
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    // the lower midpoint of the 32-key domain is a record, which cannot compare itself with a
    // tuple; below 32 keys TLC searches from the start and meets the tuple first
    for tuples in [7, 8] {
        let mut bytes = vec![217, 128, 232, 152, 24 + tuples];
        let start = if tuples == 8 { 8 } else { 0 };
        for j in (start..24).chain(0..start) {
            bytes.extend([130, 162, 97, 97, j, 97, 98, 0, 0]);
        }
        for j in 1..=tuples {
            bytes.extend([130, 129, j, j]);
        }
        let data = bytes
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(",");
        for key in ["<<1>>", "IF x = 0 THEN <<1>> ELSE <<2>>", "<<x+1>>"] {
            let tla = module(&format!("FromCBOR(<<{data}>>)[{key}] = 1"));
            let expected = if tuples == 8 {
                Verdict::Error(75)
            } else {
                Verdict::Ok(2, 4)
            };
            assert_interpreted(
                &format!("{} keys, lookup {key}", tuples + 24),
                &tla,
                cfg,
                expected,
            );
        }
    }
    for (case, comparison, verdict) in [
        // TLC's linear search asks the record first, which cannot compare itself with a tuple
        ("first key raises", "Bad[<<1>>] = 1", Verdict::Error(75)),
        (
            "selected insertion order",
            "(IF x=0 THEN Bad ELSE FromCBOR(F(0)))[<<1>>] = 1",
            Verdict::Error(75),
        ),
        (
            "selected normalized order",
            "(IF x=0 THEN FromCBOR(F(0)) ELSE Bad)[<<1>>] = 1",
            Verdict::Violated(12, "Inv"),
        ),
        (
            "nested functions",
            r"FromCBOR(<<217,1,2,130>> \o F(0) \o F(1)) = {}",
            Verdict::Violated(12, "Inv"),
        ),
        (
            "unequal domains",
            r"FromCBOR(F(0)) = [i \in {1} |-> x]",
            Verdict::Violated(12, "Inv"),
        ),
        (
            "runtime domain",
            r"FromCBOR(F(0)) = [i \in {j \in {1, 2} : j <= x} |-> 0]",
            Verdict::Violated(12, "Inv"),
        ),
        (
            "self comparison",
            "FromCBOR(F(0)) # FromCBOR(F(0))",
            Verdict::Violated(12, "Inv"),
        ),
        (
            "lookup",
            "FromCBOR(F(0))[<<1>>] = 1",
            Verdict::Violated(12, "Inv"),
        ),
        (
            "updated domain",
            r"[FromCBOR(F(0)) EXCEPT ![<<1>>] = x] = [i \in {1} |-> 0]",
            Verdict::Violated(12, "Inv"),
        ),
        (
            "override",
            r"(FromCBOR(F(0)) @@ (<<1>> :> 1)) = [i \in {1} |-> 0]",
            Verdict::Violated(12, "Inv"),
        ),
        (
            "override after update",
            "([FromCBOR(F(0)) EXCEPT ![<<1>>] = x] @@ <<>>) = <<>>",
            Verdict::Violated(12, "Inv"),
        ),
        (
            "empty override",
            r"(FromCBOR(F(0)) @@ <<>>) = [i \in {1} |-> 0]",
            Verdict::Violated(12, "Inv"),
        ),
        (
            "enumerated keys",
            r"[k \in {[a |-> 1, b |-> 2], <<1>>} |-> 0] = [i \in {1} |-> 0]",
            Verdict::Violated(12, "Inv"),
        ),
        // these overrides put the record first, so their normalization must fail
        (
            "unsorted override",
            "(Bad @@ <<>>) # <<>>",
            Verdict::Error(75),
        ),
        (
            "unsorted update",
            "[Bad EXCEPT ![<<1>>] = 1] # <<>>",
            Verdict::Error(75),
        ),
        (
            "unsorted runtime domain",
            r"(Bad @@ <<>>) = [i \in {j \in {1,2} : j <= x} |-> 0]",
            Verdict::Error(75),
        ),
        (
            "selected domain",
            r"(IF x = 0 THEN Bad @@ <<>> ELSE [i \in {1} |-> 0]) = [i \in {j \in {1,2} : j <= x} |-> 0]",
            Verdict::Error(75),
        ),
        // the opposite byte order makes the decoder itself compare the record with the tuple
        (
            "reversed keys",
            r"FromCBOR(<<217,1,2,130>> \o R(0) \o R(1)) = {}",
            Verdict::Error(75),
        ),
    ] {
        assert_interpreted(case, &module(comparison), cfg, verdict);
    }
    // the record compares itself with the tuple as TLC sorts the domain, which every engine knows
    assert_verdict(
        "reversed enumeration",
        &module(r"[k \in {<<1>>, [a |-> 1, b |-> 2]} |-> 0] = [i \in {1} |-> 0]"),
        cfg,
        &[],
        Verdict::Error(75),
    );
    for (arg, status, prints) in [
        ("Bad @@ <<>>", 75, serde_json::json!([])),
        (
            "[FromCBOR(F(0)) EXCEPT ![<<1>>] = x]",
            12,
            serde_json::json!(["(<<1>> :> 0 @@ [a |-> 1, b |-> 2] :> 0)"]),
        ),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let tla = module(&format!(r"(PrintT({arg}) /\ FALSE)"));
        check_all_modes(dir.path(), "M", &tla, cfg, |at, code, v| {
            if forced_run(at) && !leaves_initial_open(v) {
                assert_no_answer(&format!("{arg} {at}"), code, v);
                return;
            }
            assert_eq!(code, Some(status), "{arg} {at}: {v}");
            assert_eq!(v["prints"], prints, "{arg} {at}: {v}");
        });
    }
}

/// Asserts checking module `M` gives `want` on the default cold check, and that a compiled
/// search, which knows neither how the decoder orders its keys nor which key TLC's lookup asks
/// first, stops with no part of an answer, or gives `want` too where an initial state fails
fn assert_interpreted(what: &str, tla: &str, cfg: &str, want: Verdict) {
    assert_default_verdict(what, tla, cfg, &[], want);
    for backend in crate::harness::active_backends(&["jit", "rustc"]) {
        for (at, (code, v)) in check_modes(tla, cfg, &[], backend) {
            let at = format!("{what} on {at}");
            match want {
                Verdict::Error(_) | Verdict::Violated(..) if leaves_initial_open(&v) => {
                    assert_run(&at, code, &v, want);
                }
                _ => assert_no_answer(&at, code, &v),
            }
        }
    }
}

fn assert_no_answer(at: &str, code: Option<i32>, v: &Value) {
    assert_eq!(code, Some(1), "{at}: {v}");
    assert_eq!(v["result"], "stopped", "{at}: {v}");
    assert!(
        matches!(
            v["error"]["reason"].as_str(),
            Some("unsupported" | "unsettled")
        ),
        "{at}: {v}"
    );
    for part in ["stats", "violation", "trace", "lasso_trace"] {
        assert!(v[part].is_null(), "{at}: {part}: {v}");
    }
    assert_eq!(v["prints"], serde_json::json!([]), "{at}: {v}");
}
