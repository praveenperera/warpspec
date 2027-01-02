//! Functions over more keys than one word has bits. Each spec was run through TLC at each size
//! here, and its exit code, states and depth do not depend on the size

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;

use harness::{AUTO_COLD, counts, json, run};
use serde_json::Value;

/// An exit code with the distinct states, states generated and depth
type Answer = (i64, (u64, u64, u64));

/// The spec `name` with `body`, whose `LAST` is the last of `keys` keys from 0
fn write(dir: &Path, name: &str, keys: usize, constants: &str, body: &str, cfg: &str) -> String {
    let body = body.replace("LAST", &(keys - 1).to_string());
    let tla = format!(
        "---- MODULE {name} ----\nEXTENDS Naturals, Sequences, FiniteSets, TLC\n{constants}\
         VARIABLES x, n\n{body}====\n"
    );
    let spec = dir.join(format!("{name}.tla"));
    std::fs::write(&spec, tla).unwrap();
    std::fs::write(
        spec.with_extension("cfg"),
        format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n{cfg}"),
    )
    .unwrap();
    spec.to_str().unwrap().to_owned()
}

fn check(spec: &str, backend: &str, flags: &[&str]) -> Value {
    let args = ["check", spec, "--cpu", "--json", "--cpu-backend", backend];
    json(&run(&[&args[..], flags].concat()))
}

/// Requires TLC's exit code and its distinct states, states generated and depth of `spec`
fn answers(spec: &str, backend: &str, flags: &[&str], (code, totals): Answer) {
    let v = check(spec, backend, flags);
    assert_eq!(v["exit_code"], code, "{spec} {backend} {flags:?}: {v}");
    assert_eq!(counts(&v), totals, "{spec} {backend} {flags:?}");
    let trace = v["trace"].as_array().map_or(0, Vec::len);
    let want = if code == 0 { 0 } else { 5 };
    assert_eq!(trace, want, "{spec} {backend} {flags:?}: {v}");
}

const ZERO: &str = "Init == x = [i \\in 0..LAST |-> 0] /\\ n = 0\n";
const SYMMETRIC: &str = "CONSTANTS a, b, c\n";

/// Where a function of many keys can be: alone, with every key read, as a part of each other
/// kind of value, under SYMMETRY and VIEW, and with a domain that grows
#[test]
fn a_function_answers_at_any_number_of_keys() {
    let step = |by: &str, body: &str| format!("Next == n < {by} /\\ n' = n + 1 /\\ {body}\n");
    let cases: &[(&str, &str, String, &str, Answer)] = &[
        (
            "Alone",
            "",
            format!(
                "{ZERO}{}Inv == x[0] + x[LAST] + x[32] < 20 /\\ DOMAIN x = 0..LAST\n",
                step(
                    "4",
                    "\\E i \\in {0, 1, 32, LAST} : x' = [x EXCEPT ![i] = @ + n]"
                )
            ),
            "",
            (0, (80, 89, 5)),
        ),
        (
            "Fails",
            "",
            format!(
                "{ZERO}{}Inv == x[0] + x[LAST] < 6\n",
                step("4", "\\E i \\in {LAST, 0} : x' = [x EXCEPT ![i] = @ + n]")
            ),
            "",
            (12, (9, 10, 5)),
        ),
        (
            "InTuple",
            "",
            format!(
                "Init == x = <<[i \\in 0..LAST |-> 0], 0>> /\\ n = 0\n{}\
                 Inv == x[1][0] + x[1][LAST] = n\n",
                step(
                    "4",
                    "\\E i \\in {LAST, 0} : x' = <<[x[1] EXCEPT ![i] = @ + 1], x[1][LAST]>>"
                )
            ),
            "",
            (0, (21, 27, 5)),
        ),
        (
            "InRecord",
            "",
            format!(
                "Init == x = [a |-> [i \\in 0..LAST |-> 0], b |-> 0] /\\ n = 0\n{}\
                 Inv == x.a[0] + x.a[LAST] = n\n",
                step(
                    "4",
                    "\\E i \\in {0, LAST} : x' = [x EXCEPT !.a[i] = @ + 1, !.b = x.a[LAST]]"
                )
            ),
            "",
            (0, (21, 27, 5)),
        ),
        (
            "InFunction",
            "",
            format!(
                "Init == x = [j \\in 1..2 |-> [i \\in 0..LAST |-> 0]] /\\ n = 0\n{}\
                 Inv == x[1][0] + x[1][LAST] + x[2][0] + x[2][LAST] = n\n",
                step(
                    "3",
                    "\\E i \\in {LAST, 0}, j \\in 1..2 : x' = [x EXCEPT ![j][i] = @ + 1]"
                )
            ),
            "",
            (0, (35, 61, 4)),
        ),
        (
            "Permuted",
            SYMMETRIC,
            format!(
                "S == Permutations({{a, b, c}})\n\
                 Init == x = [i \\in 0..LAST |-> a] /\\ n = 0\n{}Inv == x[0] \\in {{a, b, c}}\n",
                step(
                    "3",
                    "\\E i \\in {0, LAST}, v \\in {a, b, c} : x' = [x EXCEPT ![i] = v]"
                )
            ),
            "CONSTANTS a = a b = b c = c\nSYMMETRY S\n",
            (0, (14, 55, 4)),
        ),
        (
            "Viewed",
            "",
            format!(
                "V == <<x, 0>>\n{ZERO}{}Inv == x[0] < 2\n",
                step(
                    "4",
                    "\\E i \\in {0, LAST} : x' = [x EXCEPT ![i] = (@ + 1) % 2]"
                )
            ),
            "VIEW V\n",
            (0, (4, 9, 3)),
        ),
        (
            "Grows",
            "",
            format!(
                "Init == x = [i \\in {{LAST}} |-> 0] /\\ n = 0\n{}\
                 Inv == Cardinality(DOMAIN x) < 4 /\\ \\A i \\in DOMAIN x : x[i] < 4\n",
                step("4", "\\E i \\in {0, 32, LAST} : x' = (i :> n) @@ x")
            ),
            "",
            (0, (61, 85, 5)),
        ),
    ];
    let dir = tempfile::tempdir().unwrap();
    for (name, constants, body, cfg, want) in cases {
        for keys in [64, 65, 128, 129, 1_000] {
            let module = format!("{name}{keys}");
            let spec = write(dir.path(), &module, keys, constants, body, cfg);
            answers(&spec, "jit", &[], *want);
            if keys == 129 {
                let spill = tempfile::tempdir().unwrap();
                let spill = spill.path().to_str().unwrap();
                answers(&spec, "interp", &[], *want);
                answers(&spec, AUTO_COLD, &[], *want);
                // a compact search cannot tell which state TLC keeps for a view
                if cfg.contains("VIEW") {
                    continue;
                }
                answers(&spec, "jit", &["--compact", "65536"], *want);
                answers(
                    &spec,
                    "auto",
                    &["--compact", "65536", "--spill", spill],
                    *want,
                );
            }
        }
    }
}

/// A domain is the same fixed set however a constant expression writes it
#[test]
fn a_fixed_domain_is_known_in_every_form() {
    let dir = tempfile::tempdir().unwrap();
    for (name, keys, at) in [
        (
            "Product",
            "(0..3) \\X (1..250)",
            ["<<0, 1>>", "<<3, 250>>", "<<2, 2>>"],
        ),
        (
            "Swapped",
            "(1..250) \\X (0..3)",
            ["<<1, 0>>", "<<250, 3>>", "<<2, 2>>"],
        ),
        (
            "Mapped",
            "{<<i % 4, i>> : i \\in 1..1000}",
            ["<<1, 1>>", "<<0, 1000>>", "<<2, 2>>"],
        ),
        (
            "Filtered",
            "{k \\in (0..3) \\X (1..1000) : k[2] % 4 = k[1]}",
            ["<<1, 1>>", "<<0, 1000>>", "<<2, 2>>"],
        ),
        (
            "Records",
            "[a : 0..3, b : 1..250]",
            [
                "[a |-> 0, b |-> 1]",
                "[a |-> 3, b |-> 250]",
                "[a |-> 2, b |-> 2]",
            ],
        ),
        (
            "MappedRecords",
            "{[a |-> i % 4, b |-> i] : i \\in 1..1000}",
            [
                "[a |-> 1, b |-> 1]",
                "[a |-> 0, b |-> 1000]",
                "[a |-> 2, b |-> 2]",
            ],
        ),
        ("Most", "0..4095", ["0", "4095", "64"]),
    ] {
        let body = format!(
            "K == {keys}\nInit == x = [k \\in K |-> 0] /\\ n = 0\n\
             Next == n < 4 /\\ n' = n + 1 /\\ \\E k \\in {{{}}} : x' = [x EXCEPT ![k] = @ + n]\n\
             Inv == x[{}] + x[{}] < 20\n",
            at.join(", "),
            at[0],
            at[1],
        );
        let spec = write(dir.path(), name, 1_000, "", &body, "");
        answers(&spec, "jit", &[], (0, (38, 43, 5)));
        answers(&spec, "interp", &[], (0, (38, 43, 5)));
    }
}

/// A function over few of many possible keys: the same answer as TLC wherever it is read,
/// changed, compared, converted to one over every key, or kept in a set
#[test]
fn a_function_over_few_of_many_keys_answers() {
    let cases: &[(&str, &str, Answer, usize)] = &[
        (
            "Read",
            "DOMAIN F(x, q) = {x, q} /\\ F(x, q)[x] = x + 1 /\\ F(x, q) = F(q, x) \
             /\\ (F(x, q) = F(x, x)) = (x = q) \
             /\\ Cardinality({F(x, q), F(q, x), F(x, x)}) = IF x = q THEN 1 ELSE 2",
            (0, (21, 38, 7)),
            0,
        ),
        (
            "Changed",
            "LET g == [F(x, q) EXCEPT ![x] = 0] IN g[x] = 0 /\\ (x # q => g[q] = q + 1) \
             /\\ [g EXCEPT ![x] = @ + x + 1] = F(x, q) /\\ DOMAIN g = {q, x}",
            (0, (21, 38, 7)),
            0,
        ),
        (
            "Converted",
            "LET g == IF x < q THEN F(x, q) ELSE [k \\in 1..LAST |-> k + 1] \
             IN g[x] = x + 1 /\\ Cardinality(DOMAIN g) = IF x < q THEN 2 ELSE LAST",
            (0, (21, 38, 7)),
            0,
        ),
        (
            "Merged",
            "LET g == F(x, q) @@ (3 :> 9) IN g[x] = x + 1 \
             /\\ g[3] = (IF 3 \\in {x, q} THEN 4 ELSE 9) /\\ DOMAIN g = {x, q, 3}",
            (0, (21, 38, 7)),
            0,
        ),
        (
            "Nested",
            "LET f == [k \\in {x, q} |-> F(k, 2)] IN f[x][2] = 3 /\\ f[q] = F(2, q) \
             /\\ <<f, 1>> = <<[k \\in {q, x} |-> F(2, k)], 1>>",
            (0, (21, 38, 7)),
            0,
        ),
        (
            "TupleKeys",
            "LET f == [k \\in {<<x, 1>>, <<q, 2>>} |-> k[1] + k[2]] IN f[<<x, 1>>] = x + 1 \
             /\\ f[<<q, 2>>] = q + 2 /\\ DOMAIN f = {<<q, 2>>, <<x, 1>>}",
            (0, (21, 38, 7)),
            0,
        ),
        ("Violated", "F(x, q)[x] < LAST", (12, (16, 24, 6)), 6),
        (
            "BadBody",
            "LET f == [k \\in {x, q} |-> IF k = LAST THEN <<1>>[2] ELSE k] IN f[x] = x",
            (75, (20, 29, 7)),
            7,
        ),
        ("BadKey", "F(x, q)[2] = 3", (75, (1, 1, 1)), 1),
    ];
    let dir = tempfile::tempdir().unwrap();
    for (name, inv, (code, totals), length) in cases {
        for last in [64, 65, 129, 1_000] {
            let module = format!("{name}{last}");
            let body = format!(
                "q == n\nF(a, b) == [k \\in {{a, b}} |-> k + 1]\n\
                 Init == x = 1 /\\ n \\in {{1, 2, LAST}}\n\
                 Next == /\\ x' = IF x = LAST THEN 1 \
                 ELSE IF x < 4 \\/ x > LAST - 3 THEN x + 1 ELSE LAST - 2\n        \
                 /\\ n' \\in {{n, 2}}\n\
                 TypeOK == x \\in 1..LAST /\\ n \\in 1..LAST\nInv == {inv}\n"
            );
            let cfg = "INVARIANT TypeOK\n";
            let spec = write(dir.path(), &module, last + 1, "", &body, cfg);
            let spill = tempfile::tempdir().unwrap();
            let spill = spill.path().to_str().unwrap();
            for (backend, flags) in [
                ("jit", &[][..]),
                ("interp", &[]),
                ("jit", &["--compact", "65536"]),
                ("auto", &["--compact", "65536", "--spill", spill]),
            ] {
                let v = check(&spec, backend, flags);
                assert_eq!(v["exit_code"], *code, "{module} {backend} {flags:?}: {v}");
                assert_eq!(counts(&v), *totals, "{module} {backend} {flags:?}");
                let trace = v["trace"].as_array().map_or(0, Vec::len);
                assert_eq!(trace, *length, "{module} {backend} {flags:?}: {v}");
            }
        }
    }
}

/// A function over as many records as a set of them has, with each value read from another
#[test]
fn a_function_over_a_set_of_records_answers() {
    let spec = "specs/regress/RuntimeFcn.tla";
    let v = check(spec, "jit", &[]);
    assert_eq!(v["exit_code"], 0, "{v}");
    assert_eq!(counts(&v), (5_566, 32_604, 13));

    let flags = ["specs/regress/RuntimeFcnTrace.cfg"];
    let v = check(spec, "jit", &flags);
    assert_eq!(v["exit_code"], 12, "{v}");
    assert_eq!(counts(&v), (24, 24, 3));
    assert_eq!(v["violation"]["property"], "Calm", "{v}");
    assert_eq!(v["trace"].as_array().map(Vec::len), Some(3), "{v}");
}
