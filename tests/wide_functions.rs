//! Functions over more keys than one word has bits. Each spec was run through TLC at each size
//! here, and its exit code, states and depth do not depend on the size

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;

use harness::{AUTO_COLD, counts, json, run};
use serde_json::Value;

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
fn answers(spec: &str, backend: &str, flags: &[&str], (code, totals): (i64, (u64, u64, u64))) {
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
    let cases: &[(&str, &str, String, &str, (i64, (u64, u64, u64)))] = &[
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
