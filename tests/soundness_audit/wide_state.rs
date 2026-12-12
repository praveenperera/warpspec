//! A state wider than the model ABI's old 512-word cap runs on the JIT with TLC's counts, and
//! a padded width past the model's own never changes a verdict

use crate::support::check_all_modes;

/// 1200 integers of 30 bits each pack into 563 words, which the drivers run at width 768
const WIDE: &str = r"
---- MODULE Wide ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
TypeOK == x \in [1..N -> 0..1000000000]
Init == x = [i \in 1..N |-> 0]
Next == \E i \in {1, 2, N} : /\ x[i] < 2
                             /\ x' = [x EXCEPT ![i] = x[i] + 1]
Inv == x[1] + x[2] + x[N] <= 6
Low == x[1] + x[2] + x[N] < 5
====
";

/// TLC 2.19: 27 distinct states, 55 generated, depth 7
#[test]
fn a_state_past_512_words_checks_on_the_jit() {
    let dir = tempfile::tempdir().unwrap();
    let cfg =
        "CONSTANT N = 1200\nINIT Init\nNEXT Next\nINVARIANT TypeOK Inv\nCHECK_DEADLOCK FALSE\n";
    check_all_modes(dir.path(), "Wide", WIDE, cfg, |at, code, v| {
        assert_eq!(code, Some(0), "{at}: {v}");
        assert_eq!(v["result"], "ok", "{at}: {v}");
        if at.contains(" jit ") {
            assert_eq!(v["cpu_backend"], "jit", "{at}: {v}");
        }
        let s = &v["stats"];
        assert_eq!(
            (&s["distinct"], &s["generated"], &s["depth"]),
            (&27.into(), &55.into(), &7.into()),
            "{at}: {v}"
        );
    });
}

/// TLC 2.19 stops on `Low` at a state where the three watched entries sum to 5, after a
/// shortest trace of six steps from Init
#[test]
fn a_violation_past_512_words_traces_on_the_jit() {
    let dir = tempfile::tempdir().unwrap();
    let cfg =
        "CONSTANT N = 1200\nINIT Init\nNEXT Next\nINVARIANT TypeOK Low\nCHECK_DEADLOCK FALSE\n";
    check_all_modes(
        dir.path(),
        "WideLow",
        &WIDE.replace("MODULE Wide", "MODULE WideLow"),
        cfg,
        |at, code, v| {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Low", "{at}: {v}");
            if at.contains(" jit ") {
                assert_eq!(v["cpu_backend"], "jit", "{at}: {v}");
            }
            // the watched entries x[1], x[2] and x[N] of each state, as TLC prints them
            let watched: Vec<[String; 3]> = v["trace"]
                .as_array()
                .unwrap_or_else(|| panic!("{at}: no trace: {v}"))
                .iter()
                .map(|s| {
                    let x = s["tla"]["x"]
                        .as_str()
                        .unwrap_or_else(|| panic!("{at}: {s}"));
                    let xs: Vec<&str> = x
                        .trim_start_matches("<<")
                        .trim_end_matches(">>")
                        .split(", ")
                        .collect();
                    assert_eq!(xs.len(), 1200, "{at}: {x}");
                    [xs[0], xs[1], xs[1199]].map(String::from)
                })
                .collect();
            let want = [
                ["0", "0", "0"],
                ["1", "0", "0"],
                ["2", "0", "0"],
                ["2", "1", "0"],
                ["2", "2", "0"],
                ["2", "2", "1"],
            ];
            assert_eq!(watched, want.map(|s| s.map(String::from)), "{at}");
        },
    );
}
