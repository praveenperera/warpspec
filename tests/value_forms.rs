//! Checks where TLC may have built a value already or still hold what it was written as: a set by
//! its parts or by its members, a function by its bound or by its graph. A compiled check
//! answers where both give TLC's answer, or where the spec tells which of the two TLC holds.
//! Each expected answer is TLC's, from the pinned jar

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run};
use serde_json::Value;

/// The exit code, then distinct states, generated states and depth
type Answer = (i32, (u64, u64, u64));

/// Checks `spec` with `cfg` on forced `jit` in each storage, on `interp` and on the cold default,
/// which have to agree on the property violated and its trace too
fn every_engine(spec: &str, cfg: &str, (exit, totals): Answer) {
    let spill = tempfile::tempdir().unwrap();
    let spill = spill.path().to_str().unwrap();
    let engines: [(&str, &[&str]); 5] = [
        ("jit", &[]),
        ("jit", &["--compact", "4096"]),
        ("jit", &["--spill", spill]),
        ("interp", &[]),
        (AUTO_COLD, &[]),
    ];
    let mut shown: Option<(Value, Value)> = None;
    for (backend, storage) in engines {
        // `--compact` refuses a VIEW, since it may check states TLC never reaches
        if storage.contains(&"--compact") && std::fs::read_to_string(cfg).unwrap().contains("VIEW")
        {
            continue;
        }
        let args = [
            "check",
            spec,
            cfg,
            "--cpu",
            "--json",
            "--cpu-backend",
            backend,
        ];
        let out = run(&[&args[..], storage].concat());
        let v = json(&out);
        let at = format!("{spec} {cfg} on {backend} {storage:?}: {v}");
        assert_eq!(out.status.code(), Some(exit), "{at}");
        assert_eq!(counts(&v), totals, "{at}");
        if backend == "jit" {
            assert_eq!(v["cpu_backend"], "jit", "{at}");
        }
        let found = (v["violation"]["property"].clone(), v["trace"].clone());
        let first = shown.get_or_insert_with(|| found.clone());
        assert_eq!(&found, first, "{at}");
    }
}

/// A model whose `n` alternates between 1 and 2 and whose `r` keeps what `test` last gave
struct Model {
    name: &'static str,
    defs: &'static str,
    init: &'static str,
    next: &'static str,
    test: &'static str,
    inv: &'static str,
    cfg: &'static str,
    want: Answer,
}

fn models(models: &[Model]) {
    for m in models {
        let dir = tempfile::tempdir().unwrap();
        let spec = dir.path().join(format!("{}.tla", m.name));
        let cfg = dir.path().join(format!("{}.cfg", m.name));
        let text = format!(
            "---- MODULE {} ----\n\
             EXTENDS Naturals, Sequences, FiniteSets, TLC\n\
             CONSTANTS a, b\n\
             VARIABLES s, n, r\n\
             {}\n\
             Init == n \\in 1..2 /\\ r = FALSE /\\ {}\n\
             Next == n' = 3 - n /\\ {} /\\ r' = ({})\n\
             Inv == {}\n\
             ====\n",
            m.name, m.defs, m.init, m.next, m.test, m.inv
        );
        std::fs::write(&spec, text).unwrap();
        let config = format!(
            "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\nCONSTANTS a = a b = b\n{}",
            m.cfg
        );
        std::fs::write(&cfg, config).unwrap();
        every_engine(spec.to_str().unwrap(), cfg.to_str().unwrap(), m.want);
    }
}

/// A variable passed to an operator takes only the values the operator gives that parameter
#[test]
fn a_variable_passed_to_an_operator_is_assigned_only_what_its_parameter_is() {
    models(&[
        Model {
            name: "Ordered",
            defs: r"RECURSIVE Sorted(_)
Sorted(S) == IF S = {} THEN <<>> ELSE
    LET e == CHOOSE e \in S : TRUE IN Append(Sorted(S \ {e}), e)",
            init: "s = {}",
            next: r"s' = s \cup {n}",
            test: "Len(Sorted(s')) = 1",
            inv: "Len(Sorted(s)) < 2",
            cfg: "",
            want: (12, (5, 5, 3)),
        },
        Model {
            name: "Assigned",
            defs: r"Set(v, w) == v = w
Via(v, w) == Set(v, w)
Later(v, w) == v' = w",
            init: "s = {1}",
            next: "Set(s', 1..n)",
            test: "n = 1",
            inv: "Cardinality(s) < 2",
            cfg: "",
            want: (12, (4, 4, 2)),
        },
        Model {
            name: "Primed",
            defs: r"Set(v, w) == v = w
Via(v, w) == Set(v, w)
Later(v, w) == v' = w",
            init: "Set(s, {1})",
            next: "Later(s, 1..n)",
            test: "n = 1",
            inv: "Cardinality(s) < 2",
            cfg: "",
            want: (12, (4, 4, 2)),
        },
    ]);
}

/// TLC lists a filter to fingerprint the state that holds it, so a later state tests its members
/// and never the product it filters, whose parts `"a"` cannot be compared with
#[test]
fn a_filter_in_a_state_is_tested_by_its_members_once_fingerprinted() {
    models(&[
        Model {
            name: "Stored",
            defs: "",
            init: r"s = {p \in (1..2) \X (1..2) : p[1] = n + 4}",
            next: r"s' = {p \in (1..2) \X (1..2) : p[1] = n + 4}",
            test: r#"<<1, "a">> \in s"#,
            inv: "n > 0",
            cfg: "",
            want: (0, (2, 4, 1)),
        },
        Model {
            name: "Kept",
            defs: "",
            init: r"s = {p \in (1..2) \X (1..2) : p[1] = 5}",
            next: "s' = s",
            test: r#"<<1, "a">> \in s"#,
            inv: "n > 0",
            cfg: "",
            want: (0, (2, 4, 1)),
        },
        Model {
            name: "Held",
            defs: "",
            init: r"s = [k |-> <<{p \in (1..2) \X (1..2) : p[1] = n + 4}>>]",
            next: r"s' = [k |-> <<{p \in (1..2) \X (1..2) : p[1] = n + 4}>>]",
            test: r#"<<1, "a">> \in s.k[1]"#,
            inv: "n > 0",
            cfg: "",
            want: (0, (2, 4, 1)),
        },
        Model {
            name: "Partly",
            defs: "",
            init: r"s = {p \in (1..2) \X (1..2) : p[1] = n}",
            next: r"s' = {p \in (1..2) \X (1..2) : p[1] = n}",
            test: r"<<n, 1>> \in s",
            inv: "n > 0",
            cfg: "",
            want: (0, (6, 8, 3)),
        },
    ]);
}
