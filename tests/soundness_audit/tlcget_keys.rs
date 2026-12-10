//! A `TLCGet` argument that is no string or nonnegative integer, whether a constant such as
//! `TRUE` or a value the state gives it such as `{x}`, is the error TLC's `TLCGetEval`
//! override throws before it reads anything the checker keeps: its core EvalException, which
//! a breadth-first search exits 75 on. The generator once took a constant one for a register
//! read and refused an invariant holding it beside a CONSTRAINT, and refused a runtime one
//! everywhere

use crate::support::{BACKENDS, check, modes, write_spec};

/// The module `name` whose definitions `defs` read `TLCGet(key)`, where `@K@` stands
fn spec(name: &str, defs: &str, key: &str) -> String {
    format!(
        "---- MODULE {name} ----\nEXTENDS Integers, TLC\nVARIABLE x\n{}\n====\n",
        defs.replace("@K@", key)
    )
}

/// TLC 2026.11.28's exit codes (`-workers 1`, breadth-first and `-dfid 3`) for each key at
/// each site that raises it on the state `x = 1`, on both CPU backends under exact,
/// `--compact` and `--spill`
#[test]
fn an_invalid_key_raises_tlcs_error_at_every_site() {
    let dir = tempfile::tempdir().expect("a temp dir");
    // (site, definitions, cfg, error kind, breadth-first exit, -dfid exit)
    let sites = [
        (
            "Kept",
            "Init == x = 0\nNext == x' = x + 1\nKeep == x < 3\nInv == x = 0 \\/ TLCGet(@K@) = 0",
            "CONSTRAINT Keep\nINVARIANT Inv",
            "evaluation",
            76,
            76,
        ),
        (
            "Pruned",
            "Init == x = 0\nNext == x' = x + 1\nKeep == x = 0\nInv == x = 0 \\/ TLCGet(@K@) = 0",
            "CONSTRAINT Keep\nINVARIANT Inv",
            "evaluation",
            75,
            76,
        ),
        (
            "Constraint",
            "Init == x = 0\nNext == x' = x + 1\nKeep == x = 0 \\/ TLCGet(@K@) = 0",
            "CONSTRAINT Keep",
            "next_evaluation",
            75,
            255,
        ),
        (
            "ActionConstraint",
            "Init == x = 0\nNext == x' = x + 1\nKeep == x < 3\nAct == x = 0 \\/ TLCGet(@K@) = 0",
            "CONSTRAINT Keep\nACTION_CONSTRAINT Act",
            "next_evaluation",
            75,
            255,
        ),
        (
            "Init",
            "Init == x \\in {0, 1} /\\ (x = 0 \\/ TLCGet(@K@) = 0)\nNext == UNCHANGED x",
            "",
            "init_evaluation",
            75,
            75,
        ),
    ];
    let keys = [
        ("Bool", "TRUE"),
        ("Tuple", "<<1>>"),
        ("Negative", "-1"),
        ("StateBool", "(x = 1)"),
        ("StateSet", "{x}"),
    ];
    for (site, defs, cfg, error, bfs, dfid) in sites {
        for (kind, key) in keys {
            let name = format!("Get{kind}{site}");
            let (tla, cfg) = write_spec(
                dir.path(),
                &name,
                &spec(&name, defs, key),
                &format!("INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n{cfg}\n"),
            );
            for backend in BACKENDS {
                for mode in modes(dir.path(), &name) {
                    let (code, v) = check(&tla, &cfg, backend, &mode);
                    assert_eq!(code, Some(bfs), "{name} {mode:?} {backend}: {v}");
                    assert_eq!(v["error"]["kind"], error, "{name} {mode:?} {backend}: {v}");
                }
                let (code, v) = check(&tla, &cfg, backend, &["--dfid".into(), "3".into()]);
                assert_eq!(code, Some(dfid), "{name} dfid {backend}: {v}");
            }
        }
    }
}
