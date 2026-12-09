//! The cfg's checks TLC makes once, at startup, before it computes any state: a constant
//! CONSTRAINT or ACTION_CONSTRAINT that is FALSE is refused (exit 151), as a constant invariant
//! or property is, even for a SPECIFICATION with no Next, where pruning every initial state
//! would otherwise leave nothing to report

use crate::harness::{counts, json, run};
use crate::support::{BACKENDS, arg, write_spec};

const SPEC: &str = r"---- MODULE Startup ----
EXTENDS Integers
VARIABLE x
Init == x \in {0, 1}
Next == UNCHANGED x
Spec == Init
Keep == FALSE
KeepState == x > 5
====
";

/// TLC refuses each constant FALSE constraint ("The constraint of Keep is equal to FALSE",
/// exit 151), and with a state constraint that prunes both initial states passes with 2
/// states generated and none distinct
#[test]
fn a_constant_false_constraint_is_refused_at_startup() {
    let dir = tempfile::tempdir().expect("temp dir");
    let cases = [
        (
            "SPECIFICATION Spec\nCONSTRAINT Keep\n",
            Some("The constraint of Keep is equal to FALSE"),
        ),
        (
            "INIT Init\nNEXT Next\nCONSTRAINT Keep\n",
            Some("The constraint of Keep is equal to FALSE"),
        ),
        (
            "INIT Init\nNEXT Next\nACTION_CONSTRAINT Keep\n",
            Some("The action constraint of Keep is equal to FALSE"),
        ),
        ("SPECIFICATION Spec\nCONSTRAINT KeepState\n", None),
    ];
    for b in BACKENDS {
        for (cfg, refused) in cases {
            for extra in [&[][..], &["--compact", "64"]] {
                let (spec, conf) = write_spec(dir.path(), "Startup", SPEC, cfg);
                let mut args = vec![
                    "check",
                    arg(&spec),
                    arg(&conf),
                    "--cpu",
                    "--cpu-backend",
                    b,
                    "--json",
                ];
                args.extend(extra);
                let out = run(&args);
                let v = json(&out);
                let at = format!("{cfg:?} {b} {extra:?}: {v}");
                match refused {
                    Some(m) => {
                        assert_eq!(out.status.code(), Some(151), "{at}");
                        assert_eq!(v["error"]["message"], m, "{at}");
                    }
                    None => {
                        assert_eq!(out.status.code(), Some(0), "{at}");
                        assert_eq!((counts(&v).0, counts(&v).1), (0, 2), "{at}");
                    }
                }
            }
        }
    }
}
