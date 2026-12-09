//! TLC checks a `_POSSIBLE` predicate at each initial state before its search starts, so an
//! error there leaves `-dump`'s file with no state. warpspec's labeled search wrote the whole
//! graph to the dump before the generator replayed the predicate's checks; the dump is now
//! staged and written to its path only once those checks settle

use crate::support::{BACKENDS, tlc, write_spec};

/// TLC (2026.11.28) `-dump result` exits 75 on P's Assert at x = 0 and leaves a 0-byte
/// result.dump; `-dump dot result` leaves only the graph's frame
const SPEC: &str = "---- MODULE PossibleDumpInit ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = (x+1) % 3
P == IF x = 0 THEN Assert(FALSE, \"POSSIBLE-INIT\") ELSE TRUE
====
";

#[test]
fn an_init_possible_error_dumps_no_state() {
    let dir = tempfile::tempdir().expect("temp dir");
    let d = dir.path();
    write_spec(
        d,
        "PossibleDumpInit",
        SPEC,
        "INIT Init\nNEXT Next\n_POSSIBLE P\n",
    );
    for b in BACKENDS {
        let plain = d.join(format!("plain-{b}"));
        let (code, text) = tlc(
            d,
            b,
            &["-dump", plain.to_str().expect("a path"), "PossibleDumpInit"],
        );
        assert_eq!(code, Some(75), "{b}: {text}");
        assert!(text.contains("Assert evaluated to FALSE"), "{b}: {text}");
        let dump = std::fs::read(plain.with_extension("dump")).expect("the dump file");
        assert!(dump.is_empty(), "{b}: {}", String::from_utf8_lossy(&dump));

        let dot = d.join(format!("graph-{b}"));
        let (code, text) = tlc(
            d,
            b,
            &[
                "-dump",
                "dot",
                dot.to_str().expect("a path"),
                "PossibleDumpInit",
            ],
        );
        assert_eq!(code, Some(75), "{b}: {text}");
        let graph = std::fs::read_to_string(dot.with_extension("dot")).expect("the DOT file");
        assert!(
            graph.starts_with("strict digraph DiskGraph {")
                && !graph.contains("x = ")
                && !graph.contains("->"),
            "{b}: {graph}"
        );
    }
}
