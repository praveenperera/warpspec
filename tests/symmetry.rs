//! Full symmetric group function canonicalization under exact, `--compact`, and `--spill`
//! storage modes with both symmetric and asymmetric invariants.

#[path = "support/harness.rs"]
mod harness;

use std::path::Path;

use harness::{counts, json, run};

/// Writes `<name>.tla` and `<name>.cfg` inside `dir` and returns the `.tla` path
fn write_spec(dir: &Path, name: &str, body: &str, cfg: &str) -> std::path::PathBuf {
    let spec = dir.join(format!("{name}.tla"));
    std::fs::write(
        &spec,
        format!("---- MODULE {name} ----\nEXTENDS Naturals, TLC\n{body}\n====\n"),
    )
    .unwrap();
    std::fs::write(spec.with_extension("cfg"), format!("{cfg}\n")).unwrap();
    spec
}

#[test]
fn full_symmetric_function_canonicalization_agrees_across_storage_modes() {
    // S_4 over a total function N -> 0..3: C(4 + 4 - 1, 4) = 35 distinct orbits
    let orbits_body = r"CONSTANT N
VARIABLE f
Sym == Permutations(N)
Init == f = [n \in N |-> 0]
Next == \E n \in N : f' = [f EXCEPT ![n] = (@ + 1) % 4]
Inv == \A n \in N : f[n] \in 0..3";
    let orbits_cfg =
        "CONSTANT N = {n1, n2, n3, n4}\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv";

    // symmetric Next [1,0,0,0] -> [2,0,0,0] with asymmetric invariant violated on n1
    let asym_hit_body = r"CONSTANT N, n1, n2, n3, n4
VARIABLE f
Sym == Permutations(N)
Init == f = [n \in N |-> IF n = n1 THEN 1 ELSE 0]
Next == \E n \in N : f[n] = 1 /\ f' = [f EXCEPT ![n] = 2]
Inv == f[n1] < 2";
    let asym_cfg = "CONSTANT N = {n1, n2, n3, n4}\nCONSTANT n1 = n1\nCONSTANT n2 = n2\nCONSTANT n3 = n3\nCONSTANT n4 = n4\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE";

    // same transition with asymmetric invariant on n4 (must pass even though sorted canon moves 2 into slot 3)
    let asym_pass_body = r"CONSTANT N, n1, n2, n3, n4
VARIABLE f
Sym == Permutations(N)
Init == f = [n \in N |-> IF n = n1 THEN 1 ELSE 0]
Next == \E n \in N : f[n] = 1 /\ f' = [f EXCEPT ![n] = 2]
Inv == f[n4] < 2";

    let dir = tempfile::tempdir().unwrap();
    let orbits_spec = write_spec(dir.path(), "SymSortOrbits", orbits_body, orbits_cfg);
    let asym_hit_spec = write_spec(dir.path(), "SymSortAsymHit", asym_hit_body, asym_cfg);
    let asym_pass_spec = write_spec(dir.path(), "SymSortAsymPass", asym_pass_body, asym_cfg);

    let run_check = |spec: &Path, extra: &[&str]| {
        let mut args = vec!["check", "--json", spec.to_str().unwrap()];
        args.extend_from_slice(extra);
        run(&args)
    };

    // establish interpreter ground truth for counts on the passing cases
    let interp_orbits = json(&run_check(&orbits_spec, &["--cpu-backend", "interp"]));
    assert_eq!(interp_orbits["exit_code"], 0);
    let orbits_counts = counts(&interp_orbits);
    assert_eq!(orbits_counts.0, 35);

    let interp_asym_pass = json(&run_check(&asym_pass_spec, &["--cpu-backend", "interp"]));
    assert_eq!(interp_asym_pass["exit_code"], 0);
    let asym_pass_counts = counts(&interp_asym_pass);
    assert_eq!(asym_pass_counts.0, 2);

    let interp_asym_hit = json(&run_check(&asym_hit_spec, &["--cpu-backend", "interp"]));
    assert_eq!(interp_asym_hit["exit_code"], 12);
    assert_eq!(interp_asym_hit["violation"]["property"], "Inv");

    for threads in ["1", "4"] {
        let spill_orbits = dir.path().join(format!("spill-orbits-{threads}"));
        let spill_hit = dir.path().join(format!("spill-hit-{threads}"));
        let spill_pass = dir.path().join(format!("spill-pass-{threads}"));

        for (mode, spec, spill_dir, want_exit, want_counts) in [
            ("exact", &orbits_spec, None, 0, Some(orbits_counts)),
            ("compact", &orbits_spec, None, 0, Some(orbits_counts)),
            (
                "spill",
                &orbits_spec,
                Some(&spill_orbits),
                0,
                Some(orbits_counts),
            ),
            ("exact", &asym_hit_spec, None, 12, None),
            ("compact", &asym_hit_spec, None, 12, None),
            ("spill", &asym_hit_spec, Some(&spill_hit), 12, None),
            ("exact", &asym_pass_spec, None, 0, Some(asym_pass_counts)),
            ("compact", &asym_pass_spec, None, 0, Some(asym_pass_counts)),
            (
                "spill",
                &asym_pass_spec,
                Some(&spill_pass),
                0,
                Some(asym_pass_counts),
            ),
        ] {
            let mut args = vec!["--cpu-backend", "jit", "--threads", threads];
            let spill_str;
            match mode {
                "exact" => {}
                "compact" => args.extend(["--compact", "1024"]),
                "spill" => {
                    spill_str = spill_dir.unwrap().to_str().unwrap().to_owned();
                    args.extend(["--compact", "64", "--spill", &spill_str, "--spill-ram", "0"]);
                }
                _ => unreachable!(),
            }
            let out = run_check(spec, &args);
            assert_eq!(
                out.status.code(),
                Some(want_exit),
                "{spec:?} mode={mode} threads={threads}: {out:?}"
            );
            let report = json(&out);
            if let Some(expected) = want_counts {
                assert_eq!(
                    counts(&report),
                    expected,
                    "{spec:?} mode={mode} threads={threads}: {report}"
                );
            } else {
                assert_eq!(
                    report["violation"]["property"], "Inv",
                    "{spec:?} mode={mode} threads={threads}: {report}"
                );
            }
        }
    }
}
