//! Configured operators retain the caller's binding through instance expansion

use std::fs;

use warpspec_interp::{Limits, Options, Verdict, check};

#[test]
fn configured_operator_through_explicit_and_nested_implicit_instances() {
    let dir = std::env::temp_dir().join(format!("warpspec_instance_cfg_{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("M.tla");
    let cfg = dir.join("M.cfg");
    fs::write(
        &spec,
        r#"
---- MODULE M ----
---- MODULE Inner ----
CONSTANTS F(_,_,_), C
Value == F(C, 2, 3)
====
---- MODULE Middle ----
CONSTANTS F(_,_,_), C
I == INSTANCE Inner
Read == I!Value
====
CONSTANTS F(_,_,_), C
VARIABLE x
Impl(a,b,c) == <<c,a,b>>
D == INSTANCE Inner WITH F <- F, C <- C
N == INSTANCE Middle
Init == x = D!Value
Next == x' = N!Read
Inv == x = <<3,1,2>>
====
"#,
    )
    .unwrap();
    fs::write(
        &cfg,
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANTS F <- Impl C = 1\n",
    )
    .unwrap();
    let result = check(&spec, &cfg, &Options::default(), Limits::default());
    fs::remove_dir_all(dir).unwrap();

    let report = result.unwrap();
    assert_eq!(report.verdict, Verdict::Passed);
    assert_eq!(
        (
            report.stats.generated,
            report.stats.distinct,
            report.stats.depth
        ),
        (2, 1, 1)
    );
    assert!(report.trace.is_none());
}
