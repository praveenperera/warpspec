//! Parameterized instances preserve operator arguments and evaluate each call in order

use crate::support::{BACKENDS, Verdict, assert_verdict, tlc, write_spec};

const CFG: &str = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
const SUB: &str = r#"---- MODULE Sub ----
CONSTANTS K, Op(_, _)
Apply2(G(_, _), a, b) == G(a, b)
Res == Op(K, 3)
Via == Apply2(Op, K, 3)
====
"#;

#[test]
fn instance_operator_arguments_keep_their_arity() {
    let spec = r#"---- MODULE M ----
EXTENDS Naturals
VARIABLE x
Add(a, b) == a + b
P(k, F(_, _)) == INSTANCE Sub WITH K <- k, Op <- F
Q(_ \oplus _) == INSTANCE Sub WITH K <- 4, Op <- \oplus
R(Op(_, _)) == INSTANCE Sub WITH K <- 2
Init == x = P(2, Add)!Res
Next == UNCHANGED x
Inv == /\ x = 5 /\ P(2, Add)!Via = 5 /\ Q( + )!Res = 7 /\ R(Add)!Res = 5
       /\ P(4, LAMBDA a, b : a * b)!Res = 12
       /\ LET L(k, F(_, _)) == INSTANCE Sub WITH K <- k, Op <- F
          IN L(3, Add)!Res = 6
====
"#;
    assert_verdict(
        "operator arguments",
        spec,
        CFG,
        &[("Sub", SUB)],
        Verdict::Ok(1, 2),
    );
}

#[test]
fn let_instance_operator_effects_follow_call_order() {
    let spec = r#"---- MODULE M ----
EXTENDS Naturals, TLC
VARIABLE x
Log(a, b) == Print(a, a + b)
ASSUME LET L(k, F(_, _)) == INSTANCE Sub WITH K <- k, Op <- F
       IN <<L(2, Log)!Res, L(4, Log)!Res, L(2, Log)!Res>> = <<5, 7, 5>>
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
"#;
    for backend in BACKENDS.into_iter().chain(["interp"]) {
        let dir = tempfile::tempdir().unwrap();
        write_spec(dir.path(), "M", spec, CFG);
        std::fs::write(dir.path().join("Sub.tla"), SUB).unwrap();
        let (code, out) = tlc(dir.path(), backend, &["M"]);
        assert_eq!(code, Some(0), "{backend}: {out}");
        assert!(
            out.contains("2 states generated, 1 distinct"),
            "{backend}: {out}"
        );
        let prints: Vec<_> = out
            .lines()
            .filter(|line| line.starts_with("2  ") || line.starts_with("4  "))
            .collect();
        assert_eq!(prints, ["2  5", "4  7", "2  5"], "{backend}: {out}");
    }
}
