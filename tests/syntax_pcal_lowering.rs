//! End-to-end CLI checks across CPU backends (`auto` cold/warm, `jit`, `rustc`, `interp`) for
//! PlusCal macro returns, `INSTANCE ... WITH F <- F` higher-order operator passing, and
//! multi-argument function domain checking, verified against pinned TLC `faafd17`

#[path = "support/harness.rs"]
mod harness;

use harness::{AUTO_COLD, counts, json, run};
use warpspec_pcal::{Params, join_lines, perform_translation, split_lines};

const BACKENDS: crate::harness::BackendList = crate::harness::BackendList {
    all: &[AUTO_COLD, "auto", "interp", "jit", "rustc"],
    fast: &[AUTO_COLD, "auto", "interp", "jit"],
};

enum Expected {
    Pass { generated: u64, distinct: u64 },
    EvalError { exit_code: i64 },
}

fn check_spec(files: &[(&str, &str)], main: &str, cfg: &str, expected: Expected) {
    let dir = tempfile::tempdir().unwrap();
    for (name, content) in files {
        std::fs::write(dir.path().join(name), content).unwrap();
    }
    let spec = dir.path().join(main);
    std::fs::write(spec.with_extension("cfg"), cfg).unwrap();

    for backend in BACKENDS {
        let output = run(&[
            "check",
            spec.to_str().unwrap(),
            "--cpu",
            "--cpu-backend",
            backend,
            "--json",
        ]);
        let v = json(&output);
        let case = format!("{backend} on {main}:\n{v}");
        assert_eq!(
            output.status.code().map(i64::from),
            v["exit_code"].as_i64(),
            "{case}"
        );
        let forced = matches!(backend, "jit" | "rustc");
        if forced && output.status.code() == Some(1) {
            assert_eq!(v["result"], "stopped", "{case}");
            assert_eq!(v["error"]["reason"], "unsupported", "{case}");
            assert!(
                v["cpu_backend"].is_null() && v["stats"].is_null() && v["stopped_bfs"].is_null(),
                "{case}"
            );
            continue;
        }
        match expected {
            Expected::Pass {
                generated,
                distinct,
            } => {
                assert_eq!(output.status.code(), Some(0), "{case}");
                assert_eq!(v["result"], "ok", "{case}");
                assert_eq!(counts(&v), (distinct, generated, distinct), "{case}");
                assert!(v["error"].is_null(), "{case}");
                assert!(v["trace"].is_null() && v["violation"].is_null(), "{case}");
            }
            Expected::EvalError { exit_code } => {
                assert_eq!(output.status.code(), Some(exit_code as i32), "{case}");
                assert_eq!(v["result"], "error", "{case}");
            }
        }
    }
}

#[test]
fn pcal_macro_return_and_call_return_end_to_end() {
    let early_ret_src = r#"---- MODULE PcalEarlyRet ----
EXTENDS Naturals, Sequences
(* --algorithm Test {
variables x = 0;

macro EarlyRet() {
  x := x + 1;
  return;
}

procedure null()
variable null_local = 999;
{
  n1: x := null_local;
      return;
}

procedure Foo()
variable foo_local = 1;
{
  f1: EarlyRet();
  f2: x := 500;
      return;
}

{
  m1: call Foo();
}
} *)
====
"#;
    let translated = join_lines(
        &perform_translation(&split_lines(early_ret_src), &mut Params::default())
            .expect("PcalEarlyRet translates")
            .lines,
    )
    .replace(
        "\n====\n",
        "\nInv == (pc = \"Done\") => (x = 1 /\\ foo_local = 1 /\\ null_local = 999)\n====\n",
    );
    // pinned TLC: 4 generated, 3 distinct, exit 0
    check_spec(
        &[("PcalEarlyRet.tla", &translated)],
        "PcalEarlyRet.tla",
        "SPECIFICATION Spec\nINVARIANT Inv\n",
        Expected::Pass {
            generated: 4,
            distinct: 3,
        },
    );

    let call_ret_src = r#"---- MODULE PcalCallRet ----
EXTENDS Naturals, Sequences
(* --algorithm Test {
variables x = 0;

macro CallRet(a) {
  call Bar(a);
  return;
}

procedure null()
variable null_local = 999;
{
  n1: x := null_local;
      return;
}

procedure Bar(v)
variable bar_local = 10;
{
  b1: x := x + bar_local + v;
      return;
}

procedure Foo()
variable foo_local = 1;
{
  f1: CallRet(5);
  f2: x := 500;
      return;
}

{
  m1: call Foo();
}
} *)
====
"#;
    let translated_call_ret = join_lines(
        &perform_translation(&split_lines(call_ret_src), &mut Params::default())
            .expect("PcalCallRet translates")
            .lines,
    )
    .replace(
        "\n====\n",
        "\nInv == (pc = \"Done\") => (x = 15 /\\ foo_local = 1 /\\ bar_local = 10 /\\ null_local = 999)\n====\n",
    );
    // m1 -> f1 -> b1 -> Done (4 distinct states, 5 generated including Done stuttering)
    check_spec(
        &[("PcalCallRet.tla", &translated_call_ret)],
        "PcalCallRet.tla",
        "CONSTANT defaultInitValue = defaultInitValue\nSPECIFICATION Spec\nINVARIANT Inv\n",
        Expected::Pass {
            generated: 5,
            distinct: 4,
        },
    );
}

#[test]
fn instance_identity_operator_constant_higher_order_passing() {
    let sub = r#"---- MODULE Sub ----
CONSTANT F(_)
Apply(Op(_), v) == Op(v)
Out(v) == Apply(F, v)
Direct(v) == F(v)
====
"#;
    let main = r#"---- MODULE Main ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
F(v) == v + 1
I == INSTANCE Sub WITH F <- F
Inv == I!Out(1) = 2 /\ I!Direct(1) = 2
====
"#;
    check_spec(
        &[("Sub.tla", sub), ("Main.tla", main)],
        "Main.tla",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        Expected::Pass {
            generated: 2,
            distinct: 1,
        },
    );

    let main_let = r#"---- MODULE MainLet ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
Inv == LET F(v) == v + 1 IN LET I == INSTANCE Sub WITH F <- F IN I!Out(1) = 2 /\ I!Direct(1) = 2
====
"#;
    check_spec(
        &[("Sub.tla", sub), ("MainLet.tla", main_let)],
        "MainLet.tla",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        Expected::Pass {
            generated: 2,
            distinct: 1,
        },
    );

    let sub_infix = r#"---- MODULE SubInfix ----
CONSTANT _ ++ _
Apply2(Op(_, _), a, b) == Op(a, b)
Out(a, b) == Apply2(++, a, b)
Direct(a, b) == a ++ b
====
"#;
    let main_infix = r#"---- MODULE MainInfix ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
a ++ b == a + b
I == INSTANCE SubInfix WITH ++ <- ++
Inv == I!Out(1, 2) = 3 /\ I!Direct(1, 2) = 3
====
"#;
    check_spec(
        &[("SubInfix.tla", sub_infix), ("MainInfix.tla", main_infix)],
        "MainInfix.tla",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
        Expected::Pass {
            generated: 2,
            distinct: 1,
        },
    );
}

#[test]
fn multi_argument_function_domain_rejects_non_tuples_and_overlong_tuples() {
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let wrap = |body: &str| {
        format!(
            "---- MODULE M ----\nEXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = x\n{body}\n====\n"
        )
    };

    // valid multi-arg applications, including a 2-key function equal to <<1, 1>>
    check_spec(
        &[(
            "M.tla",
            &wrap(
                "f[a \\in 1..2, b \\in 1..2] == a + b\n\
                 h == [k \\in {1, 2} |-> 1]\n\
                 Inv == f[1, 2] = 3 /\\ f[<<1, 2>>] = 3 /\\ f[h] = 2",
            ),
        )],
        "M.tla",
        cfg,
        Expected::Pass {
            generated: 2,
            distinct: 1,
        },
    );

    // non-recursive multi-arg function rejects non-tuple function g (TLC exit 75)
    check_spec(
        &[(
            "M.tla",
            &wrap(
                "f[a \\in 1..2, b \\in 1..2] == a + b\n\
                 g == [k \\in {1, 2, 99} |-> 1]\n\
                 Inv == f[g] = 2",
            ),
        )],
        "M.tla",
        cfg,
        Expected::EvalError { exit_code: 75 },
    );

    // non-recursive multi-arg function rejects overlong tuple <<1, 2, 999>> (TLC exit 75)
    check_spec(
        &[(
            "M.tla",
            &wrap(
                "f[a \\in 1..2, b \\in 1..2] == a + b\n\
                 Inv == f[<<1, 2, 999>>] = 3",
            ),
        )],
        "M.tla",
        cfg,
        Expected::EvalError { exit_code: 75 },
    );

    // recursive multi-arg function rejects non-tuple function g (TLC exit 75)
    check_spec(
        &[(
            "M.tla",
            &wrap(
                "f[a \\in 1..2, b \\in 1..2] == IF a = 1 THEN b ELSE f[a - 1, b] + 1\n\
                 g == [k \\in {1, 2, 99} |-> 1]\n\
                 Inv == f[g] = 2",
            ),
        )],
        "M.tla",
        cfg,
        Expected::EvalError { exit_code: 75 },
    );

    // recursive LET multi-arg function rejects non-tuple function g (TLC exit 75)
    check_spec(
        &[(
            "M.tla",
            &wrap(
                "g == [k \\in {1, 2, 99} |-> 1]\n\
                 Inv == LET f[a \\in 1..2, b \\in 1..2] == IF a = 1 THEN b ELSE f[a - 1, b] + 1 IN f[g] = 2",
            ),
        )],
        "M.tla",
        cfg,
        Expected::EvalError { exit_code: 75 },
    );

    // recursive multi-arg function over infinite domain Nat \X Nat stays supported (TLC exit 0)
    check_spec(
        &[(
            "M.tla",
            &wrap(
                "f[a \\in Nat, b \\in Nat] == IF a = 0 THEN b ELSE f[a - 1, b] + 1\n\
                 Inv == f[2, 3] = 5",
            ),
        )],
        "M.tla",
        cfg,
        Expected::Pass {
            generated: 2,
            distinct: 1,
        },
    );

    // single-bound tuple-destructured function accepts <<1, 2>> (TLC exit 0)
    check_spec(
        &[(
            "M.tla",
            &wrap(
                "t[<<a, b>> \\in (1..2) \\X (1..2)] == a + b\n\
                 Inv == t[<<1, 2>>] = 3",
            ),
        )],
        "M.tla",
        cfg,
        Expected::Pass {
            generated: 2,
            distinct: 1,
        },
    );
}
