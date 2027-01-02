//! TLC computes a constant definition once, at startup, only where the module that declares it
//! has no constants or variables of its own or is not instantiated. What an INSTANCE copies
//! from any other module it evaluates again at each use, so a definition that prints or draws
//! does so there. warpspec computed every constant definition at startup: `N = N` held for a
//! drawn `N` and a print showed once (TLC 2026.11.28)

use serde_json::{Value, json};

use crate::harness::AUTO_COLD;
use crate::support::{Tlc, assert_report, check_modes};

/// Which engines give TLC's answer and prints. Another stops before the search, with no answer
#[derive(Clone, Copy)]
enum Engines {
    Every,
    /// Compiled code computes a constant once
    Interpreted,
    Stopped,
}

/// How TLC ends, over `x = 0`, 1, 2 and 3
#[derive(Clone, Copy)]
enum Answer {
    Passed,
    /// `Inv` is false (exit 12) where `x` is this
    Violated(u64),
    /// `Inv` cannot be evaluated (exit 76) where `x` is this
    Fails(u64),
}

/// A root module `M` over a variable `x` with the definitions `root`, beside the modules `others`
struct Case {
    root: &'static str,
    others: &'static [(&'static str, &'static str)],
    /// The cfg's entries past INIT and NEXT
    cfg: &'static str,
    tlc: Answer,
    /// Every line TLC prints, in order
    prints: &'static [&'static str],
    engines: Engines,
}

fn check_case(case: Case) {
    let module = |name: &str, text: &str| {
        let extends = match text.starts_with("EXTENDS") {
            true => "",
            false => "EXTENDS Naturals, TLC\n",
        };
        format!("---- MODULE {name} ----\n{extends}{text}\n====\n")
    };
    let (extends, defs) = match case.root.starts_with("EXTENDS") {
        true => case.root.split_once('\n').expect("a definition"),
        false => ("EXTENDS Naturals, TLC", case.root),
    };
    let next = match defs.contains("\nNext ==") {
        true => "",
        false => "\nNext == x' = IF x < 3 THEN x + 1 ELSE x",
    };
    let tla = module(
        "M",
        &format!("{extends}\nVARIABLE x\n{defs}\nInit == x = 0{next}"),
    );
    let cfg = format!("INIT Init\nNEXT Next\n{}\n", case.cfg);
    let texts: Vec<(&str, String)> = (case.others.iter())
        .map(|(name, text)| (*name, module(name, text)))
        .collect();
    let others: Vec<(&str, &str)> = texts.iter().map(|(n, t)| (*n, t.as_str())).collect();
    let to = |last: u64| -> Vec<Value> { (0..=last).map(|x| json!({ "x": x })).collect() };
    let trace = match case.tlc {
        Answer::Passed => Vec::new(),
        Answer::Violated(last) | Answer::Fails(last) => to(last),
    };
    let want = match case.tlc {
        Answer::Passed => Tlc::Passed((4, 5, 4)),
        Answer::Violated(_) => Tlc::Violated("Inv", &trace),
        Answer::Fails(_) => Tlc::InvEvaluation(&trace),
    };
    for backend in ["interp", AUTO_COLD, "jit"] {
        for (at, (code, v)) in check_modes(&tla, &cfg, &others, backend) {
            let answers = match case.engines {
                Engines::Every => true,
                Engines::Interpreted => backend != "jit",
                Engines::Stopped => false,
            };
            if !answers {
                assert_report(&at, code, v, &Tlc::Unsupported);
                continue;
            }
            let v = assert_report(&at, code, v, &want);
            assert_eq!(v["prints"], json!(case.prints), "{at}: {v}");
        }
    }
}

crate::support::case_tests! {
    /// What an INSTANCE copies from a module with a variable is evaluated at each use, however a use reaches it
    used, check_case;
    one_copy => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"p\")\nInv == x < 9 /\\ S")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"p\"", "\"p\"", "\"p\"", "\"p\"", "\"p\""],
        engines: Engines::Interpreted,
    },
    via_def => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nT == S\nU == T /\\ TRUE\nInv == x < 9 /\\ U")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Interpreted,
    },
    via_let => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nInv == LET y == S IN x < 9 /\\ y /\\ y")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Interpreted,
    },
    via_let_const => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nL == LET y == S IN y /\\ y\nInv == x < 9 /\\ L")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Interpreted,
    },
    via_arg => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nId(a) == a /\\ a\nInv == x < 9 /\\ Id(S)")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Interpreted,
    },
    via_oparg => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nAp(F(_)) == F(1)\nG(n) == n = 1 /\\ S\nInv == x < 9 /\\ Ap(G)")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Interpreted,
    },
    via_lambda => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nAp(F(_)) == F(1)\nInv == x < 9 /\\ Ap(LAMBDA n : n = 1 /\\ S)")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Interpreted,
    },
    fun => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nF == [i \\in {1, 2} |-> S]\nInv == x < 9 /\\ F[1] /\\ F[1]")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Stopped,
    },
    local_used => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nLOCAL S == PrintT(\"s\")\nInv == x < 9 /\\ S")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Interpreted,
    },
    local_pure => Case {
        root: "INSTANCE Z\nINSTANCE P\nInv == x < 9 /\\ T",
        others: &[("Z", "VARIABLE x\nInv2 == TRUE"), ("P", "LOCAL S == PrintT(\"s\")\nT == S")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\""],
        engines: Engines::Every,
    },
    strings => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nF == ToString(77)\nInv == x < 9 /\\ PrintT({\"zz\", F, \"aa\"})")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["{\"77\", \"zz\", \"aa\"}", "{\"77\", \"zz\", \"aa\"}", "{\"77\", \"zz\", \"aa\"}", "{\"77\", \"zz\", \"aa\"}"],
        engines: Engines::Interpreted,
    },
}

crate::support::case_tests! {
    /// Each thing a cfg names evaluates it too
    read_by, check_case;
    own_override => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nT == TRUE\nInv == x < 9 /\\ T")],
        cfg: "INVARIANT Inv CONSTANT T <- S",
        tlc: Answer::Passed,
        prints: &["\"s\""],
        engines: Engines::Stopped,
    },
    override_z => Case {
        root: "INSTANCE Z\nR == PrintT(\"r\")",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nT == TRUE\nInv == x < 9 /\\ T")],
        cfg: "INVARIANT Inv CONSTANT T <-[Z] R",
        tlc: Answer::Passed,
        prints: &["\"r\"", "\"s\"", "\"r\"", "\"r\"", "\"r\"", "\"r\""],
        engines: Engines::Stopped,
    },
    override_s => Case {
        root: "INSTANCE Z\nR == PrintT(\"r\")",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nInv == x < 9 /\\ S")],
        cfg: "INVARIANT Inv CONSTANT S <- R",
        tlc: Answer::Passed,
        prints: &["\"r\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Stopped,
    },
    action => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nAct == x < 9 /\\ S")],
        cfg: "ACTION_CONSTRAINT Act",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Interpreted,
    },
    constraint => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nCon == x < 9 /\\ S")],
        cfg: "CONSTRAINT Con",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Interpreted,
    },
    view => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nVw == <<x, S>>")],
        cfg: "VIEW Vw",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Interpreted,
    },
    prop => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nProp == [](x < 9 /\\ S)")],
        cfg: "PROPERTY Prop",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Interpreted,
    },
    prop_live => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nProp == <>(x = 9 \\/ S)")],
        cfg: "PROPERTY Prop",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Stopped,
    },
    next => Case {
        root: "INSTANCE Z\nNext == Step /\\ x' = IF x < 3 THEN x + 1 ELSE x",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nStep == S")],
        cfg: "",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    assume => Case {
        root: "INSTANCE Z\nASSUME S",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")")],
        cfg: "",
        tlc: Answer::Passed,
        prints: &["\"s\""],
        engines: Engines::Every,
    },
    assume_step => Case {
        root: "INSTANCE Z\nASSUME T",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nT == S /\\ S")],
        cfg: "",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Every,
    },
}

crate::support::case_tests! {
    /// Two levels, each way a module can take in another
    nested, check_case;
    two_levels => Case {
        root: "INSTANCE W\nInv == x < 9 /\\ Winv /\\ Zinv /\\ S",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nZinv == S"), ("W", "VARIABLE x\nINSTANCE Z\nWinv == S")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    two_named => Case {
        root: "I == INSTANCE W\nInv == x < 9 /\\ I!Winv /\\ I!J!Zinv /\\ I!J!S",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nZinv == S"), ("W", "VARIABLE x\nJ == INSTANCE Z\nWinv == J!S")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    two_ext => Case {
        root: "INSTANCE W\nInv == x < 9 /\\ Winv /\\ Zinv /\\ S",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nZinv == S"), ("W", "EXTENDS Z\nWinv == S")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    two_local => Case {
        root: "INSTANCE W\nInv == x < 9 /\\ Winv",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nZinv == S"), ("W", "VARIABLE x\nLOCAL INSTANCE Z\nWinv == S /\\ Zinv")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    const_param => Case {
        root: "INSTANCE Z WITH C <- 1\nInv == x < 9 /\\ Inv2",
        others: &[("Z", "CONSTANT C\nS == PrintT(\"s\")\nInv2 == S")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    const_param_mine => Case {
        root: "INSTANCE Z WITH C <- 1\nInv == x < 9 /\\ S",
        others: &[("Z", "CONSTANT C\nS == PrintT(\"s\")\nInv2 == S")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    no_var_order => Case {
        root: "T1 == PrintT(\"m1\")\nINSTANCE Z\nT2 == PrintT(\"m2\")\nI == INSTANCE Z\nInv == x < 9 /\\ A /\\ I!B",
        others: &[("Z", "A == PrintT(\"za\")\nB == PrintT(\"zb\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"za\"", "\"zb\"", "\"m1\"", "\"m2\"", "\"zb\"", "\"za\""],
        engines: Engines::Every,
    },
    no_var_two => Case {
        root: "INSTANCE W\nInv == x < 9 /\\ Winv",
        others: &[("Z", "S == PrintT(\"s\")\nZinv == S"), ("W", "INSTANCE Z\nWinv == S /\\ Zinv")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\""],
        engines: Engines::Every,
    },
    order => Case {
        root: "T == PrintT(\"t\")\nINSTANCE Z\nInv == x < 9",
        others: &[("Z", "EXTENDS TLC\nS == PrintT(\"z\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"z\"", "\"t\""],
        engines: Engines::Every,
    },
}

crate::support::case_tests! {
    /// A draw differs at each use, the two draws of 2000000000 numbers being equal too rarely to see
    drawn, check_case;
    draw_inv => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nN == RandomElement(1 .. 1000000)\nInv == x < 9 /\\ N = N")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Violated(0),
        prints: &[],
        engines: Engines::Stopped,
    },
    draw_via_def => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nN == RandomElement(1 .. 2000000000)\nT == N\nInv == x < 9 /\\ T = T")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Violated(0),
        prints: &[],
        engines: Engines::Stopped,
    },
    draw_via_const => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nN == RandomElement(1 .. 2000000000)\nTwo == N = N\nInv == x < 9 /\\ Two")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Violated(0),
        prints: &[],
        engines: Engines::Stopped,
    },
    draw_let => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nN == RandomElement(1 .. 2000000000)\nInv == LET y == N IN x < 9 /\\ y = y")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Stopped,
    },
    draw_let2 => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nN == RandomElement(1 .. 2000000000)\nInv == LET y == N z == N IN x < 9 /\\ y = z")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Violated(0),
        prints: &[],
        engines: Engines::Stopped,
    },
    draw_named => Case {
        root: "I == INSTANCE Z\nInv == I!Inv",
        others: &[("Z", "VARIABLE x\nN == RandomElement(1 .. 2000000000)\nInv == x < 9 /\\ N = N")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Violated(0),
        prints: &[],
        engines: Engines::Stopped,
    },
    draw_root => Case {
        root: "INSTANCE Z\nMine == N = N\nTwo == N",
        others: &[("Z", "VARIABLE x\nN == RandomElement(1 .. 2000000000)\nInv == x < 9 /\\ N = N")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Violated(0),
        prints: &[],
        engines: Engines::Stopped,
    },
    draw_root_same => Case {
        root: "INSTANCE Z\nInv == x < 9 /\\ N = N",
        others: &[("Z", "VARIABLE x\nN == RandomElement(1 .. 2000000000)")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Every,
    },
    draw_both => Case {
        root: "INSTANCE Z\nInv == x < 9 /\\ Same(N)",
        others: &[("Z", "VARIABLE x\nN == RandomElement(1 .. 2000000000)\nSame(a) == a = N")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Violated(0),
        prints: &[],
        engines: Engines::Stopped,
    },
}

crate::support::case_tests! {
    /// A definition without effects is computed once however it is used, and fails only where a state reaches it
    pure, check_case;
    fail_unused => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nB == CHOOSE i \\in {1} : i = 2\nInv == x < 9")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Every,
    },
    fail_some => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nB == CHOOSE i \\in {1} : i = 2\nInv == x < 9 /\\ (x = 2 => B = 1)")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Fails(2),
        prints: &[],
        engines: Engines::Every,
    },
    fail_guarded => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nB == CHOOSE i \\in {1} : i = 2\nInv == x < 9 /\\ (x = 7 => B = 1)")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Every,
    },
    big => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nRECURSIVE Sum(_)\nSum(n) == IF n = 0 THEN 0 ELSE n + Sum(n - 1)\nBig == Sum(90) + Sum(91)\nInv == x < 9 /\\ Big > x")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Every,
    },
    local_unused => Case {
        root: "INSTANCE Z",
        others: &[("Z", "VARIABLE x\nLOCAL S == PrintT(\"s\")\nInv == x < 9")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Every,
    },
}

crate::support::case_tests! {
    /// The root repeats a definition of the module it instantiates, which startup computes for the root alone
    repeated, check_case;
    print_unused => Case {
        root: "S == PrintT(\"p\")\nINSTANCE Z\nInv == Ok /\\ x \\in 0 .. 3\nMine == TRUE",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"p\")\nOk == x < 9")],
        cfg: "INVARIANT Inv Mine",
        tlc: Answer::Passed,
        prints: &["\"p\""],
        engines: Engines::Every,
    },
    print_order => Case {
        root: "U == PrintT(\"u\")\nS == PrintT(\"p\")\nT == PrintT(\"t\")\nINSTANCE Z\nInv == Ok /\\ x \\in 0 .. 3\nMine == TRUE",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"p\")\nT == PrintT(\"t\")\nOk == x < 9")],
        cfg: "INVARIANT Inv Mine",
        tlc: Answer::Passed,
        prints: &["\"u\"", "\"p\"", "\"t\""],
        engines: Engines::Every,
    },
    print_used_m => Case {
        root: "S == PrintT(\"p\")\nINSTANCE Z\nInv == Ok /\\ x \\in 0 .. 3\nMine == S",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"p\")\nOk == x < 9")],
        cfg: "INVARIANT Inv Mine",
        tlc: Answer::Passed,
        prints: &["\"p\""],
        engines: Engines::Every,
    },
    random => Case {
        root: "S == RandomElement({1})\nINSTANCE Z\nInv == Ok /\\ x \\in 0 .. 3\nMine == S = 1",
        others: &[("Z", "VARIABLE x\nS == RandomElement({1})\nOk == x < 9")],
        cfg: "INVARIANT Inv Mine",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Every,
    },
    random_step => Case {
        root: "S == RandomElement({1})\nStep(n) == n + S\nINSTANCE Z\nInv == Ok /\\ x \\in 0 .. 3\nMine == Step(1) = 2",
        others: &[("Z", "VARIABLE x\nS == RandomElement({1})\nStep(n) == n + S\nOk == x < 9")],
        cfg: "INVARIANT Inv Mine",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Every,
    },
    register => Case {
        root: "S == TLCSet(1, 7)\nINSTANCE Z\nInv == Ok /\\ x \\in 0 .. 3\nMine == TRUE",
        others: &[("Z", "VARIABLE x\nS == TLCSet(1, 7)\nOk == x < 9")],
        cfg: "INVARIANT Inv Mine",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Every,
    },
    made_string => Case {
        root: "S == ToString(7)\nINSTANCE Z\nInv == Ok /\\ x \\in 0 .. 3\nMine == S = ToString(7)",
        others: &[("Z", "VARIABLE x\nS == ToString(7)\nOk == x < 9")],
        cfg: "INVARIANT Inv Mine",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Every,
    },
    print_used_both => Case {
        root: "S == PrintT(\"p\")\nINSTANCE Z\nInv == Ok\nMine == S",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"p\")\nOk == x < 9 /\\ S")],
        cfg: "INVARIANT Inv Mine",
        tlc: Answer::Passed,
        prints: &["\"p\"", "\"p\"", "\"p\"", "\"p\"", "\"p\""],
        engines: Engines::Interpreted,
    },
    string_order => Case {
        root: "K == <<ToString(7), ToString(5)>>\nINSTANCE Z\nInv == Ok",
        others: &[("Z", "VARIABLE x\nK == <<ToString(7), ToString(5)>>\nOk == PrintT({\"7\", \"5\"} \\cup {K[1]})")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["{\"7\", \"5\"}"],
        engines: Engines::Every,
    },
}

crate::support::case_tests! {
    /// The root's own `F` beside a `F` that the module it extends keeps to itself
    clash, check_case;
    clash_print => Case {
        root: "EXTENDS Naturals, TLC, Z\nF == PrintT(\"hi\")\nInv == x < 9",
        others: &[("Z", "LOCAL F == 1\nLOCAL F__local_Z == 3")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"hi\""],
        engines: Engines::Every,
    },
    clash_draw => Case {
        root: "EXTENDS Naturals, TLC, Z\nF == RandomElement({1, 2})\nInv == F \\in {1, 2} /\\ F = F",
        others: &[("Z", "LOCAL F == 1\nLOCAL F__local_Z == 3")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Every,
    },
    clash_string => Case {
        root: "EXTENDS Naturals, TLC, Z\nF == ToString(7)\nInv == F = \"7\"",
        others: &[("Z", "LOCAL F == 1\nLOCAL F__local_Z == 3")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Every,
    },
    clash_both => Case {
        root: "EXTENDS Naturals, TLC, Z\nF == 2\nInv == <<G, F>> = <<1, 2>>",
        others: &[("Z", "LOCAL F == 1\nLOCAL F__local_Z == 3\nG == F")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Every,
    },
    clash_through => Case {
        root: "EXTENDS Naturals, TLC, Z\nP(v) == PrintT(v)\nF == P(1)\nInv == x < 9",
        others: &[("Z", "LOCAL F == 1\nLOCAL F__local_Z == 3\nLOCAL P(v) == 1\nLOCAL P__local_Z == 3")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["1"],
        engines: Engines::Every,
    },
}

crate::support::case_tests! {
    /// TLC takes each loaded module in turn, so it computes what a module only an INSTANCE reaches defines beside the copies
    instantiated, check_case;
    both => Case {
        root: "I == INSTANCE Z\nINSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    clash => Case {
        root: "I == INSTANCE Z\nS == PrintT(\"m\")\nT == S\nInv == x < 9 /\\ I!T",
        others: &[("Z", "S == PrintT(\"s\")\nT == S")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"m\""],
        engines: Engines::Every,
    },
    const_def => Case {
        root: "C == 5\nI == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "EXTENDS Naturals, TLC, E\nT == S"), ("E", "CONSTANT C\nS == PrintT(\"a\") /\\ PrintT(C)")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"a\"", "\"a\"", "5", "\"a\"", "5"],
        engines: Engines::Every,
    },
    const_only => Case {
        root: "CONSTANT C\nI == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "EXTENDS Naturals, TLC, E\nT == TRUE /\\ TRUE"), ("E", "CONSTANT C\nS == PrintT(C)")],
        cfg: "INVARIANT Inv CONSTANT C = 3",
        tlc: Answer::Passed,
        prints: &["3"],
        engines: Engines::Every,
    },
    const_part => Case {
        root: "I == INSTANCE Z WITH C <- 4\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "EXTENDS Naturals, TLC, E\nT == TRUE /\\ TRUE"), ("E", "CONSTANT C\nS == PrintT(\"a\") /\\ PrintT(C)")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"a\"", "\"a\"", "4"],
        engines: Engines::Every,
    },
    const_with_cfg => Case {
        root: "CONSTANT C\nI == INSTANCE Z WITH C <- 4\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "EXTENDS Naturals, TLC, E\nT == TRUE /\\ TRUE"), ("E", "CONSTANT C\nS == PrintT(C)")],
        cfg: "INVARIANT Inv CONSTANT C = 3",
        tlc: Answer::Passed,
        prints: &["4"],
        engines: Engines::Every,
    },
    draw => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ I!S = I!S",
        others: &[("Z", "S == RandomElement(1 .. 1000000)")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Every,
    },
    ext_and => Case {
        root: "EXTENDS Naturals, TLC, Z\nI == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    ext_const => Case {
        root: "CONSTANT C\nI == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "EXTENDS Naturals, TLC, E\nT == S"), ("E", "CONSTANT C\nS == PrintT(C)")],
        cfg: "INVARIANT Inv CONSTANT C = 3",
        tlc: Answer::Passed,
        prints: &["3", "3"],
        engines: Engines::Every,
    },
    ext_const_with => Case {
        root: "I == INSTANCE Z WITH C <- 4\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "EXTENDS Naturals, TLC, E\nT == S"), ("E", "CONSTANT C\nS == PrintT(C)\nA == PrintT(\"a\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"a\"", "4", "4", "\"a\""],
        engines: Engines::Every,
    },
    ext_free => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "EXTENDS Naturals, TLC, E\nT == S"), ("E", "S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    ext_var => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "EXTENDS Naturals, TLC, E\nT == S"), ("E", "VARIABLE x\nS == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    ext_var_bare => Case {
        root: "INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "EXTENDS Naturals, TLC, E\nT == S"), ("E", "VARIABLE x\nS == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    ext_var_use => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ I!T",
        others: &[("Z", "EXTENDS Naturals, TLC, E\nT == S"), ("E", "VARIABLE x\nS == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    fail => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\") /\\ Assert(FALSE, \"no\")\nT == PrintT(\"t\") /\\ 1 = \"a\"")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"t\"", "\"t\"", "\"s\""],
        engines: Engines::Every,
    },
    fails_use => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ (x = 9 => I!T)",
        others: &[("Z", "S == Assert(FALSE, \"no\")\nT == PrintT(\"t\") /\\ S")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"t\"", "\"t\""],
        engines: Engines::Every,
    },
    fails_used => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ (x = 1 => I!T)",
        others: &[("Z", "S == Assert(FALSE, \"no\")\nT == PrintT(\"t\") /\\ S")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Fails(1),
        prints: &["\"t\"", "\"t\"", "\"t\""],
        engines: Engines::Interpreted,
    },
    free => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    free_chain => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")\nT == S /\\ PrintT(\"t\")\nU == S = T")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"t\"", "\"t\"", "\"s\""],
        engines: Engines::Every,
    },
    free_local => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "LOCAL S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\""],
        engines: Engines::Every,
    },
    free_twice => Case {
        root: "I == INSTANCE Z\nJ == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    free_used => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ I!S = I!S",
        others: &[("Z", "S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    own_fun => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ I!F[1] = 2",
        others: &[("Z", "F[n \\in 0 .. 2] == IF n = 0 THEN 1 ELSE IF PrintT(\"f\") THEN 2 ELSE 3\nG == F[2]")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"f\"", "\"f\"", "\"f\"", "\"f\""],
        engines: Engines::Interpreted,
    },
    inner => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "---- MODULE In ----\nQ == PrintT(\"q\")\n====\nS == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"q\"", "\"s\""],
        engines: Engines::Every,
    },
    inner_outer => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")\n---- MODULE In ----\nQ == S /\\ PrintT(\"q\")\n====")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"q\"", "\"s\""],
        engines: Engines::Every,
    },
    inner_used => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "---- MODULE In ----\nQ == PrintT(\"q\")\nR == Q\n====\nJ == INSTANCE In\nS == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"q\"", "\"q\"", "\"s\"", "\"q\"", "\"s\"", "\"q\""],
        engines: Engines::Every,
    },
    lambda => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "Ap(F(_)) == F(1)\nS == Ap(LAMBDA n : PrintT(n))\nF2[n \\in 0 .. 1] == PrintT(n)\nT == F2[0]")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["1", "0", "1", "0", "1", "1"],
        engines: Engines::Every,
    },
    local_bare => Case {
        root: "I == INSTANCE Z\nLOCAL INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    nested => Case {
        root: "I == INSTANCE W\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")"), ("W", "H == INSTANCE Z\nV == PrintT(\"v\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"v\"", "\"v\"", "\"s\""],
        engines: Engines::Every,
    },
    nested_bare => Case {
        root: "I == INSTANCE W\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")"), ("W", "INSTANCE Z\nV == PrintT(\"v\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"v\"", "\"v\"", "\"s\""],
        engines: Engines::Every,
    },
    nested_var => Case {
        root: "I == INSTANCE W\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")"), ("W", "VARIABLE x\nH == INSTANCE Z\nV == PrintT(\"v\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"v\"", "\"s\""],
        engines: Engines::Every,
    },
    operator => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ I!F(1)",
        others: &[("Z", "S == PrintT(\"s\")\nF(n) == S /\\ PrintT(n)\nG == F(7)")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "7", "\"s\"", "7", "1", "1", "1", "1"],
        engines: Engines::Interpreted,
    },
    own_prop => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ I!T",
        others: &[("Z", "VARIABLE x\nH == INSTANCE Y\nT == x < 9 /\\ H!S"), ("Y", "S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Interpreted,
    },
    pure => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ I!T = 3",
        others: &[("Z", "S == 1 + 1\nT == S + 1")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &[],
        engines: Engines::Every,
    },
    reg => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ TLCSet(1, 5) /\\ I!T",
        others: &[("Z", "S == TLCSet(1, 1)\nT == PrintT(\"t\") /\\ S")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"t\"", "\"t\"", "\"t\"", "\"t\"", "\"t\"", "\"t\""],
        engines: Engines::Interpreted,
    },
    replaced => Case {
        root: "I == INSTANCE Z\nS == PrintT(\"ms\")\nR == PrintT(\"r\")\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv CONSTANT S <- R",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"r\""],
        engines: Engines::Every,
    },
    root_inner => Case {
        root: "---- MODULE In ----\nQ == PrintT(\"q\")\n====\nS == PrintT(\"s\")\nInv == x < 9 /\\ TRUE",
        others: &[],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"q\""],
        engines: Engines::Every,
    },
    same_name => Case {
        root: "Z == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    same_text => Case {
        root: "I == INSTANCE Z\nS == PrintT(\"s\")\nT == S\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")\nT == S")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Every,
    },
    scoped => Case {
        root: "I == INSTANCE Z\nR == PrintT(\"r\")\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv CONSTANT S <- [Z] R",
        tlc: Answer::Passed,
        prints: &["\"r\"", "\"r\""],
        engines: Engines::Stopped,
    },
    string => Case {
        root: "I == INSTANCE Z\nInv == x < 9 /\\ PrintT({\"b\", ToString(7), \"a\", ToString(8)})",
        others: &[("Z", "S == ToString(8)")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["{\"7\", \"8\", \"a\", \"b\"}", "{\"7\", \"8\", \"a\", \"b\"}", "{\"7\", \"8\", \"a\", \"b\"}", "{\"7\", \"8\", \"a\", \"b\"}"],
        engines: Engines::Interpreted,
    },
    two_ways => Case {
        root: "I == INSTANCE Z\nINSTANCE W\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")\nT == S"), ("W", "INSTANCE Z\nV == T")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\""],
        engines: Engines::Every,
    },
}

crate::support::case_tests! {
    /// An INSTANCE in a LET or with parameters loads its module for startup too
    unexpanded, check_case;
    own_let => Case {
        root: "Inv == x < 9 /\\ LET K == INSTANCE Z IN K!S",
        others: &[("Z", "S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"s\"", "\"s\"", "\"s\"", "\"s\""],
        engines: Engines::Interpreted,
    },
    let_chain => Case {
        root: "Inv == x < 9 /\\ LET K == INSTANCE Z IN K!T",
        others: &[("Z", "S == PrintT(\"s\")\nT == S /\\ PrintT(\"t\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"t\"", "\"t\"", "\"t\"", "\"t\"", "\"t\""],
        engines: Engines::Interpreted,
    },
    let_ext => Case {
        root: "EXTENDS Naturals, TLC, Z\nInv == x < 9 /\\ LET K == INSTANCE Z IN K!T",
        others: &[("Z", "S == PrintT(\"s\")\nT == S /\\ PrintT(\"t\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"t\"", "\"t\"", "\"t\"", "\"t\"", "\"t\""],
        engines: Engines::Interpreted,
    },
    let_param => Case {
        root: "Inv == x < 9 /\\ LET K(n) == INSTANCE Z IN K(1)!T",
        others: &[("Z", "S == PrintT(\"s\")\nT == S /\\ PrintT(\"t\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"t\"", "\"t\"", "\"t\"", "\"t\"", "\"t\""],
        engines: Engines::Interpreted,
    },
    let_twice => Case {
        root: "Inv == x < 9 /\\ LET K == INSTANCE W IN K!J!T",
        others: &[("Z", "S == PrintT(\"s\")\nT == S /\\ PrintT(\"t\")"), ("W", "J == INSTANCE Z")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"t\"", "\"t\"", "\"s\"", "\"t\"", "\"t\"", "\"t\"", "\"t\""],
        engines: Engines::Interpreted,
    },
    let_unused => Case {
        root: "Inv == x < 9 /\\ LET K == INSTANCE Z IN TRUE",
        others: &[("Z", "S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\""],
        engines: Engines::Every,
    },
    let_var => Case {
        root: "Inv == x < 9 /\\ LET K == INSTANCE Z IN K!T",
        others: &[("Z", "VARIABLE x\nS == PrintT(\"s\")\nT == S /\\ PrintT(\"t\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"t\"", "\"s\"", "\"t\"", "\"s\"", "\"t\"", "\"s\"", "\"t\""],
        engines: Engines::Interpreted,
    },
    param => Case {
        root: "I(n) == INSTANCE Z\nInv == x < 9 /\\ TRUE",
        others: &[("Z", "S == PrintT(\"s\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\""],
        engines: Engines::Every,
    },
    param_chain => Case {
        root: "I(n) == INSTANCE Z\nInv == x < 9 /\\ I(1)!T",
        others: &[("Z", "S == PrintT(\"s\")\nT == S /\\ PrintT(\"t\")")],
        cfg: "INVARIANT Inv",
        tlc: Answer::Passed,
        prints: &["\"s\"", "\"t\"", "\"t\"", "\"t\"", "\"t\"", "\"t\""],
        engines: Engines::Interpreted,
    },
}

crate::support::case_tests! {
    /// A bare INSTANCE of a module that holds a named one shares that one's copies, or makes
    /// its own where the module has a parameter or the INSTANCE is LOCAL
    named_in_bare, check_case;
    substituted => Case {
        root: "MW == INSTANCE W",
        others: &[("W", "VARIABLE x\nINSTANCE Z WITH c <- 4\nW0 == ZY!Y0 /\\ PrintT(\"w0\")"), ("Z", "CONSTANT c\nZY == INSTANCE Y"), ("Y", "Y0 == PrintT(\"y0\")\nY1 == Y0 /\\ PrintT(\"y1\")")],
        cfg: "",
        tlc: Answer::Passed,
        prints: &["\"y0\"", "\"y1\"", "\"y0\"", "\"w0\"", "\"y1\"", "\"y0\""],
        engines: Engines::Every,
    },
    variable => Case {
        root: "MW == INSTANCE W",
        others: &[("W", "VARIABLE x\nINSTANCE Z\nW0 == ZY!Y0 /\\ PrintT(\"w0\")"), ("Z", "VARIABLE x\nZY == INSTANCE Y"), ("Y", "Y0 == PrintT(\"y0\")\nY1 == Y0 /\\ PrintT(\"y1\")")],
        cfg: "",
        tlc: Answer::Passed,
        prints: &["\"y0\"", "\"y1\"", "\"y0\"", "\"w0\"", "\"y1\"", "\"y0\""],
        engines: Engines::Every,
    },
    shared => Case {
        root: "MW == INSTANCE W",
        others: &[("W", "VARIABLE x\nINSTANCE Z\nW0 == ZY!Y0 /\\ PrintT(\"w0\")"), ("Z", "ZY == INSTANCE Y"), ("Y", "Y0 == PrintT(\"y0\")\nY1 == Y0 /\\ PrintT(\"y1\")")],
        cfg: "",
        tlc: Answer::Passed,
        prints: &["\"y0\"", "\"y1\"", "\"y1\"", "\"y0\"", "\"w0\"", "\"y1\"", "\"y0\""],
        engines: Engines::Every,
    },
    shared_over_parameter => Case {
        root: "MW == INSTANCE W",
        others: &[("W", "VARIABLE x\nINSTANCE Z\nW0 == ZY!Y0 /\\ PrintT(\"w0\")"), ("Z", "ZY == INSTANCE Y WITH c <- 4"), ("Y", "CONSTANT c\nY0 == PrintT(\"y0\")\nY1 == Y0 /\\ PrintT(\"y1\")")],
        cfg: "",
        tlc: Answer::Passed,
        prints: &["\"y0\"", "\"y1\"", "\"y0\"", "\"w0\"", "\"y0\"", "\"y1\"", "\"y0\""],
        engines: Engines::Every,
    },
    substituted_over_parameter => Case {
        root: "MW == INSTANCE W",
        others: &[("W", "VARIABLE x\nINSTANCE Z WITH c <- 4\nW0 == ZY!Y0 /\\ PrintT(\"w0\")"), ("Z", "CONSTANT c\nZY == INSTANCE Y"), ("Y", "CONSTANT c\nY0 == PrintT(\"y0\")\nY1 == Y0 /\\ PrintT(\"y1\")")],
        cfg: "",
        tlc: Answer::Passed,
        prints: &["\"y0\"", "\"w0\"", "\"y0\"", "\"y1\"", "\"y0\""],
        engines: Engines::Every,
    },
    local => Case {
        root: "MW == INSTANCE W",
        others: &[("W", "VARIABLE x\nLOCAL INSTANCE Z WITH c <- 4\nW0 == ZY!Y0 /\\ PrintT(\"w0\")"), ("Z", "CONSTANT c\nZY == INSTANCE Y"), ("Y", "Y0 == PrintT(\"y0\")\nY1 == Y0 /\\ PrintT(\"y1\")")],
        cfg: "",
        tlc: Answer::Passed,
        prints: &["\"y0\"", "\"y1\"", "\"y0\"", "\"w0\""],
        engines: Engines::Every,
    },
    in_root => Case {
        root: "INSTANCE W\nM0 == W0 /\\ ZY!Y0",
        others: &[("W", "VARIABLE x\nINSTANCE Z WITH c <- 4\nW0 == ZY!Y0 /\\ PrintT(\"w0\")"), ("Z", "CONSTANT c\nZY == INSTANCE Y"), ("Y", "Y0 == PrintT(\"y0\")\nY1 == Y0 /\\ PrintT(\"y1\")")],
        cfg: "",
        tlc: Answer::Passed,
        prints: &["\"y0\"", "\"y1\"", "\"y0\"", "\"w0\"", "\"y1\"", "\"y0\""],
        engines: Engines::Every,
    },
}
