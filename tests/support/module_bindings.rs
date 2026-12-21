//! Single-state module checks run through both the interpreter and the CPU front ends

#[derive(Clone, Copy, Debug)]
pub enum Outcome {
    Pass,
    PassJava,
    InitialViolation,
    InfiniteArgument,
    ConfigError,
}

/// Each model stutters and each initial violation has x = 200
pub fn cases(mut run: impl FnMut(&str, &str, &str, &str, &str, Outcome)) {
    use Outcome::{ConfigError, InitialViolation, Pass};
    let mut holds = |body: &str, z: &str, binding: &str, want| {
        let m = format!("---- MODULE M ----\n{body}\nNext == UNCHANGED x\n====\n");
        let z = format!("---- MODULE Z ----\n{z}\n====\n");
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT {binding}\n");
        run(body, &m, &cfg, &z, "---- MODULE B ----\n====\n", want);
    };
    for binding in ["Foo <- [Z] Bar", "Foo = [Z] 2"] {
        holds(
            "EXTENDS Z\nVARIABLE x\nFoo == 99\nBar == 2\nInit == x = Out\nInv == x = 2",
            "LOCAL Foo == 1\nOut == Foo",
            binding,
            Pass,
        );
    }
    holds(
        "EXTENDS Naturals, Z\nVARIABLE x\nSmall == {0,1}\nFoo == 200 \\in Nat\nInit == x = 0\nInv == InZ /\\ ~Foo",
        "LOCAL INSTANCE Naturals\nLOCAL Foo == 200 \\in Nat\nInZ == Foo",
        "Nat <- Small",
        Pass,
    );
    for import in ["EXTENDS", "INSTANCE"] {
        holds(
            &format!(
                "{import} Naturals\n---- MODULE Z ----\nLOCAL INSTANCE Naturals\nInZ(v) == v \\in Nat\n====\nQ == INSTANCE Z\nVARIABLE x\nSmall == {{0,1}}\nInit == x = 200\nInv == ~Q!InZ(x)"
            ),
            "",
            "Nat <- Small",
            Pass,
        );
    }
    holds(
        "EXTENDS Z\nVARIABLE x\nSetToBag(s) == 999\nMySetToBag(s) == 888\nInit == x = InZ({1})\nInv == x = [i \\in {1} |-> 1]",
        "I == INSTANCE Bags\nInZ(s) == I!SetToBag(s)",
        "SetToBag <- MySetToBag",
        Outcome::PassJava,
    );
    holds(
        "VARIABLE x\nI == INSTANCE Bags\nF(s) == 999\nInit == x = F({1})\nInv == x = [i \\in {1} |-> 1]",
        "",
        "F <- SetToBag",
        Outcome::PassJava,
    );
    holds(
        "EXTENDS Bags\nVARIABLE x\nEmpty(s) == {}\nInit == x = BagToSet(SetToBag({1}))\nInv == x = {}",
        "",
        "BagToSet <- Empty",
        Pass,
    );
    holds(
        "EXTENDS Naturals, Z\nVARIABLE x\nLeft(a,b) == a\nInit == x = Add(1,2)\nInv == x = 1",
        "EXTENDS Naturals\nAdd(a,b) == a + b",
        "+ <- [Z] Left",
        Pass,
    );
    run(
        "a local import keeps its own declaration beside an EXTENDS",
        "---- MODULE M ----\nEXTENDS B, Z\nVARIABLE x\nOther == 2\nInit == x = <<Foo, Out>>\nNext == UNCHANGED x\nInv == x = <<2, 1>>\n====\n",
        "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT Foo <- Other\n",
        "---- MODULE Z ----\nLOCAL INSTANCE B\nOut == Foo\n====\n",
        "---- MODULE B ----\nFoo == 1\n====\n",
        Pass,
    );
    let parameter = "CONSTANT S\nHas(v) == v \\in S";
    let nat = "CONSTANT Nat\nHas(v) == v \\in Nat";
    let local = "LOCAL INSTANCE Naturals";
    let member = "InZ(v) == v \\in Nat";
    let standard = "EXTENDS Naturals, Z\nVARIABLE x";
    for (binding, missing) in [
        ("Nat = {0, 1}", InitialViolation),
        ("Nat <- Small", ConfigError),
    ] {
        let cfg = format!("INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTANT {binding}\n");
        let mut check = |case: &str,
                         header: &str,
                         z: &str,
                         b: &str,
                         inv: &str,
                         extra: &str,
                         want| {
            let root = format!(
                "---- MODULE M ----\n{header}\nSmall == {{0, 1}}\nInit == x = 200\nNext == UNCHANGED x\n{inv}\n====\n"
            );
            let z = format!("---- MODULE Z ----\n{z}\n====\n");
            let b = format!("---- MODULE B ----\n{b}\n====\n");
            run(
                &format!("{case}, {binding}"),
                &root,
                &format!("{cfg}{extra}"),
                &z,
                &b,
                want,
            );
        };
        let inv = "Inv == ~InZ(x)";
        check(
            "formal",
            standard,
            &format!("F(Nat, v) == v \\in Nat\n{local}\nInZ(v) == F({{0}}, v)"),
            parameter,
            inv,
            "",
            Pass,
        );
        check(
            "parameter",
            standard,
            &format!("I(Nat) == INSTANCE B WITH S <- Nat\n{local}\nInZ(v) == I({{0}})!Has(v)"),
            parameter,
            inv,
            "",
            Pass,
        );
        for (case, body, target) in [
            ("constant", nat, "Nat"),
            (
                "definition",
                "CONSTANT S\nNat == S\nHas(v) == v \\in Nat",
                "S",
            ),
        ] {
            check(
                case,
                standard,
                &format!("{local}\nI == INSTANCE B WITH {target} <- {{0}}\n{member} /\\ ~I!Has(v)"),
                body,
                inv,
                "",
                InitialViolation,
            );
        }
        check(
            "inner",
            standard,
            &format!(
                "{local}\n---- MODULE Inner ----\nHas(v) == v \\in Nat\n====\nI == INSTANCE Inner\nInZ(v) == I!Has(v)"
            ),
            parameter,
            inv,
            "",
            InitialViolation,
        );
        check(
            "missing",
            "EXTENDS Z\nVARIABLE x",
            &format!("{local}\n{member}"),
            parameter,
            inv,
            "",
            missing,
        );
        check(
            "implicit",
            standard,
            &format!("{local}\nI == INSTANCE B\nInZ(v) == I!Has(v)"),
            nat,
            inv,
            "",
            Outcome::InfiniteArgument,
        );
        for (import, want) in [
            (local, Outcome::InfiniteArgument),
            ("EXTENDS Naturals", Pass),
        ] {
            check(
                import,
                standard,
                &format!("{import}\nI == INSTANCE B WITH S <- Nat\nInZ(v) == I!Has(v)"),
                parameter,
                inv,
                "",
                want,
            );
        }
        check(
            "both",
            standard,
            &format!("{local}\n{member}"),
            parameter,
            "Other == {0}\nInv == InZ(x)",
            "CONSTANT Nat <- [Z] Other\n",
            InitialViolation,
        );
        check(
            "distinct",
            standard,
            &format!("{local}\n{member}"),
            parameter,
            "Large == {200}\nInv == InZ(x) /\\ ~(x \\in Nat)",
            "CONSTANT Nat <- [Z] Large\n",
            Pass,
        );
        check(
            "written",
            "EXTENDS Naturals, Z",
            &format!("VARIABLE x\n{local}\nLarge == x \\in Nat"),
            parameter,
            "Alias == FALSE\nNever == x # x\nInv == Alias /\\ ~Large",
            "CONSTANT Alias <- Large\nCONSTANT Large <- [Z] Never\n",
            Pass,
        );
    }
}
