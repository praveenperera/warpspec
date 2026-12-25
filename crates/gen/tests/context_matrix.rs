//! Composable Context × Operator parity matrix harness
//!
//! Proves the core compiler soundness invariant across every `(context, probe)` cell: whenever
//! `pipeline::compile` compiles a spec (with real hints or with `misguess` wrong hints), raw LIR,
//! optimized LIR, the LIR interpreter, and Cranelift MUST either produce the exact same verdict,
//! error class, and `(distinct, generated, depth)` counts as the reference interpreter, OR
//! decline/stop cleanly without producing a wrong answer.
//!
//! Error-class coverage matches TLC's and the ABI's granularity: `Next`, `CONSTRAINT`,
//! `ACTION_CONSTRAINT`, `VIEW`, and `Init` `VIEW` check exact `Core` vs `Module`/`Assert` fault
//! class, while `INVARIANT` checks `Violated` vs `EvalError` vs `Overflow` (matching TLC's uniform
//! exit-75 invariant evaluation error and `INV_EVAL_ERROR` ABI)

#[path = "support/parity.rs"]
mod parity;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use parity::{Case, Outcome, on_checker_stack};

/// Helper module used by `INSTANCE` contexts so two operators share one substituted expression
const HELPER_MODULE: &str = "\
CONSTANT P
UseA == P
UseB == <<P>>[1]";

/// One operator or error-class probe parameterized by an integer state expression `p` (0 = safe
/// baseline value, 1 = active/error-triggering value)
#[derive(Clone, Copy)]
struct Probe {
    name: &'static str,
    /// Minimal `EXTENDS` list needed by this probe (keeps SANY startup fast across hundreds of cells)
    extends: &'static str,
    /// Optional helper operator definition needed by this probe (e.g. predicate for `SelectSeq`)
    helper: &'static str,
    /// Expression template with `{p}` replaced by the context's state/binder expression
    expr: &'static str,
    /// Predicate template with `{r}` replaced by the evaluated probe value (or binding name)
    test: &'static str,
    /// Alternate-shape value used in `IfMixed` to exercise narrowing / mixed-form `IF` arms
    mixed_alt: &'static str,
}

impl Probe {
    fn expr(&self, p: &str) -> String {
        self.expr.replace("{p}", p)
    }

    fn test(&self, r: &str) -> String {
        self.test.replace("{r}", r)
    }

    fn pred(&self, p: &str) -> String {
        self.test(&format!("({})", self.expr(p)))
    }
}

/// All 9 context categories and their sub-variants
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Context {
    // 1. Direct Next & Direct INVARIANT
    DirectNext,
    DirectInv,
    DirectInvAll,
    // 2. LET binding
    LetSingle,
    LetRepeated,
    LetShadowed,
    LetDependent,
    LetInv,
    // 3. Operator argument
    OpSingle,
    OpRepeated,
    OpUnused,
    OpShadowed,
    // 4. IF branch
    IfTaken,
    IfUntaken,
    IfMixed,
    // 5. Quantifier binders
    QuantNested,
    QuantCommaForall,
    QuantCommaExists,
    // 6. INSTANCE with substitutions
    InstanceTop,
    InstanceLet,
    // 7. Pruned successor
    PrunedFalseBefore,
    PrunedFalseAfter,
    PrunedConstraint,
    PrunedActionConstraint,
    // 8. VIEW
    ViewMerge,
    ViewInit,
    // 9. Primed vs unprimed / Init vs Next
    InInit,
    InNextPrimed,
}

impl Context {
    const ALL: &'static [Self] = &[
        Self::DirectNext,
        Self::DirectInv,
        Self::DirectInvAll,
        Self::LetSingle,
        Self::LetRepeated,
        Self::LetShadowed,
        Self::LetDependent,
        Self::LetInv,
        Self::OpSingle,
        Self::OpRepeated,
        Self::OpUnused,
        Self::OpShadowed,
        Self::IfTaken,
        Self::IfUntaken,
        Self::IfMixed,
        Self::QuantNested,
        Self::QuantCommaForall,
        Self::QuantCommaExists,
        Self::InstanceTop,
        Self::InstanceLet,
        Self::PrunedFalseBefore,
        Self::PrunedFalseAfter,
        Self::PrunedConstraint,
        Self::PrunedActionConstraint,
        Self::ViewMerge,
        Self::ViewInit,
        Self::InInit,
        Self::InNextPrimed,
    ];

    /// Additional context sub-variants beyond [`Self::CANONICAL`], covering every remaining
    /// variation of all 9 context categories with no duplicate `(context, probe)` work
    const EXTRA: &'static [Self] = &[
        Self::DirectInvAll,
        Self::LetSingle,
        Self::LetShadowed,
        Self::LetDependent,
        Self::LetInv,
        Self::OpSingle,
        Self::OpUnused,
        Self::OpShadowed,
        Self::IfTaken,
        Self::IfUntaken,
        Self::QuantNested,
        Self::QuantCommaForall,
        Self::InstanceLet,
        Self::PrunedFalseBefore,
        Self::PrunedFalseAfter,
        Self::PrunedActionConstraint,
        Self::ViewInit,
        Self::InInit,
    ];

    /// One canonical representative context per category (plus DirectInv so both Next and INVARIANT
    /// are crossed with every single probe)
    const CANONICAL: &'static [Self] = &[
        Self::DirectNext,
        Self::DirectInv,
        Self::LetRepeated,
        Self::OpRepeated,
        Self::IfMixed,
        Self::QuantCommaExists,
        Self::InstanceTop,
        Self::PrunedConstraint,
        Self::ViewMerge,
        Self::InNextPrimed,
    ];

    fn name(self) -> &'static str {
        match self {
            Self::DirectNext => "DirectNext",
            Self::DirectInv => "DirectInv",
            Self::DirectInvAll => "DirectInvAll",
            Self::LetSingle => "LetSingle",
            Self::LetRepeated => "LetRepeated",
            Self::LetShadowed => "LetShadowed",
            Self::LetDependent => "LetDependent",
            Self::LetInv => "LetInv",
            Self::OpSingle => "OpSingle",
            Self::OpRepeated => "OpRepeated",
            Self::OpUnused => "OpUnused",
            Self::OpShadowed => "OpShadowed",
            Self::IfTaken => "IfTaken",
            Self::IfUntaken => "IfUntaken",
            Self::IfMixed => "IfMixed",
            Self::QuantNested => "QuantNested",
            Self::QuantCommaForall => "QuantCommaForall",
            Self::QuantCommaExists => "QuantCommaExists",
            Self::InstanceTop => "InstanceTop",
            Self::InstanceLet => "InstanceLet",
            Self::PrunedFalseBefore => "PrunedFalseBefore",
            Self::PrunedFalseAfter => "PrunedFalseAfter",
            Self::PrunedConstraint => "PrunedConstraint",
            Self::PrunedActionConstraint => "PrunedActionConstraint",
            Self::ViewMerge => "ViewMerge",
            Self::ViewInit => "ViewInit",
            Self::InInit => "InInit",
            Self::InNextPrimed => "InNextPrimed",
        }
    }

    fn build(self, probe: &Probe) -> Case {
        let name = format!("{}_{}", self.name(), probe.name);
        let head = if probe.helper.is_empty() {
            format!("EXTENDS {}\nVARIABLE x\n", probe.extends)
        } else {
            format!("EXTENDS {}\nVARIABLE x\n{}\n", probe.extends, probe.helper)
        };
        let (body, cfg, needs_helper) = match self {
            Self::DirectNext => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ ({}) /\\ x' = 2)",
                    probe.pred("x")
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::DirectInv => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == x = 0 /\\ x' = 1\n\
                     Inv == x = 0 \\/ ({})",
                    probe.pred("x")
                ),
                "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::DirectInvAll => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == x = 0 /\\ x' = 1\n\
                     Inv == (x = 0 /\\ (({e0}) = ({e0}))) \\/ (x = 1 /\\ ({p1}))",
                    e0 = probe.expr("x"),
                    p1 = probe.pred("x"),
                ),
                "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::LetSingle => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ (LET lv == {e} IN {t}) /\\ x' = 2)",
                    e = probe.expr("x"),
                    t = probe.test("lv"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::LetRepeated => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ (LET lv == {e} IN ({t}) /\\ (lv = lv)) /\\ x' = 2)",
                    e = probe.expr("x"),
                    t = probe.test("lv"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::LetShadowed => (
                // outer LET lk is passed into UseLet(lu), whose body introduces an inner LET lk
                format!(
                    "{head}\
                     UseLet(lu) == LET lk == 999 IN (lk = 999) /\\ ({t})\n\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ (LET lk == ({e}) IN UseLet(lk)) /\\ x' = 2)",
                    e = probe.expr("x"),
                    t = probe.test("lu"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::LetDependent => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ (LET la == {e} IN LET lb == <<la, x>> IN {t}) /\\ x' = 2)",
                    e = probe.expr("x"),
                    t = probe.test("lb[1]"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::LetInv => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == x = 0 /\\ x' = 1\n\
                     Inv == x = 0 \\/ (LET lv == {e} IN ({t}) /\\ (lv = lv))",
                    e = probe.expr("x"),
                    t = probe.test("lv"),
                ),
                "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::OpSingle => (
                format!(
                    "{head}\
                     Use1(oa) == {t}\n\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ Use1({e}) /\\ x' = 2)",
                    e = probe.expr("x"),
                    t = probe.test("oa"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::OpRepeated => (
                format!(
                    "{head}\
                     Use2(oa) == ({t}) /\\ (oa = oa)\n\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ Use2({e}) /\\ x' = 2)",
                    e = probe.expr("x"),
                    t = probe.test("oa"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::OpUnused => (
                format!(
                    "{head}\
                     Ignore(oa) == TRUE\n\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ Ignore({e}) /\\ x' = 2)",
                    e = probe.expr("x"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::OpShadowed => (
                // caller binds ok; parameter ok in Shadow(ok, ou) shadows caller's ok while ou carries it
                format!(
                    "{head}\
                     Shadow(ok, ou) == (ok = 999) /\\ ({t})\n\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ (LET ok == ({e}) IN Shadow(999, ok)) /\\ x' = 2)",
                    e = probe.expr("x"),
                    t = probe.test("ou"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::IfTaken => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ (IF x = 1 THEN ({p}) ELSE TRUE) /\\ x' = 2)",
                    p = probe.pred("x"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::IfUntaken => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ (IF x = 99 THEN ({p}) ELSE TRUE) /\\ x' = 2)",
                    p = probe.pred("x"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::IfMixed => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == x = 0 /\\ x' = 1\n\
                     Inv == LET mr == IF x = 0 THEN {alt} ELSE ({e}) IN\n\
                            IF x = 0 THEN mr = {alt} ELSE ({t})",
                    alt = probe.mixed_alt,
                    e = probe.expr("x"),
                    t = probe.test("mr"),
                ),
                "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::QuantNested => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ (\\A qi \\in {{x}} : \\E qj \\in {{0, qi}} : qj = x /\\ ({p})) /\\ x' = 2)",
                    p = probe.pred("qj"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::QuantCommaForall => (
                // comma-separated `\A qk \in {0}, qy \in {qu}` where `qu` carries caller's outer `qk`
                format!(
                    "{head}\
                     QuantA(qu) == \\A qk \\in {{0}}, qy \\in {{qu}} : (qk = 0) /\\ (qy = 1 => ({p}))\n\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ (LET qk == x IN QuantA(qk)) /\\ x' = 2)",
                    p = probe.pred("qy"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::QuantCommaExists => (
                // comma-separated `\E qk \in {0}, qy \in {qu}` where `qu` carries caller's outer `qk`
                format!(
                    "{head}\
                     QuantE(qu) == \\E qk \\in {{0}}, qy \\in {{qu}} : (qk = 0) /\\ (qy = 1) /\\ ({p})\n\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ (LET qk == x IN QuantE(qk)) /\\ x' = 2)",
                    p = probe.pred("qy"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::InstanceTop => (
                format!(
                    "{head}\
                     M == INSTANCE Helper WITH P <- ({e})\n\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ ({t}) /\\ (M!UseA = M!UseB) /\\ x' = 2)",
                    e = probe.expr("x"),
                    t = probe.test("M!UseA"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                true,
            ),
            Self::InstanceLet => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ (LET M == INSTANCE Helper WITH P <- ({e}) IN ({t}) /\\ (M!UseA = M!UseB)) /\\ x' = 2)",
                    e = probe.expr("x"),
                    t = probe.test("M!UseA"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                true,
            ),
            Self::PrunedFalseBefore => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ FALSE /\\ ({p}) /\\ x' = 2)",
                    p = probe.pred("x"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::PrunedFalseAfter => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == (x = 0 /\\ x' = 1) \\/ (x = 1 /\\ ({p}) /\\ FALSE /\\ x' = 2)",
                    p = probe.pred("x"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::PrunedConstraint => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == x = 0 /\\ x' = 1\n\
                     C == x = 0 \\/ ({p})",
                    p = probe.pred("x"),
                ),
                "INIT Init\nNEXT Next\nCONSTRAINT C\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::PrunedActionConstraint => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == x = 0 /\\ x' = 1\n\
                     AC == x' = 0 \\/ ({p})",
                    p = probe.pred("x'"),
                ),
                "INIT Init\nNEXT Next\nACTION_CONSTRAINT AC\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::ViewMerge => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == x < 2 /\\ x' = x + 1\n\
                     V == IF x = 0 THEN <<0, ({e0})>> ELSE <<1, ({e1})>>",
                    e0 = probe.expr("0"),
                    e1 = probe.expr("(IF x = 2 THEN 1 ELSE x)"),
                ),
                "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::ViewInit => (
                format!(
                    "{head}\
                     Init == x = 1\n\
                     Next == UNCHANGED x\n\
                     V == ({e})",
                    e = probe.expr("x"),
                ),
                "INIT Init\nNEXT Next\nVIEW V\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::InInit => (
                format!(
                    "{head}\
                     Init == x \\in {{0, 1}} /\\ (x = 0 \\/ ({p}))\n\
                     Next == UNCHANGED x",
                    p = probe.pred("x"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
            Self::InNextPrimed => (
                format!(
                    "{head}\
                     Init == x = 0\n\
                     Next == x = 0 /\\ x' = 1 /\\ ({p})",
                    p = probe.pred("x'"),
                ),
                "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n",
                false,
            ),
        };
        if needs_helper {
            Case::with_modules(&name, &[(&name, &body), ("Helper", HELPER_MODULE)], cfg)
        } else {
            Case::new(&name, &body, cfg)
        }
    }
}

// ---------------------------------------------------------------------------
// Operator & error-class probes
// ---------------------------------------------------------------------------

/// Core vs standard-module error classification probes (Sequences, FiniteSets, Bags, BagsExt)
const STD_MODULE_PROBES: &[Probe] = &[
    Probe {
        name: "LenValid",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Len(IF {p} = 0 THEN <<1>> ELSE <<1, 2>>)",
        test: "{r} = 2",
        mixed_alt: "{0}",
    },
    Probe {
        name: "LenWrongType",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Len(IF {p} = 0 THEN <<1>> ELSE 1)",
        test: "{r} = 1",
        mixed_alt: "{0}",
    },
    Probe {
        name: "HeadValid",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Head(IF {p} = 0 THEN <<1>> ELSE <<2, 3>>)",
        test: "{r} = 2",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "HeadEmpty",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Head(IF {p} = 0 THEN <<1>> ELSE <<>>)",
        test: "{r} = 1",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "HeadWrongType",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Head(IF {p} = 0 THEN <<1>> ELSE 1)",
        test: "{r} = 1",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "TailValid",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Tail(IF {p} = 0 THEN <<1, 2>> ELSE <<1, 2, 3>>)",
        test: "{r} = <<2, 3>>",
        mixed_alt: "{0}",
    },
    Probe {
        name: "TailEmpty",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Tail(IF {p} = 0 THEN <<1, 2>> ELSE <<>>)",
        test: "{r} = <<>>",
        mixed_alt: "{0}",
    },
    Probe {
        name: "SubSeqValid",
        extends: "Integers, Sequences",
        helper: "",
        expr: "SubSeq(<<1, 2, 3>>, 1, {p} + 1)",
        test: "{r} = <<1, 2>>",
        mixed_alt: "{0}",
    },
    Probe {
        name: "SubSeqOutOfRange",
        extends: "Integers, Sequences",
        helper: "",
        expr: "SubSeq(<<1, 2>>, 1, IF {p} = 0 THEN 2 ELSE 5)",
        test: "{r} = <<1, 2>>",
        mixed_alt: "{0}",
    },
    Probe {
        name: "SubSeqEmptyBounds",
        extends: "Integers, Sequences",
        helper: "",
        expr: "SubSeq(<<1, 2>>, {p} + 1, 1)",
        test: "{r} = <<>>",
        mixed_alt: "{0}",
    },
    Probe {
        name: "AppendValid",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Append(<<1>>, {p} + 1)",
        test: "{r} = <<1, 2>>",
        mixed_alt: "{0}",
    },
    Probe {
        name: "AppendWrongType",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Append(IF {p} = 0 THEN <<1>> ELSE 1, 2)",
        test: "{r} = <<1, 2>>",
        mixed_alt: "{0}",
    },
    Probe {
        name: "CardinalityValid",
        extends: "Integers, FiniteSets",
        helper: "",
        expr: "Cardinality(IF {p} = 0 THEN {1} ELSE {1, 2})",
        test: "{r} = 2",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "CardinalityWrongType",
        extends: "Integers, FiniteSets",
        helper: "",
        expr: "Cardinality(IF {p} = 0 THEN {1} ELSE 1)",
        test: "{r} = 1",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "SetToBagValid",
        extends: "Integers, Bags",
        helper: "",
        expr: "SetToBag(IF {p} = 0 THEN {1} ELSE {1, 2})",
        test: "CopiesIn(2, {r}) = 1",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "SetToBagWrongType",
        extends: "Integers, Bags",
        helper: "",
        expr: "SetToBag(IF {p} = 0 THEN {1} ELSE 1)",
        test: "CopiesIn(1, {r}) = 1",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "BagToSetValid",
        extends: "Integers, Bags",
        helper: "",
        expr: "BagToSet(SetToBag(IF {p} = 0 THEN {1} ELSE {1, 2}))",
        test: "{r} = {1, 2}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "BagToSetWrongType",
        extends: "Integers, Bags",
        helper: "",
        expr: "BagToSet(IF {p} = 0 THEN SetToBag({1}) ELSE 1)",
        test: "{r} = {1}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "BagCardinalityValid",
        extends: "Integers, Bags",
        helper: "",
        expr: "BagCardinality(SetToBag(IF {p} = 0 THEN {1} ELSE {1, 2}))",
        test: "{r} = 2",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "BagCardinalityWrongType",
        extends: "Integers, Bags",
        helper: "",
        expr: "BagCardinality(IF {p} = 0 THEN SetToBag({1}) ELSE 1)",
        test: "{r} = 1",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "CopiesInValid",
        extends: "Integers, Bags",
        helper: "",
        expr: "CopiesIn(1, SetToBag(IF {p} = 0 THEN {2} ELSE {1, 2}))",
        test: "{r} = 1",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "CopiesInWrongType",
        extends: "Integers, Bags",
        helper: "",
        expr: "CopiesIn(1, IF {p} = 0 THEN SetToBag({1}) ELSE 1)",
        test: "{r} = 1",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "BagAddValid",
        extends: "Integers, Bags, BagsExt",
        helper: "",
        expr: "BagAdd(SetToBag({1}), {p} + 1)",
        test: "CopiesIn(2, {r}) = 1",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "BagAddWrongType",
        extends: "Integers, Bags, BagsExt",
        helper: "",
        expr: "BagAdd(IF {p} = 0 THEN SetToBag({1}) ELSE 1, 2)",
        test: "CopiesIn(2, {r}) = 1",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "SelectSeqValid",
        extends: "Integers, Sequences",
        helper: "IsPos(k) == k > 0",
        expr: "SelectSeq(IF {p} = 0 THEN <<0>> ELSE <<0, 1, 2>>, IsPos)",
        test: "{r} = <<1, 2>>",
        mixed_alt: "{0}",
    },
    Probe {
        name: "SelectSeqWrongType",
        extends: "Integers, Sequences",
        helper: "IsPos(k) == k > 0",
        expr: "SelectSeq(IF {p} = 0 THEN <<1>> ELSE 1, IsPos)",
        test: "{r} = <<1>>",
        mixed_alt: "{0}",
    },
    Probe {
        name: "SelectSeqEmpty",
        extends: "Integers, Sequences",
        helper: "IsPos(k) == k > 0",
        expr: "SelectSeq(IF {p} = 0 THEN <<1>> ELSE <<>>, IsPos)",
        test: "{r} = <<>>",
        mixed_alt: "{0}",
    },
];

/// Set & mixed-kind operation probes
const SET_MIXED_PROBES: &[Probe] = &[
    Probe {
        name: "EqSameKind",
        extends: "Integers",
        helper: "",
        expr: "{1, {p} + 1} = {{p} + 1, 1}",
        test: "{r}",
        mixed_alt: "{0}",
    },
    Probe {
        name: "EqMixedKind",
        extends: "Integers",
        helper: "",
        expr: "(IF {p} = 0 THEN 1 ELSE \"a\") = 1",
        test: "~({r})",
        mixed_alt: "{0}",
    },
    Probe {
        name: "EqViolates",
        extends: "Integers",
        helper: "",
        expr: "{1, {p}} = {1, 2}",
        test: "{r}",
        mixed_alt: "{0}",
    },
    Probe {
        name: "InValid",
        extends: "Integers",
        helper: "",
        expr: "{p} \\in {0, 1}",
        test: "{r}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "InWrongType",
        extends: "Integers",
        helper: "",
        expr: "{p} \\in (IF {p} = 0 THEN {0} ELSE 2)",
        test: "{r}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "InMixedKind",
        extends: "Integers",
        helper: "",
        expr: "(IF {p} = 0 THEN 1 ELSE \"a\") \\in {1, 2}",
        test: "~({r})",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "SubseteqValid",
        extends: "Integers",
        helper: "",
        expr: "{{p}} \\subseteq {0, 1}",
        test: "{r}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "SubseteqWrongType",
        extends: "Integers",
        helper: "",
        expr: "(IF {p} = 0 THEN {0} ELSE 1) \\subseteq {0, 1}",
        test: "{r}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "SetCupCapDiff",
        extends: "Integers",
        helper: "",
        expr: "(({0} \\cup {{p}, 2}) \\cap {1, 2}) \\ {2}",
        test: "{r} = {1}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "LazySetOps",
        extends: "Integers",
        helper: "",
        expr: "((1..({p} + 1)) \\cup {3}) \\cap {2, 3}",
        test: "{r} = {2, 3}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "BigUnionValid",
        extends: "Integers",
        helper: "",
        expr: "UNION (IF {p} = 0 THEN {{0}} ELSE {{1}, {2}})",
        test: "{r} = {1, 2}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "SubsetValid",
        extends: "Integers, FiniteSets",
        helper: "",
        expr: "SUBSET (IF {p} = 0 THEN {} ELSE {1})",
        test: "Cardinality({r}) = 2",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "CrossValid",
        extends: "Integers",
        helper: "",
        expr: "{0} \\X {{p}}",
        test: "{r} = {<<0, 1>>}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "CrossWrongType",
        extends: "Integers",
        helper: "",
        expr: "(IF {p} = 0 THEN {0} ELSE 1) \\X {2}",
        test: "{r} = {<<0, 2>>}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "RecordSetValid",
        extends: "Integers",
        helper: "",
        expr: "[a |-> {p}, b |-> 1] \\in [a : {0, 1}, b : {1}]",
        test: "{r}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "FuncSetValid",
        extends: "Integers",
        helper: "",
        expr: "[k \\in {1} |-> {p}] \\in [{1} -> {0, 1}]",
        test: "{r}",
        mixed_alt: "<<0>>",
    },
];

/// Arithmetic, indexing, EXCEPT, DOMAIN, and CHOOSE probes
const ARITH_INDEX_PROBES: &[Probe] = &[
    Probe {
        name: "ArithValid",
        extends: "Integers",
        helper: "",
        expr: "(({p} + 5) * 2 - 3) \\div 3 + (7 % ({p} + 2))",
        test: "{r} = 4",
        mixed_alt: "{0}",
    },
    Probe {
        name: "ArithViolates",
        extends: "Integers",
        helper: "",
        expr: "{p} + 1",
        test: "{r} = 1",
        mixed_alt: "{0}",
    },
    Probe {
        name: "RangeValid",
        extends: "Integers",
        helper: "",
        expr: "1..({p} + 1)",
        test: "{r} = {1, 2}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "DivByZero",
        extends: "Integers",
        helper: "",
        expr: "1 \\div (1 - {p})",
        test: "{r} = 1",
        mixed_alt: "{0}",
    },
    Probe {
        name: "ModByZero",
        extends: "Integers",
        helper: "",
        expr: "1 % (1 - {p})",
        test: "{r} = 0",
        mixed_alt: "{0}",
    },
    Probe {
        name: "ArithWrongType",
        extends: "Integers",
        helper: "",
        expr: "(IF {p} = 0 THEN 1 ELSE \"a\") + 1",
        test: "{r} = 2",
        mixed_alt: "{0}",
    },
    Probe {
        name: "FnApplyOutOfDomain",
        extends: "Integers",
        helper: "",
        expr: "([i \\in {0} |-> i + 1])[{p}]",
        test: "{r} = 1",
        mixed_alt: "{0}",
    },
    Probe {
        name: "SeqIndexOutOfDomain",
        extends: "Integers",
        helper: "",
        expr: "<<10>>[{p} + 1]",
        test: "{r} = 10",
        mixed_alt: "{0}",
    },
    Probe {
        name: "ExceptValid",
        extends: "Integers",
        helper: "",
        expr: "[[a |-> 0, b |-> 1] EXCEPT !.a = {p} + 2].a",
        test: "{r} = 3",
        mixed_alt: "{0}",
    },
    Probe {
        name: "ExceptWrongKind",
        extends: "Integers",
        helper: "",
        expr: "[(IF {p} = 0 THEN [a |-> 0] ELSE 1) EXCEPT !.a = 2]",
        test: "{r}.a = 2",
        mixed_alt: "{0}",
    },
    Probe {
        name: "DomainValid",
        extends: "Integers",
        helper: "",
        expr: "DOMAIN (IF {p} = 0 THEN <<1>> ELSE <<1, 2>>)",
        test: "{r} = {1, 2}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "DomainWrongType",
        extends: "Integers",
        helper: "",
        expr: "DOMAIN (IF {p} = 0 THEN <<1>> ELSE 1)",
        test: "{r} = {1}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "ChooseMatch",
        extends: "Integers",
        helper: "",
        expr: "CHOOSE v \\in {0, 1, 2} : v = {p} + 1",
        test: "{r} = 2",
        mixed_alt: "{0}",
    },
    Probe {
        name: "ChooseNoWitness",
        extends: "Integers",
        helper: "",
        expr: "CHOOSE v \\in {0, 1} : v = (IF {p} = 0 THEN 0 ELSE 9)",
        test: "{r} = 0",
        mixed_alt: "{0}",
    },
];

/// Short-circuit and evaluation-order probes
const SHORT_CIRCUIT_PROBES: &[Probe] = &[
    Probe {
        name: "AndShortCircuit",
        extends: "Integers",
        helper: "",
        expr: "({p} = 0) /\\ (1 \\div (1 - {p}) = 1)",
        test: "~({r})",
        mixed_alt: "{0}",
    },
    Probe {
        name: "AndReachedError",
        extends: "Integers",
        helper: "",
        expr: "(1 \\div (1 - {p}) = 1) /\\ ({p} = 0)",
        test: "{r}",
        mixed_alt: "{0}",
    },
    Probe {
        name: "OrShortCircuit",
        extends: "Integers",
        helper: "",
        expr: "({p} = 1) \\/ (1 \\div (1 - {p}) = 1)",
        test: "{r}",
        mixed_alt: "{0}",
    },
    Probe {
        name: "OrReachedError",
        extends: "Integers",
        helper: "",
        expr: "(1 \\div (1 - {p}) = 1) \\/ ({p} = 1)",
        test: "{r}",
        mixed_alt: "{0}",
    },
    Probe {
        name: "ImpliesShortCircuit",
        extends: "Integers",
        helper: "",
        expr: "({p} = 0) => (1 \\div (1 - {p}) = 1)",
        test: "{r}",
        mixed_alt: "{0}",
    },
    Probe {
        name: "ImpliesReachedError",
        extends: "Integers",
        helper: "",
        expr: "({p} = 1) => (1 \\div (1 - {p}) = 1)",
        test: "{r}",
        mixed_alt: "{0}",
    },
    Probe {
        name: "IfShortCircuit",
        extends: "Integers",
        helper: "",
        expr: "IF {p} = 1 THEN 1 ELSE 1 \\div (1 - {p})",
        test: "{r} = 1",
        mixed_alt: "{0}",
    },
    Probe {
        name: "IfReachedError",
        extends: "Integers",
        helper: "",
        expr: "IF {p} = 0 THEN 1 ELSE 1 \\div (1 - {p})",
        test: "{r} = 1",
        mixed_alt: "{0}",
    },
    Probe {
        name: "ExistsShortCircuit",
        extends: "Integers",
        helper: "",
        expr: "\\E k \\in {0, 1} : k = 0 \\/ (1 \\div (1 - {p}) = 1)",
        test: "{r}",
        mixed_alt: "{0}",
    },
    Probe {
        name: "ExistsReachedError",
        extends: "Integers",
        helper: "",
        expr: "\\E k \\in {0, 1} : k = 1 /\\ (1 \\div (1 - {p}) = 1)",
        test: "{r}",
        mixed_alt: "{0}",
    },
    Probe {
        name: "ForallShortCircuit",
        extends: "Integers",
        helper: "",
        expr: "\\A k \\in {0, 1} : k = 1 /\\ (1 \\div (1 - {p}) = 1)",
        test: "~({r})",
        mixed_alt: "{0}",
    },
    Probe {
        name: "ForallReachedError",
        extends: "Integers",
        helper: "",
        expr: "\\A k \\in {0, 1} : k = 0 => (1 \\div (1 - {p}) = 1)",
        test: "{r}",
        mixed_alt: "{0}",
    },
];

/// Probes that expose confirmed pre-existing `master` bugs (verified against `tools/tla2tools.jar`):
///
/// 1. `SubsetWrongType` (`Cardinality(SUBSET (IF x = 0 THEN {} ELSE 1)) = 1`):
///    - TLC (`tla2tools.jar`): exit 75 (`Core` `RuntimeException`), counts `(2, 2, 2)`.
///    - Interpreter (`warpspec-interp`): `NextError { cause: Eval }` (`RaisedKind::Core`), `(2, 2, 2)`.
///    - Compiled (`warpspec-gen`): `NextError(FaultKind::ModuleError)` (`RaisedKind::Module`, exit 255)
///      across `DirectNext`, `LetRepeated`, `OpRepeated`, `QuantCommaExists`, `InstanceTop` because
///      `whole_power` calls `no_more_than` -> `cardinality` with hardcoded `FaultCause::ModuleError`
///      before `ArenaOp::Power`.
///
/// 2. `SetCupWrongType` (`({0} \cup (IF x = 0 THEN {1} ELSE 2)) = {0, 1}`):
///    - TLC (`tla2tools.jar`): exit 75 (`Core`) in `Next`, exit 76 (`InvariantError`) in `Inv`, `(2, 2, 2)`.
///    - Interpreter (`warpspec-interp`): `End::Refused`.
///    - Compiled (`warpspec-gen`): `NextError(FaultKind::ModuleError)` (wrong vs both TLC exit 75 and
///      interpreter refusal; same `no_more_than` -> `cardinality` `ModuleError` bug in `set_op`) in
///      `Next`, and `InvariantError("Inv")` in `Inv` (disagrees with interpreter refusal).
///
/// 3. `BigUnionWrongType` (`(UNION (IF x = 0 THEN {{0}} ELSE {1})) = {0}`):
///    - TLC (`tla2tools.jar`): exit 75 (`Core`) in `Next`, exit 76 (`InvariantError`) in `Inv`, `(2, 2, 2)`.
///    - Interpreter (`warpspec-interp`): `End::Refused`.
///    - Compiled (`warpspec-gen`): `NextError(FaultKind::EvalError)` in `Next` and `InvariantError("Inv")`
///      in `Inv` (disagrees with interpreter refusal).
///
/// 4. `BigUnionNonSetWrongType` (`(UNION (IF x = 0 THEN {{0}} ELSE 1)) = {0}`):
///    - TLC (`tla2tools.jar`): exit 75 (`Core`) in `Next`, exit 76 (`InvariantError`) in `Inv`, `(2, 2, 2)`.
///    - Compiled (`warpspec-gen`): `whole_union` calls `listed_most` -> `no_more_than` -> `cardinality`
///      with hardcoded `FaultCause::ModuleError` before `ArenaOp::Flatten`.
const KNOWN_MASTER_BUG_PROBES: &[Probe] = &[
    Probe {
        name: "SubsetWrongType",
        extends: "Integers, FiniteSets",
        helper: "",
        expr: "SUBSET (IF {p} = 0 THEN {} ELSE 1)",
        test: "Cardinality({r}) = 1",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "SetCupWrongType",
        extends: "Integers",
        helper: "",
        expr: "{0} \\cup (IF {p} = 0 THEN {1} ELSE 2)",
        test: "{r} = {0, 1}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "BigUnionWrongType",
        extends: "Integers",
        helper: "",
        expr: "UNION (IF {p} = 0 THEN {{0}} ELSE {1})",
        test: "{r} = {0}",
        mixed_alt: "<<0>>",
    },
    Probe {
        name: "BigUnionNonSetWrongType",
        extends: "Integers",
        helper: "",
        expr: "UNION (IF {p} = 0 THEN {{0}} ELSE 1)",
        test: "{r} = {0}",
        mixed_alt: "<<0>>",
    },
];

/// Cross-family probe sample run against every remaining context sub-variant in [`Context::EXTRA`]
const EXTRA_CONTEXT_PROBES: &[Probe] = &[
    STD_MODULE_PROBES[0],    // LenValid
    STD_MODULE_PROBES[3],    // HeadEmpty (module error)
    STD_MODULE_PROBES[14],   // SetToBagValid
    SET_MIXED_PROBES[2],     // EqViolates (clean violation/false)
    SET_MIXED_PROBES[7],     // SubseteqWrongType (core eval error)
    SET_MIXED_PROBES[9],     // LazySetOps
    ARITH_INDEX_PROBES[0],   // ArithValid
    ARITH_INDEX_PROBES[3],   // DivByZero (module error)
    ARITH_INDEX_PROBES[6],   // FnApplyOutOfDomain (core eval error)
    SHORT_CIRCUIT_PROBES[0], // AndShortCircuit
    SHORT_CIRCUIT_PROBES[1], // AndReachedError
];

#[derive(Default)]
struct MatrixStats {
    total: usize,
    settled: BTreeSet<String>,
    compiled_agreed: usize,
    declined: BTreeSet<String>,
    stopped: BTreeSet<String>,
    wrong: BTreeMap<String, String>,
}

fn diff_exact_set(
    label: &str,
    kind: &str,
    actual: &BTreeSet<String>,
    expected: &[&str],
) -> Option<String> {
    let mut expected_set = BTreeSet::new();
    for &item in expected {
        assert!(
            expected_set.insert(item.to_string()),
            "{label}: duplicate entry `{item}` in expected {kind} allowlist"
        );
    }
    assert!(
        expected.windows(2).all(|w| w[0] < w[1]),
        "{label}: expected {kind} allowlist must be strictly sorted"
    );
    if actual == &expected_set {
        return None;
    }
    let added: Vec<&str> = actual
        .difference(&expected_set)
        .map(String::as_str)
        .collect();
    let removed: Vec<&str> = expected_set
        .difference(actual)
        .map(String::as_str)
        .collect();
    let formatted: Vec<String> = actual.iter().map(|s| format!("{s:?}")).collect();
    Some(format!(
        "{label}: {kind} set changed (expected {}, got {})\n  unexpectedly {kind}: {added:?}\n  no longer {kind}: {removed:?}\n  actual sorted: [{}]",
        expected_set.len(),
        actual.len(),
        formatted.join(", ")
    ))
}

impl MatrixStats {
    fn run_cells(&mut self, contexts: &[Context], probes: &[Probe]) {
        for &ctx in contexts {
            for probe in probes {
                self.total += 1;
                let case = ctx.build(probe);
                let cell = format!("{}_{}", ctx.name(), probe.name);
                let (ran, verdict) = case.run_with_verdict();
                match &ran.compiled {
                    None => {
                        self.settled.insert(cell);
                    }
                    Some(Err(_)) => {
                        self.declined.insert(cell);
                    }
                    Some(Ok(model)) => {
                        match model.strict_outcome(&ran.reference, verdict.as_ref()) {
                            Outcome::Agrees => self.compiled_agreed += 1,
                            Outcome::Declined(_) => {
                                self.declined.insert(cell);
                            }
                            Outcome::Stopped => {
                                self.stopped.insert(cell);
                            }
                            Outcome::Wrong(why) => {
                                self.wrong.insert(cell, why);
                            }
                        }
                    }
                }
            }
        }
    }

    fn summary_line(&self, label: &str) -> String {
        let mut line = String::new();
        let _ = write!(
            line,
            "[{label}] total={} compiled_agreed={} settled={} declined={} stopped={} wrong={}",
            self.total,
            self.compiled_agreed,
            self.settled.len(),
            self.declined.len(),
            self.stopped.len(),
            self.wrong.len(),
        );
        line
    }

    fn assert_exact(&self, label: &str, expected_declined: &[&str], expected_stopped: &[&str]) {
        let line = self.summary_line(label);
        println!("{line}");
        assert!(
            self.wrong.is_empty(),
            "{label}: {} wrong cell(s):\n{}",
            self.wrong.len(),
            self.wrong
                .iter()
                .map(|(k, v)| format!("{k}: {v}"))
                .collect::<Vec<_>>()
                .join("\n")
        );
        assert!(
            self.settled.is_empty(),
            "{label}: unexpected startup-settled cells: {:?}",
            self.settled
        );
        let mut diffs = Vec::new();
        if let Some(d) = diff_exact_set(label, "declined", &self.declined, expected_declined) {
            diffs.push(d);
        }
        if let Some(d) = diff_exact_set(label, "stopped", &self.stopped, expected_stopped) {
            diffs.push(d);
        }
        assert!(diffs.is_empty(), "{}", diffs.join("\n"));
        assert_eq!(
            self.compiled_agreed + self.declined.len() + self.stopped.len(),
            self.total,
            "{label}: outcome accounting mismatch ({line})"
        );
    }

    fn assert_exact_with_known_wrong(
        &self,
        label: &str,
        expected_known_wrong: &[&str],
        expected_declined: &[&str],
        expected_stopped: &[&str],
    ) {
        let line = self.summary_line(label);
        println!("{line}");
        assert!(
            self.settled.is_empty(),
            "{label}: unexpected startup-settled cells: {:?}",
            self.settled
        );
        let actual_wrong: BTreeSet<String> = self.wrong.keys().cloned().collect();
        let mut diffs = Vec::new();
        if let Some(d) = diff_exact_set(label, "known_wrong", &actual_wrong, expected_known_wrong) {
            diffs.push(d);
        }
        if let Some(d) = diff_exact_set(label, "declined", &self.declined, expected_declined) {
            diffs.push(d);
        }
        if let Some(d) = diff_exact_set(label, "stopped", &self.stopped, expected_stopped) {
            diffs.push(d);
        }
        assert!(diffs.is_empty(), "{}", diffs.join("\n"));
        assert_eq!(
            self.compiled_agreed + self.declined.len() + self.stopped.len() + self.wrong.len(),
            self.total,
            "{label}: outcome accounting mismatch ({line})"
        );
    }
}

#[test]
fn seq_and_finiteset_error_class_matrix() {
    const EXPECTED_DECLINED: &[&str] = &["ViewMerge_AppendWrongType", "ViewMerge_HeadWrongType"];
    const EXPECTED_STOPPED: &[&str] = &["ViewMerge_CardinalityWrongType", "ViewMerge_LenWrongType"];
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(Context::CANONICAL, &STD_MODULE_PROBES[..14]);
        stats.assert_exact("seq_finiteset", EXPECTED_DECLINED, EXPECTED_STOPPED);
    });
}

#[test]
fn bags_and_selectseq_error_class_matrix() {
    const EXPECTED_DECLINED: &[&str] = &[
        "ViewMerge_BagAddWrongType",
        "ViewMerge_BagCardinalityValid",
        "ViewMerge_BagCardinalityWrongType",
        "ViewMerge_BagToSetWrongType",
        "ViewMerge_CopiesInValid",
        "ViewMerge_CopiesInWrongType",
        "ViewMerge_SelectSeqWrongType",
        "ViewMerge_SetToBagValid",
        "ViewMerge_SetToBagWrongType",
    ];
    const EXPECTED_STOPPED: &[&str] = &[
        "DirectInv_BagAddValid",
        "DirectInv_BagAddWrongType",
        "DirectInv_BagCardinalityValid",
        "DirectInv_BagCardinalityWrongType",
        "DirectInv_CopiesInValid",
        "DirectInv_CopiesInWrongType",
        "DirectInv_SetToBagValid",
        "DirectInv_SetToBagWrongType",
        "DirectNext_BagAddValid",
        "DirectNext_BagAddWrongType",
        "DirectNext_BagCardinalityValid",
        "DirectNext_BagCardinalityWrongType",
        "DirectNext_CopiesInValid",
        "DirectNext_CopiesInWrongType",
        "DirectNext_SetToBagValid",
        "DirectNext_SetToBagWrongType",
        "IfMixed_BagAddValid",
        "IfMixed_BagAddWrongType",
        "IfMixed_BagCardinalityValid",
        "IfMixed_BagCardinalityWrongType",
        "IfMixed_CopiesInValid",
        "IfMixed_CopiesInWrongType",
        "IfMixed_SetToBagValid",
        "IfMixed_SetToBagWrongType",
        "InNextPrimed_BagAddValid",
        "InNextPrimed_BagAddWrongType",
        "InNextPrimed_BagCardinalityValid",
        "InNextPrimed_BagCardinalityWrongType",
        "InNextPrimed_CopiesInValid",
        "InNextPrimed_CopiesInWrongType",
        "InNextPrimed_SetToBagValid",
        "InNextPrimed_SetToBagWrongType",
        "InstanceTop_BagAddValid",
        "InstanceTop_BagAddWrongType",
        "InstanceTop_BagCardinalityValid",
        "InstanceTop_BagCardinalityWrongType",
        "InstanceTop_CopiesInValid",
        "InstanceTop_CopiesInWrongType",
        "InstanceTop_SetToBagValid",
        "InstanceTop_SetToBagWrongType",
        "LetRepeated_BagAddValid",
        "LetRepeated_BagAddWrongType",
        "LetRepeated_BagCardinalityValid",
        "LetRepeated_BagCardinalityWrongType",
        "LetRepeated_CopiesInValid",
        "LetRepeated_CopiesInWrongType",
        "LetRepeated_SetToBagValid",
        "LetRepeated_SetToBagWrongType",
        "OpRepeated_BagAddValid",
        "OpRepeated_BagAddWrongType",
        "OpRepeated_BagCardinalityValid",
        "OpRepeated_BagCardinalityWrongType",
        "OpRepeated_CopiesInValid",
        "OpRepeated_CopiesInWrongType",
        "OpRepeated_SetToBagValid",
        "OpRepeated_SetToBagWrongType",
        "PrunedConstraint_BagAddValid",
        "PrunedConstraint_BagAddWrongType",
        "PrunedConstraint_BagCardinalityValid",
        "PrunedConstraint_BagCardinalityWrongType",
        "PrunedConstraint_CopiesInValid",
        "PrunedConstraint_CopiesInWrongType",
        "PrunedConstraint_SetToBagValid",
        "PrunedConstraint_SetToBagWrongType",
        "QuantCommaExists_BagAddValid",
        "QuantCommaExists_BagAddWrongType",
        "QuantCommaExists_BagCardinalityValid",
        "QuantCommaExists_BagCardinalityWrongType",
        "QuantCommaExists_CopiesInValid",
        "QuantCommaExists_CopiesInWrongType",
        "QuantCommaExists_SetToBagValid",
        "QuantCommaExists_SetToBagWrongType",
        "ViewMerge_BagAddValid",
    ];
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(Context::CANONICAL, &STD_MODULE_PROBES[14..]);
        stats.assert_exact("bags_selectseq", EXPECTED_DECLINED, EXPECTED_STOPPED);
    });
}

#[test]
fn set_and_mixed_kind_matrix() {
    const EXPECTED_DECLINED: &[&str] = &["ViewMerge_CrossValid", "ViewMerge_CrossWrongType"];
    const EXPECTED_STOPPED: &[&str] = &[
        "DirectInv_CrossWrongType",
        "DirectNext_CrossWrongType",
        "IfMixed_CrossWrongType",
        "InstanceTop_CrossWrongType",
        "LetRepeated_CrossWrongType",
        "OpRepeated_CrossWrongType",
        "QuantCommaExists_CrossWrongType",
        "ViewMerge_EqMixedKind",
        "ViewMerge_InMixedKind",
        "ViewMerge_InWrongType",
        "ViewMerge_SubseteqWrongType",
    ];
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(Context::CANONICAL, SET_MIXED_PROBES);
        stats.assert_exact("set_mixed", EXPECTED_DECLINED, EXPECTED_STOPPED);
    });
}

#[test]
fn arith_and_indexing_matrix() {
    const EXPECTED_DECLINED: &[&str] = &["ViewMerge_DomainWrongType"];
    const EXPECTED_STOPPED: &[&str] = &["ViewMerge_ArithWrongType", "ViewMerge_ExceptWrongKind"];
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(Context::CANONICAL, ARITH_INDEX_PROBES);
        stats.assert_exact("arith_index", EXPECTED_DECLINED, EXPECTED_STOPPED);
    });
}

#[test]
fn short_circuit_and_eval_order_matrix() {
    const EXPECTED_DECLINED: &[&str] = &[];
    const EXPECTED_STOPPED: &[&str] = &[];
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(Context::CANONICAL, SHORT_CIRCUIT_PROBES);
        stats.assert_exact("short_circuit", EXPECTED_DECLINED, EXPECTED_STOPPED);
    });
}

#[test]
fn extra_context_variants_scoping_matrix() {
    // verify CANONICAL and EXTRA partition ALL with zero duplicates, and every probe name is unique
    let all_names: BTreeSet<&str> = Context::ALL.iter().map(|c| c.name()).collect();
    let canonical_names: BTreeSet<&str> = Context::CANONICAL.iter().map(|c| c.name()).collect();
    let extra_names: BTreeSet<&str> = Context::EXTRA.iter().map(|c| c.name()).collect();
    assert_eq!(
        all_names.len(),
        Context::ALL.len(),
        "duplicate Context::ALL name"
    );
    assert_eq!(
        canonical_names.len(),
        Context::CANONICAL.len(),
        "duplicate Context::CANONICAL name"
    );
    assert_eq!(
        extra_names.len(),
        Context::EXTRA.len(),
        "duplicate Context::EXTRA name"
    );
    assert!(
        canonical_names.is_disjoint(&extra_names),
        "CANONICAL and EXTRA share contexts: {:?}",
        canonical_names
            .intersection(&extra_names)
            .collect::<Vec<_>>()
    );
    let union_names: BTreeSet<&str> = canonical_names.union(&extra_names).copied().collect();
    assert_eq!(union_names, all_names, "CANONICAL U EXTRA != ALL");

    let mut all_probes = BTreeSet::new();
    for probe in STD_MODULE_PROBES
        .iter()
        .chain(SET_MIXED_PROBES)
        .chain(ARITH_INDEX_PROBES)
        .chain(SHORT_CIRCUIT_PROBES)
        .chain(KNOWN_MASTER_BUG_PROBES)
    {
        assert!(
            all_probes.insert(probe.name),
            "duplicate probe name `{}` across probe families",
            probe.name
        );
    }
    let extra_probes: BTreeSet<&str> = EXTRA_CONTEXT_PROBES.iter().map(|p| p.name).collect();
    assert_eq!(
        extra_probes.len(),
        EXTRA_CONTEXT_PROBES.len(),
        "duplicate probe in EXTRA_CONTEXT_PROBES"
    );

    const EXPECTED_DECLINED: &[&str] = &[];
    const EXPECTED_STOPPED: &[&str] = &[
        "DirectInvAll_SetToBagValid",
        "IfTaken_SetToBagValid",
        "LetDependent_SetToBagValid",
        "LetInv_SetToBagValid",
        "LetShadowed_SetToBagValid",
        "LetSingle_SetToBagValid",
        "OpShadowed_SetToBagValid",
        "OpSingle_SetToBagValid",
    ];
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(&Context::EXTRA[..9], EXTRA_CONTEXT_PROBES);
        stats.assert_exact("extra_scoping", EXPECTED_DECLINED, EXPECTED_STOPPED);
    });
}

#[test]
fn extra_context_variants_control_view_matrix() {
    const EXPECTED_DECLINED: &[&str] = &[
        "InInit_AndReachedError",
        "InInit_DivByZero",
        "InInit_FnApplyOutOfDomain",
        "InInit_HeadEmpty",
        "InInit_SetToBagValid",
        "InInit_SubseteqWrongType",
    ];
    const EXPECTED_STOPPED: &[&str] = &[
        "InstanceLet_SetToBagValid",
        "PrunedActionConstraint_SetToBagValid",
        "PrunedFalseAfter_SetToBagValid",
        "QuantCommaForall_AndReachedError",
        "QuantCommaForall_DivByZero",
        "QuantCommaForall_FnApplyOutOfDomain",
        "QuantCommaForall_HeadEmpty",
        "QuantCommaForall_SetToBagValid",
        "QuantCommaForall_SubseteqWrongType",
        "QuantNested_AndReachedError",
        "QuantNested_DivByZero",
        "QuantNested_FnApplyOutOfDomain",
        "QuantNested_HeadEmpty",
        "QuantNested_SetToBagValid",
        "QuantNested_SubseteqWrongType",
    ];
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(&Context::EXTRA[9..], EXTRA_CONTEXT_PROBES);
        stats.assert_exact("extra_control_view", EXPECTED_DECLINED, EXPECTED_STOPPED);
    });
}

/// Active regression lock for confirmed pre-existing `master` operator error-class and refusal
/// bugs (see `KNOWN_MASTER_BUG_PROBES` doc comment for exact TLC, interpreter, and compiled
/// verdicts). Locks today's exact known-wrong cells while enforcing zero unexpected wrongs on the
/// remaining cells; the follow-up operator error-class PR will remove this allowlist and add
/// `tests/soundness_audit/` regression cases
#[test]
fn known_master_bug_set_error_class_and_refusal_parity() {
    const EXPECTED_KNOWN_WRONG: &[&str] = &[
        "DirectInv_BigUnionNonSetWrongType",
        "DirectInv_BigUnionWrongType",
        "DirectInv_SetCupWrongType",
        "DirectNext_BigUnionNonSetWrongType",
        "DirectNext_BigUnionWrongType",
        "DirectNext_SetCupWrongType",
        "DirectNext_SubsetWrongType",
        "IfMixed_BigUnionNonSetWrongType",
        "IfMixed_BigUnionWrongType",
        "IfMixed_SetCupWrongType",
        "InstanceTop_BigUnionNonSetWrongType",
        "InstanceTop_BigUnionWrongType",
        "InstanceTop_SetCupWrongType",
        "InstanceTop_SubsetWrongType",
        "LetRepeated_BigUnionNonSetWrongType",
        "LetRepeated_BigUnionWrongType",
        "LetRepeated_SetCupWrongType",
        "LetRepeated_SubsetWrongType",
        "OpRepeated_BigUnionNonSetWrongType",
        "OpRepeated_BigUnionWrongType",
        "OpRepeated_SetCupWrongType",
        "OpRepeated_SubsetWrongType",
        "QuantCommaExists_BigUnionNonSetWrongType",
        "QuantCommaExists_BigUnionWrongType",
        "QuantCommaExists_SetCupWrongType",
        "QuantCommaExists_SubsetWrongType",
    ];
    const EXPECTED_DECLINED: &[&str] = &[
        "InNextPrimed_SetCupWrongType",
        "ViewMerge_BigUnionNonSetWrongType",
        "ViewMerge_BigUnionWrongType",
        "ViewMerge_SubsetWrongType",
    ];
    const EXPECTED_STOPPED: &[&str] = &[
        "InNextPrimed_BigUnionNonSetWrongType",
        "InNextPrimed_BigUnionWrongType",
        "InNextPrimed_SubsetWrongType",
        "PrunedConstraint_BigUnionNonSetWrongType",
        "PrunedConstraint_BigUnionWrongType",
        "PrunedConstraint_SetCupWrongType",
        "PrunedConstraint_SubsetWrongType",
        "ViewMerge_SetCupWrongType",
    ];
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(Context::CANONICAL, KNOWN_MASTER_BUG_PROBES);
        stats.assert_exact_with_known_wrong(
            "known_master_bugs",
            EXPECTED_KNOWN_WRONG,
            EXPECTED_DECLINED,
            EXPECTED_STOPPED,
        );
    });
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MisguessCellOutcome {
    Agrees,
    Declined,
    Stopped,
}

#[test]
fn misguess_context_operator_parity() {
    use MisguessCellOutcome as M;
    const SEEDS: std::ops::Range<u64> = 0..4;
    const MISGUESS_CONTEXTS: &[Context] = &[
        Context::DirectNext,
        Context::DirectInv,
        Context::LetRepeated,
        Context::OpRepeated,
        Context::IfMixed,
        Context::QuantCommaExists,
        Context::InstanceTop,
        Context::PrunedConstraint,
        Context::ViewMerge,
    ];
    const MISGUESS_PROBES: &[Probe] = &[
        STD_MODULE_PROBES[0],    // LenValid
        STD_MODULE_PROBES[3],    // HeadEmpty
        SET_MIXED_PROBES[8],     // SetCupCapDiff
        ARITH_INDEX_PROBES[0],   // ArithValid
        ARITH_INDEX_PROBES[3],   // DivByZero
        ARITH_INDEX_PROBES[6],   // FnApplyOutOfDomain
        SHORT_CIRCUIT_PROBES[0], // AndShortCircuit
    ];
    const EXPECTED_ROWS: &[(&str, [M; 4])] = &[
        (
            "DirectNext_LenValid",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "DirectNext_HeadEmpty",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "DirectNext_SetCupCapDiff",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "DirectNext_ArithValid",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "DirectNext_DivByZero",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "DirectNext_FnApplyOutOfDomain",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "DirectNext_AndShortCircuit",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "DirectInv_LenValid",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "DirectInv_HeadEmpty",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "DirectInv_SetCupCapDiff",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "DirectInv_ArithValid",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "DirectInv_DivByZero",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "DirectInv_FnApplyOutOfDomain",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "DirectInv_AndShortCircuit",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "LetRepeated_LenValid",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "LetRepeated_HeadEmpty",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "LetRepeated_SetCupCapDiff",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "LetRepeated_ArithValid",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "LetRepeated_DivByZero",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "LetRepeated_FnApplyOutOfDomain",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "LetRepeated_AndShortCircuit",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "OpRepeated_LenValid",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "OpRepeated_HeadEmpty",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "OpRepeated_SetCupCapDiff",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "OpRepeated_ArithValid",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "OpRepeated_DivByZero",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "OpRepeated_FnApplyOutOfDomain",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "OpRepeated_AndShortCircuit",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "IfMixed_LenValid",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "IfMixed_HeadEmpty",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "IfMixed_SetCupCapDiff",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "IfMixed_ArithValid",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "IfMixed_DivByZero",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "IfMixed_FnApplyOutOfDomain",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "IfMixed_AndShortCircuit",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "QuantCommaExists_LenValid",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "QuantCommaExists_HeadEmpty",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "QuantCommaExists_SetCupCapDiff",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "QuantCommaExists_ArithValid",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "QuantCommaExists_DivByZero",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "QuantCommaExists_FnApplyOutOfDomain",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "QuantCommaExists_AndShortCircuit",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "InstanceTop_LenValid",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "InstanceTop_HeadEmpty",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "InstanceTop_SetCupCapDiff",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "InstanceTop_ArithValid",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "InstanceTop_DivByZero",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "InstanceTop_FnApplyOutOfDomain",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "InstanceTop_AndShortCircuit",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "PrunedConstraint_LenValid",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "PrunedConstraint_HeadEmpty",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "PrunedConstraint_SetCupCapDiff",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "PrunedConstraint_ArithValid",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "PrunedConstraint_DivByZero",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "PrunedConstraint_FnApplyOutOfDomain",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "PrunedConstraint_AndShortCircuit",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "ViewMerge_LenValid",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "ViewMerge_HeadEmpty",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "ViewMerge_SetCupCapDiff",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
        (
            "ViewMerge_ArithValid",
            [M::Declined, M::Declined, M::Declined, M::Declined],
        ),
        (
            "ViewMerge_DivByZero",
            [M::Declined, M::Declined, M::Declined, M::Stopped],
        ),
        (
            "ViewMerge_FnApplyOutOfDomain",
            [M::Stopped, M::Agrees, M::Declined, M::Stopped],
        ),
        (
            "ViewMerge_AndShortCircuit",
            [M::Stopped, M::Stopped, M::Declined, M::Stopped],
        ),
    ];

    let mut expected_map: BTreeMap<&str, [M; 4]> = BTreeMap::new();
    for &(cell, outcomes) in EXPECTED_ROWS {
        assert!(
            expected_map.insert(cell, outcomes).is_none(),
            "duplicate misguess expected row `{cell}`"
        );
    }

    on_checker_stack(|| {
        let (mut total, mut compiled_agreed, mut declined, mut stopped) = (0, 0, 0, 0);
        let mut wrong = Vec::new();
        let mut actual_map: BTreeMap<String, [M; 4]> = BTreeMap::new();
        for &ctx in MISGUESS_CONTEXTS {
            for probe in MISGUESS_PROBES {
                let case = ctx.build(probe);
                let cell = format!("{}_{}", ctx.name(), probe.name);
                let (ran, verdict) = case.run_with_verdict();
                let Some(Ok(model)) = &ran.compiled else {
                    panic!("misguess baseline cell `{cell}` failed to compile under normal hints");
                };
                let mut row = [M::Agrees; 4];
                for seed in SEEDS {
                    total += 1;
                    match model.misguessed_strict(&ran.reference, verdict.as_ref(), seed) {
                        Outcome::Agrees => {
                            compiled_agreed += 1;
                            row[seed as usize] = M::Agrees;
                        }
                        Outcome::Declined(_) => {
                            declined += 1;
                            row[seed as usize] = M::Declined;
                        }
                        Outcome::Stopped => {
                            stopped += 1;
                            row[seed as usize] = M::Stopped;
                        }
                        Outcome::Wrong(why) => {
                            wrong.push(format!("{cell} seed={seed}: {why}"));
                        }
                    }
                }
                assert!(
                    actual_map.insert(cell.clone(), row).is_none(),
                    "duplicate misguess cell `{cell}`"
                );
            }
        }
        println!(
            "[misguess] total={total} compiled_agreed={compiled_agreed} declined={declined} stopped={stopped} wrong={}",
            wrong.len()
        );
        assert!(
            wrong.is_empty(),
            "misguess: {} wrong run(s):\n{}",
            wrong.len(),
            wrong.join("\n")
        );
        let mut diffs = Vec::new();
        for (cell, actual) in &actual_map {
            match expected_map.get(cell.as_str()) {
                Some(expected) if expected == actual => {}
                Some(expected) => {
                    diffs.push(format!("{cell}: expected {expected:?}, got {actual:?}"))
                }
                None => diffs.push(format!("{cell}: unexpected cell with outcomes {actual:?}")),
            }
        }
        for &cell in expected_map.keys() {
            if !actual_map.contains_key(cell) {
                diffs.push(format!("{cell}: expected cell missing from run"));
            }
        }
        assert!(
            diffs.is_empty(),
            "misguess outcomes changed:\n{}",
            diffs.join("\n")
        );
    });
}
