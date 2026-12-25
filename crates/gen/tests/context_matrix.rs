//! Composable Context × Operator parity matrix harness
//!
//! Proves the core compiler soundness invariant across every `(context, probe)` cell: whenever
//! `pipeline::compile` compiles a spec (with real hints or with `misguess` wrong hints), raw LIR,
//! optimized LIR, the LIR interpreter, and Cranelift MUST either produce the exact same verdict,
//! error class (core eval vs standard module vs pruning stage vs init VIEW), and
//! `(distinct, generated, depth)` counts as the reference interpreter, OR decline/stop cleanly
//! without producing a wrong answer

#[path = "support/parity.rs"]
mod parity;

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
    settled: usize,
    compiled_agreed: usize,
    declined: usize,
    stopped: usize,
    wrong: Vec<String>,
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
                        self.settled += 1;
                    }
                    Some(Err(_)) => {
                        self.declined += 1;
                    }
                    Some(Ok(model)) => {
                        match model.strict_outcome(&ran.reference, verdict.as_ref()) {
                            Outcome::Agrees => self.compiled_agreed += 1,
                            Outcome::Declined(_) => self.declined += 1,
                            Outcome::Stopped => self.stopped += 1,
                            Outcome::Wrong(why) => {
                                self.wrong.push(format!("{cell}: {why}"));
                            }
                        }
                    }
                }
            }
        }
    }

    fn report(&self, label: &str, min_compiled_agreed: usize) {
        let mut line = String::new();
        let _ = write!(
            line,
            "[{label}] total={} compiled_agreed={} settled={} declined={} stopped={} wrong={}",
            self.total,
            self.compiled_agreed,
            self.settled,
            self.declined,
            self.stopped,
            self.wrong.len(),
        );
        println!("{line}");
        assert!(
            self.wrong.is_empty(),
            "{label}: {} wrong cell(s):\n{}",
            self.wrong.len(),
            self.wrong.join("\n")
        );
        assert!(
            self.compiled_agreed >= min_compiled_agreed,
            "{label}: expected at least {min_compiled_agreed} compiled_agreed cells, got {} ({line})",
            self.compiled_agreed
        );
    }
}

#[test]
fn seq_and_finiteset_error_class_matrix() {
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(Context::CANONICAL, &STD_MODULE_PROBES[..14]);
        stats.report("seq_finiteset", 100);
    });
}

#[test]
fn bags_and_selectseq_error_class_matrix() {
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(Context::CANONICAL, &STD_MODULE_PROBES[14..]);
        stats.report("bags_selectseq", 40);
    });
}

#[test]
fn set_and_mixed_kind_matrix() {
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(Context::CANONICAL, SET_MIXED_PROBES);
        stats.report("set_mixed", 120);
    });
}

#[test]
fn arith_and_indexing_matrix() {
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(Context::CANONICAL, ARITH_INDEX_PROBES);
        stats.report("arith_index", 100);
    });
}

#[test]
fn short_circuit_and_eval_order_matrix() {
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(Context::CANONICAL, SHORT_CIRCUIT_PROBES);
        stats.report("short_circuit", 100);
    });
}

#[test]
fn extra_context_variants_scoping_matrix() {
    // verify CANONICAL and EXTRA partition ALL with zero duplicates
    assert_eq!(
        Context::CANONICAL.len() + Context::EXTRA.len(),
        Context::ALL.len()
    );
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(&Context::EXTRA[..9], EXTRA_CONTEXT_PROBES);
        stats.report("extra_scoping", 70);
    });
}

#[test]
fn extra_context_variants_control_view_matrix() {
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(&Context::EXTRA[9..], EXTRA_CONTEXT_PROBES);
        stats.report("extra_control_view", 70);
    });
}

/// Known pre-existing `master` bugs discovered by this harness (see `KNOWN_MASTER_BUG_PROBES` doc
/// comment for exact TLC, interpreter, and compiled verdicts and root causes)
#[test]
#[ignore = "known master bugs: SubsetWrongType/SetCupWrongType/BigUnionNonSetWrongType emit ModuleError via no_more_than->cardinality instead of Core EvalError, and SetCupWrongType/BigUnionWrongType diverge from interpreter refusal"]
fn known_master_bug_set_error_class_and_refusal_parity() {
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(Context::CANONICAL, KNOWN_MASTER_BUG_PROBES);
        stats.report("known_master_bugs", 1);
    });
}

#[test]
fn misguess_context_operator_parity() {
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

    on_checker_stack(|| {
        let (mut total, mut compiled_agreed, mut declined, mut stopped) = (0, 0, 0, 0);
        let mut wrong = Vec::new();
        for &ctx in MISGUESS_CONTEXTS {
            for probe in MISGUESS_PROBES {
                let case = ctx.build(probe);
                let cell = format!("{}_{}", ctx.name(), probe.name);
                let (ran, verdict) = case.run_with_verdict();
                let Some(Ok(model)) = &ran.compiled else {
                    continue;
                };
                for seed in SEEDS {
                    total += 1;
                    match model.misguessed_strict(&ran.reference, verdict.as_ref(), seed) {
                        Outcome::Agrees => compiled_agreed += 1,
                        Outcome::Declined(_) => declined += 1,
                        Outcome::Stopped => stopped += 1,
                        Outcome::Wrong(why) => {
                            wrong.push(format!("{cell} seed={seed}: {why}"));
                        }
                    }
                }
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
        assert!(
            compiled_agreed >= 30,
            "expected at least 30 compiled_agreed misguess runs, got {compiled_agreed}"
        );
    });
}
