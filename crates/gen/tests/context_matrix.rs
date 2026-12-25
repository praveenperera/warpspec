//! Composable Context × Operator parity matrix harness
//!
//! Proves the core compiler soundness invariant across every `(context, probe)` cell: whenever
//! `pipeline::compile` compiles a spec (with real hints or with `misguess` wrong hints), raw LIR,
//! optimized LIR, the LIR interpreter, and Cranelift MUST either produce the exact same verdict,
//! error class, and `(distinct, generated, depth)` counts as the reference interpreter, OR
//! decline/stop cleanly without producing a wrong answer.
//!
//! Error-class coverage matches TLC's and the ABI's granularity: `Next`, `CONSTRAINT`,
//! `ACTION_CONSTRAINT`, `VIEW`, and `Init` `VIEW` check exact `Core` vs `Module` fault class,
//! while `INVARIANT` checks `Violated` vs `EvalError` vs `Overflow` (matching TLC's uniform
//! exit-76 invariant evaluation error and `INV_EVAL_ERROR` ABI)

#[path = "support/parity.rs"]
mod parity;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use parity::{Case, Counts, Decline, End, MisguessRun, Outcome, Reference, on_checker_stack};
use warpspec_abi::RaisedKind;
use warpspec_interp::{Pruner, Verdict};
use warpspec_value::TlcException;

/// Helper module used by `INSTANCE` contexts so two operators share one substituted expression
const HELPER_MODULE: &str = "\
CONSTANT P
UseA == P
UseB == <<P>>[1]";

/// Expected reference/TLC behavior when a [`Probe`] is evaluated at `{p} = 1`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ProbeExpect {
    /// Evaluates cleanly at `{p} = 1` and satisfies `test` (`TRUE`)
    Pass,
    /// Evaluates cleanly as a Boolean expression (`INVARIANT`, `CONSTRAINT`, `VIEW`, or
    /// post-assignment guard), but forks in pre-assignment action position (`DirectNext`,
    /// `LetRepeated`, `OpRepeated`, `QuantCommaExists`, `InstanceTop`) where TLC explores every
    /// `\/` / `\E` branch and hits the `ModuleError` on the second branch
    PassUnlessActionFork,
    /// Evaluates cleanly at `{p} = 1` and falsifies `test` (`FALSE`)
    False,
    /// Raises a core TLC evaluation error (`RaisedKind::Core`, exit 75 in `Next` / exit 76 in `Inv`)
    CoreError,
    /// Raises a standard-module error (`RaisedKind::Module`, exit 255 in `Next` / exit 76 in `Inv`)
    ModuleError,
    /// Interpreter currently refuses the expression when compared via `probe.test` (known
    /// pre-existing refusal gap; `ViewMerge` evaluates `probe.expr` directly and raises `CoreError`)
    InterpRefused,
}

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
    /// Expected TLC/reference outcome when `{p} = 1`
    expect: ProbeExpect,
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
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "LenWrongType",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Len(IF {p} = 0 THEN <<1>> ELSE 1)",
        test: "{r} = 1",
        mixed_alt: "{0}",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "HeadValid",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Head(IF {p} = 0 THEN <<1>> ELSE <<2, 3>>)",
        test: "{r} = 2",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "HeadEmpty",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Head(IF {p} = 0 THEN <<1>> ELSE <<>>)",
        test: "{r} = 1",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "HeadWrongType",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Head(IF {p} = 0 THEN <<1>> ELSE 1)",
        test: "{r} = 1",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "TailValid",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Tail(IF {p} = 0 THEN <<1, 2>> ELSE <<1, 2, 3>>)",
        test: "{r} = <<2, 3>>",
        mixed_alt: "{0}",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "TailEmpty",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Tail(IF {p} = 0 THEN <<1, 2>> ELSE <<>>)",
        test: "{r} = <<>>",
        mixed_alt: "{0}",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "SubSeqValid",
        extends: "Integers, Sequences",
        helper: "",
        expr: "SubSeq(<<1, 2, 3>>, 1, {p} + 1)",
        test: "{r} = <<1, 2>>",
        mixed_alt: "{0}",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "SubSeqOutOfRange",
        extends: "Integers, Sequences",
        helper: "",
        expr: "SubSeq(<<1, 2>>, 1, IF {p} = 0 THEN 2 ELSE 5)",
        test: "{r} = <<1, 2>>",
        mixed_alt: "{0}",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "SubSeqEmptyBounds",
        extends: "Integers, Sequences",
        helper: "",
        expr: "SubSeq(<<1, 2>>, {p} + 1, 1)",
        test: "{r} = <<>>",
        mixed_alt: "{0}",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "AppendValid",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Append(<<1>>, {p} + 1)",
        test: "{r} = <<1, 2>>",
        mixed_alt: "{0}",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "AppendWrongType",
        extends: "Integers, Sequences",
        helper: "",
        expr: "Append(IF {p} = 0 THEN <<1>> ELSE 1, 2)",
        test: "{r} = <<1, 2>>",
        mixed_alt: "{0}",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "CardinalityValid",
        extends: "Integers, FiniteSets",
        helper: "",
        expr: "Cardinality(IF {p} = 0 THEN {1} ELSE {1, 2})",
        test: "{r} = 2",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "CardinalityWrongType",
        extends: "Integers, FiniteSets",
        helper: "",
        expr: "Cardinality(IF {p} = 0 THEN {1} ELSE 1)",
        test: "{r} = 1",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::ModuleError,
    },
    // `SetToBag` and `BagAdd` check their result with `BagToSet` so compiled cells exercise full
    // execution parity; `CopiesIn` and `BagCardinality` probes below still stop in compiled runs
    Probe {
        name: "SetToBagValid",
        extends: "Integers, Bags",
        helper: "",
        expr: "SetToBag(IF {p} = 0 THEN {1} ELSE {1, 2})",
        test: "BagToSet({r}) = {1, 2}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "SetToBagWrongType",
        extends: "Integers, Bags",
        helper: "",
        expr: "SetToBag(IF {p} = 0 THEN {1} ELSE 1)",
        test: "BagToSet({r}) = {1}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "BagToSetValid",
        extends: "Integers, Bags",
        helper: "",
        expr: "BagToSet(SetToBag(IF {p} = 0 THEN {1} ELSE {1, 2}))",
        test: "{r} = {1, 2}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "BagToSetWrongType",
        extends: "Integers, Bags",
        helper: "",
        expr: "BagToSet(IF {p} = 0 THEN SetToBag({1}) ELSE 1)",
        test: "{r} = {1}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "BagCardinalityValid",
        extends: "Integers, Bags",
        helper: "",
        expr: "BagCardinality(SetToBag(IF {p} = 0 THEN {1} ELSE {1, 2}))",
        test: "{r} = 2",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "BagCardinalityWrongType",
        extends: "Integers, Bags",
        helper: "",
        expr: "BagCardinality(IF {p} = 0 THEN SetToBag({1}) ELSE 1)",
        test: "{r} = 1",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "CopiesInValid",
        extends: "Integers, Bags",
        helper: "",
        expr: "CopiesIn(1, SetToBag(IF {p} = 0 THEN {2} ELSE {1, 2}))",
        test: "{r} = 1",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "CopiesInWrongType",
        extends: "Integers, Bags",
        helper: "",
        expr: "CopiesIn(1, IF {p} = 0 THEN SetToBag({1}) ELSE 1)",
        test: "{r} = 1",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "BagAddValid",
        extends: "Integers, Bags, BagsExt",
        helper: "",
        expr: "BagAdd(SetToBag({1}), {p} + 1)",
        test: "BagToSet({r}) = {1, 2}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "BagAddWrongType",
        extends: "Integers, Bags, BagsExt",
        helper: "",
        expr: "BagAdd(IF {p} = 0 THEN SetToBag({1}) ELSE 1, 2)",
        test: "BagToSet({r}) = {1, 2}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::CoreError,
    },
    Probe {
        name: "SelectSeqValid",
        extends: "Integers, Sequences",
        helper: "IsPos(k) == k > 0",
        expr: "SelectSeq(IF {p} = 0 THEN <<0>> ELSE <<0, 1, 2>>, IsPos)",
        test: "{r} = <<1, 2>>",
        mixed_alt: "{0}",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "SelectSeqWrongType",
        extends: "Integers, Sequences",
        helper: "IsPos(k) == k > 0",
        expr: "SelectSeq(IF {p} = 0 THEN <<1>> ELSE 1, IsPos)",
        test: "{r} = <<1>>",
        mixed_alt: "{0}",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "SelectSeqEmpty",
        extends: "Integers, Sequences",
        helper: "IsPos(k) == k > 0",
        expr: "SelectSeq(IF {p} = 0 THEN <<1>> ELSE <<>>, IsPos)",
        test: "{r} = <<>>",
        mixed_alt: "{0}",
        expect: ProbeExpect::Pass,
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
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "EqMixedKind",
        extends: "Integers",
        helper: "",
        expr: "(IF {p} = 0 THEN 1 ELSE \"a\") = 1",
        test: "~({r})",
        mixed_alt: "{0}",
        expect: ProbeExpect::CoreError,
    },
    Probe {
        name: "EqViolates",
        extends: "Integers",
        helper: "",
        expr: "{1, {p}} = {1, 2}",
        test: "{r}",
        mixed_alt: "{0}",
        expect: ProbeExpect::False,
    },
    Probe {
        name: "InValid",
        extends: "Integers",
        helper: "",
        expr: "{p} \\in {0, 1}",
        test: "{r}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "InWrongType",
        extends: "Integers",
        helper: "",
        expr: "{p} \\in (IF {p} = 0 THEN {0} ELSE 2)",
        test: "{r}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::CoreError,
    },
    Probe {
        name: "InMixedKind",
        extends: "Integers",
        helper: "",
        expr: "(IF {p} = 0 THEN 1 ELSE \"a\") \\in {1, 2}",
        test: "~({r})",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::CoreError,
    },
    Probe {
        name: "SubseteqValid",
        extends: "Integers",
        helper: "",
        expr: "{{p}} \\subseteq {0, 1}",
        test: "{r}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "SubseteqWrongType",
        extends: "Integers",
        helper: "",
        expr: "(IF {p} = 0 THEN {0} ELSE 1) \\subseteq {0, 1}",
        test: "{r}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::CoreError,
    },
    Probe {
        name: "SetCupCapDiff",
        extends: "Integers",
        helper: "",
        expr: "(({0} \\cup {{p}, 2}) \\cap {1, 2}) \\ {2}",
        test: "{r} = {1}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "LazySetOps",
        extends: "Integers",
        helper: "",
        expr: "((1..({p} + 1)) \\cup {3}) \\cap {2, 3}",
        test: "{r} = {2, 3}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "BigUnionValid",
        extends: "Integers",
        helper: "",
        expr: "UNION (IF {p} = 0 THEN {{0}} ELSE {{1}, {2}})",
        test: "{r} = {1, 2}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "SubsetValid",
        extends: "Integers, FiniteSets",
        helper: "",
        expr: "SUBSET (IF {p} = 0 THEN {} ELSE {1})",
        test: "Cardinality({r}) = 2",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "CrossValid",
        extends: "Integers",
        helper: "",
        expr: "{0} \\X {{p}}",
        test: "{r} = {<<0, 1>>}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "CrossWrongType",
        extends: "Integers",
        helper: "",
        expr: "(IF {p} = 0 THEN {0} ELSE 1) \\X {2}",
        test: "{r} = {<<0, 2>>}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::CoreError,
    },
    Probe {
        name: "RecordSetValid",
        extends: "Integers",
        helper: "",
        expr: "[a |-> {p}, b |-> 1] \\in [a : {0, 1}, b : {1}]",
        test: "{r}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "FuncSetValid",
        extends: "Integers",
        helper: "",
        expr: "[k \\in {1} |-> {p}] \\in [{1} -> {0, 1}]",
        test: "{r}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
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
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "ArithViolates",
        extends: "Integers",
        helper: "",
        expr: "{p} + 1",
        test: "{r} = 1",
        mixed_alt: "{0}",
        expect: ProbeExpect::False,
    },
    Probe {
        name: "RangeValid",
        extends: "Integers",
        helper: "",
        expr: "1..({p} + 1)",
        test: "{r} = {1, 2}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "DivByZero",
        extends: "Integers",
        helper: "",
        expr: "1 \\div (1 - {p})",
        test: "{r} = 1",
        mixed_alt: "{0}",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "ModByZero",
        extends: "Integers",
        helper: "",
        expr: "1 % (1 - {p})",
        test: "{r} = 0",
        mixed_alt: "{0}",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "ArithWrongType",
        extends: "Integers",
        helper: "",
        expr: "(IF {p} = 0 THEN 1 ELSE \"a\") + 1",
        test: "{r} = 2",
        mixed_alt: "{0}",
        expect: ProbeExpect::CoreError,
    },
    Probe {
        name: "FnApplyOutOfDomain",
        extends: "Integers",
        helper: "",
        expr: "([i \\in {0} |-> i + 1])[{p}]",
        test: "{r} = 1",
        mixed_alt: "{0}",
        expect: ProbeExpect::CoreError,
    },
    Probe {
        name: "SeqIndexOutOfDomain",
        extends: "Integers",
        helper: "",
        expr: "<<10>>[{p} + 1]",
        test: "{r} = 10",
        mixed_alt: "{0}",
        expect: ProbeExpect::CoreError,
    },
    Probe {
        name: "ExceptValid",
        extends: "Integers",
        helper: "",
        expr: "[[a |-> 0, b |-> 1] EXCEPT !.a = {p} + 2].a",
        test: "{r} = 3",
        mixed_alt: "{0}",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "ExceptWrongKind",
        extends: "Integers",
        helper: "",
        expr: "[(IF {p} = 0 THEN [a |-> 0] ELSE 1) EXCEPT !.a = 2]",
        test: "{r}.a = 2",
        mixed_alt: "{0}",
        expect: ProbeExpect::CoreError,
    },
    Probe {
        name: "DomainValid",
        extends: "Integers",
        helper: "",
        expr: "DOMAIN (IF {p} = 0 THEN <<1>> ELSE <<1, 2>>)",
        test: "{r} = {1, 2}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "DomainWrongType",
        extends: "Integers",
        helper: "",
        expr: "DOMAIN (IF {p} = 0 THEN <<1>> ELSE 1)",
        test: "{r} = {1}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::CoreError,
    },
    Probe {
        name: "ChooseMatch",
        extends: "Integers",
        helper: "",
        expr: "CHOOSE v \\in {0, 1, 2} : v = {p} + 1",
        test: "{r} = 2",
        mixed_alt: "{0}",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "ChooseNoWitness",
        extends: "Integers",
        helper: "",
        expr: "CHOOSE v \\in {0, 1} : v = (IF {p} = 0 THEN 0 ELSE 9)",
        test: "{r} = 0",
        mixed_alt: "{0}",
        expect: ProbeExpect::CoreError,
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
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "AndReachedError",
        extends: "Integers",
        helper: "",
        expr: "(1 \\div (1 - {p}) = 1) /\\ ({p} = 0)",
        test: "{r}",
        mixed_alt: "{0}",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "OrShortCircuit",
        extends: "Integers",
        helper: "",
        expr: "({p} = 1) \\/ (1 \\div (1 - {p}) = 1)",
        test: "{r}",
        mixed_alt: "{0}",
        expect: ProbeExpect::PassUnlessActionFork,
    },
    Probe {
        name: "OrReachedError",
        extends: "Integers",
        helper: "",
        expr: "(1 \\div (1 - {p}) = 1) \\/ ({p} = 1)",
        test: "{r}",
        mixed_alt: "{0}",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "ImpliesShortCircuit",
        extends: "Integers",
        helper: "",
        expr: "({p} = 0) => (1 \\div (1 - {p}) = 1)",
        test: "{r}",
        mixed_alt: "{0}",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "ImpliesReachedError",
        extends: "Integers",
        helper: "",
        expr: "({p} = 1) => (1 \\div (1 - {p}) = 1)",
        test: "{r}",
        mixed_alt: "{0}",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "IfShortCircuit",
        extends: "Integers",
        helper: "",
        expr: "IF {p} = 1 THEN 1 ELSE 1 \\div (1 - {p})",
        test: "{r} = 1",
        mixed_alt: "{0}",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "IfReachedError",
        extends: "Integers",
        helper: "",
        expr: "IF {p} = 0 THEN 1 ELSE 1 \\div (1 - {p})",
        test: "{r} = 1",
        mixed_alt: "{0}",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "ExistsShortCircuit",
        extends: "Integers",
        helper: "",
        expr: "\\E k \\in {0, 1} : k = 0 \\/ (1 \\div (1 - {p}) = 1)",
        test: "{r}",
        mixed_alt: "{0}",
        expect: ProbeExpect::PassUnlessActionFork,
    },
    Probe {
        name: "ExistsReachedError",
        extends: "Integers",
        helper: "",
        expr: "\\E k \\in {0, 1} : k = 1 /\\ (1 \\div (1 - {p}) = 1)",
        test: "{r}",
        mixed_alt: "{0}",
        expect: ProbeExpect::ModuleError,
    },
    Probe {
        name: "ForallShortCircuit",
        extends: "Integers",
        helper: "",
        expr: "\\A k \\in {0, 1} : k = 1 /\\ (1 \\div (1 - {p}) = 1)",
        test: "~({r})",
        mixed_alt: "{0}",
        expect: ProbeExpect::Pass,
    },
    Probe {
        name: "ForallReachedError",
        extends: "Integers",
        helper: "",
        expr: "\\A k \\in {0, 1} : k = 0 => (1 \\div (1 - {p}) = 1)",
        test: "{r}",
        mixed_alt: "{0}",
        expect: ProbeExpect::ModuleError,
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
        expect: ProbeExpect::CoreError,
    },
    Probe {
        name: "SetCupWrongType",
        extends: "Integers",
        helper: "",
        expr: "{0} \\cup (IF {p} = 0 THEN {1} ELSE 2)",
        test: "{r} = {0, 1}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::InterpRefused,
    },
    Probe {
        name: "BigUnionWrongType",
        extends: "Integers",
        helper: "",
        expr: "UNION (IF {p} = 0 THEN {{0}} ELSE {1})",
        test: "{r} = {0}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::InterpRefused,
    },
    Probe {
        name: "BigUnionNonSetWrongType",
        extends: "Integers",
        helper: "",
        expr: "UNION (IF {p} = 0 THEN {{0}} ELSE 1)",
        test: "{r} = {0}",
        mixed_alt: "<<0>>",
        expect: ProbeExpect::InterpRefused,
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

#[derive(Clone, Debug, PartialEq, Eq)]
enum ExpectedFault {
    Next {
        raised: RaisedKind,
        pruner: Option<Pruner>,
    },
    Init(TlcException),
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ExpectedRef {
    end: End,
    counts: Option<Counts>,
    fault: Option<ExpectedFault>,
}

fn expected_reference(ctx: Context, probe: &Probe) -> ExpectedRef {
    let err_raised = |e: ProbeExpect| match e {
        ProbeExpect::CoreError => RaisedKind::Core,
        ProbeExpect::ModuleError => RaisedKind::Module,
        _ => unreachable!(),
    };
    let err_init_exc = |e: ProbeExpect| match e {
        ProbeExpect::CoreError => TlcException::Runtime,
        ProbeExpect::ModuleError => TlcException::Eval,
        _ => unreachable!(),
    };

    match (ctx, probe.expect) {
        // Lazy/untaken/short-circuited contexts never evaluate the probe at x = 1
        (Context::OpUnused | Context::IfUntaken, _) => ExpectedRef {
            end: End::Pass,
            counts: Some((3, 3, 3)),
            fault: None,
        },
        (Context::PrunedFalseBefore, _) => ExpectedRef {
            end: End::Pass,
            counts: Some((2, 2, 2)),
            fault: None,
        },
        // `ViewMerge` evaluates `probe.expr` directly (without `probe.test`), so the 3
        // `InterpRefused` set probes raise `Core` `NextError` in `ViewMerge` rather than refusing
        (Context::ViewMerge, ProbeExpect::InterpRefused) => ExpectedRef {
            end: End::NextError,
            counts: Some((1, 2, 1)),
            fault: Some(ExpectedFault::Next {
                raised: RaisedKind::Core,
                pruner: None,
            }),
        },
        // Interpreter refuses these 3 set probes in every other active evaluation context
        (_, ProbeExpect::InterpRefused) => ExpectedRef {
            end: End::Refused,
            counts: None,
            fault: None,
        },
        // Direct and wrapper Next contexts where x: 0 -> 1 -> 2 when probe holds at x = 1
        (
            Context::DirectNext
            | Context::LetSingle
            | Context::LetRepeated
            | Context::LetShadowed
            | Context::LetDependent
            | Context::OpSingle
            | Context::OpRepeated
            | Context::OpShadowed
            | Context::IfTaken
            | Context::QuantNested
            | Context::QuantCommaForall
            | Context::QuantCommaExists
            | Context::InstanceTop
            | Context::InstanceLet,
            ProbeExpect::Pass,
        ) => ExpectedRef {
            end: End::Pass,
            counts: Some((3, 3, 3)),
            fault: None,
        },
        (
            Context::DirectNext
            | Context::LetSingle
            | Context::LetRepeated
            | Context::LetShadowed
            | Context::LetDependent
            | Context::OpSingle
            | Context::OpRepeated
            | Context::OpShadowed
            | Context::IfTaken
            | Context::QuantNested
            | Context::QuantCommaForall
            | Context::QuantCommaExists
            | Context::InstanceTop
            | Context::InstanceLet,
            ProbeExpect::PassUnlessActionFork,
        ) => ExpectedRef {
            end: End::NextError,
            counts: Some((3, 3, 3)),
            fault: Some(ExpectedFault::Next {
                raised: RaisedKind::Module,
                pruner: None,
            }),
        },
        (
            Context::DirectNext
            | Context::LetSingle
            | Context::LetRepeated
            | Context::LetShadowed
            | Context::LetDependent
            | Context::OpSingle
            | Context::OpRepeated
            | Context::OpShadowed
            | Context::IfTaken
            | Context::QuantNested
            | Context::QuantCommaForall
            | Context::QuantCommaExists
            | Context::InstanceTop
            | Context::InstanceLet,
            ProbeExpect::False,
        ) => ExpectedRef {
            end: End::Pass,
            counts: Some((2, 2, 2)),
            fault: None,
        },
        (
            Context::DirectNext
            | Context::LetSingle
            | Context::LetRepeated
            | Context::LetShadowed
            | Context::LetDependent
            | Context::OpSingle
            | Context::OpRepeated
            | Context::OpShadowed
            | Context::IfTaken
            | Context::QuantNested
            | Context::QuantCommaForall
            | Context::QuantCommaExists
            | Context::InstanceTop
            | Context::InstanceLet
            | Context::PrunedFalseAfter,
            e @ (ProbeExpect::CoreError | ProbeExpect::ModuleError),
        ) => ExpectedRef {
            end: End::NextError,
            counts: Some((2, 2, 2)),
            fault: Some(ExpectedFault::Next {
                raised: err_raised(e),
                pruner: None,
            }),
        },
        (
            Context::PrunedFalseAfter,
            ProbeExpect::Pass | ProbeExpect::PassUnlessActionFork | ProbeExpect::False,
        ) => ExpectedRef {
            end: End::Pass,
            counts: Some((2, 2, 2)),
            fault: None,
        },
        // Invariant contexts (x = 0 -> x = 1, checked at x = 1)
        (
            Context::DirectInv | Context::DirectInvAll | Context::LetInv | Context::IfMixed,
            ProbeExpect::Pass | ProbeExpect::PassUnlessActionFork,
        ) => ExpectedRef {
            end: End::Pass,
            counts: Some((2, 2, 2)),
            fault: None,
        },
        (
            Context::DirectInv | Context::DirectInvAll | Context::LetInv | Context::IfMixed,
            ProbeExpect::False,
        ) => ExpectedRef {
            end: End::Violated("Inv".into()),
            counts: Some((2, 2, 2)),
            fault: None,
        },
        (
            Context::DirectInv | Context::DirectInvAll | Context::LetInv | Context::IfMixed,
            ProbeExpect::CoreError | ProbeExpect::ModuleError,
        ) => ExpectedRef {
            end: End::InvariantError("Inv".into()),
            counts: Some((2, 2, 2)),
            fault: None,
        },
        // CONSTRAINT & ACTION_CONSTRAINT pruning contexts
        (
            Context::PrunedConstraint | Context::PrunedActionConstraint,
            ProbeExpect::Pass | ProbeExpect::PassUnlessActionFork,
        ) => ExpectedRef {
            end: End::Pass,
            counts: Some((2, 2, 2)),
            fault: None,
        },
        (Context::PrunedConstraint | Context::PrunedActionConstraint, ProbeExpect::False) => {
            ExpectedRef {
                end: End::Pass,
                counts: Some((1, 2, 1)),
                fault: None,
            }
        }
        (Context::PrunedConstraint, e @ (ProbeExpect::CoreError | ProbeExpect::ModuleError)) => {
            ExpectedRef {
                end: End::NextError,
                counts: Some((1, 2, 1)),
                fault: Some(ExpectedFault::Next {
                    raised: err_raised(e),
                    pruner: Some(Pruner::Constraint),
                }),
            }
        }
        (
            Context::PrunedActionConstraint,
            e @ (ProbeExpect::CoreError | ProbeExpect::ModuleError),
        ) => ExpectedRef {
            end: End::NextError,
            counts: Some((1, 2, 1)),
            fault: Some(ExpectedFault::Next {
                raised: err_raised(e),
                pruner: Some(Pruner::ActionConstraint),
            }),
        },
        // VIEW contexts (evaluate `probe.expr`, not `probe.test`)
        (
            Context::ViewMerge,
            ProbeExpect::Pass | ProbeExpect::PassUnlessActionFork | ProbeExpect::False,
        ) => ExpectedRef {
            end: End::Pass,
            counts: Some((2, 3, 2)),
            fault: None,
        },
        (Context::ViewMerge, e @ (ProbeExpect::CoreError | ProbeExpect::ModuleError)) => {
            ExpectedRef {
                end: End::NextError,
                counts: Some((1, 2, 1)),
                fault: Some(ExpectedFault::Next {
                    raised: err_raised(e),
                    pruner: None,
                }),
            }
        }
        (
            Context::ViewInit,
            ProbeExpect::Pass | ProbeExpect::PassUnlessActionFork | ProbeExpect::False,
        ) => ExpectedRef {
            end: End::Pass,
            counts: Some((1, 2, 1)),
            fault: None,
        },
        (Context::ViewInit, e @ (ProbeExpect::CoreError | ProbeExpect::ModuleError)) => {
            ExpectedRef {
                end: End::InitError,
                counts: Some((0, 1, 1)),
                fault: Some(ExpectedFault::Init(err_init_exc(e))),
            }
        }
        // Init & primed Next contexts
        (Context::InInit, ProbeExpect::Pass | ProbeExpect::PassUnlessActionFork) => ExpectedRef {
            end: End::Pass,
            counts: Some((2, 4, 1)),
            fault: None,
        },
        (Context::InInit, ProbeExpect::False) => ExpectedRef {
            end: End::Pass,
            counts: Some((1, 2, 1)),
            fault: None,
        },
        (Context::InInit, e @ (ProbeExpect::CoreError | ProbeExpect::ModuleError)) => ExpectedRef {
            end: End::InitError,
            counts: Some((1, 1, 1)),
            fault: Some(ExpectedFault::Init(err_init_exc(e))),
        },
        (Context::InNextPrimed, ProbeExpect::Pass | ProbeExpect::PassUnlessActionFork) => {
            ExpectedRef {
                end: End::Pass,
                counts: Some((2, 2, 2)),
                fault: None,
            }
        }
        (Context::InNextPrimed, ProbeExpect::False) => ExpectedRef {
            end: End::Pass,
            counts: Some((1, 1, 1)),
            fault: None,
        },
        (Context::InNextPrimed, e @ (ProbeExpect::CoreError | ProbeExpect::ModuleError)) => {
            ExpectedRef {
                end: End::NextError,
                counts: Some((1, 1, 1)),
                fault: Some(ExpectedFault::Next {
                    raised: err_raised(e),
                    pruner: None,
                }),
            }
        }
    }
}

fn check_reference(
    cell: &str,
    expected: &ExpectedRef,
    reference: &Reference,
    verdict: Option<&Verdict>,
) -> Option<String> {
    if reference.end != expected.end {
        return Some(format!(
            "{cell}: reference end {:?} != expected {:?}",
            reference.end, expected.end
        ));
    }
    if reference.counts != expected.counts {
        return Some(format!(
            "{cell}: reference counts {:?} != expected {:?}",
            reference.counts, expected.counts
        ));
    }
    match (&expected.fault, verdict) {
        (Some(ExpectedFault::Next { raised, pruner }), Some(Verdict::NextError { cause, .. })) => {
            if cause.raised() != *raised || cause.pruner() != *pruner {
                return Some(format!(
                    "{cell}: reference NextError ({:?}, {:?}) != expected ({raised:?}, {pruner:?})",
                    cause.raised(),
                    cause.pruner()
                ));
            }
        }
        (Some(ExpectedFault::Next { .. }), other) => {
            return Some(format!(
                "{cell}: expected Verdict::NextError, got {other:?}"
            ));
        }
        (Some(ExpectedFault::Init(exc)), Some(Verdict::InitError { message, .. })) => {
            if message.exception() != Some(*exc) {
                return Some(format!(
                    "{cell}: reference InitError exception {:?} != expected Some({exc:?})",
                    message.exception()
                ));
            }
        }
        (Some(ExpectedFault::Init(_)), other) => {
            return Some(format!(
                "{cell}: expected Verdict::InitError, got {other:?}"
            ));
        }
        (None, Some(v @ (Verdict::NextError { .. } | Verdict::InitError { .. }))) => {
            return Some(format!(
                "{cell}: unexpected reference error verdict {v:?} when none expected"
            ));
        }
        (None, _) => {}
    }
    None
}

#[derive(Default)]
struct MatrixStats {
    total: usize,
    settled: BTreeSet<String>,
    compiled_agreed: usize,
    declined: BTreeMap<String, Decline>,
    stopped: BTreeSet<String>,
    wrong: BTreeMap<String, String>,
    ref_mismatches: Vec<String>,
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

fn diff_exact_declined(
    label: &str,
    actual: &BTreeMap<String, Decline>,
    expected: &[(&str, Decline)],
) -> Option<String> {
    let mut expected_map: BTreeMap<String, Decline> = BTreeMap::new();
    for (cell, why) in expected {
        assert!(
            expected_map
                .insert((*cell).to_string(), why.clone())
                .is_none(),
            "{label}: duplicate entry `{cell}` in expected declined allowlist"
        );
    }
    assert!(
        expected.windows(2).all(|w| w[0].0 < w[1].0),
        "{label}: expected declined allowlist must be strictly sorted"
    );
    if actual == &expected_map {
        return None;
    }
    let mut lines = vec![format!(
        "{label}: declined map changed (expected {}, got {})",
        expected_map.len(),
        actual.len()
    )];
    for (cell, why) in actual {
        match expected_map.get(cell) {
            None => lines.push(format!(
                "  unexpectedly declined: ({cell:?}, Decline::{why:?})"
            )),
            Some(exp) if exp != why => lines.push(format!(
                "  decline reason changed for {cell:?}: expected {exp:?}, got {why:?}"
            )),
            Some(_) => {}
        }
    }
    for (cell, exp) in &expected_map {
        if !actual.contains_key(cell) {
            lines.push(format!(
                "  no longer declined: ({cell:?}, Decline::{exp:?})"
            ));
        }
    }
    let formatted: Vec<String> = actual
        .iter()
        .map(|(k, v)| format!("({k:?}, Decline::{v:?})"))
        .collect();
    lines.push(format!("  actual sorted: [{}]", formatted.join(", ")));
    Some(lines.join("\n"))
}

fn diff_exact_wrong(
    label: &str,
    actual: &BTreeMap<String, String>,
    expected: &[(&str, &str)],
) -> Option<String> {
    let mut expected_map: BTreeMap<String, String> = BTreeMap::new();
    for &(cell, msg) in expected {
        assert!(
            expected_map
                .insert(cell.to_string(), msg.to_string())
                .is_none(),
            "{label}: duplicate entry `{cell}` in expected known_wrong allowlist"
        );
    }
    assert!(
        expected.windows(2).all(|w| w[0].0 < w[1].0),
        "{label}: expected known_wrong allowlist must be strictly sorted"
    );
    if actual == &expected_map {
        return None;
    }
    let mut lines = vec![format!(
        "{label}: known_wrong map changed (expected {}, got {})",
        expected_map.len(),
        actual.len()
    )];
    for (cell, msg) in actual {
        match expected_map.get(cell) {
            None => lines.push(format!("  unexpectedly wrong: ({cell:?}, {msg:?})")),
            Some(exp) if exp != msg => lines.push(format!(
                "  wrong diagnostic changed for {cell:?}:\n    expected: {exp:?}\n    got:      {msg:?}"
            )),
            Some(_) => {}
        }
    }
    for (cell, exp) in &expected_map {
        if !actual.contains_key(cell) {
            lines.push(format!("  no longer wrong: ({cell:?}, {exp:?})"));
        }
    }
    let formatted: Vec<String> = actual
        .iter()
        .map(|(k, v)| format!("({k:?}, {v:?})"))
        .collect();
    lines.push(format!(
        "  actual sorted:\n    {}",
        formatted.join(",\n    ")
    ));
    Some(lines.join("\n"))
}

impl MatrixStats {
    fn run_cells(&mut self, contexts: &[Context], probes: &[Probe]) {
        for &ctx in contexts {
            for probe in probes {
                self.total += 1;
                let case = ctx.build(probe);
                let cell = format!("{}_{}", ctx.name(), probe.name);
                let (ran, verdict) = case.run_with_verdict();
                let expected_ref = expected_reference(ctx, probe);
                if let Some(mismatch) =
                    check_reference(&cell, &expected_ref, &ran.reference, verdict.as_ref())
                {
                    self.ref_mismatches.push(mismatch);
                }
                match &ran.compiled {
                    None => {
                        self.settled.insert(cell);
                    }
                    Some(Err(why)) => {
                        self.declined.insert(cell, why.clone());
                    }
                    Some(Ok(model)) => {
                        match model.strict_outcome(&ran.reference, verdict.as_ref()) {
                            Outcome::Agrees => self.compiled_agreed += 1,
                            Outcome::Declined(why) => {
                                self.declined.insert(cell, why);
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

    fn assert_exact(
        &self,
        label: &str,
        expected_declined: &[(&str, Decline)],
        expected_stopped: &[&str],
    ) {
        let line = self.summary_line(label);
        println!("{line}");
        assert!(
            self.ref_mismatches.is_empty(),
            "{label}: {} reference expectation mismatch(es):\n{}",
            self.ref_mismatches.len(),
            self.ref_mismatches.join("\n")
        );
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
        if let Some(d) = diff_exact_declined(label, &self.declined, expected_declined) {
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
        expected_interp_refusals: &[(&str, &str)],
        expected_compiler_bugs: &[(&str, &str)],
        expected_declined: &[(&str, Decline)],
        expected_stopped: &[&str],
    ) {
        let line = self.summary_line(label);
        println!("{line}");
        assert!(
            self.ref_mismatches.is_empty(),
            "{label}: {} reference expectation mismatch(es):\n{}",
            self.ref_mismatches.len(),
            self.ref_mismatches.join("\n")
        );
        assert!(
            self.settled.is_empty(),
            "{label}: unexpected startup-settled cells: {:?}",
            self.settled
        );
        assert!(
            expected_interp_refusals.windows(2).all(|w| w[0].0 < w[1].0),
            "{label}: expected_interp_refusals must be strictly sorted"
        );
        assert!(
            expected_compiler_bugs.windows(2).all(|w| w[0].0 < w[1].0),
            "{label}: expected_compiler_bugs must be strictly sorted"
        );
        let mut combined: Vec<(&str, &str)> = expected_interp_refusals
            .iter()
            .chain(expected_compiler_bugs)
            .copied()
            .collect();
        combined.sort_by_key(|&(cell, _)| cell);
        let mut diffs = Vec::new();
        if let Some(d) = diff_exact_wrong(label, &self.wrong, &combined) {
            diffs.push(d);
        }
        if let Some(d) = diff_exact_declined(label, &self.declined, expected_declined) {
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
    const EXPECTED_DECLINED: &[(&str, Decline)] = &[
        ("ViewMerge_AppendWrongType", Decline::Interned),
        ("ViewMerge_HeadWrongType", Decline::Interned),
    ];
    const EXPECTED_STOPPED: &[&str] = &["ViewMerge_CardinalityWrongType", "ViewMerge_LenWrongType"];
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(Context::CANONICAL, &STD_MODULE_PROBES[..14]);
        stats.assert_exact("seq_finiteset", EXPECTED_DECLINED, EXPECTED_STOPPED);
    });
}

#[test]
fn bags_and_selectseq_error_class_matrix() {
    const EXPECTED_DECLINED: &[(&str, Decline)] = &[
        ("ViewMerge_BagAddWrongType", Decline::Interned),
        ("ViewMerge_BagCardinalityValid", Decline::Interned),
        ("ViewMerge_BagCardinalityWrongType", Decline::Interned),
        ("ViewMerge_BagToSetWrongType", Decline::Interned),
        ("ViewMerge_CopiesInValid", Decline::Interned),
        ("ViewMerge_CopiesInWrongType", Decline::Interned),
        ("ViewMerge_SelectSeqWrongType", Decline::Interned),
        ("ViewMerge_SetToBagValid", Decline::Feature),
        ("ViewMerge_SetToBagWrongType", Decline::Interned),
    ];
    const EXPECTED_STOPPED: &[&str] = &[
        "DirectInv_BagCardinalityValid",
        "DirectInv_BagCardinalityWrongType",
        "DirectInv_CopiesInValid",
        "DirectInv_CopiesInWrongType",
        "DirectNext_BagCardinalityValid",
        "DirectNext_BagCardinalityWrongType",
        "DirectNext_CopiesInValid",
        "DirectNext_CopiesInWrongType",
        "IfMixed_BagCardinalityValid",
        "IfMixed_BagCardinalityWrongType",
        "IfMixed_CopiesInValid",
        "IfMixed_CopiesInWrongType",
        "InNextPrimed_BagCardinalityValid",
        "InNextPrimed_BagCardinalityWrongType",
        "InNextPrimed_CopiesInValid",
        "InNextPrimed_CopiesInWrongType",
        "InstanceTop_BagCardinalityValid",
        "InstanceTop_BagCardinalityWrongType",
        "InstanceTop_CopiesInValid",
        "InstanceTop_CopiesInWrongType",
        "LetRepeated_BagCardinalityValid",
        "LetRepeated_BagCardinalityWrongType",
        "LetRepeated_CopiesInValid",
        "LetRepeated_CopiesInWrongType",
        "OpRepeated_BagCardinalityValid",
        "OpRepeated_BagCardinalityWrongType",
        "OpRepeated_CopiesInValid",
        "OpRepeated_CopiesInWrongType",
        "PrunedConstraint_BagCardinalityValid",
        "PrunedConstraint_BagCardinalityWrongType",
        "PrunedConstraint_CopiesInValid",
        "PrunedConstraint_CopiesInWrongType",
        "QuantCommaExists_BagCardinalityValid",
        "QuantCommaExists_BagCardinalityWrongType",
        "QuantCommaExists_CopiesInValid",
        "QuantCommaExists_CopiesInWrongType",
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
    const EXPECTED_DECLINED: &[(&str, Decline)] = &[
        ("ViewMerge_CrossValid", Decline::Feature),
        ("ViewMerge_CrossWrongType", Decline::Interned),
    ];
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
    const EXPECTED_DECLINED: &[(&str, Decline)] =
        &[("ViewMerge_DomainWrongType", Decline::Interned)];
    const EXPECTED_STOPPED: &[&str] = &["ViewMerge_ArithWrongType", "ViewMerge_ExceptWrongKind"];
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(Context::CANONICAL, ARITH_INDEX_PROBES);
        stats.assert_exact("arith_index", EXPECTED_DECLINED, EXPECTED_STOPPED);
    });
}

#[test]
fn short_circuit_and_eval_order_matrix() {
    const EXPECTED_DECLINED: &[(&str, Decline)] = &[];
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

    const EXPECTED_DECLINED: &[(&str, Decline)] = &[];
    const EXPECTED_STOPPED: &[&str] = &[];
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(&Context::EXTRA[..9], EXTRA_CONTEXT_PROBES);
        stats.assert_exact("extra_scoping", EXPECTED_DECLINED, EXPECTED_STOPPED);
    });
}

#[test]
fn extra_context_variants_control_view_matrix() {
    const EXPECTED_DECLINED: &[(&str, Decline)] = &[
        ("InInit_AndReachedError", Decline::Feature),
        ("InInit_DivByZero", Decline::Feature),
        ("InInit_FnApplyOutOfDomain", Decline::Feature),
        ("InInit_HeadEmpty", Decline::Feature),
        ("InInit_SubseteqWrongType", Decline::Feature),
    ];
    const EXPECTED_STOPPED: &[&str] = &[
        "QuantCommaForall_AndReachedError",
        "QuantCommaForall_DivByZero",
        "QuantCommaForall_FnApplyOutOfDomain",
        "QuantCommaForall_HeadEmpty",
        "QuantCommaForall_SubseteqWrongType",
        "QuantNested_AndReachedError",
        "QuantNested_DivByZero",
        "QuantNested_FnApplyOutOfDomain",
        "QuantNested_HeadEmpty",
        "QuantNested_SubseteqWrongType",
    ];
    on_checker_stack(|| {
        let mut stats = MatrixStats::default();
        stats.run_cells(&Context::EXTRA[9..], EXTRA_CONTEXT_PROBES);
        stats.assert_exact("extra_control_view", EXPECTED_DECLINED, EXPECTED_STOPPED);
    });
}

/// Active regression lock for confirmed pre-existing `master` operator error-class and refusal
/// gaps (see `KNOWN_MASTER_BUG_PROBES` doc comment for exact TLC, interpreter, and compiled
/// verdicts). Separates the 11 cells where the interpreter refuses while the compiler already
/// matches TLC from the 15 real compiler error-class bugs, locking every diagnostic string; the
/// follow-up operator error-class PR will remove the compiler bug list and add
/// `tests/soundness_audit/` regression cases
#[test]
fn known_master_bug_set_error_class_and_refusal_parity() {
    /// Interpreter returns `End::Refused`, while the compiled model already matches TLC
    /// (exit 76 `InvariantError("Inv")` on `DirectInv`/`IfMixed`, exit 75 `EvalError` on `Next`)
    const EXPECTED_INTERP_REFUSAL_COMPILER_MATCHES_TLC: &[(&str, &str)] = &[
        (
            "DirectInv_BigUnionNonSetWrongType",
            "DirectInv_BigUnionNonSetWrongType (raw): compiled InvariantError(\"Inv\") != reference Refused",
        ),
        (
            "DirectInv_BigUnionWrongType",
            "DirectInv_BigUnionWrongType (raw): compiled InvariantError(\"Inv\") != reference Refused",
        ),
        (
            "DirectInv_SetCupWrongType",
            "DirectInv_SetCupWrongType (raw): compiled InvariantError(\"Inv\") != reference Refused",
        ),
        (
            "DirectNext_BigUnionWrongType",
            "DirectNext_BigUnionWrongType (raw): compiled NextError(EvalError) != reference Refused",
        ),
        (
            "IfMixed_BigUnionNonSetWrongType",
            "IfMixed_BigUnionNonSetWrongType (raw): compiled InvariantError(\"Inv\") != reference Refused",
        ),
        (
            "IfMixed_BigUnionWrongType",
            "IfMixed_BigUnionWrongType (raw): compiled InvariantError(\"Inv\") != reference Refused",
        ),
        (
            "IfMixed_SetCupWrongType",
            "IfMixed_SetCupWrongType (raw): compiled InvariantError(\"Inv\") != reference Refused",
        ),
        (
            "InstanceTop_BigUnionWrongType",
            "InstanceTop_BigUnionWrongType (raw): compiled NextError(EvalError) != reference Refused",
        ),
        (
            "LetRepeated_BigUnionWrongType",
            "LetRepeated_BigUnionWrongType (raw): compiled NextError(EvalError) != reference Refused",
        ),
        (
            "OpRepeated_BigUnionWrongType",
            "OpRepeated_BigUnionWrongType (raw): compiled NextError(EvalError) != reference Refused",
        ),
        (
            "QuantCommaExists_BigUnionWrongType",
            "QuantCommaExists_BigUnionWrongType (raw): compiled NextError(EvalError) != reference Refused",
        ),
    ];
    /// Real compiler error-class bugs: compiled model emits `ModuleError` (exit 255) instead of
    /// TLC's `Core` `EvalError` (exit 75) via `no_more_than -> cardinality`
    const EXPECTED_COMPILER_ERROR_CLASS_BUGS: &[(&str, &str)] = &[
        (
            "DirectNext_BigUnionNonSetWrongType",
            "DirectNext_BigUnionNonSetWrongType (raw): compiled NextError(ModuleError) != reference Refused",
        ),
        (
            "DirectNext_SetCupWrongType",
            "DirectNext_SetCupWrongType (raw): compiled NextError(ModuleError) != reference Refused",
        ),
        (
            "DirectNext_SubsetWrongType",
            "DirectNext_SubsetWrongType (raw): fault class Module (ModuleError) != reference Core (Eval)",
        ),
        (
            "InstanceTop_BigUnionNonSetWrongType",
            "InstanceTop_BigUnionNonSetWrongType (raw): compiled NextError(ModuleError) != reference Refused",
        ),
        (
            "InstanceTop_SetCupWrongType",
            "InstanceTop_SetCupWrongType (raw): compiled NextError(ModuleError) != reference Refused",
        ),
        (
            "InstanceTop_SubsetWrongType",
            "InstanceTop_SubsetWrongType (raw): fault class Module (ModuleError) != reference Core (Eval)",
        ),
        (
            "LetRepeated_BigUnionNonSetWrongType",
            "LetRepeated_BigUnionNonSetWrongType (raw): compiled NextError(ModuleError) != reference Refused",
        ),
        (
            "LetRepeated_SetCupWrongType",
            "LetRepeated_SetCupWrongType (raw): compiled NextError(ModuleError) != reference Refused",
        ),
        (
            "LetRepeated_SubsetWrongType",
            "LetRepeated_SubsetWrongType (raw): fault class Module (ModuleError) != reference Core (Eval)",
        ),
        (
            "OpRepeated_BigUnionNonSetWrongType",
            "OpRepeated_BigUnionNonSetWrongType (raw): compiled NextError(ModuleError) != reference Refused",
        ),
        (
            "OpRepeated_SetCupWrongType",
            "OpRepeated_SetCupWrongType (raw): compiled NextError(ModuleError) != reference Refused",
        ),
        (
            "OpRepeated_SubsetWrongType",
            "OpRepeated_SubsetWrongType (raw): fault class Module (ModuleError) != reference Core (Eval)",
        ),
        (
            "QuantCommaExists_BigUnionNonSetWrongType",
            "QuantCommaExists_BigUnionNonSetWrongType (raw): compiled NextError(ModuleError) != reference Refused",
        ),
        (
            "QuantCommaExists_SetCupWrongType",
            "QuantCommaExists_SetCupWrongType (raw): compiled NextError(ModuleError) != reference Refused",
        ),
        (
            "QuantCommaExists_SubsetWrongType",
            "QuantCommaExists_SubsetWrongType (raw): fault class Module (ModuleError) != reference Core (Eval)",
        ),
    ];
    const EXPECTED_DECLINED: &[(&str, Decline)] = &[
        ("InNextPrimed_SetCupWrongType", Decline::Set),
        ("ViewMerge_BigUnionNonSetWrongType", Decline::Interned),
        ("ViewMerge_BigUnionWrongType", Decline::Interned),
        ("ViewMerge_SubsetWrongType", Decline::Interned),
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
            EXPECTED_INTERP_REFUSAL_COMPILER_MATCHES_TLC,
            EXPECTED_COMPILER_ERROR_CLASS_BUGS,
            EXPECTED_DECLINED,
            EXPECTED_STOPPED,
        );
    });
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum MisguessCellOutcome {
    Agrees { changed_layout: bool },
    Declined(Decline),
    Stopped { changed_layout: bool },
}

#[test]
fn misguess_context_operator_parity() {
    // Seeds chosen after checking `misguess` layout mutations:
    // - seed 2 declines with `Decline::Layout` across all 63 rows
    // - seeds 4 and 5 widen the state variable `x` (`changed_layout = true`) and mutate `VIEW`
    // - seed 8 leaves `x` unchanged and mutates `VIEW` so every `ViewMerge` row (including
    //   `ViewMerge_ArithValid`) reaches `Agrees` with a genuinely mutated layout
    const SEEDS: &[u64] = &[2, 4, 5, 8];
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
    const DL: MisguessCellOutcome = MisguessCellOutcome::Declined(Decline::Layout);
    const DF: MisguessCellOutcome = MisguessCellOutcome::Declined(Decline::Feature);
    const AM: MisguessCellOutcome = MisguessCellOutcome::Agrees {
        changed_layout: true,
    };
    const AU: MisguessCellOutcome = MisguessCellOutcome::Agrees {
        changed_layout: false,
    };
    const SM: MisguessCellOutcome = MisguessCellOutcome::Stopped {
        changed_layout: true,
    };
    // Exact expected outcome per `(cell, seed)` for `SEEDS = [2, 4, 5, 8]`, locking exact
    // `Decline` variants and whether each `Agrees`/`Stopped` run genuinely changed `LayoutPlan`
    const EXPECTED_ROWS: &[(&str, [MisguessCellOutcome; 4])] = &[
        ("DirectInv_AndShortCircuit", [DL, AM, AM, AU]),
        ("DirectInv_ArithValid", [DL, AM, AM, AU]),
        ("DirectInv_DivByZero", [DL, AM, AM, AU]),
        ("DirectInv_FnApplyOutOfDomain", [DL, AM, AM, AU]),
        ("DirectInv_HeadEmpty", [DL, AM, AM, AU]),
        ("DirectInv_LenValid", [DL, AM, AM, AU]),
        ("DirectInv_SetCupCapDiff", [DL, AM, AM, AU]),
        ("DirectNext_AndShortCircuit", [DL, AM, AM, AU]),
        ("DirectNext_ArithValid", [DL, AM, AM, AU]),
        ("DirectNext_DivByZero", [DL, AM, AM, AU]),
        ("DirectNext_FnApplyOutOfDomain", [DL, AM, AM, AU]),
        ("DirectNext_HeadEmpty", [DL, AM, AM, AU]),
        ("DirectNext_LenValid", [DL, AM, AM, AU]),
        ("DirectNext_SetCupCapDiff", [DL, AM, AM, AU]),
        ("IfMixed_AndShortCircuit", [DL, AM, AM, AU]),
        ("IfMixed_ArithValid", [DL, AM, AM, AU]),
        ("IfMixed_DivByZero", [DL, AM, AM, AU]),
        ("IfMixed_FnApplyOutOfDomain", [DL, AM, AM, AU]),
        ("IfMixed_HeadEmpty", [DL, AM, AM, AU]),
        ("IfMixed_LenValid", [DL, AM, AM, AU]),
        ("IfMixed_SetCupCapDiff", [DL, AM, AM, AU]),
        ("InstanceTop_AndShortCircuit", [DL, AM, AM, AU]),
        ("InstanceTop_ArithValid", [DL, AM, AM, AU]),
        ("InstanceTop_DivByZero", [DL, AM, AM, AU]),
        ("InstanceTop_FnApplyOutOfDomain", [DL, AM, AM, AU]),
        ("InstanceTop_HeadEmpty", [DL, AM, AM, AU]),
        ("InstanceTop_LenValid", [DL, AM, AM, AU]),
        ("InstanceTop_SetCupCapDiff", [DL, AM, AM, AU]),
        ("LetRepeated_AndShortCircuit", [DL, AM, AM, AU]),
        ("LetRepeated_ArithValid", [DL, AM, AM, AU]),
        ("LetRepeated_DivByZero", [DL, AM, AM, AU]),
        ("LetRepeated_FnApplyOutOfDomain", [DL, AM, AM, AU]),
        ("LetRepeated_HeadEmpty", [DL, AM, AM, AU]),
        ("LetRepeated_LenValid", [DL, AM, AM, AU]),
        ("LetRepeated_SetCupCapDiff", [DL, AM, AM, AU]),
        ("OpRepeated_AndShortCircuit", [DL, AM, AM, AU]),
        ("OpRepeated_ArithValid", [DL, AM, AM, AU]),
        ("OpRepeated_DivByZero", [DL, AM, AM, AU]),
        ("OpRepeated_FnApplyOutOfDomain", [DL, AM, AM, AU]),
        ("OpRepeated_HeadEmpty", [DL, AM, AM, AU]),
        ("OpRepeated_LenValid", [DL, AM, AM, AU]),
        ("OpRepeated_SetCupCapDiff", [DL, AM, AM, AU]),
        ("PrunedConstraint_AndShortCircuit", [DL, AM, AM, AU]),
        ("PrunedConstraint_ArithValid", [DL, AM, AM, AU]),
        ("PrunedConstraint_DivByZero", [DL, AM, AM, AU]),
        ("PrunedConstraint_FnApplyOutOfDomain", [DL, AM, AM, AU]),
        ("PrunedConstraint_HeadEmpty", [DL, AM, AM, AU]),
        ("PrunedConstraint_LenValid", [DL, AM, AM, AU]),
        ("PrunedConstraint_SetCupCapDiff", [DL, AM, AM, AU]),
        ("QuantCommaExists_AndShortCircuit", [DL, AM, AM, AU]),
        ("QuantCommaExists_ArithValid", [DL, AM, AM, AU]),
        ("QuantCommaExists_DivByZero", [DL, AM, AM, AU]),
        ("QuantCommaExists_FnApplyOutOfDomain", [DL, AM, AM, AU]),
        ("QuantCommaExists_HeadEmpty", [DL, AM, AM, AU]),
        ("QuantCommaExists_LenValid", [DL, AM, AM, AU]),
        ("QuantCommaExists_SetCupCapDiff", [DL, AM, AM, AU]),
        ("ViewMerge_AndShortCircuit", [DL, AM, DF, AM]),
        ("ViewMerge_ArithValid", [DL, DF, DF, AM]),
        ("ViewMerge_DivByZero", [DL, AM, AM, AU]),
        ("ViewMerge_FnApplyOutOfDomain", [DL, AM, AM, AM]),
        ("ViewMerge_HeadEmpty", [DL, AM, AM, AM]),
        ("ViewMerge_LenValid", [DL, SM, AM, AM]),
        ("ViewMerge_SetCupCapDiff", [DL, SM, DF, AM]),
    ];

    assert!(
        EXPECTED_ROWS.windows(2).all(|w| w[0].0 < w[1].0),
        "misguess EXPECTED_ROWS must stay strictly sorted"
    );
    let expected_map: BTreeMap<&str, &[MisguessCellOutcome; 4]> =
        EXPECTED_ROWS.iter().map(|(k, v)| (*k, v)).collect();
    assert_eq!(
        expected_map.len(),
        MISGUESS_CONTEXTS.len() * MISGUESS_PROBES.len(),
        "misguess EXPECTED_ROWS must cover every (context, probe) cell once"
    );

    on_checker_stack(|| {
        let mut total = 0usize;
        let mut mutated_agreed = 0usize;
        let mut unchanged_agreed = 0usize;
        let mut declined = 0usize;
        let mut stopped = 0usize;
        let mut wrong = Vec::new();
        let mut row_mismatches = Vec::new();
        let mut rows_without_mutated_agree = Vec::new();
        let mut seen_cells = BTreeSet::new();

        for &ctx in MISGUESS_CONTEXTS {
            for probe in MISGUESS_PROBES {
                let case = ctx.build(probe);
                let cell = format!("{}_{}", ctx.name(), probe.name);
                assert!(
                    seen_cells.insert(cell.clone()),
                    "duplicate misguess cell `{cell}`"
                );
                let (ran, verdict) = case.run_with_verdict();
                let expected_ref = expected_reference(ctx, probe);
                if let Some(mismatch) =
                    check_reference(&cell, &expected_ref, &ran.reference, verdict.as_ref())
                {
                    panic!("{mismatch}");
                }
                let Some(Ok(model)) = &ran.compiled else {
                    panic!("misguess baseline cell `{cell}` failed to compile under normal hints");
                };
                let expected_row = *expected_map
                    .get(cell.as_str())
                    .unwrap_or_else(|| panic!("missing expected misguess row for `{cell}`"));
                let mut actual_row = Vec::with_capacity(SEEDS.len());
                let mut row_mutated_agrees = 0usize;
                for &seed in SEEDS {
                    total += 1;
                    let MisguessRun {
                        outcome,
                        changed_layout,
                    } = model.misguessed_strict(&ran.reference, verdict.as_ref(), seed);
                    match outcome {
                        Outcome::Agrees => {
                            if changed_layout {
                                mutated_agreed += 1;
                                row_mutated_agrees += 1;
                            } else {
                                unchanged_agreed += 1;
                            }
                            actual_row.push(MisguessCellOutcome::Agrees { changed_layout });
                        }
                        Outcome::Declined(d) => {
                            declined += 1;
                            actual_row.push(MisguessCellOutcome::Declined(d));
                        }
                        Outcome::Stopped => {
                            stopped += 1;
                            actual_row.push(MisguessCellOutcome::Stopped { changed_layout });
                        }
                        Outcome::Wrong(why) => {
                            wrong.push(format!("{cell} seed={seed}: {why}"));
                        }
                    }
                }
                if row_mutated_agrees == 0 {
                    rows_without_mutated_agree.push(cell.clone());
                }
                if actual_row.len() == expected_row.len() && actual_row.as_slice() != expected_row {
                    row_mismatches.push(format!(
                        "{cell}: actual {actual_row:?} != expected {expected_row:?}"
                    ));
                }
            }
        }

        eprintln!(
            "[misguess] total={total} mutated_agreed={mutated_agreed} unchanged_agreed={unchanged_agreed} declined={declined} stopped={stopped} wrong={}",
            wrong.len()
        );
        assert!(
            wrong.is_empty(),
            "misguess parity had {} wrong outcome(s):\n{}",
            wrong.len(),
            wrong.join("\n")
        );
        assert!(
            rows_without_mutated_agree.is_empty(),
            "every misguess row must reach Agrees with a mutated layout at least once; missing: {rows_without_mutated_agree:?}"
        );
        assert!(
            row_mismatches.is_empty(),
            "misguess per-seed outcomes drifted from expected table:\n{}",
            row_mismatches.join("\n")
        );
    });
}
