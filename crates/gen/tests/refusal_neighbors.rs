//! Exhaustive contract test for the typed [`DeclineRule`] registry.
//!
//! Iterates over [`DeclineRule::ALL`] with an exhaustive `match` (no wildcard arm). Each rule
//! supplies:
//! - a minimal TLA+ specification and cfg that must decline with that exact [`DeclineRule`], and
//! - a minimal neighboring TLA+ specification and cfg just across the boundary that must compile
//!   cleanly, proving the refusal rule is neither overly broad nor regressing adjacent specs.

#![deny(clippy::wildcard_enum_match_arm)]

#[path = "../../../tests/support/pipeline.rs"]
mod pipeline;

use std::collections::BTreeSet;

use pipeline::{CompileError, Fixture};
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, DeclineRule, EffectGrant, lower::LowerError,
};
use warpspec_interp::{
    Limits, Options, RunConfig, StartupOutcome, WalkKind, WalkPlan, startup_walk,
};

const CPU: CompileRequest = CompileRequest::verdict(CompileTarget::Cpu(EffectGrant::Denied));
const GPU: CompileRequest = CompileRequest::verdict(CompileTarget::Gpu);

#[derive(Clone, Copy)]
enum LoadMode {
    Search,
    Walk,
}

struct Case {
    tla: &'static str,
    cfg: &'static str,
    request: CompileRequest,
    compile_options: CompileOptions,
    mode: LoadMode,
}

impl Case {
    fn cpu(tla: &'static str, cfg: &'static str) -> Self {
        Self {
            tla,
            cfg,
            request: CPU,
            compile_options: CompileOptions::default(),
            mode: LoadMode::Search,
        }
    }

    fn gpu(tla: &'static str, cfg: &'static str) -> Self {
        Self {
            tla,
            cfg,
            request: GPU,
            compile_options: CompileOptions::default(),
            mode: LoadMode::Search,
        }
    }

    fn with_compile_options(mut self, compile_options: CompileOptions) -> Self {
        self.compile_options = compile_options;
        self
    }

    fn with_walk_mode(mut self) -> Self {
        self.mode = LoadMode::Walk;
        self
    }

    fn compile(&self) -> Result<(), String> {
        match self.compile_raw()? {
            Ok(()) => Ok(()),
            Err(CompileError::Compile(LowerError::Declined(reason))) => {
                Err(format!("DECLINED({:?}): {reason}", reason.decline_rule()))
            }
            Err(other) => Err(format!("compile failed: {other}")),
        }
    }

    fn compile_raw(&self) -> Result<Result<(), CompileError>, String> {
        let tla = format!("---- MODULE Neighbor ----\n{}\n====\n", self.tla);
        match self.mode {
            LoadMode::Search => {
                let fixture = Fixture::load("Neighbor", &tla, self.cfg)
                    .map_err(|e| format!("startup failed: {e}"))?;
                Ok(fixture
                    .compile(self.request, self.compile_options)
                    .map(drop))
            }
            LoadMode::Walk => {
                let dir = tempfile::tempdir().map_err(|e| format!("tempdir: {e}"))?;
                let spec = dir.path().join("Neighbor.tla");
                let cfg = dir.path().join("Neighbor.cfg");
                std::fs::write(&spec, &tla).map_err(|e| format!("write spec: {e}"))?;
                std::fs::write(&cfg, self.cfg).map_err(|e| format!("write cfg: {e}"))?;
                let opts = Options {
                    walk: Some(WalkKind::Simulate),
                    ..Options::default()
                };
                let plan = WalkPlan {
                    kind: WalkKind::Simulate,
                    options: warpspec_interp::SimOptions {
                        traces: 1,
                        depth: 3,
                        seed: 1,
                        startup_seed: 1,
                        replay: None,
                        refuse_draws: false,
                        file: None,
                        workers: 1,
                        per_worker: None,
                    },
                    configured_traces: 1,
                    aril: 1,
                };
                let snap = startup_walk(
                    &spec,
                    &cfg,
                    RunConfig::recorded(opts, Limits::default()),
                    plan,
                    |outcome| {
                        Ok(match outcome {
                            StartupOutcome::Settled(report) => {
                                Err(format!("startup settled: {:?}", report.verdict))
                            }
                            StartupOutcome::Ready(ready) => ready
                                .snapshot()
                                .cloned()
                                .map_err(|reason| format!("snapshot declined: {reason}")),
                        })
                    },
                )
                .map_err(|e| format!("startup failed: {e:?}"))??;
                let input = snap
                    .compiler_input(self.request)
                    .map_err(|e| format!("compiler input declined: {e}"))?;
                Ok(
                    warpspec_gen::pipeline::compile(&input, self.compile_options)
                        .map(drop)
                        .map_err(CompileError::Compile),
                )
            }
        }
    }
}

struct RulePair {
    trigger: Case,
    neighbor: Case,
}

fn pair_for(rule: DeclineRule) -> RulePair {
    match rule {
        DeclineRule::MissingInit => RulePair {
            trigger: Case::cpu(
                "Init == TRUE\nNext == TRUE\nSpec == Init /\\ [][Next]_<<>>",
                "SPECIFICATION Spec\n",
            ),
            neighbor: Case::cpu(
                "VARIABLE x\nInit == x = 0\nNext == x' = 0\nSpec == Init /\\ [][Next]_x",
                "SPECIFICATION Spec\n",
            ),
        },
        DeclineRule::MissingNext => RulePair {
            trigger: Case::cpu("EXTENDS TLC\nInit == TLCGet(\"level\") = 1", "INIT Init\n"),
            neighbor: Case::cpu(
                "VARIABLE x\nInit == x = 0\nNext == x' = x",
                "INIT Init\nNEXT Next\n",
            ),
        },
        DeclineRule::DeferredCapture => RulePair {
            trigger: Case::cpu(
                "EXTENDS Naturals\nVARIABLE x\nInc(n) == n + 1\nUse(F(_)) == x' = F(0)\nInit == x = 0\nNext == Use(Inc)",
                "INIT Init\nNEXT Next\n",
            ),
            neighbor: Case::cpu(
                "EXTENDS Naturals\nVARIABLE x\nInc(n) == n + 1\nUse == x' = Inc(0)\nInit == x = 0\nNext == Use",
                "INIT Init\nNEXT Next\n",
            ),
        },
        DeclineRule::UnsupportedSyntax => RulePair {
            trigger: Case::cpu(
                "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == LET E == INSTANCE TLCExt IN x' = IF E!Trace = <<>> THEN 0 ELSE 1",
                "INIT Init\nNEXT Next\n",
            ),
            neighbor: Case::cpu(
                "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == LET y == <<>> IN x' = IF y = <<>> THEN 0 ELSE 1",
                "INIT Init\nNEXT Next\n",
            ),
        },
        DeclineRule::UnsupportedActionEntry => RulePair {
            trigger: Case::cpu(
                "EXTENDS Naturals\nVARIABLE x\nInit == <<1>>_<<>> /\\ x = 0\nNext == UNCHANGED x",
                "INIT Init\nNEXT Next\n",
            ),
            neighbor: Case::cpu(
                "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == <<x' = 1 - x>>_x",
                "INIT Init\nNEXT Next\n",
            ),
        },
        DeclineRule::ActionCompositionWithOuterChecks => RulePair {
            trigger: Case::cpu(
                "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == (x' = 1) \\cdot (x' = 2)\nAct == x' >= 0",
                "INIT Init\nNEXT Next\nACTION_CONSTRAINT Act\n",
            ),
            neighbor: Case::cpu(
                "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == (x' = 1) \\cdot (x' = 2)",
                "INIT Init\nNEXT Next\n",
            ),
        },
        DeclineRule::MissingLivenessPlan => RulePair {
            trigger: Case::cpu(
                "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nProp == TRUE \\/ <>(x = 1)",
                "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            )
            .with_walk_mode(),
            neighbor: Case::cpu(
                "EXTENDS Naturals\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nProp == <>(x = 1)",
                "INIT Init\nNEXT Next\nPROPERTY Prop\n",
            ),
        },
        DeclineRule::SymmetryUnsupported => RulePair {
            trigger: Case::cpu(
                "EXTENDS Naturals, TLC\nCONSTANT P\nVARIABLE x\nSym == Permutations(P)\nInit == x = {}\nNext == \\E p \\in P, i \\in 1..30 : x' = {<<p, i>>}",
                "CONSTANT P = {p1, p2, p3, p4, p5, p6, p7}\nSYMMETRY Sym\nINIT Init\nNEXT Next\n",
            ),
            neighbor: Case::cpu(
                "EXTENDS Naturals, TLC\nCONSTANT P\nVARIABLE x\nSym == Permutations(P)\nInit == x = {}\nNext == \\E p \\in P, i \\in 1..30 : x' = {<<p, i>>}",
                "CONSTANT P = {p1, p2, p3, p4, p5}\nSYMMETRY Sym\nINIT Init\nNEXT Next\n",
            ),
        },
        DeclineRule::SymmetryTypedModelIntern => RulePair {
            trigger: Case::cpu(
                "EXTENDS Naturals, TLC\nCONSTANTS T_a, T_b\nVARIABLE x\nSym == Permutations({T_a, T_b})\nInit == x = T_a\nNext == x' = IF x = T_a THEN <<1, 2>> ELSE T_a",
                "CONSTANTS T_a = T_a T_b = T_b\nSYMMETRY Sym\nINIT Init\nNEXT Next\n",
            ),
            neighbor: Case::cpu(
                "EXTENDS Naturals, TLC\nCONSTANTS a, b\nVARIABLE x\nSym == Permutations({a, b})\nInit == x = a\nNext == x' = IF x = a THEN <<1, 2>> ELSE a",
                "CONSTANTS a = a b = b\nSYMMETRY Sym\nINIT Init\nNEXT Next\n",
            ),
        },
        DeclineRule::FunctionDomainLimit => RulePair {
            trigger: Case::cpu(
                "EXTENDS Naturals\nVARIABLE f\nInit == f = [i \\in 1..65 |-> 0]\nNext == f' = [f EXCEPT ![1] = 1 - @]",
                "INIT Init\nNEXT Next\n",
            ),
            neighbor: Case::cpu(
                "EXTENDS Naturals\nVARIABLE f\nInit == f = [i \\in 1..64 |-> 0]\nNext == f' = [f EXCEPT ![1] = 1 - @]",
                "INIT Init\nNEXT Next\n",
            ),
        },
        DeclineRule::LoweringCapacityLimit => RulePair {
            trigger: Case::cpu(
                "EXTENDS Naturals\nVARIABLES n, s\nInit == n = 1 /\\ s = {}\nNext == n' = n + 1 /\\ s' = 1..n",
                "INIT Init\nNEXT Next\n",
            )
            .with_compile_options(CompileOptions {
                set_cap: Some(4097),
                int_bits: Some(4),
                ..CompileOptions::default()
            }),
            neighbor: Case::cpu(
                "EXTENDS Naturals\nVARIABLES n, s\nInit == n = 1 /\\ s = {}\nNext == n' = n + 1 /\\ s' = 1..n",
                "INIT Init\nNEXT Next\n",
            )
            .with_compile_options(CompileOptions {
                set_cap: Some(8),
                int_bits: Some(4),
                ..CompileOptions::default()
            }),
        },
        DeclineRule::UnsupportedFunctionDomainSort => RulePair {
            trigger: Case::gpu(
                "EXTENDS Naturals\nVARIABLE f\nInit == f = [k \\in {<<1, 2>>, <<2, 1>>} |-> 0]\nNext == f' = [f EXCEPT ![<<1, 2>>] = 1 - @]",
                "INIT Init\nNEXT Next\n",
            ),
            neighbor: Case::cpu(
                "EXTENDS Naturals\nVARIABLE f\nInit == f = [k \\in {<<1, 2>>, <<2, 1>>} |-> 0]\nNext == f' = [f EXCEPT ![<<1, 2>>] = 1 - @]",
                "INIT Init\nNEXT Next\n",
            ),
        },
        DeclineRule::GpuTargetRefusal => RulePair {
            trigger: Case::gpu(
                "EXTENDS Naturals\nVARIABLE x\nInit == x = {}\nNext == \\E n \\in 1..3 : n \\notin x /\\ x' = x \\cup {n}\nInv == DOMAIN [i \\in x |-> 1] = x",
                "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            ),
            neighbor: Case::gpu(
                "EXTENDS Naturals\nVARIABLE x\nInit == x = {}\nNext == \\E n \\in 1..3 : n \\notin x /\\ x' = x \\cup {n}\nInv == \\A n \\in x : [i \\in x |-> i + 1][n] = n + 1",
                "INIT Init\nNEXT Next\nINVARIANT Inv\n",
            ),
        },
        DeclineRule::InitPartialFault => RulePair {
            trigger: Case::gpu(
                "EXTENDS Integers\nVARIABLE x\nInit == x = 1 \\/ x = 2 \\/ x = 1 \\div 0\nNext == x' = x",
                "INIT Init\nNEXT Next\n",
            ),
            neighbor: Case::gpu(
                "EXTENDS Integers\nVARIABLE x\nInit == x = 1 \\/ x = 2\nNext == x' = x",
                "INIT Init\nNEXT Next\n",
            ),
        },
        DeclineRule::InitViewTrap => RulePair {
            trigger: Case::cpu(
                "EXTENDS Naturals, Sequences\nVARIABLE x\nOp(a) == 1\nInit == x = 0\nNext == x' = 1 - x\nV == IF x = 0 THEN Len(SelectSeq(<<1>>, Op)) ELSE x",
                "INIT Init\nNEXT Next\nVIEW V\n",
            ),
            neighbor: Case::cpu(
                "EXTENDS Naturals, Sequences\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nV == IF x = 0 THEN Len(SelectSeq(<<1>>, LAMBDA a : a = 1)) ELSE x",
                "INIT Init\nNEXT Next\nVIEW V\n",
            ),
        },
        DeclineRule::PrunedInitOutsideLayout => RulePair {
            trigger: Case::cpu(
                "EXTENDS Naturals, Sequences\nVARIABLE q\nInit == q \\in {<<>>, <<1, 2, 3, 4, 5, 6, 7, 8, 9, 100>>}\nNext == q' = Append(q, 2)\nKeep == q = <<>> \\/ Head(q) = 2",
                "INIT Init\nNEXT Next\nCONSTRAINT Keep\n",
            )
            .with_compile_options(CompileOptions {
                seq_words: Some(1),
                ..CompileOptions::default()
            }),
            neighbor: Case::cpu(
                "EXTENDS Naturals, Sequences\nVARIABLE q\nInit == q \\in {<<>>, <<1, 2, 3, 4, 5, 6, 7, 8, 100>>}\nNext == q' = Append(q, 2)\nKeep == q = <<>> \\/ Head(q) = 2",
                "INIT Init\nNEXT Next\nCONSTRAINT Keep\n",
            )
            .with_compile_options(CompileOptions {
                seq_words: Some(1),
                ..CompileOptions::default()
            }),
        },
        DeclineRule::IncompatibleRegisterForm => RulePair {
            trigger: Case::gpu(
                "CONSTANT m1\nVARIABLES a, b\nInit == a = {} /\\ b = {}\nNext == a' = (IF a = {} THEN {\"x\"} ELSE {}) /\\ b' = (IF b = {} THEN {m1} ELSE {})\nInv == a = b",
                "CONSTANT m1 = m1\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
            ),
            neighbor: Case::gpu(
                "CONSTANT m1\nVARIABLES a, b\nInit == a = {} /\\ b = {}\nNext == a' = (IF a = {} THEN {\"x\"} ELSE {}) /\\ b' = (IF b = {} THEN {\"y\"} ELSE {})\nInv == a = b",
                "CONSTANT m1 = m1\nINIT Init\nNEXT Next\nINVARIANT Inv\n",
            ),
        },
        DeclineRule::ValuelessVariable => RulePair { trigger: Case::gpu("EXTENDS Naturals\nVARIABLE x\nInit == x \\in {}\nNext == x' = 1 - x", "INIT Init\nNEXT Next\n"), neighbor: Case::gpu("EXTENDS Naturals\nVARIABLE x\nInit == x \\in {0}\nNext == x' = 1 - x", "INIT Init\nNEXT Next\n"), },
        DeclineRule::ViewOfChangingDomain => RulePair { trigger: Case::cpu("EXTENDS Naturals\nVARIABLE f\nInit == f = [i \\in {5} |-> 0]\nNext == IF DOMAIN f = {5} THEN f' = [i \\in {5, 7} |-> 0] ELSE f' = [i \\in {5} |-> 0]\nV == f", "INIT Init\nNEXT Next\nVIEW V\n"), neighbor: Case::cpu("EXTENDS Naturals\nVARIABLE f\nInit == f = [i \\in {5} |-> 0]\nNext == IF DOMAIN f = {5} THEN f' = [i \\in {5, 7} |-> 0] ELSE f' = [i \\in {5} |-> 0]\nV == DOMAIN f", "INIT Init\nNEXT Next\nVIEW V\n"), },
        DeclineRule::LargeInitialFilter => RulePair { trigger: Case::cpu("EXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x \\in {E \\in SUBSET (SUBSET (1..4)) : \\A a, b, c \\in E : Cardinality(a \\cup b \\cup c) <= 4}\nNext == UNCHANGED x", "INIT Init\nNEXT Next\n"), neighbor: Case::cpu("EXTENDS Naturals, FiniteSets\nVARIABLE x\nInit == x \\in {E \\in SUBSET (SUBSET (1..2)) : \\A a, b, c \\in E : Cardinality(a \\cup b \\cup c) <= 4}\nNext == UNCHANGED x", "INIT Init\nNEXT Next\n"), },
        DeclineRule::VaryingShape => RulePair { trigger: Case::gpu("EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == (IF x = 0 THEN 1 ELSE <<x>>) # 2", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), neighbor: Case::gpu("EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == (IF x = 0 THEN 1 ELSE x) # 2", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), },
        DeclineRule::RuntimeOperand => RulePair { trigger: Case::cpu("EXTENDS Naturals\nVARIABLE r\nInit == r = [a |-> 0]\nNext == r' = IF \"b\" \\in DOMAIN r THEN [a |-> 0] ELSE [a |-> 0, b |-> 1]\nInv == \\A f \\in DOMAIN r : r[f] < 3", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), neighbor: Case::cpu("EXTENDS Naturals\nVARIABLE r\nInit == r = [a |-> 0]\nNext == r' = IF \"b\" \\in DOMAIN r THEN [a |-> 0] ELSE [a |-> 0, b |-> 1]\nInv == r.a < 3", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), },
        DeclineRule::LazyValue => RulePair { trigger: Case::cpu("EXTENDS Integers, FiniteSets, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == IsFiniteSet(x)", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), neighbor: Case::cpu("EXTENDS Integers, FiniteSets, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == IsFiniteSet({x})", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), },
        DeclineRule::OperandSort => RulePair { trigger: Case::cpu("EXTENDS Integers, FiniteSets, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == Cardinality(x) = 1", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), neighbor: Case::cpu("EXTENDS Integers, FiniteSets, TLC\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == Cardinality({x}) = 1", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), },
        DeclineRule::IncomparableOperands => RulePair { trigger: Case::cpu("EXTENDS Integers, Functions\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == IsInjective([a |-> x, b |-> \"s\"])", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), neighbor: Case::cpu("EXTENDS Integers, Functions\nVARIABLE x\nInit == x = 0\nNext == x' = 1 - x\nInv == IsInjective([a |-> x, b |-> 5])", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), },
        DeclineRule::UnprovenOperation => RulePair { trigger: Case::cpu("EXTENDS Integers, SequencesExt\nVARIABLE x\nInit == x = <<>>\nNext == x' = <<1, 2>>\nInv == Len(SetToSeq({x})) = 1", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), neighbor: Case::cpu("EXTENDS Integers, SequencesExt\nVARIABLE x\nInit == x = <<>>\nNext == x' = <<1, 2>>\nInv == ToSet(x) \\subseteq {1, 2}", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), },
        DeclineRule::IntermediateState => RulePair { trigger: Case::cpu("EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == (x' = 1) \\cdot (UNCHANGED <<x + 1>> /\\ x' = 0)", "INIT Init\nNEXT Next\n"), neighbor: Case::cpu("EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == (x' = 1) \\cdot (UNCHANGED x)", "INIT Init\nNEXT Next\n"), },
        DeclineRule::EffectPlacement => RulePair { trigger: Case::cpu("EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == TLCSet(-1, 1) /\\ x' = 1 - x", "INIT Init\nNEXT Next\n"), neighbor: Case::cpu("EXTENDS Integers, TLC\nVARIABLE x\nInit == x = 0\nNext == Assert(x < 2, \"x\") /\\ x' = 1 - x", "INIT Init\nNEXT Next\n"), },
        DeclineRule::CertainFailure => RulePair { trigger: Case::cpu("EXTENDS Naturals\nVARIABLE s\nInit == s = {0, 1}\nNext == s' = s\nF(S) == [k \\in S |-> 10 \\div k]\nInv == F(s)[1] = 10", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), neighbor: Case::cpu("EXTENDS Naturals\nVARIABLE s\nInit == s = {2, 1}\nNext == s' = s\nF(S) == [k \\in S |-> 10 \\div k]\nInv == F(s)[1] = 10", "INIT Init\nNEXT Next\nINVARIANT Inv\n"), },
    }
}

#[test]
fn decline_rule_registry_has_unique_codes_and_messages() {
    let mut codes = BTreeSet::new();
    for &rule in DeclineRule::ALL {
        let code = rule.code();
        assert!(!code.is_empty(), "{rule:?} has empty code");
        assert!(codes.insert(code), "duplicate DeclineRule code: {code}");
        assert!(!rule.message().is_empty(), "{rule:?} has empty message");
    }
}

#[test]
fn every_decline_rule_triggers_and_has_a_passing_neighbor() {
    let mut failures = Vec::new();
    for &rule in DeclineRule::ALL {
        let pair = pair_for(rule);

        match pair.trigger.compile_raw() {
            Ok(Err(CompileError::Compile(LowerError::Declined(reason)))) => {
                if reason.decline_rule() != Some(rule) {
                    failures.push(format!(
                        "{rule:?} ({}) trigger got {:?}: {reason}",
                        rule.code(),
                        reason.decline_rule()
                    ));
                }
            }
            Ok(Err(other)) => failures.push(format!(
                "{rule:?} ({}) trigger non-decline error: {other}",
                rule.code()
            )),
            Ok(Ok(())) => failures.push(format!(
                "{rule:?} ({}) trigger unexpectedly compiled cleanly",
                rule.code()
            )),
            Err(startup) => failures.push(format!("{rule:?} ({}) trigger {startup}", rule.code())),
        }

        if let Err(err) = pair.neighbor.compile() {
            failures.push(format!("{rule:?} ({}) neighbor failed: {err}", rule.code()));
        }
    }
    assert!(
        failures.is_empty(),
        "refusal neighbor failures ({}/{}):\n{}",
        failures.len(),
        DeclineRule::ALL.len(),
        failures.join("\n")
    );
}
