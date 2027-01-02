//! Init's ordered evidence through the compiler pipeline, for CPU and GPU targets alike: a
//! check of no variables against an Init that generates no state, repeated initial states, an
//! Init that stops with an error after some states, and initial states a CONSTRAINT prunes
//! between kept ones. Every expectation was first confirmed against TLC with one worker
//! (`cargo xtask tlc probe`), and the CLI is held to the same answer

use std::path::PathBuf;
use std::process::Command;
use std::sync::{Arc, OnceLock};

use serde_json::Value;
use warpspec_abi::{FaultCause, FaultKind, InitEffect, TrapReason};
use warpspec_gen::pipeline::core_ir::{
    Action, Block, CoreExpr, Def, End as CoreEnd, InitAction, SetOp, SetSource, Stmt, verify_core,
};
use warpspec_gen::pipeline::lower::init::{
    InitEmission, InitEnd, InitEntry, InitStage, InitStates,
};
use warpspec_gen::pipeline::lower::{LowerError, init_states};
use warpspec_gen::pipeline::passes::{analyze, specialize};
use warpspec_gen::pipeline::schema::infer_schema;
use warpspec_gen::pipeline::{
    CompileOptions, CompileRequest, CompileTarget, CompiledPackage, CoreVal, DeclineReason,
    EffectGrant, VarRepr, compile,
};
use warpspec_interp::{
    CompileDecline, Limits, Options, RunConfig, StartupOutcome, StartupSnapshot, startup,
};
use warpspec_lir::ModelMeta;
use warpspec_lir::interp::{Interp, Value as LirValue};
use warpspec_lir::ir::Int;
use warpspec_lir::meta::{InitCutoff, InitError, InitItem, InitStop, Stop};
use warpspec_sema::startup::StartupRegister;
use warpspec_value::canon::{Reader, ops::as_int};

/// Both targets a verdict compiles for: each must give the same evidence
const TARGETS: [CompileTarget; 2] = [CompileTarget::Cpu(EffectGrant::Denied), CompileTarget::Gpu];

/// A spec, its cfg, and TLC's answer for it
struct Case<'a> {
    name: &'static str,
    body: &'a str,
    cfg: &'static str,
}

/// No variables at all: TLC reports 0 states generated and exit 0, never one empty state
const NO_VARIABLES: Case = Case {
    name: "NoVariables",
    body: "Init == TRUE\nNext == TRUE\nSpec == Init /\\ [][Next]_<<>>",
    cfg: "SPECIFICATION Spec",
};

/// One variable and an Init over an empty set: TLC reports 0 states generated and exit 0
const EMPTY_INIT: Case = Case {
    name: "EmptyInit",
    body: "VARIABLE x\nInit == x \\in {}\nNext == x' = x",
    cfg: "INIT Init\nNEXT Next",
};

/// The same state twice: TLC reports 4 generated, 2 distinct, exit 0
const REPEATED: Case = Case {
    name: "Repeated",
    body: "VARIABLE x\nInit == (x = 0) \\/ (x = 0)\nNext == x' = (x + 1) % 2",
    cfg: "INIT Init\nNEXT Next",
};

/// Two states, then `1 \div 0`: TLC stops with exit 75 at 2 generated and 2 distinct
const LATE_FAULT: Case = Case {
    name: "LateFault",
    body: "VARIABLE x\nInit == \\/ x = 1\n        \\/ x = 2\n        \\/ x = 1 \\div 0\nNext == x' = x",
    cfg: "INIT Init\nNEXT Next",
};

/// The error on Init's first state: TLC stops with exit 75 at 0 generated
const FIRST_FAULT: Case = Case {
    name: "FirstFault",
    body: "VARIABLE x\nInit == x \\in {0, 1} /\\ 10 \\div x > 0\nNext == x' = x",
    cfg: "INIT Init\nNEXT Next",
};

/// CONSTRAINT faults on the third candidate: TLC counts the candidate before checking CONSTRAINT
/// and stops with exit 75 at 3 generated and 2 distinct
const CONSTRAINT_FAULT: Case = Case {
    name: "ConstraintFault",
    body: "VARIABLE x\nInit == x \\in 0..2\nNext == x' = x\nKeep == 10 \\div (2 - x) > 0",
    cfg: "INIT Init\nNEXT Next\nCONSTRAINT Keep",
};

/// CONSTRAINT prints on each candidate before faulting on the third: each check effect stays at
/// its candidate's ordinal (`InitEffect::Check(at)`)
const CONSTRAINT_PRINT_FAULT: Case = Case {
    name: "ConstraintPrintFault",
    body: "VARIABLE x\nInit == x \\in 0..2\nNext == x' = x\nKeep == PrintT(x) /\\ 10 \\div (2 - x) > 0",
    cfg: "INIT Init\nNEXT Next\nCONSTRAINT Keep",
};

/// Pruned states before, between and after the kept ones, and the pruned `x = 2` fails the
/// invariant: TLC stops with exit 12, `Inv` violated by the initial state `x = 2`
const PRUNED_FAILS: Case = Case {
    name: "PrunedFails",
    body: "VARIABLE x\nInit == x \\in 0..4\nNext == x' = x\nKeep == x \\in {1, 3}\nInv == x # 2",
    cfg: "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv",
};

/// The same order with an invariant every state passes: TLC reports 7 generated, 2 distinct
const PRUNED_PASSES: Case = Case {
    name: "PrunedPasses",
    body: "VARIABLE x\nInit == x \\in 0..4\nNext == x' = x\nKeep == x \\in {1, 3}\nInv == x < 5",
    cfg: "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT Inv",
};

fn source(c: &Case) -> String {
    format!(
        "---- MODULE {} ----\nEXTENDS Naturals, TLC\n{}\n====\n",
        c.name, c.body
    )
}

fn write(c: &Case, dir: &std::path::Path) -> PathBuf {
    let spec = dir.join(format!("{}.tla", c.name));
    std::fs::write(&spec, source(c)).unwrap();
    std::fs::write(spec.with_extension("cfg"), format!("{}\n", c.cfg)).unwrap();
    spec
}

fn frozen(c: &Case) -> Arc<StartupSnapshot> {
    snapshot(c).unwrap()
}

/// What startup leaves the compilers of `c`, or why it leaves them nothing
fn snapshot(c: &Case) -> Result<Arc<StartupSnapshot>, CompileDecline> {
    let dir = tempfile::tempdir().unwrap();
    let spec = write(c, dir.path());
    startup(
        &spec,
        &spec.with_extension("cfg"),
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("{}: expected a search", c.name)
            };
            Ok(ready.snapshot().cloned().map_err(Clone::clone))
        },
    )
    .unwrap()
}

fn request(target: CompileTarget) -> CompileRequest {
    CompileRequest::verdict(target)
}

/// The Init evidence of `c` for `target`
fn evidence(c: &Case, target: CompileTarget) -> Result<InitStates, LowerError> {
    let snap = frozen(c);
    let input = snap.compiler_input(request(target)).unwrap();
    let solved = analyze(&input, CompileOptions::default())?;
    infer_schema(solved)
        .map_err(LowerError::from)
        .and_then(specialize)
        .and_then(|s| verify_core(s).map_err(|e| LowerError::Internal(format!("{e:?}"))))
        .and_then(|core| init_states(&core))
}

fn package(c: &Case, target: CompileTarget) -> Result<CompiledPackage, LowerError> {
    let snap = frozen(c);
    let input = snap.compiler_input(request(target)).unwrap();
    compile(&input, CompileOptions::default())
}

fn decline(r: Result<impl std::fmt::Debug, LowerError>) -> String {
    match r {
        Err(LowerError::Declined(DeclineReason::UnsupportedFeature { why })) => why,
        other => panic!("expected an unsupported feature, got {other:?}"),
    }
}

/// The fingerprint the module gives each kept initial state
fn fingerprints(pkg: &CompiledPackage) -> Vec<u64> {
    let m = pkg.lir().unwrap();
    let it = Interp::new(m.module()).unwrap();
    m.meta
        .init
        .chunks_exact(m.meta.words as usize)
        .map(|s| {
            let mut args = [LirValue::Array(
                s.iter()
                    .map(|w| LirValue::int(Int::U64, i128::from(*w)))
                    .collect(),
            )];
            let fp = it.call("fingerprint", &mut args, None).unwrap();
            u64::try_from(fp.bits().unwrap()).unwrap()
        })
        .collect()
}

fn meta(pkg: &CompiledPackage) -> ModelMeta {
    ModelMeta::new("model", pkg.lir().unwrap(), None)
}

#[test]
fn a_check_of_no_variables_is_not_an_init_that_generates_no_state() {
    for target in TARGETS {
        let init = evidence(&NO_VARIABLES, target);
        assert_eq!(
            decline(init),
            "the specification states no initial predicate"
        );
        let init = evidence(&EMPTY_INIT, target);
        assert_eq!(
            decline(init),
            "no state the search generates gives variable x a value"
        );
        assert_eq!(
            decline(package(&EMPTY_INIT, target)),
            "no state the search generates gives variable x a value"
        );
    }
    // in a model's tables an Init that generated nothing is its own emission, apart from one
    // state of all-zero words, and a table that disagrees with its count is refused
    let pkg = package(&REPEATED, CompileTarget::Gpu).unwrap();
    let mut m = meta(&pkg);
    assert_eq!(
        m.init_emission(),
        Ok(InitEmission::Emitted {
            generated: 2.try_into().unwrap()
        })
    );
    m.init = vec![0];
    m.init_generated = 1;
    assert_eq!(m.init_emission(), Ok(InitEmission::of(1)));
    m.init_generated = 0;
    assert_eq!(
        m.init_emission(),
        Err(InitError::Generated {
            generated: 0,
            listed: 1
        })
    );
    m.init.clear();
    assert_eq!(m.init_emission(), Ok(InitEmission::Empty));
    assert_eq!(InitEmission::Empty.generated(), 0);
}

#[test]
fn repeated_initial_states_are_generated_twice_and_counted_once() {
    for target in TARGETS {
        let init = evidence(&REPEATED, target);
        let init = init.unwrap();
        assert_eq!(init.end, InitEnd::Complete);
        assert_eq!(init.generated, 2);
        assert_eq!(
            init.order(),
            [
                InitEntry::Kept { at: 0, index: 0 },
                InitEntry::Kept { at: 1, index: 1 }
            ]
        );
        assert_eq!(init.kept().count(), 2);
        assert_eq!(init.distinct(), 1);
        assert_eq!(init.emission(), InitEmission::of(2));

        let pkg = package(&REPEATED, target).unwrap();
        let m = meta(&pkg);
        assert_eq!(m.init, init.words);
        assert_eq!(m.init_generated, 2);
        let fps = fingerprints(&pkg);
        assert_eq!(fps[0], fps[1]);
        let evidence = m.init_evidence().unwrap();
        assert_eq!(
            evidence.items().collect::<Vec<_>>(),
            [(0, InitItem::Kept(0)), (1, InitItem::Kept(1))]
        );
        assert_eq!(evidence.seed(&[0, 0], &fps).unwrap().distinct(), 1);
        assert_eq!(m.first_init_failure(&[0, 0], &fps), Ok(None));
    }
}

#[test]
fn a_duplicate_keeps_its_own_write_and_constraint() {
    let case = Case {
        name: "RepeatedWrites",
        body: r"VARIABLE x
ASSUME TLCSet(1, 2)
Init == (TLCSet(1, 3) \/ TLCSet(1, 4)) /\ x = 0
Keep == TLCSet(2, x)
Next == UNCHANGED x",
        cfg: "INIT Init\nNEXT Next\nCONSTRAINT Keep",
    };
    let target = CompileTarget::Cpu(EffectGrant::Runtime);
    let init = evidence(&case, target).unwrap();
    assert_eq!(init.end, InitEnd::Complete);
    assert_eq!(init.generated, 2);
    assert_eq!(init.at, [0, 1]);
    assert_eq!(init.distinct(), 1);
    assert_eq!(
        init.start
            .iter()
            .map(|(place, action)| {
                let InitAction::WriteRegister {
                    key: StartupRegister::Index(i),
                    value,
                } = action
                else {
                    panic!("expected a register write")
                };
                (*place, *i, as_int(&Reader, value).unwrap())
            })
            .collect::<Vec<_>>(),
        [
            (InitEffect::Own(0), 1, 3),
            (InitEffect::Check(0), 2, 0),
            (InitEffect::Own(1), 1, 4),
            (InitEffect::Check(1), 2, 0),
        ]
    );
    let pkg = package(&case, target).unwrap();
    let m = &pkg.lir().unwrap().meta;
    assert!(m.runtime && m.one_worker && !m.prints);
    assert_eq!(m.recovery.as_ref().unwrap().seeds, 1);
    assert_eq!(m.init_generated, 2);
    assert_eq!(m.init, init.words);
    let fps = fingerprints(&pkg);
    assert_eq!(fps.len(), 2);
    assert_eq!(fps[0], fps[1]);
}

#[test]
fn a_view_let_keeps_separate_fault_sites_inside_and_outside_tlc_eval() {
    use FaultCause::{EvalError, ModuleError};

    for (pair, expected) in [
        ("a, TLCEval(a)", [ModuleError, EvalError]),
        ("TLCEval(a), a", [EvalError, ModuleError]),
    ] {
        // TLC stops at the first division by zero in either order. inspect
        // both checks so reusing the first evaluation cannot hide the second
        let case = Case {
            name: "CachedView",
            body: &format!(
                r"VARIABLE x
Init == x \in 0..1
Next == x' = x
V == LET a == 12 \div x IN <<{pair}>>"
            ),
            cfg: "INIT Init\nNEXT Next\nVIEW V",
        };
        let snap = frozen(&case);
        let input = snap
            .compiler_input(request(CompileTarget::Cpu(EffectGrant::Denied)))
            .unwrap();
        let solved = analyze(&input, CompileOptions::default()).unwrap();
        let spec = specialize(infer_schema(solved).unwrap()).unwrap();
        let causes: Vec<_> = spec
            .program()
            .sites
            .iter()
            .map(|site| site.fault().cause())
            .filter(|cause| !matches!(cause, FaultCause::Trap(_)))
            .collect();
        assert_eq!(causes, expected, "{pair}");
    }
}

#[test]
fn tlc_eval_declines_a_replacement_that_reads_an_ignored_argument() {
    let case = Case {
        name: "EvalOverride",
        body: r"VARIABLE x
Hidden(y) == 0
Read(y) == y
Init == x = 0
Next == x' = 0 /\ TLCEval(Hidden(x)) = x",
        cfg: "INIT Init\nNEXT Next\nCONSTANT Hidden <- Read",
    };
    for target in TARGETS {
        assert!(matches!(
            package(&case, target),
            Err(LowerError::Declined(
                DeclineReason::UnsupportedFeature { .. }
            ))
        ));
    }
}

#[test]
fn tlc_eval_keeps_lexical_constants_apart_from_bound_values() {
    for (expr, declined) in [
        ("TLCEval(2*x) < 100", true),
        (r"TLCEval([i \in 0..3 |-> i*x])[1] = x", true),
        ("TLCEval(2+x) < 100", false),
        (r"\A i \in {2} : TLCEval(i*x) < 100", false),
    ] {
        let case = Case {
            name: "EvalLevel",
            body: &format!("VARIABLE x\nInit == x \\in 0..3\nNext == x' = (x+1)%4\nInv == {expr}"),
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv",
        };
        if declined {
            assert_eq!(
                snapshot(&case).err(),
                Some(CompileDecline::DetachedEval),
                "{expr}"
            );
            continue;
        }
        for target in TARGETS {
            let result = package(&case, target);
            assert_eq!(
                result.unwrap().lir().unwrap().meta.init_generated,
                4,
                "{expr}"
            );
        }
    }
}

#[test]
fn tlc_eval_does_not_expose_a_conditional_undefined_site() {
    let case = Case {
        name: "ConditionalRaise",
        body: r"VARIABLES x, y
Init == x \in 0..1 /\ y = 1
Next == x' = TLCEval(IF x = 0 THEN y' ELSE 1) /\ y' = 1",
        cfg: "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE",
    };
    // TLC raises a core error at x = 0 after two initial states. the
    // conditional branch must not report the unwrapped undefined identifier
    for target in TARGETS {
        assert!(matches!(
            package(&case, target),
            Err(LowerError::Declined(
                DeclineReason::UnsupportedFeature { .. }
            ))
        ));
    }
}

#[test]
fn an_unassigned_initial_variable_is_not_a_raised_error() {
    let case = Case {
        name: "IncompleteInit",
        body: "VARIABLE x\nInit == (x = 1) \\/ TRUE\nNext == x' = x",
        cfg: "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE",
    };
    for target in TARGETS {
        let init = evidence(&case, target).unwrap();
        let InitEnd::Fault(fault) = init.end else {
            panic!("expected an incomplete candidate after x = 1")
        };
        assert_eq!(fault.after, 1);
        assert_eq!(fault.fault, FaultKind::Trap(TrapReason::Unsupported));
        assert!(matches!(
            package(&case, target),
            Err(LowerError::Declined(
                DeclineReason::UnsupportedFeature { .. }
            ))
        ));
    }
}

#[test]
fn a_late_init_fault_keeps_its_ordinal_and_the_states_before_it() {
    for target in TARGETS {
        let init = evidence(&LATE_FAULT, target);
        let init = init.unwrap();
        let InitEnd::Fault(fault) = &init.end else {
            panic!("{target:?}: expected a fault, got {:?}", init.end)
        };
        assert_eq!(fault.after, 2);
        assert_eq!(fault.stage, InitStage::Init);
        assert_eq!(fault.fault, FaultKind::ModuleError);
        assert_eq!(fault.label, "The second argument of \\div is 0.");
        // the two states before the error stay, at their places, and are not an empty Init
        assert_eq!(init.generated, 2);
        assert_eq!(init.emission(), InitEmission::of(2));
        assert_eq!(
            init.order(),
            [
                InitEntry::Kept { at: 0, index: 0 },
                InitEntry::Kept { at: 1, index: 1 }
            ]
        );
        assert_eq!(init.distinct(), 2);
        if target.is_gpu() {
            assert_eq!(
                decline(package(&LATE_FAULT, target)),
                "an Init that stops with an error (ModuleError at The second argument of \\div is \
                 0.) after 2 initial states"
            );
        } else {
            let pkg = package(&LATE_FAULT, target).unwrap();
            let m = pkg.lir().unwrap();
            assert_eq!(m.meta.init, init.words);
            assert!(matches!(
                m.meta.init_stop,
                Some(warpspec_lir::ir::InitStop::Generation {
                    fault: warpspec_abi::wire::claim::Fault {
                        site: 0,
                        raised: warpspec_abi::RaisedKind::Module
                    },
                    ..
                })
            ));
            assert!(warpspec_lir::GpuModule::try_from(m.clone()).is_err());
        }

        // an error on the first state is a fault after none, not an Init of no states
        let init = evidence(&FIRST_FAULT, target);
        let init = init.unwrap();
        assert_eq!(init.emission(), InitEmission::Empty);
        assert!(init.order().is_empty());
        let InitEnd::Fault(fault) = &init.end else {
            panic!("{target:?}: expected a fault, got {:?}", init.end)
        };
        assert_eq!((fault.after, &fault.stage), (0, &InitStage::Init));
        assert_eq!(fault.label, "The second argument of \\div is 0.");
    }
}

#[test]
fn a_constraint_fault_counts_its_candidate_before_raising() {
    for target in TARGETS {
        let init = evidence(&CONSTRAINT_FAULT, target);
        let init = init.unwrap();
        let InitEnd::Fault(fault) = &init.end else {
            panic!("{target:?}: expected a fault, got {:?}", init.end)
        };
        assert_eq!(fault.after, 2);
        assert_eq!(
            fault.stage,
            InitStage::Constraint {
                index: 0,
                state: vec![2]
            }
        );
        assert_eq!(
            fault.fault,
            FaultKind::ConstraintError(FaultCause::ModuleError)
        );
        assert_eq!(fault.label, "The second argument of \\div is 0.");
        // TLC counts the candidate state before evaluating CONSTRAINT: 3 generated, 2 kept
        assert_eq!(init.generated, 3);
        assert_eq!(init.emission(), InitEmission::of(3));
        assert_eq!(
            init.order(),
            [
                InitEntry::Kept { at: 0, index: 0 },
                InitEntry::Kept { at: 1, index: 1 }
            ]
        );
        assert_eq!(init.distinct(), 2);
        if target.is_gpu() {
            assert_eq!(
                decline(package(&CONSTRAINT_FAULT, target)),
                "an Init that stops with an error (ConstraintError(ModuleError) at The second \
                 argument of \\div is 0.) after 2 initial states"
            );
        } else {
            let pkg = package(&CONSTRAINT_FAULT, target).unwrap();
            let meta = &pkg.lir().unwrap().meta;
            let [
                warpspec_abi::wire::claim::UnkeyedInit::Constraint {
                    at,
                    state,
                    which,
                    fault: raised,
                },
            ] = meta.unkeyed_init.as_slice()
            else {
                panic!("missing constraint evidence")
            };
            assert_eq!((*at, state.as_slice()), (2, &[2][..]));
            assert_eq!((which.index, which.name.as_str()), (0, "Keep"));
            assert_eq!(raised.raised, warpspec_abi::RaisedKind::Module);
            assert_eq!(raised.site, u64::from(fault.site.0) + 1);
        }
    }

    let printed = evidence(
        &CONSTRAINT_PRINT_FAULT,
        CompileTarget::Cpu(EffectGrant::Runtime),
    );
    let printed = printed.unwrap();
    assert_eq!(printed.generated, 3);
    assert_eq!(
        printed
            .start
            .iter()
            .map(|(place, action)| {
                let InitAction::PrintT { value } = action else {
                    panic!("expected PrintT")
                };
                (
                    *place,
                    as_int(&Reader, value.values().next().unwrap()).unwrap(),
                )
            })
            .collect::<Vec<_>>(),
        [
            (InitEffect::Check(0), 0),
            (InitEffect::Check(1), 1),
            (InitEffect::Check(2), 2),
        ]
    );
    let InitEnd::Fault(fault) = &printed.end else {
        panic!("expected a fault, got {:?}", printed.end)
    };
    assert_eq!(fault.after, 2);
    assert_eq!(
        fault.stage,
        InitStage::Constraint {
            index: 0,
            state: vec![2]
        }
    );
}

#[test]
fn pruned_initial_states_keep_their_places_between_kept_ones() {
    for target in TARGETS {
        let init = evidence(&PRUNED_FAILS, target);
        let init = init.unwrap();
        assert_eq!(init.end, InitEnd::Complete);
        assert_eq!(init.generated, 5);
        assert_eq!(
            init.order(),
            [
                InitEntry::Pruned { at: 0, index: 0 },
                InitEntry::Kept { at: 1, index: 0 },
                InitEntry::Pruned { at: 2, index: 1 },
                InitEntry::Kept { at: 3, index: 1 },
                InitEntry::Pruned { at: 4, index: 2 },
            ]
        );
        assert_eq!(init.distinct(), 2);

        // the module keeps the pruned `x = 2` that fails Inv at its place, after the kept
        // `x = 1` and before the kept `x = 3`
        let pkg = package(&PRUNED_FAILS, target).unwrap();
        let m = meta(&pkg);
        let lowered = &pkg.lir().unwrap().meta;
        assert_eq!(lowered.init_at, [1, 3, 2]);
        assert_eq!(lowered.init_pruned, [1]);
        if !target.is_gpu() {
            use warpspec_abi::wire::claim::UnkeyedInit;
            assert_eq!(
                lowered.unkeyed_init,
                init.pruned
                    .iter()
                    .map(|p| UnkeyedInit::Pruned {
                        at: p.at,
                        state: p.words.clone().unwrap()
                    })
                    .collect::<Vec<_>>()
            );
        }
        assert_eq!(m.init_generated, 5);
        assert_eq!(
            m.init_evidence().unwrap().items().collect::<Vec<_>>(),
            [
                (1, InitItem::Kept(0)),
                (2, InitItem::Pruned(0)),
                (3, InitItem::Kept(1))
            ]
        );
        let fps = fingerprints(&pkg);
        assert_eq!(
            m.first_init_failure(&[0, 0], &fps),
            Ok(Some(InitStop {
                at: 2,
                item: InitItem::Pruned(0),
                stop: Stop::in_init(
                    warpspec_abi::ERR_INVARIANT,
                    1,
                    InitCutoff {
                        generated: 3,
                        distinct: 1
                    }
                ),
            }))
        );
        // a kept state's failure before the pruned one comes first
        assert_eq!(
            m.first_init_failure(&[1, 0], &fps).unwrap().map(|s| s.at),
            Some(1)
        );

        let pkg = package(&PRUNED_PASSES, target).unwrap();
        let m = meta(&pkg);
        assert_eq!(pkg.lir().unwrap().meta.init_at, [1, 3]);
        assert_eq!(m.init_emission(), Ok(InitEmission::of(5)));
        assert_eq!(m.first_init_failure(&[0, 0], &fingerprints(&pkg)), Ok(None));
    }
}

fn binary() -> &'static PathBuf {
    static BIN: OnceLock<PathBuf> = OnceLock::new();
    BIN.get_or_init(|| {
        let build = Command::new(env!("CARGO"))
            .args([
                "build",
                "--locked",
                "--bin",
                "warpspec",
                "--message-format=json",
            ])
            .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
            .output()
            .unwrap();
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        String::from_utf8(build.stdout)
            .unwrap()
            .lines()
            .filter_map(|s| serde_json::from_str::<Value>(s).ok())
            .find_map(|v| v["executable"].as_str().map(PathBuf::from))
            .unwrap()
    })
}

#[test]
fn the_cli_gives_tlcs_answer_on_every_init_case() {
    // TLC's exit code and (generated, distinct), from `cargo xtask tlc probe`
    for (c, exit, counts) in [
        (&NO_VARIABLES, 0, Some((0, 0))),
        (&EMPTY_INIT, 0, Some((0, 0))),
        (&REPEATED, 0, Some((4, 2))),
        (&LATE_FAULT, 75, Some((2, 2))),
        (&FIRST_FAULT, 75, Some((0, 0))),
        (&CONSTRAINT_FAULT, 75, Some((3, 2))),
        (&PRUNED_FAILS, 12, None),
        (&PRUNED_PASSES, 0, Some((7, 2))),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let spec = write(c, dir.path());
        let out = Command::new(binary())
            .args(["check", "--json"])
            .arg(&spec)
            .output()
            .unwrap();
        assert_eq!(out.status.code(), Some(exit), "{}: {out:?}", c.name);
        let r: Value = serde_json::from_slice(&out.stdout).unwrap();
        match counts {
            Some((generated, distinct)) => {
                // a search that failed has no totals, only the counts it reached
                let bfs = match (exit, r["cpu_backend"].as_str()) {
                    (0, _) => &r["stats"],
                    (_, Some("interp")) => &r["stopped_bfs"],
                    _ => &r["compiled_bfs"],
                };
                assert_eq!(bfs["generated"], generated, "{}: {r}", c.name);
                assert_eq!(bfs["distinct"], distinct, "{}: {r}", c.name);
            }
            None => {
                assert_eq!(r["violation"]["property"], "Inv", "{}: {r}", c.name);
                let rows = r["trace"].as_array().unwrap();
                assert_eq!(rows.len(), 1, "{}: {r}", c.name);
                assert_eq!(rows[0]["vars"]["x"], 2, "{}: {r}", c.name);
            }
        }
    }
}

/// Golden structural key words from the compiled VIEW hasher, independent of packed layout
#[test]
fn view_fingerprints_match_structural_values() {
    for (expr, hash) in [
        ("x", 0x492b_8d60_66c0_9227),
        ("x = 0", 0xe4d9_7177_1b65_2c20),
        ("{100000, x}", 0x70d1_2ef4_c026_e6e5),
        ("<<x, TRUE>>", 0x91ed_327b_b816_3209),
        (
            r"IF x = 0 THEN [i \in {4, 5} |-> 1] ELSE [i \in {4, 5} |-> 2]",
            0x4880_5aca_3c21_aa2a,
        ),
    ] {
        let body = format!("VARIABLE x\nInit == x = 0\nNext == x' = 1\nV == {expr}");
        let case = Case {
            name: "Key",
            body: &body,
            cfg: "INIT Init\nNEXT Next\nVIEW V",
        };
        for target in TARGETS {
            let pkg = package(&case, target).unwrap();
            let meta = &pkg.lir().unwrap().meta;
            assert!(meta.view);
            assert_eq!(meta.dense_key_bits, 0);
            assert_eq!(fingerprints(&pkg), [hash], "{expr} on {target:?}");
        }
    }
    let handles = Case {
        name: "HandleKeys",
        body: r"VARIABLE x
Init == x = 0 \/ x = TRUE
Next == UNCHANGED x
V == x",
        cfg: "INIT Init\nNEXT Next\nVIEW V",
    };
    let pkg = package(&handles, TARGETS[0]).unwrap();
    assert!(pkg.layout().uses_intern());
    assert_eq!(
        fingerprints(&pkg),
        [0x492b_8d60_66c0_9227, 0xe4d9_7177_1b65_2c20]
    );
    assert!(matches!(
        package(&handles, CompileTarget::Gpu),
        Err(LowerError::Declined(DeclineReason::InternedHandle { .. }))
    ));
}

fn collect_set_sources_in_block(block: &Block, out: &mut Vec<SetSource>) {
    for stmt in &block.stmts {
        collect_set_sources_in_stmt(stmt, out);
    }
}

fn collect_set_sources_in_stmt(stmt: &Stmt, out: &mut Vec<SetSource>) {
    match stmt {
        Stmt::Let {
            def: Def::Expr(CoreExpr::Set(set)),
            ..
        } => {
            out.push(set.source.clone());
            if let SetSource::Comprehension { body, .. } = &set.source {
                collect_set_sources_in_block(body, out);
            }
        }
        Stmt::If { then, els, .. } => {
            collect_set_sources_in_block(then, out);
            collect_set_sources_in_block(els, out);
        }
        Stmt::Fold { body, .. } => collect_set_sources_in_block(body, out),
        _ => {}
    }
}

fn collect_set_sources_in_action(action: &Action, out: &mut Vec<SetSource>) {
    match action {
        Action::Do(stmts, rest) => {
            for stmt in stmts {
                collect_set_sources_in_stmt(stmt, out);
            }
            collect_set_sources_in_action(rest, out);
        }
        Action::Choose(branches) => {
            for branch in branches {
                collect_set_sources_in_action(branch, out);
            }
        }
        Action::If { then, els, .. } => {
            collect_set_sources_in_action(then, out);
            collect_set_sources_in_action(els, out);
        }
        Action::ForEach { body, .. } => collect_set_sources_in_action(body, out),
        Action::Disabled | Action::Raise(_) | Action::Generate { .. } | Action::Found => {}
    }
}

#[test]
fn bitmask_filter_and_subset_folding_preserve_semantics_and_faults() {
    // 2-word record bitmask set (70 elements) with constant filter and SUBSET check
    let folded = Case {
        name: "MaskFold",
        body: r"VARIABLE s
M == [id: 0..69]
Init == s = {[id |-> 0], [id |-> 65]}
Next == \E x \in {m \in s : m.id >= 64} :
            \/ s' = s \cup {[id |-> x.id - 64]}
            \/ s' = s \cup {[id |-> 66]}
Inv == s \in SUBSET M",
        cfg: "INIT Init\nNEXT Next\nINVARIANT Inv",
    };
    // assert directly on the specialized CoreProgram that both folds fired
    {
        let snap = frozen(&folded);
        let input = snap
            .compiler_input(request(CompileTarget::Cpu(EffectGrant::Denied)))
            .unwrap();
        let solved = analyze(&input, CompileOptions::default()).unwrap();
        let layout = infer_schema(solved).unwrap();
        assert!(
            matches!(
                &layout.plan().schema.vars[0].repr,
                VarRepr::BitSet { universe, .. } if universe.len() > 64
            ),
            "expected multi-word BitSet for s, got {:?}",
            layout.plan().schema.vars[0].repr
        );
        let spec = specialize(layout).unwrap();
        let mut sources = Vec::new();
        for slot in &spec.program().next {
            collect_set_sources_in_action(&slot.body, &mut sources);
        }
        assert!(
            sources.iter().any(|src| matches!(
                src,
                SetSource::Combine(SetOp::Intersect, _, CoreVal::Static(_))
            )),
            "expected constant Intersect mask in Next, got {sources:?}"
        );
        assert!(
            !sources
                .iter()
                .any(|src| matches!(src, SetSource::Comprehension { .. })),
            "filter comprehension should have folded away: {sources:?}"
        );
        let inv = &spec.program().invariants[0].body;
        assert!(
            matches!(&inv.end, CoreEnd::Yield(CoreVal::Static(_)))
                && !inv
                    .stmts
                    .iter()
                    .any(|s| matches!(s, Stmt::Fold { .. } | Stmt::Check { .. })),
            "s \\in SUBSET M should fold to a static Boolean with no loop or check, got {inv:?}"
        );
    }
    // mixed BitSet + SparseSet integer variables: SparseSet filter must NOT fold to a static
    // Intersect mask because lower/rep/collect.rs does not give Sort::Int a bitmask universe here
    let mixed_sparse = Case {
        name: "MaskMixedSparse",
        body: r"VARIABLES b, sparse
Init == b = {0, 1} /\ sparse = {10, 150}
Next == /\ b' = b \cup {2}
        /\ \E x \in {m \in sparse : m < 100} :
               sparse' = IF x < 12 THEN sparse \cup {x + 1} ELSE sparse",
        cfg: "INIT Init\nNEXT Next",
    };
    {
        let snap = frozen(&mixed_sparse);
        let input = snap
            .compiler_input(request(CompileTarget::Cpu(EffectGrant::Denied)))
            .unwrap();
        let solved = analyze(&input, CompileOptions::default()).unwrap();
        let layout = infer_schema(solved).unwrap();
        assert!(
            matches!(layout.plan().schema.vars[0].repr, VarRepr::BitSet { .. }),
            "expected BitSet for b, got {:?}",
            layout.plan().schema.vars[0].repr
        );
        assert!(
            matches!(layout.plan().schema.vars[1].repr, VarRepr::SparseSet { .. }),
            "expected SparseSet for sparse, got {:?}",
            layout.plan().schema.vars[1].repr
        );
        let spec = specialize(layout).unwrap();
        let mut sources = Vec::new();
        for slot in &spec.program().next {
            collect_set_sources_in_action(&slot.body, &mut sources);
        }
        assert!(
            !sources.iter().any(|src| matches!(
                src,
                SetSource::Combine(SetOp::Intersect, _, CoreVal::Static(_))
            )),
            "SparseSet integer filter must not fold to a static Intersect mask: {sources:?}"
        );
    }
    // filter over a small 2-element set drawn from a 0..20 bitset universe: preserving the
    // tighter base cardinality (2 instead of 20) keeps the 3-tuple set map within MAX_UNROLL
    let tight_card = Case {
        name: "MaskTightCard",
        body: r"VARIABLES x, y, b, out
U == 0..20
F == {m \in {x, y} : m > 0}
Init == x \in {0, 1, 20} /\ y \in {0, 2, 20} /\ b = {0, 20} /\ out = FALSE
Next == /\ x' = x /\ y' = y /\ b' = b
        /\ out' = (<<1, 1, 1>> \in {<<a, p, c>> : a \in F, p \in F, c \in F})",
        cfg: "INIT Init\nNEXT Next",
    };
    {
        let pkg = package(&tight_card, CompileTarget::Cpu(EffectGrant::Denied)).unwrap();
        assert!(pkg.lir().is_some());
    }
    // fault-raising filter predicate: member 0 faults at runtime and must NOT be folded away
    let fault_hit = Case {
        name: "MaskFaultHit",
        body: r"VARIABLE s
Init == s = {0, 2}
Next == s' = {m \in s : 10 \div m > 0}",
        cfg: "INIT Init\nNEXT Next",
    };
    // fault-possible universe (0 in {0, 1, 2}) where runtime set avoids 0: must fall back cleanly
    let fault_avoided = Case {
        name: "MaskFaultAvoided",
        body: r"VARIABLE s
Init == s = {1, 2} \/ s = {1}
Next == s' = {m \in s : 10 \div m > 0}",
        cfg: "INIT Init\nNEXT Next",
    };
    for (case, expected_exit) in [
        (&folded, 0),
        (&mixed_sparse, 0),
        (&tight_card, 0),
        (&fault_hit, 255),
        (&fault_avoided, 0),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let spec = write(case, dir.path());
        let mut results = Vec::new();
        for backend in ["jit", "interp"] {
            let out = Command::new(binary())
                .args(["check", "--json", "--cpu-backend", backend])
                .arg(&spec)
                .output()
                .unwrap();
            assert_eq!(
                out.status.code(),
                Some(expected_exit),
                "{} ({backend}): {out:?}",
                case.name
            );
            let r: Value = serde_json::from_slice(&out.stdout).unwrap();
            results.push(r);
        }
        if expected_exit == 0 {
            assert_eq!(
                results[0]["stats"]["distinct"], results[1]["stats"]["distinct"],
                "{}",
                case.name
            );
            assert_eq!(
                results[0]["stats"]["generated"], results[1]["stats"]["generated"],
                "{}",
                case.name
            );
            assert_eq!(results[0]["result"], "ok", "{}", case.name);
        }
    }
}

#[test]
fn full_symmetric_function_canonicalization_matches_interpreter() {
    // S_3 on a total function N -> 0..2: C(3 + 3 - 1, 3) = 10 distinct orbits
    let orbits = Case {
        name: "SymFunOrbits",
        body: r"CONSTANT N
VARIABLE f
Sym == Permutations(N)
Init == f = [n \in N |-> 0]
Next == \E n \in N : f' = [f EXCEPT ![n] = (@ + 1) % 3]",
        cfg: "CONSTANT N = {n1, n2, n3}\nSYMMETRY Sym\nINIT Init\nNEXT Next",
    };
    // symmetric Next with a single step [1,0,0] -> [2,0,0]: exercises full S_3 sorting network
    // and checks that an asymmetric invariant on n1 catches the violation
    let asym_hit = Case {
        name: "SymFunAsymHit",
        body: r"CONSTANT N, n1, n2, n3
VARIABLE f
Sym == Permutations(N)
Init == f = [n \in N |-> IF n = n1 THEN 1 ELSE 0]
Next == \E n \in N : f[n] = 1 /\ f' = [f EXCEPT ![n] = 2]
Inv == f[n1] < 2",
        cfg: "CONSTANT N = {n1, n2, n3}\nCONSTANT n1 = n1\nCONSTANT n2 = n2\nCONSTANT n3 = n3\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE",
    };
    // same transition, asymmetric invariant on n3: canon puts 2 in slot 2, but actual f[n3] stays 0
    let asym_pass = Case {
        name: "SymFunAsymPass",
        body: r"CONSTANT N, n1, n2, n3
VARIABLE f
Sym == Permutations(N)
Init == f = [n \in N |-> IF n = n1 THEN 1 ELSE 0]
Next == \E n \in N : f[n] = 1 /\ f' = [f EXCEPT ![n] = 2]
Inv == f[n3] < 2",
        cfg: "CONSTANT N = {n1, n2, n3}\nCONSTANT n1 = n1\nCONSTANT n2 = n2\nCONSTANT n3 = n3\nSYMMETRY Sym\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE",
    };
    // VIEW + SYMMETRY uses the TLC-ordered path and must match the interpreter
    let with_view = Case {
        name: "SymFunView",
        body: r"CONSTANT N
VARIABLE f
Sym == Permutations(N)
Init == f = [n \in N |-> 0]
Next == \E n \in N : f' = [f EXCEPT ![n] = (@ + 1) % 3]
V == f",
        cfg: "CONSTANT N = {n1, n2, n3}\nSYMMETRY Sym\nVIEW V\nINIT Init\nNEXT Next",
    };
    // verify the sorting network fired for `orbits` (no SYMMETRY_IMAGES table) and fell back to
    // the TLC-ordered inverse-permutation path for `with_view` (emits SYMMETRY_IMAGES)
    let orbits_pkg = package(&orbits, CompileTarget::Cpu(EffectGrant::Denied)).unwrap();
    assert!(
        !orbits_pkg
            .lir()
            .unwrap()
            .module()
            .consts
            .iter()
            .any(|c| c.name == "SYMMETRY_IMAGES"),
        "expected S_3 sorting network without SYMMETRY_IMAGES table"
    );
    let view_pkg = package(&with_view, CompileTarget::Cpu(EffectGrant::Denied)).unwrap();
    assert!(
        view_pkg
            .lir()
            .unwrap()
            .module()
            .consts
            .iter()
            .any(|c| c.name == "SYMMETRY_IMAGES"),
        "expected VIEW + SYMMETRY to use TLC-ordered group loop"
    );
    for (case, expected_exit, expected_distinct) in [
        (&orbits, 0, Some(10)),
        (&asym_hit, 12, None),
        (&asym_pass, 0, Some(2)),
        (&with_view, 0, Some(10)),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let spec = write(case, dir.path());
        let mut results = Vec::new();
        for backend in ["jit", "interp"] {
            let out = Command::new(binary())
                .args(["check", "--json", "--cpu-backend", backend])
                .arg(&spec)
                .output()
                .unwrap();
            assert_eq!(
                out.status.code(),
                Some(expected_exit),
                "{} ({backend}): {out:?}",
                case.name
            );
            let r: Value = serde_json::from_slice(&out.stdout).unwrap();
            if let Some(d) = expected_distinct {
                assert_eq!(r["stats"]["distinct"], d, "{} ({backend}): {r}", case.name);
            } else {
                assert_eq!(
                    r["violation"]["property"], "Inv",
                    "{} ({backend}): {r}",
                    case.name
                );
            }
            results.push(r);
        }
        if expected_distinct.is_some() {
            assert_eq!(
                results[0]["stats"]["generated"], results[1]["stats"]["generated"],
                "{}: generated mismatch",
                case.name
            );
        }
    }
}

#[test]
fn dependent_initial_bindings_leave_room_for_independent_loops() {
    let dir = tempfile::tempdir().unwrap();
    let cfg = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE";
    // TLC counts every initial candidate, including those dropped by Limit
    for (name, body, cfg, initial, distinct) in [
        (
            "InitSpeculativeBurn",
            r"VARIABLES a, b, c
Init == a \in 1..2 /\ b \in 1..200 /\ c \in 1..200 /\ a = 1
Next == UNCHANGED <<a, b, c>>",
            cfg,
            40_000,
            40_000,
        ),
        (
            "InitShareRetryBurn",
            r"VARIABLES a, b, c, d, e, f, g
Init == a \in 1..2 /\ b \in 1..8 /\ c \in 1..8 /\ d \in 1..8
                   /\ e \in 1..8 /\ f \in 1..8 /\ g \in 1..8 /\ a = 1
Next == UNCHANGED <<a, b, c, d, e, f, g>>",
            cfg,
            262_144,
            262_144,
        ),
        (
            "InitConstraintBurn",
            r"VARIABLES a, b, c
Init == a \in 1..2 /\ b \in 1..200 /\ c \in 1..200
Limit == a = 1
Next == UNCHANGED <<a, b, c>>",
            "INIT Init\nNEXT Next\nCONSTRAINT Limit\nCHECK_DEADLOCK FALSE",
            80_000,
            40_000,
        ),
        // the first trial spends its allowance on an unreachable branch.
        // with static members, the fallback never visits that branch
        (
            "FalseBranch",
            r"VARIABLES a, b, c
Init == a \in 1..257 /\ IF a % 300 = 0 THEN b \in 1..250 /\ c \in 1..250 /\ a = 1 ELSE b = 0 /\ c = 0
Next == UNCHANGED <<a, b, c>>",
            cfg,
            257,
            257,
        ),
    ] {
        let spec = write(&Case { name, body, cfg }, dir.path());
        let out = Command::new(binary())
            .args([
                "check",
                "--cpu",
                "--cpu-backend",
                "jit",
                "--threads",
                "1",
                "--json",
                "--cache-dir",
            ])
            .arg(dir.path())
            .arg(spec)
            .output()
            .unwrap();
        let v: Value = serde_json::from_slice(&out.stdout).unwrap();
        assert_eq!(out.status.code(), Some(0), "{name}: {v}");
        assert_eq!(v["result"], "ok", "{name}: {v}");
        assert_eq!(v["cpu_backend"], "jit", "{name}: {v}");
        let stats = &v["stats"];
        assert_eq!(stats["init_generated"], initial, "{name}: {v}");
        assert_eq!(stats["generated"], initial + distinct, "{name}: {v}");
        assert_eq!(stats["distinct"], distinct, "{name}: {v}");
        assert_eq!(stats["depth"], 1, "{name}: {v}");
    }
}

#[test]
fn shared_initial_bindings_keep_the_outer_member_slowest() {
    let case = Case {
        name: "Ordered",
        body: r"VARIABLES x, y, z
Row == x \in 1..193 /\ y \in 1..211 /\ z \in 0..1
Init == Row \/ (x = 1 /\ y = 1 /\ z = 0) \/ (x = 1 /\ y = 2 /\ z = 2) \/ x = 1 \div 0
Keep == z # 2
TypeOK == x \in 1..193 /\ y \in 1..211 /\ z \in 0..2
Next == UNCHANGED <<x, y, z>>",
        cfg: "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT TypeOK",
    };
    let target = CompileTarget::Cpu(EffectGrant::Denied);
    let init = evidence(&case, target).unwrap();
    assert_eq!(init.generated, 81_448);
    assert_eq!(init.distinct(), 81_446);
    assert_eq!(init.pruned.len(), 1);
    assert_eq!(init.pruned[0].at, 81_447);
    let InitEnd::Fault(fault) = init.end else {
        panic!("missing final fault")
    };
    assert_eq!(fault.after, 81_448);
    assert_eq!(fault.stage, InitStage::Init);
    assert_eq!(fault.fault, FaultKind::ModuleError);
    let pkg = package(&case, target).unwrap();
    let mut rows = init.words.chunks_exact(init.state_words);
    for x in 1..=193 {
        for y in 1..=211 {
            for z in 0..=1 {
                let row = rows.next().unwrap();
                let values = [0, 1, 2].map(|i| pkg.layout().decode_var(row, i).unwrap());
                assert_eq!(values, [x, y, z].map(warpspec_trace::Val::Int));
            }
        }
    }
    assert_eq!(rows.next(), Some(&init.words[..init.state_words]));
    assert_eq!(rows.next(), None);
}

#[test]
fn each_initial_write_precedes_the_print_of_its_value() {
    let case = Case {
        name: "WritePrint",
        body: r"VARIABLE x
ASSUME TLCSet(1, 0)
Init == x \in 1..3 /\ TLCSet(1, x) /\ PrintT(x)
Next == UNCHANGED x",
        cfg: "INIT Init\nNEXT Next",
    };
    let init = evidence(&case, CompileTarget::Cpu(EffectGrant::Runtime)).unwrap();
    assert_eq!(init.end, InitEnd::Complete);
    assert_eq!(init.generated, 3);
    assert_eq!(init.start.len(), 6);
    for ((at, expected), actions) in [(0, 1), (1, 2), (2, 3)]
        .into_iter()
        .zip(init.start.as_chunks::<2>().0)
    {
        let [
            (
                write,
                InitAction::WriteRegister {
                    key: StartupRegister::Index(1),
                    value,
                },
            ),
            (print, InitAction::PrintT { value: shown }),
        ] = actions
        else {
            panic!("expected a write and print at {at}")
        };
        assert_eq!((*write, *print), (InitEffect::Own(at), InitEffect::Own(at)));
        assert_eq!(as_int(&Reader, value).unwrap(), expected);
        assert_eq!(shown.values().collect::<Vec<_>>(), [value]);
    }
}

#[test]
fn unreachable_writes_leave_every_initial_row_at_the_startup_value() {
    let case = Case {
        name: "DiscardedRegWritePass",
        body: r"VARIABLES x, y
ASSUME TLCSet(1, 0)
Init == x \in 1..257 /\ (IF x = 0 THEN TLCSet(1, 1) ELSE TRUE) /\ y = TLCGet(1)
Next == UNCHANGED <<x, y>>
Inv == y = 1",
        cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE",
    };
    for grant in [EffectGrant::Denied, EffectGrant::Runtime] {
        let target = CompileTarget::Cpu(grant);
        let init = evidence(&case, target).unwrap();
        assert_eq!(init.end, InitEnd::Complete);
        assert!(init.start.is_empty());
        assert_eq!(init.generated, 257);
        assert_eq!(init.distinct(), 257);
        let pkg = package(&case, target).unwrap();
        let mut rows = init.words.chunks_exact(init.state_words);
        for x in 1..=257 {
            let row = rows.next().unwrap();
            let values = [0, 1].map(|i| pkg.layout().decode_var(row, i).unwrap());
            assert_eq!(values, [x, 0].map(warpspec_trace::Val::Int));
        }
        assert_eq!(rows.next(), None);
    }
}

#[test]
fn unreachable_register_reads_allow_runtime_effects_in_next() {
    for case in [
        Case {
            name: "DiscardedRead",
            body: r"VARIABLES x, y
ASSUME TLCSet(1, 0)
Init == x \in 1..257 /\ y = IF x = 0 THEN TLCGet(1) ELSE 0
Next == TLCSet(1, 1) /\ UNCHANGED <<x, y>>
Inv == y = 0",
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE",
        },
        Case {
            name: "DeadConstraint",
            body: r"VARIABLES x, y
ASSUME TLCSet(1, 0)
Init == x \in 1..257 /\ y = 0
Keep == IF x = 0 THEN TLCGet(1) = 0 ELSE TRUE
Next == PrintT(x) /\ FALSE /\ UNCHANGED <<x, y>>
Inv == y = 0",
            cfg: "INIT Init\nNEXT Next\nINVARIANT Inv\nCONSTRAINT Keep\nCHECK_DEADLOCK FALSE",
        },
    ] {
        let pkg = package(&case, CompileTarget::Cpu(EffectGrant::Runtime)).unwrap();
        let meta = &pkg.lir().unwrap().meta;
        assert!(meta.runtime);
        assert_eq!(meta.init_generated, 257);
        assert!(!meta.recovery.as_ref().unwrap().init_reads);
    }
}

#[test]
fn a_folded_register_read_prevents_shared_expansion() {
    let case = Case {
        name: "ReadRegister",
        body: r"VARIABLES x, y, z
Row == x \in 1..193 /\ y \in 1..211 /\ z \in 0..1
ASSUME TLCSet(1, 0)
Init == Row /\ TLCGet(1) = 0
Keep == z # 2
TypeOK == x \in 1..193 /\ y \in 1..211 /\ z \in 0..2
Next == UNCHANGED <<x, y, z>>",
        cfg: "INIT Init\nNEXT Next\nCONSTRAINT Keep\nINVARIANT TypeOK",
    };
    let result = evidence(&case, CompileTarget::Cpu(EffectGrant::Runtime));
    assert!(
        matches!(
            result,
            Err(LowerError::Declined(DeclineReason::Expansion(_)))
        ),
        "{result:?}"
    );
}
