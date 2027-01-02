//! Metadata that names nothing in its module is refused as the module is verified, whether a
//! builder or a file made it, and what verification accepts reads back as typed indices

#[path = "../../cranelift/tests/support/ir.rs"]
mod fixtures;

use warpspec_lir::gpu::Kind;
use warpspec_lir::ir::{Int, Liveness, Module, Ty};
use warpspec_lir::meta::{self, Atom, Check, Literal, LiveMeta, Node};
use warpspec_lir::verify::{MODULE, MetaFault};
use warpspec_lir::{
    Dialect, GpuModule, VerifyError, lower_cpu_module, lower_module, verify, verify_probe, wire,
};

fn live() -> Module {
    fixtures::live_increment().into_module()
}

fn tables(m: &mut Module) -> &mut LiveMeta {
    let Liveness::Lowered(live) = &mut m.live else {
        panic!("a liveness pass");
    };
    &mut live.tables
}

/// One check whose tableau is a single node of literals `lits` and successors `succ`
fn check(lits: &[u32], succ: &[u32]) -> Vec<Check> {
    let node = Node {
        init: true,
        lits: lits.to_vec(),
        succ: succ.to_vec(),
    };
    vec![Check {
        property: "P".into(),
        nodes: vec![node],
        accept: vec![vec![0]],
    }]
}

fn tables_fault(reason: &str) -> VerifyError {
    MetaFault::Liveness {
        reason: format!("the liveness tables are inconsistent: {reason}"),
    }
    .into()
}

/// What is corrupted, how, and the error that refuses it
type Corruption = (&'static str, fn(&mut Module), VerifyError);

fn corruptions() -> Vec<Corruption> {
    vec![
        (
            "part of an initial row",
            |m| {
                m.meta.words = 2;
                m.meta.init = vec![0; 3];
            },
            MetaFault::PartialInitialState { held: 3, words: 2 }.into(),
        ),
        (
            "no state words under slots",
            |m| m.meta.words = 0,
            VerifyError::Malformed {
                item: MODULE.into(),
                reason: "slot functions over states of no words".into(),
            },
        ),
        (
            "no state words under initial rows",
            |m| {
                m.funcs.clear();
                m.consts.clear();
                m.live = Liveness::Off;
                m.meta.tlc_action_ids.clear();
                m.meta.words = 0;
            },
            MetaFault::PartialInitialState { held: 1, words: 0 }.into(),
        ),
        (
            "an action short",
            |m| m.meta.tlc_action_ids.clear(),
            VerifyError::Malformed {
                item: MODULE.into(),
                reason: "expected one ordered TLC action index per slot".into(),
            },
        ),
        (
            "an action past the slots",
            |m| m.meta.tlc_action_ids.push(1),
            VerifyError::Malformed {
                item: MODULE.into(),
                reason: "expected one ordered TLC action index per slot".into(),
            },
        ),
        (
            "a slot of no action",
            |m| m.meta.tlc_action_ids = vec![warpspec_abi::NO_SLOT],
            MetaFault::SlotWithoutAction.into(),
        ),
        (
            "more slots than the mask has bits",
            |m| {
                let slots = m.consts.iter_mut().find(|c| c.name == "SLOTS").unwrap();
                slots.value = warpspec_lir::ir::ConstVal::Int(65);
                m.meta.tlc_action_ids = vec![0; 65];
            },
            MetaFault::UnmaskedSlots {
                slots: 65,
                mask_words: 1,
            }
            .into(),
        ),
        (
            "a cursor without its width",
            |m| {
                let mut done = m.func("fingerprint").unwrap().clone();
                done.name = "cursor_done".into();
                m.funcs.push(done);
            },
            VerifyError::Malformed {
                item: MODULE.into(),
                reason: "the model has cursor_done but no FAM".into(),
            },
        ),
        (
            "flags that share a bit",
            |m| m.meta.inv_overflow = m.meta.inv_eval_error,
            MetaFault::SharedInvariantFlags.into(),
        ),
        (
            "an invariant code that reaches a flag",
            |m| {
                m.meta.inv_eval_error = 2;
                m.meta.inv_overflow = 4;
                m.meta.invariant_names = vec!["A".into(), "B".into()];
            },
            MetaFault::InvariantCodeReachesFlag {
                invariants: 2,
                flags: 6,
            }
            .into(),
        ),
        (
            "a dense key wider than its word",
            |m| m.meta.dense_key_bits = 65,
            MetaFault::DenseKey { bits: 65, words: 1 }.into(),
        ),
        (
            "an atom without a name",
            |m| tables(m).atom_names.clear(),
            tables_fault("0 atom names for 1 state and 1 step atoms"),
        ),
        (
            "a literal of no state atom",
            |m| tables(m).checks = check(&[1 << 2 | 1], &[0]),
            tables_fault("P names state atom 1 of 1"),
        ),
        (
            "a successor of no node",
            |m| tables(m).checks = check(&[1], &[1]),
            tables_fault("P names node 1 of 1"),
        ),
        (
            "an atom that returns a word",
            |m| {
                let Liveness::Lowered(live) = &mut m.live else {
                    panic!("a liveness pass");
                };
                let p = live.funcs[1].params[2].local.0 as usize;
                live.funcs[1].locals[p].ty = Ty::Int(Int::U32);
            },
            MetaFault::AtomSignature { entry: "live_step" }.into(),
        ),
    ]
}

#[test]
fn corrupt_metadata_is_refused_before_any_backend() {
    for (what, corrupt, want) in corruptions() {
        let mut m = live();
        corrupt(&mut m);
        let text = wire::to_string(&m, "src").unwrap();
        assert_eq!(verify(m.clone()).unwrap_err(), want, "{what}");
        assert_eq!(verify_probe(m).unwrap_err(), want, "{what}");
        assert!(wire::from_str(&text, "src").is_err(), "{what}");
    }
}

/// A file whose tables lose or gain an entry never parses into a module a verdict may rest on
#[test]
fn corrupt_files_are_refused() {
    let text = wire::to_string(&live(), "src").unwrap();
    assert_eq!(
        *wire::from_str(&text, "src").unwrap(),
        *verify(live()).unwrap()
    );
    let edits: [(&str, serde_json::Value); 9] = [
        ("/meta/words", 2.into()),
        ("/meta/words", 0.into()),
        ("/meta/words", (-1).into()),
        ("/meta/init", serde_json::json!([])),
        ("/meta/init/0", "0".into()),
        ("/meta/tlc_action_ids/0", (1u64 << 32).into()),
        (
            "/meta/checks",
            serde_json::json!({ "Incomplete": { "Configured": "NotNeeded" } }),
        ),
        ("/live/Lowered/tables/state_atoms", 2.into()),
        ("/live/Lowered/funcs/0/ret", "Bool".into()),
    ];
    let mut kept = 0;
    for (at, value) in edits {
        let mut file: serde_json::Value = serde_json::from_str(&text).unwrap();
        *file.pointer_mut(at).unwrap() = value.clone();
        let read = wire::from_str(&file.to_string(), "src");
        if at == "/meta/init" {
            // no initial state is a model too, whose search finds nothing
            assert_eq!(read.unwrap().checked().initial_rows().len(), 0);
            kept += 1;
        } else {
            assert!(read.is_err(), "{at} = {value}");
        }
    }
    assert_eq!(kept, 1);

    let file: serde_json::Value = serde_json::from_str(&text).unwrap();
    let tables = file.pointer("/live/Lowered/tables").unwrap();
    for table in tables.as_object().unwrap().keys() {
        let mut without = file.clone();
        let tables = without.pointer_mut("/live/Lowered/tables").unwrap();
        tables.as_object_mut().unwrap().remove(table);
        let why = wire::from_str(&without.to_string(), "src").unwrap_err();
        assert!(why.contains(&format!("missing field `{table}`")), "{why}");
    }
}

#[test]
fn checked_metadata_reads_back_as_typed_indices() {
    let mut raw = live();
    raw.meta.init = vec![4, 9];
    raw.meta.init_generated = 2;
    raw.meta.invariant_names = vec!["A".into(), "B".into()];
    tables(&mut raw).checks = check(&[1, 2], &[0]);
    let verified = verify(raw).unwrap();
    let m = verified.checked();
    assert_eq!(m.state_words().unwrap().get(), 1);
    assert_eq!(m.cursor_words().get(), 1);
    assert_eq!(m.initial_rows().collect::<Vec<_>>(), [&[4][..], &[9]]);
    let invariants: Vec<_> = m.invariants().map(|(i, n)| (i.code(), n)).collect();
    assert_eq!(invariants, [(1, "A"), (2, "B")]);
    let actions: Vec<_> = m.actions().map(|(s, a)| (s.get(), a.get())).collect();
    assert_eq!(actions, [(0, 0)]);
    assert_eq!(m.action(0), m.actions().next());
    assert_eq!(m.action(1), None);
    let literals: Vec<Literal> = m.temporal().unwrap().checks[0].nodes[0]
        .literals()
        .collect();
    let literal = |atom, positive| Literal { atom, positive };
    assert_eq!(
        literals,
        [literal(Atom::State(0), true), literal(Atom::Step(0), false)]
    );
    // the GPU view reads the facts of the module it narrows
    let gpu = GpuModule::try_from(verified.clone()).unwrap();
    assert_eq!(gpu.checked().temporal(), m.temporal());
    let dropped = verified.without_liveness("a backend without atoms".into());
    assert_eq!(dropped.checked().temporal(), None);
    assert_eq!(
        dropped.checked().liveness(),
        Some(&meta::Liveness::Unsupported(
            "a backend without atoms".into()
        ))
    );
}

/// A pass without an entry point still verifies for a safety search, and no backend runs it
#[test]
fn a_pass_without_an_entry_point_reaches_no_backend() {
    let mut raw = live();
    let Liveness::Lowered(live) = &mut raw.live else {
        panic!("a liveness pass");
    };
    live.funcs.pop();
    let m = verify(raw).unwrap();
    assert_eq!(m.checked().temporal(), None);
    let cpu = lower_cpu_module(&m, "model").unwrap_err();
    let gpu = lower_module(m, "model", Dialect::Msl).unwrap_err();
    assert_eq!((cpu.kind, gpu.kind), (Kind::Liveness, Kind::Liveness));
}

#[test]
fn a_module_without_its_liveness_has_its_own_digest() {
    let whole = verify(live()).unwrap();
    let copy = whole.clone();
    let digest = whole.digest().unwrap().to_owned();
    assert_eq!(digest, wire::module_digest(whole.module()).unwrap());
    assert_eq!(copy.digest().unwrap(), digest);

    let safety = copy.without_liveness("the backend runs no atoms".into());
    assert_eq!(
        safety.digest().unwrap(),
        wire::module_digest(safety.module()).unwrap()
    );
    assert_ne!(safety.digest().unwrap(), digest);
    assert_eq!(whole.digest().unwrap(), digest);
}
