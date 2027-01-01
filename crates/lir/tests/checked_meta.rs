//! Metadata that names nothing in its module is refused as the module is verified, whether a
//! builder or a file made it, and what verification accepts reads back as typed indices

#[path = "../../cranelift/tests/support/ir.rs"]
mod fixtures;

use std::collections::BTreeMap;

use warpspec_lir::gpu::Kind;
use warpspec_lir::ir::{Int, Liveness, Module, Table, Ty};
use warpspec_lir::meta::{self, Atom, Literal};
use warpspec_lir::verify::MODULE;
use warpspec_lir::{
    Dialect, GpuModule, VerifyError, lower_cpu_module, lower_module, verify, verify_probe, wire,
};

fn live() -> Module {
    fixtures::live_increment().into_module()
}

fn tables(m: &mut Module) -> &mut BTreeMap<String, Table> {
    let Liveness::Lowered(live) = &mut m.live else {
        panic!("a liveness pass");
    };
    &mut live.tables
}

fn list(xs: impl IntoIterator<Item = Table>) -> Table {
    Table::List(xs.into_iter().collect())
}

fn ints(xs: &[u64]) -> Table {
    list(xs.iter().map(|&x| Table::Int(x)))
}

/// One check whose tableau is a single node of literals `lits` and successors `succ`
fn check(lits: &[u64], succ: &[u64]) -> Table {
    let node = list([Table::Bool(true), ints(lits), ints(succ)]);
    let accept = list([ints(&[0])]);
    list([list([Table::Str("P".into()), list([node]), accept])])
}

/// Each corruption, with the item and a part of the reason verification gives
fn corruptions() -> Vec<(&'static str, fn(&mut Module), &'static str, &'static str)> {
    vec![
        (
            "part of an initial row",
            |m| {
                m.meta.words = 2;
                m.meta.init = vec![0; 3];
            },
            MODULE,
            "3 words, not whole states of 2",
        ),
        (
            "no state words under slots",
            |m| m.meta.words = 0,
            MODULE,
            "slot functions over states of no words",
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
            MODULE,
            "meta.init holds 1 words for states of no words",
        ),
        (
            "an action short",
            |m| m.meta.tlc_action_ids.clear(),
            MODULE,
            "one ordered TLC action index per slot",
        ),
        (
            "an action past the slots",
            |m| m.meta.tlc_action_ids.push(1),
            MODULE,
            "one ordered TLC action index per slot",
        ),
        (
            "a slot of no action",
            |m| m.meta.tlc_action_ids = vec![warpspec_abi::NO_SLOT],
            MODULE,
            "a slot of no action",
        ),
        (
            "more slots than the mask has bits",
            |m| {
                let slots = m.consts.iter_mut().find(|c| c.name == "SLOTS").unwrap();
                slots.value = warpspec_lir::ir::ConstVal::Int(65);
                m.meta.tlc_action_ids = vec![0; 65];
            },
            MODULE,
            "slot mask does not cover the action map",
        ),
        (
            "a cursor without its width",
            |m| {
                let mut done = m.func("fingerprint").unwrap().clone();
                done.name = "cursor_done".into();
                m.funcs.push(done);
            },
            MODULE,
            "cursor_done but no FAM",
        ),
        (
            "flags that share a bit",
            |m| m.meta.inv_overflow = m.meta.inv_eval_error,
            MODULE,
            "invariant code flags share a bit",
        ),
        (
            "an invariant code that reaches a flag",
            |m| {
                m.meta.inv_eval_error = 2;
                m.meta.inv_overflow = 4;
                m.meta.invariant_names = vec!["A".into(), "B".into()];
            },
            MODULE,
            "2 invariants, whose codes reach the flags 0x6",
        ),
        (
            "a dense key wider than its word",
            |m| m.meta.dense_key_bits = 65,
            MODULE,
            "a dense key of 65 bits in states of 1 words",
        ),
        (
            "an atom without a name",
            |m| {
                tables(m).insert("atom_names".into(), list([]));
            },
            MODULE,
            "0 atom names for 1 state and 1 step atoms",
        ),
        (
            "a literal of no state atom",
            |m| {
                tables(m).insert("checks".into(), check(&[1 << 2 | 1], &[0]));
            },
            MODULE,
            "P names state atom 1 of 1",
        ),
        (
            "a successor of no node",
            |m| {
                tables(m).insert("checks".into(), check(&[1], &[1]));
            },
            MODULE,
            "P names node 1 of 1",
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
            "live_step",
            "not the signature the liveness runners call",
        ),
    ]
}

#[test]
fn corrupt_metadata_is_refused_before_any_backend() {
    for (what, corrupt, item, why) in corruptions() {
        let mut m = live();
        corrupt(&mut m);
        let text = wire::to_string(&m, "src").unwrap();
        for err in [
            verify(m.clone()).unwrap_err(),
            verify_probe(m.clone()).unwrap_err(),
        ] {
            let VerifyError::Malformed { item: at, reason } = err else {
                panic!("{what}: {err}");
            };
            assert_eq!(at, item, "{what}: {reason}");
            assert!(reason.contains(why), "{what}: {reason}");
        }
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
        ("/meta/dropped_checks", true.into()),
        ("/live/Lowered/state_atoms", 2.into()),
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
}

#[test]
fn checked_metadata_reads_back_as_typed_indices() {
    let mut raw = live();
    raw.meta.init = vec![4, 9];
    raw.meta.init_generated = 2;
    raw.meta.invariant_names = vec!["A".into(), "B".into()];
    tables(&mut raw).insert("checks".into(), check(&[1, 2], &[0]));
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
    let cpu = lower_cpu_module(m.clone(), "model").unwrap_err();
    let gpu = lower_module(m, "model", Dialect::Msl).unwrap_err();
    assert_eq!((cpu.kind, gpu.kind), (Kind::Liveness, Kind::Liveness));
}
