//! The same packed words through the interpreter, JIT, GPU trace layout and Rust runner
#[path = "../../../tests/support/pipeline.rs"]
mod pipeline;

use std::{fs, process::Command};

use pipeline::Fixture;
use warpspec_cranelift::{CompiledModel, StateBuf};
use warpspec_gen::pipeline::{CompileRequest, CompileTarget, CompiledPackage, EffectGrant};
use warpspec_lir::{
    RunnerSource, emit_runner,
    interp::{Interp, Value},
    ir::Int,
};
use warpspec_trace::{Layout, Val, layout::DecodeError};

fn compile(body: &str, target: CompileTarget) -> CompiledPackage {
    Fixture::load(
        "Values",
        &format!("---- MODULE Values ----\nEXTENDS Naturals, Sequences\n{body}\n====\n"),
        "INIT Init\nNEXT Next\n",
    )
    .unwrap()
    .compile(CompileRequest::verdict(target), Default::default())
    .unwrap()
}

const CPU: CompileTarget = CompileTarget::Cpu(EffectGrant::Denied);

#[test]
fn nested_sequences_keep_their_own_enums_sets_and_function_keys() {
    let p = compile(
        r#"VARIABLE q
Init == q = <<[label |-> "red", flags |-> {1, 3}, f |-> [k \in {0, 2} |-> k]]>>
Next == q' = <<[label |-> "blue", flags |-> {2}, f |-> [k \in {0, 2} |-> k]]>>"#,
        CPU,
    );
    let init = &p.lir().unwrap().meta.init;
    let expected = Val::Seq(vec![Val::Rec(vec![
        ("label".into(), Val::Str("red".into())),
        ("flags".into(), Val::Set(vec![Val::Int(1), Val::Int(3)])),
        (
            "f".into(),
            Val::Fun(vec![(Val::Int(0), Val::Int(0)), (Val::Int(2), Val::Int(2))]),
        ),
    ])]);
    assert_eq!(p.layout().try_decode(init).unwrap(), [("q", expected)]);
}

#[test]
fn placed_sequence_crosses_a_word_and_rejects_nonzero_padding() {
    let p = compile(
        r"VARIABLE q
Init == q = <<0, 536870912, 1>>
Next == q' = <<>>",
        CPU,
    );
    let m = p.lir().unwrap();
    let layout = p.layout();
    assert_eq!(m.meta.init, [3 | (1 << 61), 1]);
    assert_eq!(
        layout.try_decode_var(&m.meta.init, 0),
        Ok(Val::Seq(vec![
            Val::Int(0),
            Val::Int(536870912),
            Val::Int(1)
        ]))
    );
    assert_eq!(layout.try_decode_var(&[0, 0], 0), Ok(Val::Seq(vec![])));
    assert_eq!(
        layout.try_decode_var(&[1 << 62, 0], 0),
        Err(DecodeError::Padding { word: 0 })
    );
    assert_eq!(
        layout.try_decode_var(&[0, 1], 0),
        Err(DecodeError::NonzeroTail)
    );
}

#[test]
fn same_words_and_rejections_in_every_reader() {
    let body = r#"VARIABLE q
Init == q = <<"red", "blue">>
Next == q' = <<"green">>"#;
    let p = compile(body, CPU);
    let m = p.lir().unwrap();
    let layout = p.layout();
    let gpu = compile(body, CompileTarget::Gpu);
    let restored: Layout =
        serde_json::from_slice(&serde_json::to_vec(gpu.layout()).unwrap()).unwrap();
    assert_eq!(*layout, restored);
    let from = &m.meta.init;
    assert_eq!(from, &[18]);
    assert_eq!(
        layout.try_decode_var(from, 0),
        Ok(Val::Seq(vec![
            Val::Str("red".into()),
            Val::Str("blue".into())
        ]))
    );

    let mut out = StateBuf::new(layout.words());
    let jit = CompiledModel::compile(m).unwrap();
    assert_eq!(jit.successors(from, &mut out), 1);
    assert_eq!(out.generated_count(), 1);
    assert_eq!(out.states().collect::<Vec<_>>(), [&[9]]);
    let state = |word: u64| Value::Array(vec![Value::int(Int::U64, word.into())]);
    let mut args = [state(from[0]), state(0), Value::int(Int::U32, 0), state(0)];
    let built = Interp::new(m)
        .unwrap()
        .call("build", &mut args, None)
        .unwrap();
    assert_eq!(
        built.bits(),
        Some(warpspec_abi::pack_build(warpspec_abi::BuildOutcome::Built, 1).into())
    );
    assert_eq!(args[1], state(9));
    let green = Val::Seq(vec![Val::Str("green".into())]);
    assert_eq!(layout.decode_var(&[9], 0), Some(green.clone()));
    assert_eq!(restored.try_decode(&[9]).unwrap(), [("q", green)]);
    for (word, error) in [
        (
            3,
            DecodeError::Length {
                count: 3,
                capacity: 2,
            },
        ),
        (
            13,
            DecodeError::Member {
                universe: 0,
                index: 3,
            },
        ),
        (17, DecodeError::NonzeroTail),
        (64, DecodeError::Padding { word: 0 }),
    ] {
        assert_eq!(layout.try_decode_var(&[word], 0), Err(error));
        assert_eq!(
            layout.decode_var_with(&[word], 0, &|_| unreachable!()),
            None
        );
        assert!(restored.try_decode(&[word]).is_err());
    }

    let model = emit_runner(
        m,
        &RunnerSource {
            header: &[],
            layout,
        },
    )
    .unwrap();
    let dir = tempfile::tempdir().unwrap();
    fs::write(dir.path().join("model.rs"), model.code).unwrap();
    fs::write(
        dir.path().join("main.rs"),
        r#"
mod model;
use model::trace::{DecodeError, Text, fmt_var, try_var};
fn main() {
    let mut text = String::new();
    fmt_var(&model::INIT[0], 0, &mut text).unwrap();
    assert_eq!(text, "<<\"red\", \"blue\">>");
    text.clear();
    fmt_var(&[9], 0, &mut text).unwrap();
    assert_eq!(text, "<<\"green\">>");
    for (word, error) in [
        (3, DecodeError::Length {count: 3, capacity: 2}),
        (13, DecodeError::Member {universe: 0, index: 3}),
        (17, DecodeError::NonzeroTail),
        (64, DecodeError::Padding {word: 0}),
    ] {
        assert_eq!(try_var(&[word], 0, &mut Text::new(&mut text)), Err(error));
        assert!(fmt_var(&[word], 0, &mut text).is_err());
        assert_eq!(text, "<<\"green\">>");
    }
}
"#,
    )
    .unwrap();
    let rustc = std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into());
    let output = Command::new(rustc)
        .current_dir(dir.path())
        .args(["--edition=2024", "-Dwarnings", "main.rs"])
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        Command::new(dir.path().join("main"))
            .status()
            .unwrap()
            .code(),
        Some(0)
    );
}
