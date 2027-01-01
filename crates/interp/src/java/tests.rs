use super::*;
use crate::capability::{Recorded, grant};
use crate::eval::{Deferral, stack_for};
use crate::load::{LoadMode, Options, Program, load};

/// A program whose invariants are `exprs`, which a test evaluates one at a time
fn program(name: &str, exprs: &[&str]) -> Program {
    let dir = std::env::temp_dir().join(format!("warpspec-java-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a spec directory");
    let (spec, cfg) = (dir.join("M.tla"), dir.join("M.cfg"));
    let mut text = String::from(
        "---- MODULE M ----\n\
         EXTENDS Integers, Sequences, TLC, TLCExt, Json, CSV, IOUtils, CBOR, SequencesExt\n\
         VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n",
    );
    let mut settings = String::from("INIT Init\nNEXT Next\n");
    for (i, expr) in exprs.iter().enumerate() {
        text += &format!("Inv{i} == {expr}\n");
        settings += &format!("INVARIANT Inv{i}\n");
    }
    std::fs::write(&spec, text + "====\n").expect("a spec");
    std::fs::write(&cfg, settings).expect("a cfg");
    let prog = load(&spec, &cfg, &Options::default(), LoadMode::Finalized).expect("loads");
    std::fs::remove_dir_all(&dir).expect("remove the spec directory");
    prog
}

/// A machine with no host: what it runs may compute, and nothing else
fn hostless(prog: &Program) -> Machine<'_> {
    Machine::with_limits(
        prog,
        grant(Recorded::default()),
        Default::default(),
        Default::default(),
        stack_for(None),
    )
}

fn evaluated(m: &Machine<'_>, i: usize) -> R<Value> {
    m.eval(&m.prog.plan.invariants[i].1, &None, &Ctx::CONSTANT)
}

fn computed(m: &Machine<'_>, op: JavaNative, vals: &[Value]) -> R<Value> {
    let call = Call {
        admitted: m.admit(op)?,
        vals,
        interner: &m.prog.interner,
        budget: m.budget(),
    };
    call.compute()
}

fn string(s: &str) -> Value {
    Value::Str(Interner::default().atom(s))
}

#[test]
fn a_method_that_only_computes_needs_no_host_and_any_other_effect_is_refused() {
    let prog = program(
        "effects",
        &[
            r#"ToJson(<<1, 2>>) = "[1,2]""#,
            r#"JsonDeserialize("in.json") = 1"#,
            r#"JsonSerialize("out.json", <<1>>)"#,
            r#"IOExec(<<"true">>).exitValue = 0"#,
        ],
    );
    let m = hostless(&prog);
    assert_eq!(evaluated(&m, 0).unwrap(), Value::TRUE);
    for (i, why) in [
        (1, "may not read the host"),
        (2, "may not change the host"),
        (3, "may not change the host"),
    ] {
        assert!(
            matches!(evaluated(&m, i), Err(Fault::Unsupported(m)) if m.contains(why)),
            "{i}"
        );
    }
    assert!(m.output.pending_writes.borrow().is_empty());
}

#[test]
fn only_a_pure_method_runs_where_effects_are_deferred() {
    let prog = program(
        "deferred",
        &[
            r#"ToJson(<<1, 2>>) = "[1,2]""#,
            r#"TLCGetOrDefault(1, 7) = 7"#,
            r#"JsonSerialize("out.json", <<1>>)"#,
        ],
    );
    let m = hostless(&prog);
    assert_eq!(evaluated(&m, 1).unwrap(), Value::TRUE);
    let _deferred = m.defer_as(Deferral::Verification);
    assert_eq!(evaluated(&m, 0).unwrap(), Value::TRUE);
    for i in [1, 2] {
        assert!(
            matches!(evaluated(&m, i), Err(Fault::Unsupported(m)) if m.ends_with(Deferral::Verification.site())),
            "{i}"
        );
    }
}

#[test]
fn cbor_round_trips_and_refuses_what_is_no_byte() {
    let prog = program(
        "cbor",
        &[
            r#"LET v == [a |-> <<1, "two">>, b |-> {TRUE}] IN FromCBOR(ToCBOR(v)) = v"#,
            "FromCBOR(<<256>>) = 0",
            "FromCBOR(7) = 0",
        ],
    );
    let m = hostless(&prog);
    assert_eq!(evaluated(&m, 0).unwrap(), Value::TRUE);
    for i in [1, 2] {
        assert!(
            matches!(evaluated(&m, i), Err(f) if f.message().contains("a sequence of integers in 0..255")),
            "{i}"
        );
    }
}

#[test]
fn atoi_parses_what_a_java_integer_holds() {
    let prog = program("atoi", &[]);
    let m = hostless(&prog);
    let atoi = |s| computed(&m, JavaNative::Atoi, &[string(s)]);
    assert_eq!(atoi("-2147483648").unwrap(), Value::Int(-2_147_483_648));
    // past 32 bits Java throws, which is the spec's error only where its integers are TLC's
    assert!(matches!(atoi("2147483648"), Err(Fault::Unsupported(_))));
    let tlc32 = Call {
        admitted: m.admit(JavaNative::Atoi).unwrap(),
        vals: &[string("2147483648")],
        interner: &prog.interner,
        budget: Budget::TLC32_TEST,
    };
    assert!(matches!(tlc32.compute(), Err(Fault::Eval(m)) if m == "atoi of \"2147483648\""));
    assert!(matches!(atoi("1x"), Err(Fault::Eval(m)) if m == "atoi of \"1x\""));
    // Java reads these digits, which the interpreter declines rather than reject
    assert!(matches!(atoi("\u{0661}"), Err(Fault::Unsupported(_))));
}

#[test]
fn arguments_that_fit_no_method_are_told_apart_by_what_java_does_with_them() {
    let prog = program("arguments", &[]);
    let m = hostless(&prog);
    // Java rejects the type, which is the spec's error
    assert!(matches!(
        computed(&m, JavaNative::BitNot, &[Value::TRUE]),
        Err(Fault::Eval(m)) if m.ends_with("an argument of a type TLC's Java rejects")
    ));
    // no method takes this many, which no spec that parses can ask
    assert!(matches!(
        computed(&m, JavaNative::ToJson, &[]),
        Err(Fault::Unsupported(m)) if m == "Json!ToJson applied to 0 arguments"
    ));
}
