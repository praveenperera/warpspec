//! Typed fault provenance: every `Fault` variant's TLC exception class, the TLC-error /
//! refusal partition, `TlcError` round trips, and the lossless legacy string bridge.

use warpspec_value::{
    EVAL_ERROR, EvalErrorKind, Fault, FaultClass, MODULE_MARK, Refusal, TlcError, TlcException,
    eval_error, module_error, undefined_identifier,
};

/// One fault of each class, with a message naming it.
fn every_fault() -> Vec<Fault> {
    vec![
        Fault::eval("core"),
        Fault::eval("sourced").sourced(),
        Fault::undefined("undefined"),
        Fault::module("module"),
        Fault::overflow("overflow"),
        Fault::assert("assert"),
        Fault::maybe_eval("maybe"),
        Fault::unsupported("unsupported"),
        Fault::Internal("fault".into()),
    ]
}

#[test]
fn every_variant_maps_to_its_tlc_exception_class() {
    let table: Vec<(FaultClass, Option<TlcException>, Option<EvalErrorKind>)> = every_fault()
        .iter()
        .map(|f| {
            let c = f.class();
            (c, c.tlc_exception(), c.eval_error_kind())
        })
        .collect();
    assert_eq!(
        table,
        vec![
            (
                FaultClass::Core,
                Some(TlcException::Runtime),
                Some(EvalErrorKind::Core)
            ),
            (
                FaultClass::Sourced,
                Some(TlcException::Fingerprint),
                Some(EvalErrorKind::Core)
            ),
            (
                FaultClass::Undefined,
                Some(TlcException::Runtime),
                Some(EvalErrorKind::Core)
            ),
            (
                FaultClass::Module,
                Some(TlcException::Eval),
                Some(EvalErrorKind::Module)
            ),
            (
                FaultClass::Overflow,
                Some(TlcException::Eval),
                Some(EvalErrorKind::Module)
            ),
            (
                FaultClass::Assert,
                Some(TlcException::Eval),
                Some(EvalErrorKind::Assert)
            ),
            (FaultClass::MaybeEval, None, None),
            (FaultClass::Unsupported, None, None),
            (FaultClass::Internal, None, None),
        ]
    );
    // the fixture covers each class exactly once, in declaration order
    let classes: Vec<FaultClass> = every_fault().iter().map(Fault::class).collect();
    assert_eq!(classes, FaultClass::ALL);
    assert_eq!(
        FaultClass::ALL.map(FaultClass::as_str),
        [
            "core",
            "sourced",
            "undefined",
            "module",
            "overflow",
            "assert",
            "maybe-eval",
            "unsupported",
            "fault"
        ]
    );
    assert_eq!(
        TlcException::Runtime.java_class(),
        "util.Assert$TLCRuntimeException"
    );
    assert_eq!(
        TlcException::Fingerprint.java_class(),
        "tlc2.tool.FingerprintException"
    );
    assert_eq!(TlcException::Eval.java_class(), "tlc2.tool.EvalException");
}

#[test]
fn tlc_errors_and_refusals_partition_every_fault() {
    let (tlc, refusals): (Vec<Fault>, Vec<Fault>) =
        every_fault().into_iter().partition(Fault::is_tlc_error);
    assert_eq!(
        tlc.iter().map(Fault::message).collect::<Vec<_>>(),
        [
            "core",
            "sourced",
            "undefined",
            "module",
            "overflow",
            "assert"
        ]
    );
    assert_eq!(
        refusals.iter().map(Fault::message).collect::<Vec<_>>(),
        ["maybe", "unsupported", "fault"]
    );
    for f in every_fault() {
        assert_ne!(f.is_tlc_error(), f.is_refusal(), "{f:?}");
        assert_eq!(f.is_tlc_error(), f.into_deferred().is_ok());
    }
}

#[test]
fn deferred_faults_round_trip_and_refusals_keep_their_message() {
    for f in every_fault() {
        let class = f.class();
        let message = f.message().to_string();
        match f.clone().into_deferred() {
            Ok(d) => {
                assert_eq!(d.class(), class);
                assert_eq!(d.message(), message);
                assert_eq!(TlcError::of(&f).as_ref(), Some(&d));
                assert_eq!(d.to_fault(), f);
                assert_eq!(d.clone().into_fault(), f);
                assert_eq!(Fault::from_deferred(d), f);
            }
            Err(r) => {
                assert_eq!(r.class(), class);
                assert_eq!(r.message(), message);
                assert_eq!(TlcError::of(&f), None);
                assert_eq!(r.into_fault(), f);
            }
        }
    }
    assert_eq!(
        Fault::maybe_eval("m").into_deferred(),
        Err(Refusal::MaybeEval("m".into()))
    );
    assert_eq!(
        Fault::unsupported("u").into_deferred(),
        Err(Refusal::Unsupported("u".into()))
    );
}

#[test]
fn demote_module_and_sourced_keep_the_message() {
    let demoted: Vec<FaultClass> = every_fault()
        .into_iter()
        .map(|f| {
            let m = f.message().to_string();
            let d = f.demote_module();
            assert_eq!(d.message(), m);
            d.class()
        })
        .collect();
    assert_eq!(
        demoted,
        [
            FaultClass::Core,
            FaultClass::Sourced,
            FaultClass::Core,
            FaultClass::Core,
            FaultClass::Core,
            FaultClass::Assert,
            FaultClass::MaybeEval,
            FaultClass::Unsupported,
            FaultClass::Internal,
        ]
    );
    let sourced: Vec<FaultClass> = every_fault()
        .into_iter()
        .map(|f| f.sourced().class())
        .collect();
    assert_eq!(
        sourced,
        [
            FaultClass::Sourced,
            FaultClass::Sourced,
            FaultClass::Undefined,
            FaultClass::Module,
            FaultClass::Overflow,
            FaultClass::Assert,
            FaultClass::MaybeEval,
            FaultClass::Unsupported,
            FaultClass::Internal,
        ]
    );
}

#[test]
fn undefined_identifier_uses_tlc_message() {
    let f = Fault::undefined_identifier("x'");
    assert_eq!(
        f,
        Fault::Undefined(
            "In evaluation, the identifier x' is either undefined or not an operator.".into()
        )
    );
    assert_eq!(undefined_identifier(f.message()), Some("x'"));
    assert_eq!(
        undefined_identifier(
            "In evaluation, the identifier  is either undefined or not an operator."
        ),
        None
    );
    assert_eq!(
        undefined_identifier(
            "In evaluation, the identifier a b is either undefined or not an operator."
        ),
        None
    );
    // the message without TLC's closing period is not TLC's
    assert_eq!(
        undefined_identifier(
            "In evaluation, the identifier x is either undefined or not an operator"
        ),
        None
    );
}

#[test]
fn legacy_marked_strings_parse_once_into_classes() {
    assert_eq!(
        Fault::from_marked(eval_error("f applied outside its domain".into())),
        Fault::eval("f applied outside its domain")
    );
    assert_eq!(
        Fault::from_marked(module_error("division by zero".into())),
        Fault::module("division by zero")
    );
    assert_eq!(
        Fault::from_marked(eval_error(
            "In evaluation, the identifier y' is either undefined or not an operator.".into()
        )),
        Fault::undefined_identifier("y'")
    );
    // the code generator writes an integer overflow as a module error
    assert_eq!(
        Fault::from_marked(module_error("Overflow when computing 2^40".into())),
        Fault::integer_overflow("2^40")
    );
    assert_eq!(
        Fault::integer_overflow("2^40").class(),
        FaultClass::Overflow
    );
    assert_eq!(
        Fault::from_marked(eval_error(
            "evaluating set membership: Overflow when computing 2^40".into()
        )),
        Fault::eval("evaluating set membership: Overflow when computing 2^40")
    );
    assert_eq!(
        Fault::from_marked("RECURSIVE over a runtime value".into()),
        Fault::unsupported("RECURSIVE over a runtime value")
    );
    // the module mark only counts right after the prefix
    assert_eq!(
        Fault::from_marked(format!("{EVAL_ERROR}a{MODULE_MARK}b")),
        Fault::eval(format!("a{MODULE_MARK}b"))
    );
}

#[test]
fn into_marked_is_lossless_or_refuses() {
    for f in every_fault() {
        match f.clone().into_marked() {
            Ok(s) => assert_eq!(Fault::from_marked(s), f),
            Err(back) => assert_eq!(back, f),
        }
    }
    let encoded: Vec<bool> = every_fault()
        .into_iter()
        .map(|f| f.into_marked().is_ok())
        .collect();
    // `undefined` and `overflow` are no TLC undefined-identifier or overflow message, so
    // they would parse back as core and module errors
    assert_eq!(
        encoded,
        [true, false, false, true, false, false, false, true, false]
    );
    assert_eq!(
        Fault::integer_overflow("x * y").into_marked(),
        Ok(module_error("Overflow when computing x * y".into()))
    );
    assert_eq!(
        Fault::undefined_identifier("x'").into_marked(),
        Ok(eval_error(
            "In evaluation, the identifier x' is either undefined or not an operator.".into()
        ))
    );
    assert_eq!(
        Fault::module("Head(<<>>)").into_marked(),
        Ok(module_error("Head(<<>>)".into()))
    );
    // messages the encoding would read as another class stay typed
    let ambiguous = [
        Fault::eval(format!("{MODULE_MARK}looks like a module error")),
        Fault::eval("In evaluation, the identifier z is either undefined or not an operator."),
        Fault::unsupported(eval_error("looks like a TLC error".into())),
        Fault::module("Overflow when computing 1 + 1"),
        Fault::overflow("TLCFP: interval too large"),
    ];
    for f in ambiguous {
        assert_eq!(f.clone().into_marked(), Err(f));
    }
}
