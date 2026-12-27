//! Typed fault provenance: every `Fault` variant's TLC exception class, the TLC-error /
//! refusal partition, and `TlcError` round trips.

use warpspec_tlc_value::val::ValueSources;
use warpspec_tlc_value::{Budget, FilterFailure, Items, Lazy, LazySet, Value};
use warpspec_value::{
    ArithmeticFault, Fault, FaultClass, Refusal, TlcError, TlcException, undefined_identifier,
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
    let table: Vec<(FaultClass, Option<TlcException>)> = every_fault()
        .iter()
        .map(|f| {
            let c = f.class();
            (c, c.tlc_exception())
        })
        .collect();
    assert_eq!(
        table,
        vec![
            (FaultClass::Core, Some(TlcException::Runtime)),
            (FaultClass::Sourced, Some(TlcException::Fingerprint)),
            (FaultClass::Undefined, Some(TlcException::Runtime)),
            (FaultClass::Module, Some(TlcException::Eval)),
            (FaultClass::Overflow, Some(TlcException::Eval)),
            (FaultClass::Assert, Some(TlcException::Eval)),
            (FaultClass::MaybeEval, None),
            (FaultClass::Unsupported, None),
            (FaultClass::Internal, None),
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
                assert_eq!(d.into_fault(), f);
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
fn filter_membership_catches_only_eval_exceptions() {
    for fault in [
        Fault::module("module"),
        Fault::Arithmetic(ArithmeticFault::DivisionByZero, "division".into()),
        Fault::empty_sequence("Head"),
        Fault::overflow("overflow"),
        Fault::assert("assert"),
    ] {
        let expected = Fault::eval(fault.message());
        assert_eq!(fault.demote_eval(), expected);
    }
    for fault in [
        Fault::undefined("undefined"),
        Fault::Sourced("source".into()),
        Fault::Method("method".into()),
        Fault::unsupported("unsupported"),
    ] {
        assert_eq!(fault.clone().demote_eval(), fault);
    }
}

#[test]
fn demote_module_and_sourced_keep_the_message() {
    let undefined = Fault::undefined("missing");
    assert_eq!(undefined.clone().wrapped(), Fault::eval("missing"));
    assert_eq!(
        undefined.wrapped().sourced(),
        Fault::Sourced("missing".into())
    );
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
fn integer_overflow_uses_tlc_message_and_overflow_class() {
    let f = Fault::integer_overflow("2^40");
    assert_eq!(f, Fault::Overflow("Overflow when computing 2^40".into()));
    assert_eq!(f.class(), FaultClass::Overflow);
    assert_eq!(f.class().tlc_exception(), Some(TlcException::Eval));
    assert_eq!(
        TlcError::of(&f),
        Some(TlcError::Overflow("Overflow when computing 2^40".into()))
    );
}

/// `CallStackTool` copies a `SetPredValue` without its source, so an operation on a filter
/// raises an error as it is where one on another set built there wraps it
#[test]
fn a_filter_never_holds_a_source() {
    let budget = Budget::TLC32_TEST;
    let error = TlcError::Module("division".into());
    let base = Value::Lazy(LazySet::new(Lazy::Interval(1, 2)));
    let filter = LazySet::new(Lazy::FailedFilter(
        base.clone(),
        Items::empty(),
        FilterFailure::new(error.clone()),
    ));
    let cup = LazySet::new(Lazy::cup(base, Value::Lazy(filter.clone())));
    assert_eq!(filter.caught(error.to_fault(), budget), error.to_fault());
    assert_eq!(
        cup.caught(error.to_fault(), budget),
        error.to_fault().demote_module().sourced()
    );
    // the liveness check's tool sets no source on any value
    let fast = budget.with_sources(ValueSources::None);
    assert_eq!(cup.caught(error.to_fault(), fast), error.to_fault());
    // a VIEW may read a set the state built, whose source decides only between exits that differ
    let view = budget.with_sources(ValueSources::Inherited);
    assert_eq!(filter.caught(error.to_fault(), view), error.to_fault());
    assert_eq!(
        cup.caught(error.to_fault(), view).class(),
        FaultClass::Unsupported
    );
    assert_eq!(
        cup.caught(Fault::eval("e"), view),
        Fault::Sourced("e".into())
    );
}
