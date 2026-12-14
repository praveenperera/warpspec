//! Value-carried obligations: `Carried` and `ObligationSet` keep every obligation across
//! `map`, `bind`, `zip_with` and rebinding, and shed one only with evidence checked on the
//! value, by forcing a lazy set, or by finishing with nothing owed.

use std::cell::RefCell;
use std::collections::HashMap;
use warpspec_value::LazySet;

use warpspec_value::{
    Budget, Carried, DeferredFault, Evidence, Fault, FaultClass, Interner, Lazy, Obligation,
    ObligationSet, Site, Value,
};

const B: Budget<'static> = Budget::OUTSIDE_EVAL;

thread_local! {
    static SITES: RefCell<HashMap<String, Site>> = RefCell::new(HashMap::new());
}

/// The one site this test names `s`: a site is a subject, so a test reuses it by name rather
/// than creating a new subject with the same description
fn site(s: &str) -> Site {
    SITES.with(|m| {
        m.borrow_mut()
            .entry(s.to_string())
            .or_insert_with(|| Site::new(s))
            .clone()
    })
}

fn set(xs: &[i64]) -> Value {
    Value::set(xs.iter().map(|&x| Value::Int(x)).collect(), B, true).unwrap()
}

fn lazy(l: Lazy) -> Value {
    Value::Lazy(LazySet::new(l))
}

/// One obligation of each kind, each about its own site.
fn every_obligation() -> Vec<Obligation> {
    vec![
        Obligation::Finite(site("finite")),
        Obligation::Enumerable(site("enumerable")),
        Obligation::NonEmpty(site("nonempty")),
        Obligation::Comparable(site("comparable")),
        Obligation::Forced(site("forced")),
        Obligation::Deferred {
            site: site("deferred"),
            fault: DeferredFault::Module("division by zero".into()),
        },
        Obligation::unproven(site("unproven"), "no proof"),
    ]
}

fn owed<T>(c: &Carried<T>) -> Vec<Obligation> {
    c.obligations().iter().cloned().collect()
}

#[test]
fn combinators_never_drop_obligations() {
    let all = every_obligation();
    let (left, right) = all.split_at(3);
    let a = Carried::new(1_i64, left.iter().cloned().collect());
    let b = Carried::new(2_i64, right.iter().cloned().collect());

    let mapped = a.clone().map(|x| x * 10);
    assert_eq!(*mapped.value(), 10);
    assert_eq!(owed(&mapped), left);

    let zipped = a.clone().zip_with(b.clone(), |x, y| x + y);
    assert_eq!(*zipped.value(), 3);
    assert_eq!(owed(&zipped), all, "left's obligations first, then right's");

    // rebinding: the continuation's obligations add to, never replace, the source's
    let bound = a.clone().bind(|x| b.clone().map(|y| (x, y)));
    assert_eq!(*bound.value(), (1, 2));
    assert_eq!(owed(&bound), all);
    let rebound = a.clone().bind(Carried::pure);
    assert_eq!(owed(&rebound), left);

    let view = zipped.as_ref().map(|x| x + 1);
    assert_eq!(*view.value(), 4);
    assert_eq!(owed(&view), all);

    let collected: Carried<Vec<i64>> = vec![b.clone(), a.clone(), b.clone()].into_iter().collect();
    assert_eq!(collected.value(), &vec![2, 1, 2]);
    let mut expected = right.to_vec();
    expected.extend_from_slice(left);
    assert_eq!(
        owed(&collected),
        expected,
        "first incurred first, each once"
    );

    let added = Carried::pure("v")
        .with_obligation(all[0].clone())
        .with_obligations(all.iter().cloned().collect());
    assert_eq!(owed(&added), all);

    let (v, rest) = zipped.into_parts();
    assert_eq!(v, 3);
    assert_eq!(rest.iter().cloned().collect::<Vec<_>>(), all);
}

#[test]
fn union_keeps_order_and_deduplicates() {
    let all = every_obligation();
    let a: ObligationSet = all[..4].iter().cloned().collect();
    let b: ObligationSet = all[2..].iter().cloned().collect();
    let u = a.clone().union(b);
    assert_eq!(u.iter().cloned().collect::<Vec<_>>(), all);
    assert_eq!(u.len(), all.len());
    assert_eq!(a.clone().union(a.clone()), a);
    assert!(ObligationSet::new().is_empty());
    assert_eq!(
        ObligationSet::one(all[0].clone())
            .with(all[0].clone())
            .len(),
        1
    );
}

#[test]
fn finish_gives_the_value_only_when_nothing_is_owed() {
    assert_eq!(Carried::pure(7).finish(), Ok(7));

    let unproven = Obligation::unproven(site("DOMAIN f"), "a lazy bound");
    let unmet = Carried::pure(7)
        .with_obligation(unproven.clone())
        .finish()
        .unwrap_err();
    assert_eq!(unmet.obligations(), &ObligationSet::one(unproven));
    assert_eq!(
        unmet.into_fault(),
        Fault::unsupported("unmet obligations: DOMAIN f is unproven: a lazy bound")
    );

    // an unforced error is one TLC might raise: a refusal, never TLC's error itself
    let unforced = Carried::pure(7)
        .with_obligation(Obligation::Finite(site("S")))
        .with_obligation(Obligation::Deferred {
            site: site("{x \\in S : x \\div 0 = 1}"),
            fault: DeferredFault::Module("division by zero".into()),
        })
        .finish()
        .unwrap_err()
        .into_fault();
    assert_eq!(unforced.class(), FaultClass::MaybeEval);
    assert_eq!(
        unforced.message(),
        "a lazy set held an error that was never forced: division by zero"
    );
}

#[test]
fn discharge_removes_only_the_proven_obligation() {
    let all = every_obligation();
    let c = Carried::new((), all.iter().cloned().collect());

    let finite = Evidence::finite(site("finite"), &set(&[1, 2]), B)
        .unwrap()
        .unwrap();
    let left = c.clone().discharge(&finite);
    assert_eq!(owed(&left), all[1..]);

    // evidence about another site discharges nothing
    let elsewhere = Evidence::finite(site("other"), &set(&[1]), B)
        .unwrap()
        .unwrap();
    assert_eq!(owed(&c.clone().discharge(&elsewhere)), all);

    // evidence of another kind at the same site discharges nothing
    let enumerable_at_finite = Evidence::enumerable(site("finite"), &set(&[1])).unwrap();
    assert_eq!(owed(&c.clone().discharge(&enumerable_at_finite)), all);

    let interner = Interner::default();
    let proofs = [
        Evidence::enumerable(site("enumerable"), &set(&[])).unwrap(),
        Evidence::non_empty(site("nonempty"), &set(&[3]), B)
            .unwrap()
            .unwrap(),
        Evidence::comparable(
            site("comparable"),
            &Value::Int(1),
            &Value::Model(interner.atom("m")),
        )
        .unwrap(),
        Evidence::forced(site("forced"), &set(&[1])).unwrap(),
    ];
    let rest = proofs.iter().fold(left, |c, e| c.discharge(e));
    // deferred errors and unproven facts outlive every piece of evidence
    assert_eq!(owed(&rest), all[5..]);
    let unmet = rest.finish().unwrap_err();
    assert_eq!(unmet.obligations().len(), 2);
}

#[test]
fn evidence_is_only_built_where_the_check_passes() {
    let nat = lazy(Lazy::Nat);
    assert_eq!(Evidence::finite(site("Nat"), &nat, B).unwrap(), None);
    assert_eq!(Evidence::enumerable(site("Nat"), &nat), None);
    assert_eq!(Evidence::forced(site("Nat"), &nat), None);
    // an interval is finite and enumerable, but held lazily
    let interval = lazy(Lazy::Interval(1, 3));
    assert!(
        Evidence::finite(site("1..3"), &interval, B)
            .unwrap()
            .is_some()
    );
    assert!(Evidence::enumerable(site("1..3"), &interval).is_some());
    assert_eq!(Evidence::forced(site("1..3"), &interval), None);

    assert_eq!(Evidence::non_empty(site("{}"), &set(&[]), B).unwrap(), None);
    assert_eq!(
        Evidence::non_empty(site("3..1"), &lazy(Lazy::Interval(3, 1)), B).unwrap(),
        None
    );

    // TLC's error for a non-set reaches the caller instead of a proof
    let err = Evidence::finite(site("1"), &Value::Int(1), B).unwrap_err();
    assert_eq!(err.class(), FaultClass::Core);
    let err = Evidence::non_empty(site("TRUE"), &Value::Bool(true), B).unwrap_err();
    assert_eq!(err.class(), FaultClass::Core);
    assert_eq!(Evidence::enumerable(site("1"), &Value::Int(1)), None);

    let interner = Interner::default();
    let (a1, b1) = (interner.atom("a_1"), interner.atom("b_1"));
    let s = interner.atom("s");
    // kinds TLC stops on comparing
    assert_eq!(
        Evidence::comparable(site("1 = \"s\""), &Value::Int(1), &Value::Str(s)),
        None
    );
    assert_eq!(
        Evidence::comparable(site("a_1 = b_1"), &Value::Model(a1), &Value::Model(b1)),
        None
    );
    // composites may clash between members, so no shallow proof covers them
    let seq = Value::seq(vec![Value::Int(1)], B).unwrap();
    assert_eq!(
        Evidence::comparable(site("<<1>> = <<1>>"), &seq, &seq),
        None
    );
    assert_eq!(
        Evidence::comparable(site("{1} = {1}"), &set(&[1]), &set(&[1])),
        None
    );
    assert!(Evidence::comparable(site("1 = 2"), &Value::Int(1), &Value::Int(2)).is_some());
}

#[test]
fn forcing_raises_the_held_error_or_sheds_only_its_own_obligation() {
    let filter = site("{x \\in S : P}");
    let other = site("T");
    let held = DeferredFault::Assert("P failed".into());
    let c = Carried::pure(())
        .with_obligation(Obligation::Forced(other.clone()))
        .with_obligation(Obligation::Forced(filter.clone()))
        .with_obligation(Obligation::Deferred {
            site: filter.clone(),
            fault: held.clone(),
        })
        .with_obligation(Obligation::Deferred {
            site: filter.clone(),
            fault: DeferredFault::Eval("second".into()),
        });
    // the first error the set holds is raised with its own class
    assert_eq!(
        c.clone().force(&filter).unwrap_err(),
        Fault::assert("P failed")
    );

    let quiet = c.clone().force(&other).unwrap();
    assert_eq!(
        owed(&quiet),
        vec![
            Obligation::Forced(filter.clone()),
            Obligation::Deferred {
                site: filter.clone(),
                fault: held,
            },
            Obligation::Deferred {
                site: filter,
                fault: DeferredFault::Eval("second".into()),
            },
        ]
    );
    assert_eq!(
        quiet.clone().force(&other).unwrap(),
        quiet,
        "forcing twice is a no-op"
    );
}

#[test]
fn sites_that_read_alike_are_distinct_subjects() {
    // `DOMAIN f` under two bindings of `f`: one finite, one `Nat`
    let (first, second) = (Site::new("DOMAIN f"), Site::new("DOMAIN f"));
    assert_ne!(first, second);
    assert_eq!(first.as_str(), second.as_str());
    assert_eq!(first.clone(), first);

    let small = Carried::pure(1).with_obligation(Obligation::Finite(first.clone()));
    let nat = Carried::pure(2).with_obligation(Obligation::Finite(second.clone()));
    let both = small.zip_with(nat, |a, b| (a, b));
    assert_eq!(
        owed(&both),
        vec![
            Obligation::Finite(first.clone()),
            Obligation::Finite(second.clone())
        ],
        "both subjects stay owed"
    );

    let proof = Evidence::finite(first, &set(&[1]), B).unwrap().unwrap();
    let left = both.discharge(&proof);
    assert_eq!(owed(&left), vec![Obligation::Finite(second.clone())]);
    assert!(
        Evidence::finite(second, &lazy(Lazy::Nat), B)
            .unwrap()
            .is_none()
    );
    assert!(left.finish().is_err(), "Nat's finiteness is never proven");

    // forcing one lazy set never raises an error another set whose text matches holds
    let (p, q) = (Site::new("{x \\in S : P}"), Site::new("{x \\in S : P}"));
    let held = Carried::pure(()).with_obligation(Obligation::Deferred {
        site: q.clone(),
        fault: DeferredFault::Eval("held by q".into()),
    });
    let forced = held.force(&p).unwrap();
    assert_eq!(forced.force(&q).unwrap_err(), Fault::eval("held by q"));
}
