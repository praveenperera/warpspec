//! Value-carried obligations: `Carried` and `ObligationSet` keep every obligation across
//! `map`, `bind` and rebinding, and shed one only by forcing a lazy value or by
//! finishing with nothing owed.

use std::cell::RefCell;
use std::collections::HashMap;

use warpspec_tlc_value::{Carried, Obligation, ObligationSet, Site};
use warpspec_value::{Fault, FaultClass, TlcError};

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

/// Distinct obligations covering every live kind.
fn every_obligation() -> Vec<Obligation> {
    vec![
        Obligation::Forced(site("forced_a")),
        Obligation::Forced(site("forced_b")),
        Obligation::Deferred {
            site: site("deferred_a"),
            fault: TlcError::Module("division by zero".into()),
        },
        Obligation::Deferred {
            site: site("deferred_b"),
            fault: TlcError::Eval("out of domain".into()),
        },
    ]
}

fn owed<T>(c: &Carried<T>) -> Vec<Obligation> {
    c.obligations().iter().cloned().collect()
}

#[test]
fn combinators_never_drop_obligations() {
    let all = every_obligation();
    let (left, right) = all.split_at(2);
    let a = Carried::new(1_i64, left.iter().cloned().collect());
    let b = Carried::new(2_i64, right.iter().cloned().collect());

    let mapped = a.clone().map(|x| x * 10);
    assert_eq!(*mapped.value(), 10);
    assert_eq!(owed(&mapped), left);

    let sum = a.clone().bind(|x| b.clone().map(|y| x + y));
    assert_eq!(*sum.value(), 3);
    assert_eq!(owed(&sum), all, "left's obligations first, then right's");

    // rebinding: the continuation's obligations add to, never replace, the source's
    let bound = a.clone().bind(|x| b.clone().map(|y| (x, y)));
    assert_eq!(*bound.value(), (1, 2));
    assert_eq!(owed(&bound), all);
    let rebound = a.clone().bind(Carried::pure);
    assert_eq!(owed(&rebound), left);

    let view = sum.as_ref().map(|x| x + 1);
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
        .with_obligation(all[0].clone())
        .with_obligation(all[1].clone());
    assert_eq!(owed(&added), all[..2]);

    let (v, rest) = sum.into_parts();
    assert_eq!(v, 3);
    assert_eq!(rest.iter().cloned().collect::<Vec<_>>(), all);
}

#[test]
fn union_keeps_order_and_deduplicates() {
    let all = every_obligation();
    let a: ObligationSet = all[..3].iter().cloned().collect();
    let b: ObligationSet = all[1..].iter().cloned().collect();
    let u = a.clone().union(b);
    assert_eq!(u.iter().cloned().collect::<Vec<_>>(), all);
    assert_eq!((&u).into_iter().cloned().collect::<Vec<_>>(), all);
    assert_eq!(u.len(), all.len());
    assert!(u.contains(&all[0]));
    assert!(!ObligationSet::new().contains(&all[0]));
    assert_eq!(a.clone().union(a.clone()), a);
    assert!(ObligationSet::new().is_empty());
    assert_eq!(
        ObligationSet::one(all[0].clone())
            .with(all[0].clone())
            .len(),
        1
    );
    assert_eq!(all[0].site(), &site("forced_a"));
    assert_eq!(all[2].site(), &site("deferred_a"));
}

#[test]
fn finish_gives_the_value_only_when_nothing_is_owed() {
    assert_eq!(Carried::pure(7).finish(), Ok(7));

    let forced = Obligation::Forced(site("DOMAIN f"));
    let unmet = Carried::pure(7)
        .with_obligation(forced.clone())
        .finish()
        .unwrap_err();
    assert_eq!(unmet.obligations(), &ObligationSet::one(forced));
    assert_eq!(
        unmet.into_fault(),
        Fault::unsupported("unmet obligations: DOMAIN f must be listed")
    );

    // an unforced error is one TLC might raise: a refusal, never TLC's error itself
    let unforced = Carried::pure(7)
        .with_obligation(Obligation::Forced(site("S")))
        .with_obligation(Obligation::Deferred {
            site: site("{x \\in S : x \\div 0 = 1}"),
            fault: TlcError::Module("division by zero".into()),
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
fn forcing_raises_the_held_error_or_sheds_only_its_own_obligation() {
    let filter = site("{x \\in S : P}");
    let other = site("T");
    let held = TlcError::Assert("P failed".into());
    let c = Carried::pure(())
        .with_obligation(Obligation::Forced(other.clone()))
        .with_obligation(Obligation::Forced(filter.clone()))
        .with_obligation(Obligation::Deferred {
            site: filter.clone(),
            fault: held.clone(),
        })
        .with_obligation(Obligation::Deferred {
            site: filter.clone(),
            fault: TlcError::Eval("second".into()),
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
                fault: TlcError::Eval("second".into()),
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
    // `DOMAIN f` under two bindings of `f`
    let (first, second) = (Site::new("DOMAIN f"), Site::new("DOMAIN f"));
    assert_ne!(first, second);
    assert_eq!(first.as_str(), second.as_str());
    assert_eq!(first.to_string(), "DOMAIN f");
    assert_eq!(first.clone(), first);

    let a = Carried::pure(1).with_obligation(Obligation::Forced(first.clone()));
    let b = Carried::pure(2).with_obligation(Obligation::Forced(second.clone()));
    let both = a.bind(|x| b.map(|y| (x, y)));
    assert_eq!(
        owed(&both),
        vec![
            Obligation::Forced(first.clone()),
            Obligation::Forced(second.clone())
        ],
        "both subjects stay owed"
    );

    let left = both.force(&first).unwrap();
    assert_eq!(owed(&left), vec![Obligation::Forced(second.clone())]);
    assert!(left.clone().finish().is_err());
    assert_eq!(left.force(&second).unwrap().finish(), Ok((1, 2)));

    // forcing one lazy set never raises an error another set whose text matches holds
    let (p, q) = (Site::new("{x \\in S : P}"), Site::new("{x \\in S : P}"));
    let held = Carried::pure(()).with_obligation(Obligation::Deferred {
        site: q.clone(),
        fault: TlcError::Eval("held by q".into()),
    });
    let forced = held.force(&p).unwrap();
    assert_eq!(forced.force(&q).unwrap_err(), Fault::eval("held by q"));
}
