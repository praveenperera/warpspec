//! Where a compiled model could have stopped without an answer
//!
//! A run's fault code carries the reason and stage of the trap that stopped it, not its place.
//! The model says for each code where its traps are ([`TrapPlaces`])

use std::{fmt, num::NonZeroU64};
use warpspec_abi::{FaultStage, SiteRef, TrapReason, classify_site, wire::claim::TrapStage};
use warpspec_lir::ir::{FaultSite, Misfit, SiteNumber, TrapPlace, TrapPlaces};

/// What a model says of the places a run of it can have stopped at
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct Places<'a> {
    pub(crate) traps: &'a [TrapPlaces],
    pub(crate) sites: &'a [FaultSite],
}

impl<'a> Places<'a> {
    /// The trap of `reason` a run stopped at in `stage`, any stage where the run gave none
    pub(crate) fn trap(self, reason: TrapReason, stage: Option<TrapStage>) -> LocatedTrap {
        LocatedTrap::of(self.traps, reason, stage)
    }

    /// The value a run that left `site` stopped on because it did not fit. A statement the
    /// model shares between places leaves no number, so any of the values may be the one
    pub(crate) fn misfit(self, site: NonZeroU64) -> Result<LocatedMisfit<'a>, UnknownSite> {
        match classify_site(site.get()) {
            at @ SiteRef::Table(number) => SiteNumber::of(at)
                .and_then(|n| self.sites.get(n.index())?.misfit.as_ref())
                .map(LocatedMisfit::Known)
                .ok_or(UnknownSite(number)),
            SiteRef::EvalError
            | SiteRef::Generated
            | SiteRef::Composed
            | SiteRef::Incomplete
            | SiteRef::Fork
            | SiteRef::Truncated
            | SiteRef::None => Ok(LocatedMisfit::Possible(
                self.sites
                    .iter()
                    .filter_map(|s| s.misfit.as_ref())
                    .collect(),
            )),
        }
    }
}

/// The number of a check no value of the model belongs to
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct UnknownSite(pub(crate) u64);

/// The value a run stopped on, or those it can have been
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum LocatedMisfit<'a> {
    Known(&'a Misfit),
    Possible(Vec<&'a Misfit>),
}

impl<'a> LocatedMisfit<'a> {
    pub(crate) fn known(&self) -> Option<&'a Misfit> {
        match self {
            Self::Known(misfit) => Some(misfit),
            Self::Possible(_) => None,
        }
    }
}

impl fmt::Display for LocatedMisfit<'_> {
    /// The value, as words to follow that one did not fit, empty where nothing is known
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Known(misfit) => write!(f, ": {misfit}"),
            Self::Possible(misfits) => {
                let labels: Vec<_> = misfits.iter().map(ToString::to_string).collect();
                f.write_str(&possibly(&labels))
            }
        }
    }
}

/// The possible places `labels`, as words to follow a reason
fn possibly(labels: &[String]) -> String {
    let Some((first, others)) = labels.split_first() else {
        return String::new();
    };
    let mut text = format!(", possibly {first}");
    let (listed, rest) = others.split_at(others.len().min(LISTED - 1));
    for label in listed {
        text.push_str(" or ");
        text.push_str(label);
    }
    if !rest.is_empty() {
        text.push_str(&format!(" or {} other checks", rest.len()));
    }
    text
}

/// How many possible places a message lists before it counts the rest
const LISTED: usize = 3;

/// A trap that stopped a run, with what the model says of where
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LocatedTrap {
    pub(crate) reason: TrapReason,
    place: TrapPlace,
}

impl LocatedTrap {
    /// The trap of `reason` a run of the model with these `places` stopped at in `stage`, any
    /// stage where the run gave none
    pub(crate) fn of(places: &[TrapPlaces], reason: TrapReason, stage: Option<TrapStage>) -> Self {
        let mut fitting = (places.iter())
            .filter(|p| p.fault().trap_reason() == Some(reason))
            .filter(|p| stage.is_none_or(|stage| p.fault().stage() == compiled_stage(stage)))
            .map(TrapPlaces::place);
        let place = match (fitting.next(), fitting.next()) {
            (None, _) => TrapPlace::Possible(Vec::new()),
            (Some(only), None) => only.clone(),
            (Some(first), Some(second)) => {
                let mut labels: Vec<String> = Vec::new();
                for place in [first, second].into_iter().chain(fitting) {
                    let more = match place {
                        TrapPlace::Known(label) => std::slice::from_ref(label),
                        TrapPlace::Possible(labels) => labels,
                    };
                    for label in more {
                        if !labels.contains(label) {
                            labels.push(label.clone());
                        }
                    }
                }
                TrapPlace::Possible(labels)
            }
        };
        Self { reason, place }
    }

    /// Where the run stopped, as words to follow the trap's reason, empty where nothing is known
    pub(crate) fn place(&self) -> impl fmt::Display {
        match &self.place {
            TrapPlace::Known(label) => format!(": {label}"),
            TrapPlace::Possible(labels) => possibly(labels),
        }
    }
}

impl fmt::Display for LocatedTrap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}{}", self.reason, self.place())
    }
}

/// The stage a check's fault code names. An invariant's and a PROPERTY's checks are compiled as
/// those of Next are, and the run alone knows which it evaluated
fn compiled_stage(stage: TrapStage) -> FaultStage {
    match stage {
        TrapStage::Next | TrapStage::Property | TrapStage::Invariant => FaultStage::Next,
        TrapStage::Constraint => FaultStage::Constraint,
        TrapStage::ActionConstraint => FaultStage::ActionConstraint,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_abi::{FaultCause, FaultKind};
    use warpspec_lir::ir::FaultSite;
    use warpspec_lir::ir::MisfitKind;

    fn trap(reason: TrapReason, stage: FaultStage) -> FaultKind {
        FaultKind::new(FaultCause::Trap(reason), stage)
    }

    #[test]
    fn a_trap_names_its_place_only_where_the_model_knows_it() {
        use TrapReason::{Capacity, SetCharge, SetOrder, Unsupported};
        let sites: Vec<FaultSite> = [
            (SetCharge, FaultStage::Next, "a union"),
            (SetCharge, FaultStage::Next, "a union"),
            (SetCharge, FaultStage::Constraint, "a filter"),
            (Capacity, FaultStage::Next, "a sequence"),
            (Unsupported, FaultStage::Next, "a"),
            (Unsupported, FaultStage::Next, "b"),
            (Unsupported, FaultStage::Next, "c"),
            (Unsupported, FaultStage::Next, "d"),
            (Unsupported, FaultStage::Next, "e"),
        ]
        .into_iter()
        .zip(0..)
        .map(|((reason, stage, label), id)| FaultSite {
            id,
            fault: trap(reason, stage),
            label: label.into(),
            expr: None,
            misfit: None,
        })
        .collect();
        let unsited = [
            trap(Capacity, FaultStage::Next),
            trap(SetOrder, FaultStage::Next),
        ];
        let places = TrapPlaces::of(&sites, &unsited);
        let place = |reason, stage| LocatedTrap::of(&places, reason, stage).place().to_string();
        assert_eq!(place(SetCharge, Some(TrapStage::Invariant)), ": a union");
        assert_eq!(place(SetCharge, Some(TrapStage::Constraint)), ": a filter");
        assert_eq!(place(SetCharge, None), ", possibly a union or a filter");
        assert_eq!(place(SetCharge, Some(TrapStage::ActionConstraint)), "");
        assert_eq!(
            place(Unsupported, Some(TrapStage::Next)),
            ", possibly a or b or c or 2 other checks"
        );
        assert_eq!(
            place(Capacity, Some(TrapStage::Next)),
            ", possibly a sequence"
        );
        assert_eq!(place(SetOrder, Some(TrapStage::Next)), "");
    }

    #[test]
    fn a_misfit_is_named_by_its_number_or_listed_as_possible() {
        let site = |id, misfit: Option<Misfit>| FaultSite {
            id,
            fault: FaultKind::new(
                match misfit {
                    Some(_) => FaultCause::EncodingLimit,
                    None => FaultCause::EvalError,
                },
                FaultStage::Next,
            ),
            label: String::new(),
            expr: None,
            misfit,
        };
        let misfit = |kind, at: &str, detail: &str| Misfit {
            kind,
            at: at.into(),
            detail: detail.into(),
            stored: Some(0),
        };
        let q = misfit(MisfitKind::SeqLen, "q", "at most 92 elements");
        let n = misfit(MisfitKind::Int, "n", "0 to 1023");
        let sites = [site(0, None), site(1, Some(q)), site(2, Some(n.clone()))];
        let named = |sites: &[FaultSite], number: u64| {
            let places = Places { traps: &[], sites };
            let found = places.misfit(NonZeroU64::new(number).unwrap())?;
            Ok((found.known().cloned(), found.to_string()))
        };
        assert_eq!(
            named(&sites, 3),
            Ok((Some(n), ": an integer in n (0 to 1023)".into()))
        );
        let none = warpspec_abi::NO_SITE;
        assert_eq!(
            named(&sites, none),
            Ok((
                None,
                ", possibly a sequence in q (at most 92 elements) or an integer in n (0 to 1023)"
                    .into()
            ))
        );
        assert_eq!(
            named(&sites[..2], none),
            Ok((
                None,
                ", possibly a sequence in q (at most 92 elements)".into()
            ))
        );
        assert_eq!(named(&sites[..1], none), Ok((None, String::new())));
        for number in [1, 4] {
            assert_eq!(named(&sites, number), Err(UnknownSite(number)));
        }
    }
}
