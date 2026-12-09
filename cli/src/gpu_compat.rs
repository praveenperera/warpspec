//! Transitional compatibility adapter for the unowned GPU CLI glue
//! (`cli/src/{metal,cuda,cuda_live,gpu_sim}.rs`), which still passes formatted `Error: checker
//! error: ...` stderr strings into `outcome::parse_runner`, `outcome::level_failures`,
//! `outcome::level_overflowed`, and `outcome::liveness_atom_error`.
//!
//! All CPU runner (`host/` -> `cli/src/runner.rs` -> `cli/src/check.rs`) and generator
//! (`gen/` -> `cli/src/generator.rs`) paths use typed JSON records (`runner_stop` / `GenMeta`)
//! exclusively and never call this module. Once `warpspec-gpu` integrates with
//! `warpspec-abi`'s typed `StopReason`, this module can be deleted.

use serde_json::Value;

use crate::outcome::{
    EvalError, EyreReport, FRONTIER_HINT, OverflowSite, PrunedCause, Stop, StopKind,
    TABLE_FULL_HINT, Verdict, next_failure,
};

#[derive(Debug, PartialEq)]
enum LegacyCheckerError {
    Violated(String),
    EvalError(String),
    InitEvalError(String),
    PrunedEvalError(String),
    LivenessAtom(String),
    InitAtomError(String),
    Overflow(OverflowSite),
    InitView,
    Deadlock,
    Capacity(String),
    Other(String),
}

pub(crate) fn liveness_atom_error(e: &warpspec_lir::meta::AtomError) -> String {
    let on = match e.phase {
        warpspec_lir::meta::AtomPhase::Init(_) => warpspec_host::generated::INIT_SUFFIX,
        warpspec_lir::meta::AtomPhase::Initial | warpspec_lir::meta::AtomPhase::Search => "",
    };
    format!(
        "checker error: error evaluating liveness atom {}{on}",
        e.atom
    )
}

fn parse_errors(errs: &str) -> Vec<LegacyCheckerError> {
    let mut parsed = Vec::new();
    for part in errs.split(", ") {
        let part = part.trim();
        let e = if let Some(n) = part.strip_prefix("invariant violated: ") {
            LegacyCheckerError::Violated(n.to_string())
        } else if let Some(n) = part.strip_prefix("error evaluating invariant ") {
            if let Some(n) = n.strip_suffix(warpspec_host::generated::INIT_SUFFIX) {
                LegacyCheckerError::InitEvalError(n.to_string())
            } else if let Some(n) = n.strip_suffix(warpspec_host::generated::PRUNED_SUFFIX) {
                LegacyCheckerError::PrunedEvalError(n.to_string())
            } else {
                LegacyCheckerError::EvalError(n.to_string())
            }
        } else if let Some(n) = part.strip_prefix("error evaluating liveness atom ") {
            match n.strip_suffix(warpspec_host::generated::INIT_SUFFIX) {
                Some(n) => LegacyCheckerError::InitAtomError(n.to_string()),
                None => LegacyCheckerError::LivenessAtom(n.to_string()),
            }
        } else if let Some(n) = part.strip_prefix(warpspec_host::generated::ATOM_OVERFLOW_PREFIX) {
            LegacyCheckerError::Overflow(OverflowSite::LivenessAtom(n.to_string()))
        } else if let Some(n) = part.strip_prefix("encoding overflow in invariant ") {
            LegacyCheckerError::Overflow(OverflowSite::Invariant(n.to_string()))
        } else if part == warpspec_host::generated::INIT_VIEW_ERROR {
            LegacyCheckerError::InitView
        } else if part == "encoding overflow" {
            LegacyCheckerError::Overflow(OverflowSite::Next {
                action: None,
                site: None,
            })
        } else if part == "deadlock" {
            LegacyCheckerError::Deadlock
        } else if matches!(part, "table full" | "frontier full" | "compact set full") {
            LegacyCheckerError::Capacity(part.to_string())
        } else {
            LegacyCheckerError::Other(part.to_string())
        };
        parsed.push(e);
    }
    parsed
}

fn checker_errors(errs: &str) -> Verdict {
    if errs.starts_with(warpspec_host::generated::INIT_EVAL_ERROR) {
        return Verdict::Error(EvalError::Init(errs.trim().to_string()));
    }
    if errs.starts_with("compact set full") {
        return Stop::new(StopKind::Capacity, errs.trim())
            .with_hint("raise --compact")
            .into();
    }

    let parsed = parse_errors(errs);
    let find = |f: fn(&LegacyCheckerError) -> bool| parsed.iter().find(|e| f(e));
    if find(|e| matches!(e, LegacyCheckerError::Deadlock)).is_some() {
        return Verdict::Deadlock;
    }
    if let Some(LegacyCheckerError::Violated(n)) =
        find(|e| matches!(e, LegacyCheckerError::Violated(_)))
    {
        return Verdict::Violated {
            property: n.clone(),
        };
    }
    if let Some(LegacyCheckerError::EvalError(n)) =
        find(|e| matches!(e, LegacyCheckerError::EvalError(_)))
    {
        return Verdict::Error(EvalError::Invariant(n.clone()));
    }
    if let Some(LegacyCheckerError::InitEvalError(n)) =
        find(|e| matches!(e, LegacyCheckerError::InitEvalError(_)))
    {
        return Verdict::Error(EvalError::InitInvariant(n.clone()));
    }
    if let Some(LegacyCheckerError::PrunedEvalError(n)) =
        find(|e| matches!(e, LegacyCheckerError::PrunedEvalError(_)))
    {
        return Verdict::Error(EvalError::PrunedInvariant {
            name: n.clone(),
            cause: PrunedCause::Eval,
        });
    }
    if let Some(LegacyCheckerError::InitAtomError(n)) =
        find(|e| matches!(e, LegacyCheckerError::InitAtomError(_)))
    {
        return Verdict::Error(EvalError::InitAtom(n.clone()));
    }
    if let Some(LegacyCheckerError::LivenessAtom(n)) =
        find(|e| matches!(e, LegacyCheckerError::LivenessAtom(_)))
    {
        return Verdict::Error(EvalError::LivenessAtom {
            atom: n.clone(),
            raised: None,
        });
    }
    if find(|e| matches!(e, LegacyCheckerError::InitView)).is_some() {
        return Verdict::Error(EvalError::InitView);
    }
    let overflow = find(|e| matches!(e, LegacyCheckerError::Overflow(OverflowSite::Invariant(_))))
        .or_else(|| find(|e| matches!(e, LegacyCheckerError::Overflow(_))));
    if let Some(LegacyCheckerError::Overflow(site)) = overflow {
        return Verdict::EncodingLimit(site.clone());
    }
    if let Some(LegacyCheckerError::Capacity(what)) =
        find(|e| matches!(e, LegacyCheckerError::Capacity(_)))
    {
        let hint = if what == "frontier full" {
            FRONTIER_HINT
        } else {
            TABLE_FULL_HINT
        };
        return Stop::new(StopKind::Capacity, what.clone())
            .with_hint(hint)
            .into();
    }
    Stop::new(StopKind::Runner, format!("checker error: {errs}")).into()
}

pub(crate) fn classify_untyped_gpu_stop(msg: String, raw: Option<&Value>) -> Verdict {
    match msg.split_once("checker error: ") {
        Some((_, errs)) => match checker_errors(errs) {
            Verdict::EncodingLimit(OverflowSite::Next {
                action: None,
                site: None,
            }) => next_failure(raw),
            v => v,
        },
        None if msg.starts_with("frontier overflow")
            || msg.starts_with("candidate overflow")
            || msg.starts_with("frontier smaller than Init")
            || msg.starts_with("frontier or candidate buffer smaller than Init") =>
        {
            Stop::new(StopKind::Capacity, msg)
                .with_hint(FRONTIER_HINT)
                .into()
        }
        None if msg.contains("-state replay limit") => {
            Stop::new(StopKind::RecountLimit, msg).into()
        }
        None if msg.contains("--checkpoint and --recover need --skip-liveness") => {
            Stop::new(StopKind::Usage, msg)
                .with_hint("rerun with --skip-liveness to checkpoint the safety check")
                .into()
        }
        None if msg.starts_with("--replay ") => Stop::new(StopKind::Usage, msg).into(),
        None if msg.contains("--skip-liveness") => Stop::new(StopKind::Runner, msg)
            .with_hint("rerun with --skip-liveness to check safety only")
            .into(),
        None => Stop::new(StopKind::Runner, msg).into(),
    }
}

pub(crate) fn level_failures(stderr: &str) -> Vec<Verdict> {
    let msg = EyreReport::parse(stderr).message();
    let Some((_, errs)) = msg.split_once("checker error: ") else {
        return Vec::new();
    };
    parse_errors(errs)
        .into_iter()
        .filter_map(|e| match e {
            LegacyCheckerError::Violated(property) => Some(Verdict::Violated { property }),
            LegacyCheckerError::EvalError(n) => Some(Verdict::Error(EvalError::Invariant(n))),
            LegacyCheckerError::InitEvalError(n) => {
                Some(Verdict::Error(EvalError::InitInvariant(n)))
            }
            LegacyCheckerError::PrunedEvalError(n) => {
                Some(Verdict::Error(EvalError::PrunedInvariant {
                    name: n,
                    cause: PrunedCause::Eval,
                }))
            }
            LegacyCheckerError::LivenessAtom(n) => Some(Verdict::Error(EvalError::LivenessAtom {
                atom: n,
                raised: None,
            })),
            LegacyCheckerError::InitAtomError(n) => Some(Verdict::Error(EvalError::InitAtom(n))),
            LegacyCheckerError::Overflow(n) => Some(Verdict::EncodingLimit(n)),
            LegacyCheckerError::InitView => Some(Verdict::Error(EvalError::InitView)),
            LegacyCheckerError::Deadlock => Some(Verdict::Deadlock),
            LegacyCheckerError::Capacity(_) | LegacyCheckerError::Other(_) => None,
        })
        .collect()
}

pub(crate) fn level_overflowed(stderr: &str) -> bool {
    level_failures(stderr)
        .iter()
        .any(|v| matches!(v, Verdict::EncodingLimit(OverflowSite::Next { .. })))
}
