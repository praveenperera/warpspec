//! Adaptive re-layout: a check whose successor, invariant or liveness atom leaves the state
//! encoding runs again with a wider one
//!
//! The generator sizes what no invariant, TypeOK or CONSTRAINT bounds from two flags:
//! `--int-bits`, the room an integer gets past the values it is known to take, and
//! `--seq-words`, the words a sequence with no length bound may fill. A third,
//! `--seq-cap-room`, gives a sequence a CONSTRAINT caps room for one element past its cap,
//! so a successor the CONSTRAINT prunes keeps the element TLC still reads. A successor past
//! that room stops the run as an encoding overflow, and the model's failed check names its
//! site from the table the generator prints (`site:` lines). Where the site is one of those
//! kinds, the check runs again from scratch with that flag doubled (or set), up to TLC's
//! 32-bit integers or `MAX_SEQ_WORDS`, so no state of the narrower layout is mixed into the
//! wider one's search. A wider layout encodes every state the narrower one did, so the rerun
//! explores the same states up to the overflow and goes on past it. An invariant or a liveness
//! atom such as `ENABLED A` that overflows leaves no site, as it builds values no state holds,
//! so either flag may be the one

use serde_json::{Value, json};

use crate::generator::{GenFlags, Ints};
use crate::outcome::{
    CheckStage, EvalError, Failure, KeepCallStack, OverflowSite, Raised, Verdict,
};

/// The `--int-bits` the generator uses when it is not given
pub const DEFAULT_INT_BITS: u32 = 5;
/// The widest `--int-bits`: TLC's integers are 32-bit, so a value past that is TLC's
/// overflow too
pub const MAX_INT_BITS: u32 = 32;
/// The most words `--seq-words` gives a sequence with no length bound
pub const MAX_SEQ_WORDS: u32 = 16;
/// The `--seq-words` a first widening asks for: the generator's own choice is one word, or two
/// when one holds fewer than 8 elements, so 4 is always wider
const FIRST_SEQ_WORDS: u32 = 4;
/// The most members `--set-cap` gives a sparse set with no Cardinality bound
pub const MAX_SET_CAP: u32 = 64;
/// The `--set-cap` a first widening asks for (the generator's default is 16)
const FIRST_SET_CAP: u32 = 32;
/// The most times one check runs again: each widening doubles or sets at least one flag, so
/// this takes every flag from its narrowest, `--int-bits 1`, `--seq-words 1`, `--set-cap 1`
/// and no `--seq-cap-room`, to its limit one flag at a time
pub const MAX_WIDENINGS: usize =
    (MAX_INT_BITS.ilog2() + MAX_SEQ_WORDS.ilog2() + MAX_SET_CAP.ilog2() + 1) as usize;

/// The generator's overflow site table, from its `--meta-out` record
pub use warpspec_trace::gen_meta::{Site, SiteKind};

/// Why a successor's evaluation stopped the run, as far as the run names it
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cause {
    /// An error TLC raises too, such as a division by zero
    EvalError,
    /// An action whose primeless `\E` and `\/` fork one successor into more copies than a
    /// run counts, which no layout changes
    Fork,
    /// A check the generator's site table describes
    Site(Site),
    /// The run named no site, or one the table does not hold, so either flag may be the one
    Unknown,
    /// A successor overflowed in the level where an invariant failed: in a wider layout that
    /// successor may fail an invariant TLC checks first, so either flag may be the one
    SameLevel,
}

impl Cause {
    /// The cause the verdict names against the model's site table, or None for a verdict that
    /// is no overflow; `level_overflow` says a successor overflowed in the level of a failed
    /// invariant
    pub fn of(verdict: &Verdict, sites: &[Site], level_overflow: bool) -> Option<Self> {
        match verdict {
            Verdict::Violated { .. }
            | Verdict::Error(EvalError::Invariant { .. } | EvalError::PrunedInvariant { .. })
                if level_overflow =>
            {
                Some(Cause::SameLevel)
            }
            Verdict::EncodingLimit(OverflowSite::Next { site, .. }) => Some(match site {
                Some(0 | warpspec_host::generated::GENERATED_SITE) => Cause::EvalError,
                Some(warpspec_host::generated::FORK_SITE) => Cause::Fork,
                Some(warpspec_host::generated::TRUNCATED_SITE) => Cause::Site(Site {
                    id: warpspec_host::generated::TRUNCATED_SITE,
                    kind: SiteKind::Cut,
                    at: "Append".into(),
                    detail: "the capacity its CONSTRAINT's cap gives it".into(),
                }),
                Some(id) => sites
                    .iter()
                    .find(|s| s.id == *id)
                    .map_or(Cause::Unknown, |s| Cause::Site(s.clone())),
                None => Cause::Unknown,
            }),
            // TLC raises no error there, and the check leaves no site, as an invariant or an
            // atom such as `ENABLED A` builds values in no state
            Verdict::EncodingLimit(OverflowSite::Invariant(name)) => Some(
                sites
                    .iter()
                    .find(|s| s.kind == SiteKind::InvariantEffect && s.at == *name)
                    .map_or(Cause::Unknown, |s| Cause::Site(s.clone())),
            ),
            Verdict::EncodingLimit(OverflowSite::LivenessAtom(_)) => Some(Cause::Unknown),
            // a --continue search skipped a successor past the encoding, so it missed the
            // states past it; the summary names no site for it
            Verdict::Violations { found, .. }
                if found
                    .all()
                    .iter()
                    .any(|f| f.failure == Failure::EncodingOverflow(None)) =>
            {
                Some(Cause::Unknown)
            }
            _ => None,
        }
    }

    pub fn to_json(&self) -> Value {
        match self {
            Cause::EvalError => json!({ "kind": "evaluation_error" }),
            Cause::Fork => json!({ "kind": "fork" }),
            Cause::Site(s) if s.kind == SiteKind::InvariantEffect => {
                json!({ "kind": s.kind, "at": s.detail, "detail": self.describe() })
            }
            Cause::Site(s) => {
                json!({ "kind": s.kind, "at": s.at, "detail": s.detail })
            }
            Cause::Unknown => json!({ "kind": "unknown" }),
            Cause::SameLevel => json!({ "kind": "same_level" }),
        }
    }

    /// The cause in words, for a note or an error message
    pub fn describe(&self) -> String {
        match self {
            Cause::EvalError => "evaluating the action raised an error TLC raises too".into(),
            Cause::Fork => {
                "an action forked one successor into more copies than the check counts".into()
            }
            Cause::Site(s) => match s.kind {
                SiteKind::Int => format!(
                    "an integer in {} went past its encoding ({})",
                    s.at, s.detail
                ),
                SiteKind::SeqLen => {
                    format!(
                        "a sequence in {} went past its encoding ({})",
                        s.at, s.detail
                    )
                }
                SiteKind::SetCap => {
                    format!(
                        "a sparse set in {} went past its encoding ({})",
                        s.at, s.detail
                    )
                }
                SiteKind::Value => {
                    format!(
                        "a value in {} fell outside its encoding ({})",
                        s.at, s.detail
                    )
                }
                SiteKind::RuntimeEffect => s.detail.clone(),
                SiteKind::InvariantEffect => format!("invariant {} reached an unsupported effect", s.detail),
                SiteKind::Limit => format!(
                    "a sequence in {} went past the widest one warpspec packs ({})",
                    s.at, s.detail
                ),
                SiteKind::Cut => format!(
                    "a sequence in {} was cut short in a successor the CONSTRAINT prunes ({})",
                    s.at, s.detail
                ),
                SiteKind::Fingerprint => format!(
                    "a state holds a value in {} TLC cannot fingerprint ({})",
                    s.at, s.detail
                ),
            },
            Cause::Unknown => "the run did not name the value that left the encoding".into(),
            Cause::SameLevel => "a successor in the level where an invariant failed left the encoding or raised an error, which TLC may meet before that invariant".into(),
        }
    }
}

/// `verdict` as TLC reports a successor it cannot fingerprint, which the model stops on at a
/// site of `cause`'s, placed as the encoding's checks are since TLC fingerprints only the
/// successors its constraints keep: TLC's error computing that successor. None for any
/// other verdict or cause
pub fn fingerprint_error(verdict: &Verdict, cause: Option<&Cause>) -> Option<Verdict> {
    match (verdict, cause) {
        (Verdict::EncodingLimit(OverflowSite::Next { action, .. }), Some(Cause::Site(s)))
            if s.kind == SiteKind::Fingerprint =>
        {
            Some(Verdict::Error(EvalError::Next {
                action: action.clone(),
                raised: Raised::Error,
                stage: CheckStage::Next,
                keep_call_stack: KeepCallStack::Kept,
            }))
        }
        _ => None,
    }
}

/// The generator flags a widening moves, as the generator reads them
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Room {
    pub int_bits: u32,
    /// None: the generator's own choice of one or two words
    pub seq_words: Option<u32>,
    /// A sequence a CONSTRAINT caps holds one element past its cap (`--seq-cap-room`)
    pub seq_cap_room: bool,
    /// Member capacity for an unbounded sparse set (`--set-cap`), None for default 16
    pub set_cap: Option<u32>,
}

impl Room {
    pub fn of(flags: &GenFlags) -> Self {
        Room {
            // TLC's integers are already as wide as a widening goes
            int_bits: match flags.ints {
                Ints::Default => DEFAULT_INT_BITS,
                Ints::Bits(n) => n,
                Ints::Tlc => MAX_INT_BITS,
            },
            seq_words: flags.seq_words,
            seq_cap_room: flags.seq_cap_room,
            set_cap: flags.set_cap,
        }
    }

    pub fn to_json(self) -> Value {
        let mut obj = json!({
            "int_bits": self.int_bits,
            "seq_words": self.seq_words,
            "seq_cap_room": self.seq_cap_room,
        });
        if let Some(cap) = self.set_cap {
            obj["set_cap"] = json!(cap);
        }
        obj
    }

    fn wider_ints(self) -> Option<Self> {
        (self.int_bits < MAX_INT_BITS).then(|| Room {
            int_bits: (self.int_bits * 2).min(MAX_INT_BITS),
            ..self
        })
    }

    fn wider_seqs(self) -> Option<Self> {
        let next = match self.seq_words {
            None => FIRST_SEQ_WORDS,
            Some(n) if n < MAX_SEQ_WORDS => (n * 2).min(MAX_SEQ_WORDS),
            Some(_) => return None,
        };
        Some(Room {
            seq_words: Some(next),
            ..self
        })
    }

    fn wider_sets(self) -> Option<Self> {
        let next = match self.set_cap {
            None => FIRST_SET_CAP,
            Some(n) if n < MAX_SET_CAP => (n * 2).min(MAX_SET_CAP),
            Some(_) => return None,
        };
        Some(Room {
            set_cap: Some(next),
            ..self
        })
    }

    fn wider_cap_room(self) -> Option<Self> {
        (!self.seq_cap_room).then_some(Room {
            seq_cap_room: true,
            ..self
        })
    }

    /// The rooms the next run may get for an overflow at `cause`, the first tried first and
    /// the rest in turn while a wider layout fails to generate, or why no wider layout holds
    /// it. A cause any flag may be widens them all, then each alone, since a flag widened for
    /// no need may make another value too wide to pack. Wider integers widen the elements of
    /// a sequence with no length bound, so the words `--seq-words` gives it hold fewer, and
    /// where they no longer hold an initial state's, more words follow
    pub fn choices(self, cause: &Cause) -> Result<Vec<Self>, String> {
        let first = self.widen(cause)?;
        let mut all = vec![first];
        if matches!(cause, Cause::Site(s) if s.kind == SiteKind::Int) {
            let mut r = first;
            while let Some(more) = r.wider_seqs() {
                all.push(more);
                r = more;
            }
        }
        if matches!(cause, Cause::Unknown | Cause::SameLevel) {
            let each = [self.wider_seqs(), self.wider_ints(), self.wider_cap_room()];
            for one in each.into_iter().flatten() {
                if !all.contains(&one) {
                    all.push(one);
                }
            }
        }
        Ok(all)
    }

    /// The room the next run gets for an overflow at `cause`, or why no wider layout holds it
    pub fn widen(self, cause: &Cause) -> Result<Self, String> {
        match cause {
            Cause::EvalError => Err("it is an error TLC raises too, which no layout avoids".into()),
            Cause::Fork => Err("the copies are counted, not packed, so no layout counts more".into()),
            Cause::Site(s) => match s.kind {
                SiteKind::Int => self.wider_ints().ok_or_else(|| {
                    format!(
                        "--int-bits is already {MAX_INT_BITS}, the width of TLC's integers, which overflow there too"
                    )
                }),
                SiteKind::SeqLen => self.wider_seqs().ok_or_else(|| {
                    format!(
                        "--seq-words is already {MAX_SEQ_WORDS}, the most a sequence with no length bound is given; bound it with `Len(s) <= k` in an invariant or CONSTRAINT"
                    )
                }),
                SiteKind::SetCap => self.wider_sets().ok_or_else(|| {
                    format!(
                        "--set-cap is already {MAX_SET_CAP}, the most a sparse set with no Cardinality bound is given; bound it with `Cardinality(s) <= k` in an invariant or CONSTRAINT"
                    )
                }),
                SiteKind::Value => {
                    Err("the value is of a kind the encoding does not hold, which no wider layout changes".into())
                }
                SiteKind::RuntimeEffect | SiteKind::InvariantEffect => {
                    Err("a wider layout cannot perform a runtime effect".into())
                }
                SiteKind::Fingerprint => {
                    Err("TLC cannot fingerprint the state either, which no layout changes".into())
                }
                SiteKind::Limit => Err(format!(
                    "no flag packs a sequence wider than {MAX_SEQ_WORDS} words; bound its length with `Len(s) <= k` in an invariant or CONSTRAINT"
                )),
                SiteKind::Cut => self.wider_cap_room().ok_or_else(|| {
                    "--seq-cap-room already gives the sequence room for one element past its CONSTRAINT's cap, and the successor holds more; guard the action that grows it with `Len(s) < k`".to_string()
                }),
            },
            Cause::Unknown | Cause::SameLevel => self.wider_both(),
        }
    }

    // any flag may be the one, so each moves while it can
    fn wider_both(self) -> Result<Self, String> {
        let ints = self.wider_ints().unwrap_or(self);
        let seqs = ints.wider_seqs().unwrap_or(ints);
        let both = seqs.wider_cap_room().unwrap_or(seqs);
        if both == self {
            Err(format!(
                "--int-bits is {MAX_INT_BITS}, --seq-words {MAX_SEQ_WORDS} and --seq-cap-room set already"
            ))
        } else {
            Ok(both)
        }
    }

    /// `flags` with this room; an `--int-bits` left at its default stays unset, since giving
    /// it explicitly also gives integers typed only by Init room below Init's values
    pub fn apply(self, flags: &GenFlags) -> GenFlags {
        let ints = if self.int_bits == Room::of(flags).int_bits {
            flags.ints
        } else {
            Ints::Bits(self.int_bits)
        };
        GenFlags {
            ints,
            seq_words: self.seq_words,
            seq_cap_room: self.seq_cap_room,
            set_cap: self.set_cap,
            ..flags.clone()
        }
    }
}

/// What the check was evaluating when it met the overflow a widening answers
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Met {
    /// A successor, built by the named action when the trace names it
    Successor(Option<String>),
    /// The named invariant
    Invariant(String),
    /// The named atom of a temporal PROPERTY or fairness condition
    LivenessAtom(String),
}

impl Met {
    /// Where the verdict met its overflow; a successor for a verdict that names none, as a
    /// violation whose level overflowed or a `--continue` search's skipped successor
    pub fn of(verdict: &Verdict) -> Self {
        match verdict {
            Verdict::EncodingLimit(site) => match site {
                OverflowSite::Next { action, .. } => Met::Successor(action.clone()),
                OverflowSite::Invariant(n) => Met::Invariant(n.clone()),
                OverflowSite::LivenessAtom(a) => Met::LivenessAtom(a.clone()),
            },
            _ => Met::Successor(None),
        }
    }

    /// The action whose successor overflowed, when the trace names it
    pub fn action(&self) -> Option<&str> {
        match self {
            Met::Successor(action) => action.as_deref(),
            Met::Invariant(_) | Met::LivenessAtom(_) => None,
        }
    }

    fn describe(&self) -> String {
        match self {
            Met::Successor(None) => "computing a successor".into(),
            Met::Successor(Some(a)) => format!("computing a successor with action {a}"),
            Met::Invariant(n) => format!("evaluating invariant {n}"),
            Met::LivenessAtom(a) => format!("evaluating the liveness check {a}"),
        }
    }
}

/// One rerun with a wider layout
#[derive(Clone, Debug)]
pub struct Step {
    pub cause: Cause,
    pub met: Met,
    pub from: Room,
    pub to: Room,
}

impl Step {
    pub fn to_json(&self) -> Value {
        json!({
            "cause": self.cause.to_json(),
            "action": self.met.action(),
            "from": self.from.to_json(),
            "to": self.to.to_json(),
        })
    }

    /// The status line a rerun prints on stderr
    pub fn describe(&self) -> String {
        let mut moved = Vec::new();
        if self.from.int_bits != self.to.int_bits {
            moved.push(format!(
                "--int-bits {} to {}",
                self.from.int_bits, self.to.int_bits
            ));
        }
        if self.from.seq_words != self.to.seq_words {
            let from = self
                .from
                .seq_words
                .map_or("its default".to_string(), |n| n.to_string());
            moved.push(format!(
                "--seq-words {from} to {}",
                self.to.seq_words.unwrap_or(0)
            ));
        }
        if self.from.seq_cap_room != self.to.seq_cap_room {
            moved.push(
                "the room a CONSTRAINT caps a sequence to by one element (--seq-cap-room)"
                    .to_string(),
            );
        }
        if self.from.set_cap != self.to.set_cap {
            let from = self
                .from
                .set_cap
                .map_or("its default".to_string(), |n| n.to_string());
            moved.push(format!(
                "--set-cap {from} to {}",
                self.to.set_cap.unwrap_or(0)
            ));
        }
        format!(
            "encoding overflow {}: {}; widening {} and checking again",
            self.met.describe(),
            self.cause.describe(),
            moved.join(" and ")
        )
    }
}

/// What adaptive re-layout did over a whole check
#[derive(Clone, Debug, Default)]
pub struct Log {
    pub steps: Vec<Step>,
    /// Why the last overflow was not widened, when the check still stopped on one
    pub refused: Option<String>,
    /// The cause of the overflow the check stopped on, named against its model's site table
    pub cause: Option<Cause>,
}

impl Log {
    pub fn to_json(&self, room: Room) -> Value {
        json!({
            "steps": self.steps.iter().map(Step::to_json).collect::<Vec<_>>(),
            "room": room.to_json(),
            "refused": self.refused,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn site(kind: SiteKind) -> Cause {
        Cause::Site(Site {
            id: 1,
            kind,
            at: "x".into(),
            detail: "at most 31".into(),
        })
    }

    #[test]
    fn the_budget_takes_both_flags_from_their_narrowest_one_at_a_time() {
        let mut r = Room {
            int_bits: 1,
            seq_words: Some(1),
            seq_cap_room: false,
            set_cap: Some(1),
        };
        let mut n = 0;
        // take turns, as a spec whose integer, sequences and sparse sets all outgrow their room does
        let kinds = [
            SiteKind::Int,
            SiteKind::SeqLen,
            SiteKind::SetCap,
            SiteKind::Cut,
        ];
        for i in 0.. {
            let Some(next) =
                (0..kinds.len()).find_map(|j| r.widen(&site(kinds[(i + j) % kinds.len()])).ok())
            else {
                break;
            };
            r = next;
            n += 1;
        }
        assert_eq!(
            (r.int_bits, r.seq_words, r.set_cap, r.seq_cap_room),
            (MAX_INT_BITS, Some(MAX_SEQ_WORDS), Some(MAX_SET_CAP), true)
        );
        assert_eq!(n, MAX_WIDENINGS);
    }

    #[test]
    fn each_cause_widens_its_own_flag_to_its_limit() {
        let start = Room {
            int_bits: DEFAULT_INT_BITS,
            seq_words: None,
            seq_cap_room: false,
            set_cap: None,
        };
        let mut r = start;
        let mut bits = Vec::new();
        while let Ok(n) = r.widen(&site(SiteKind::Int)) {
            assert_eq!(n.seq_words, None);
            bits.push(n.int_bits);
            r = n;
        }
        assert_eq!(bits, [10, 20, 32]);
        assert!(r.widen(&site(SiteKind::Int)).unwrap_err().contains("32"));

        let mut r = start;
        let mut words = Vec::new();
        while let Ok(n) = r.widen(&site(SiteKind::SeqLen)) {
            assert_eq!(n.int_bits, DEFAULT_INT_BITS);
            words.push(n.seq_words.unwrap());
            r = n;
        }
        assert_eq!(words, [4, 8, 16]);

        let mut r = start;
        let mut caps = Vec::new();
        while let Ok(n) = r.widen(&site(SiteKind::SetCap)) {
            assert_eq!(n.int_bits, DEFAULT_INT_BITS);
            caps.push(n.set_cap.unwrap());
            r = n;
        }
        assert_eq!(caps, [32, 64]);
        assert!(r.widen(&site(SiteKind::SetCap)).unwrap_err().contains("64"));

        // a cut sequence gets room for the one element past its cap, and no other flag moves
        let r = start.widen(&site(SiteKind::Cut)).unwrap();
        assert_eq!(
            r,
            Room {
                seq_cap_room: true,
                ..start
            }
        );
        assert!(
            r.widen(&site(SiteKind::Cut))
                .unwrap_err()
                .contains("Len(s) < k")
        );

        assert!(start.widen(&site(SiteKind::Value)).is_err());
        assert!(start.widen(&Cause::EvalError).is_err());
        // an unnamed overflow moves both, until neither can move
        let mut r = start;
        let mut n = 0;
        while let Ok(next) = r.widen(&Cause::Unknown) {
            r = next;
            n += 1;
        }
        assert_eq!(n, 3);
        assert_eq!(
            (r.int_bits, r.seq_words, r.seq_cap_room),
            (MAX_INT_BITS, Some(MAX_SEQ_WORDS), true)
        );
        assert!(n <= MAX_WIDENINGS);
        // an unnamed overflow falls back to each flag alone when both fail to generate
        assert_eq!(
            start.choices(&Cause::Unknown).unwrap(),
            [
                Room {
                    int_bits: 10,
                    seq_words: Some(4),
                    seq_cap_room: true,
                    set_cap: None,
                },
                Room {
                    seq_words: Some(4),
                    ..start
                },
                Room {
                    int_bits: 10,
                    ..start
                },
                Room {
                    seq_cap_room: true,
                    ..start
                },
            ]
        );
        // wider integers fall back to more words for the sequences they widen
        assert_eq!(
            start
                .choices(&site(SiteKind::Int))
                .unwrap()
                .iter()
                .map(|r| (r.int_bits, r.seq_words))
                .collect::<Vec<_>>(),
            [(10, None), (10, Some(4)), (10, Some(8)), (10, Some(16))]
        );
        assert_eq!(start.choices(&site(SiteKind::SeqLen)).unwrap().len(), 1);
        assert!(start.widen(&site(SiteKind::Limit)).is_err());
    }

    #[test]
    fn a_site_resolves_against_the_table() {
        let table = [serde_json::from_str::<Site>(
            r#"{"id":2,"kind":"int","at":"x","detail":"at most 31"}"#,
        )
        .unwrap()];
        let next = |site| {
            Verdict::EncodingLimit(OverflowSite::Next {
                action: Some("Next".into()),
                site,
            })
        };
        assert_eq!(
            Cause::of(&next(Some(2)), &table, false),
            Some(Cause::Site(table[0].clone()))
        );
        assert_eq!(
            Cause::of(&next(Some(0)), &table, false),
            Some(Cause::EvalError)
        );
        assert_eq!(
            Cause::of(&next(Some(9)), &table, false),
            Some(Cause::Unknown)
        );
        assert_eq!(Cause::of(&next(None), &table, false), Some(Cause::Unknown));
        let inv = Verdict::EncodingLimit(OverflowSite::Invariant("I".into()));
        assert_eq!(Cause::of(&inv, &table, false), Some(Cause::Unknown));
        let atom =
            Verdict::EncodingLimit(OverflowSite::LivenessAtom("Live: ENABLED <<A>>_v".into()));
        assert_eq!(Cause::of(&atom, &table, false), Some(Cause::Unknown));
        assert_eq!(
            Met::of(&atom),
            Met::LivenessAtom("Live: ENABLED <<A>>_v".into())
        );
        let step = Step {
            cause: Cause::Unknown,
            met: Met::of(&inv),
            from: Room::of(&GenFlags::default()),
            to: Room::of(&GenFlags::default()).wider_both().unwrap(),
        };
        assert!(
            step.describe()
                .starts_with("encoding overflow evaluating invariant I: "),
            "{}",
            step.describe()
        );
        assert_eq!(step.to_json()["action"], Value::Null);
        // a violation is the verdict alone, or settled wider when its level also overflowed
        let violated = Verdict::Violated {
            property: "Inv".into(),
        };
        assert_eq!(Cause::of(&violated, &table, false), None);
        assert_eq!(Cause::of(&violated, &table, true), Some(Cause::SameLevel));
    }
}
