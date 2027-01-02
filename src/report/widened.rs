//! What a check that ran again with a wider layout says about it
use serde_json::{Value, json};
use warpspec_abi::TrapReason;
use warpspec_gen::pipeline::types::Guess;

/// The room one run gave what no fact bounds, in the units of the options that ask for it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Room {
    pub(crate) int_bits: u32,
    /// None for one word, or two where one holds fewer than 8 elements
    pub(crate) seq_words: Option<u32>,
    pub(crate) set_cap: u32,
    /// One bit for each value a set of no known size draws from
    pub(crate) set_range: bool,
    /// Each set of no known size whole in the run's arena
    pub(crate) set_whole: bool,
    pub(crate) seq_cap: bool,
}

impl Room {
    fn describe(self) -> Value {
        json!({
            "int_bits": self.int_bits,
            "seq_words": self.seq_words,
            "seq_cap_room": self.seq_cap,
            "set_cap": self.set_cap,
            "set_range": self.set_range,
            "set_whole": self.set_whole,
        })
    }

    /// What moved from this room to `to`
    fn moved(self, to: Self) -> String {
        let mut moved = vec![];
        if self.int_bits != to.int_bits {
            moved.push(format!("--int-bits {} to {}", self.int_bits, to.int_bits));
        }
        if let Some(words) = to.seq_words
            && self.seq_words != to.seq_words
        {
            let from = self.seq_words.map_or("default".into(), |n| n.to_string());
            moved.push(format!("--seq-words {from} to {words}"));
        }
        if self.set_cap != to.set_cap {
            moved.push(format!("--set-cap {} to {}", self.set_cap, to.set_cap));
        }
        if self.set_range != to.set_range {
            moved.push("one bit for each value a set can hold".into());
        }
        if self.set_whole != to.set_whole {
            moved.push("sets of any size kept outside the state".into());
        }
        if self.seq_cap != to.seq_cap {
            moved.push("--seq-cap-room".into());
        }
        moved.join(", ")
    }
}

/// What left the layout, as far as the run names it
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Cause {
    /// A value stored in this variable, with what its storage had guessed
    Variable(Guess),
    /// A value no variable holds yet, or ever
    Unnamed(Option<TrapReason>),
}

impl Cause {
    pub(crate) fn describe(&self) -> Value {
        match self {
            Self::Variable(guess) => {
                let kind = match guess {
                    Guess {
                        int: true,
                        seq: false,
                        set: false,
                        seq_cap: false,
                        ..
                    } => "int",
                    Guess {
                        int: false,
                        seq: true,
                        set: false,
                        seq_cap: false,
                        ..
                    } => "seq_len",
                    Guess {
                        int: false,
                        seq: false,
                        set: true,
                        seq_cap: false,
                        ..
                    } => "set_cap",
                    Guess {
                        int: false,
                        seq: false,
                        set: false,
                        seq_cap: true,
                        ..
                    } => "cut",
                    // more than one size was a guess, or none was
                    _ => "value",
                };
                json!({"kind": kind, "at": guess.name, "detail": self.to_string()})
            }
            Self::Unnamed(Some(trap)) => {
                json!({"kind": "limit", "at": trap.as_wire(), "detail": trap.description()})
            }
            Self::Unnamed(None) => json!({"kind": "unknown"}),
        }
    }
}

impl std::fmt::Display for Cause {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Variable(guess) => write!(f, "a value of {} outgrew its layout", guess.name),
            Self::Unnamed(Some(trap)) => write!(f, "a value outgrew the layout ({trap})"),
            Self::Unnamed(None) => f.write_str("a value outgrew the layout"),
        }
    }
}

/// One run given up for a wider one
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Step {
    pub(crate) cause: Cause,
    pub(crate) from: Room,
    pub(crate) to: Room,
}

/// Every wider layout a check went on to, and why it went no further
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct Widened {
    steps: Vec<Step>,
    /// Why the last value to outgrow its layout got no wider one, with what it was
    refused: Option<(Cause, Room, String)>,
}

impl Widened {
    pub(crate) fn step(&mut self, step: Step) {
        self.steps.push(step);
    }

    pub(crate) fn refuse(&mut self, cause: Cause, room: Room, why: String) {
        self.refused = Some((cause, room, why));
    }

    /// What outgrew the last layout tried
    pub(super) fn stopped_on(&self) -> Option<&Cause> {
        self.refused.as_ref().map(|(cause, ..)| cause)
    }

    /// Why the search that runs now started again, where it did
    pub(super) fn reason(&self) -> Option<String> {
        self.steps
            .last()
            .map(|s| format!("{} ({})", s.cause, s.from.moved(s.to)))
    }

    /// A line for each run given up
    pub(super) fn notes(&self) -> impl Iterator<Item = String> + '_ {
        (self.steps.iter())
            .map(|s| format!("Searched again with {}: {}", s.from.moved(s.to), s.cause))
    }

    /// The report's `auto_widen`, null where no value outgrew a layout
    pub(super) fn describe(&self) -> Value {
        let refused = self.refused.as_ref();
        let Some(room) = refused
            .map(|(_, room, _)| *room)
            .or(self.steps.last().map(|s| s.to))
        else {
            return Value::Null;
        };
        let steps: Vec<_> = (self.steps.iter())
            .map(|s| {
                json!({
                    "cause": s.cause.describe(),
                    // the claim of a stopped search names no action
                    "action": null,
                    "from": s.from.describe(),
                    "to": s.to.describe(),
                })
            })
            .collect();
        json!({
            "steps": steps,
            "room": room.describe(),
            "refused": refused.map(|(.., why)| why),
        })
    }
}
