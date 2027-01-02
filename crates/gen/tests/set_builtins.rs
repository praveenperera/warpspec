//! How many members TLC 2026.11.28 gives for a set each built-in makes. TLC lists some sets as
//! it computes them, keeps others lazily and repeats a member both sides of a lazy union have,
//! so the count shows how it holds the set. A compiled model gives TLC's count or stops
#[path = "support/parity.rs"]
mod parity;
use parity::{Answer, Case, Decline, End, each_gives};
use warpspec_abi::TrapReason;

/// What a compiled model does with one set in one context
#[derive(Clone, Copy)]
enum Compiled {
    Counts,
    /// The form TLC holds the set in is not known, so neither are its repeats
    UnknownForm,
    /// Init knows the form in the arm each initial state takes, and Next does not
    UnknownNextForm,
    /// No bound proves the listing fits TLC's limit
    UnknownSize,
    /// No bound known to Init proves the listing fits TLC's limit
    UnknownInitSize,
    /// Init does not know the form, and Next has no bound that proves the listing fits
    UnknownInitForm,
}
use Compiled::{
    Counts, UnknownForm, UnknownInitForm, UnknownInitSize, UnknownNextForm, UnknownSize,
};

/// A set of the parameter `m`, with (distinct, generated) over `m` of 2 and 3 for the union of
/// the set with itself, that union where `m` is 2 and the set alone where it is 3, and the
/// union through a LET. The interpreter refuses to walk a set where there is no count
struct Made {
    name: &'static str,
    set: &'static str,
    member: &'static str,
    found: [Option<(u64, u64, Compiled)>; 3],
}

/// Counts of a set kept lazily, whose repeats `union` adds to the `distinct` members of both
const fn lazy(
    distinct: u64,
    branch: u64,
    union: u64,
    known: bool,
) -> [Option<(u64, u64, Compiled)>; 3] {
    let whole = if known { Counts } else { UnknownForm };
    [
        Some((distinct, union, whole)),
        Some((distinct, branch, UnknownForm)),
        Some((distinct, union, whole)),
    ]
}

/// Counts of a set TLC lists
const fn listed(distinct: u64, compiled: Compiled) -> [Option<(u64, u64, Compiled)>; 3] {
    [Some((distinct, distinct, compiled)); 3]
}

const MADE: [Made; 18] = [
    Made {
        name: "Subset",
        set: "SUBSET {1, m}",
        member: "{}",
        found: [
            Some((8, 16, Counts)),
            Some((8, 12, UnknownNextForm)),
            Some((8, 16, Counts)),
        ],
    },
    Made {
        name: "TLCEval",
        set: "TLCEval(SUBSET {1, m})",
        member: "{}",
        found: listed(8, UnknownSize),
    },
    Made {
        name: "Union",
        set: r"(SUBSET {1}) \cup (SUBSET {m})",
        member: "{}",
        found: lazy(6, 12, 16, true),
    },
    Made {
        name: "Intersect",
        set: r"(SUBSET {1, m}) \cap (SUBSET {m, 4})",
        member: "{}",
        found: lazy(4, 6, 8, true),
    },
    Made {
        name: "SetMinus",
        set: r"(SUBSET {1, m}) \ {{}}",
        member: "{}",
        found: lazy(6, 9, 12, true),
    },
    Made {
        name: "BigUnion",
        set: "UNION {SUBSET {1}, SUBSET {m}}",
        member: "{}",
        found: [Some((6, 16, UnknownForm)), Some((6, 12, UnknownForm)), None],
    },
    Made {
        name: "Domain",
        set: r"DOMAIN [s \in SUBSET {1, m} |-> 0]",
        member: "{}",
        found: lazy(8, 12, 16, true),
    },
    Made {
        name: "BagToSet",
        set: r"BagToSet([s \in SUBSET {1, m} |-> 1])",
        member: "{}",
        found: listed(8, UnknownInitSize),
    },
    Made {
        name: "Range",
        set: "1..m",
        member: "1",
        found: listed(5, Counts),
    },
    Made {
        name: "Boolean",
        set: "IF m = 2 THEN BOOLEAN ELSE {TRUE}",
        member: "TRUE",
        found: listed(3, Counts),
    },
    Made {
        name: "Permutations",
        set: "Permutations({1, m})",
        member: "<<1>>",
        found: listed(4, UnknownForm),
    },
    Made {
        name: "Head",
        set: "Head(<<SUBSET {1, m}>>)",
        member: "{}",
        found: lazy(8, 12, 16, false),
    },
    Made {
        name: "HeadListed",
        set: "Head(<<TLCEval(SUBSET {1, m})>>)",
        member: "{}",
        found: listed(8, UnknownInitForm),
    },
    Made {
        name: "ColonGt",
        set: "(1 :> SUBSET {1, m})[1]",
        member: "{}",
        found: lazy(8, 12, 16, false),
    },
    Made {
        name: "AtAt",
        set: "((1 :> SUBSET {1, m}) @@ (2 :> {}))[1]",
        member: "{}",
        found: lazy(8, 12, 16, false),
    },
    Made {
        name: "AllSubSeqs",
        set: "AllSubSeqs(<<1, m>>)",
        member: "<<>>",
        found: listed(8, UnknownForm),
    },
    Made {
        name: "FoldLeft",
        set: r"FoldLeft(LAMBDA a, b: a \cup b, SUBSET {1}, <<SUBSET {m}>>)",
        member: "{}",
        found: lazy(6, 12, 16, false),
    },
    Made {
        name: "SelectSeq",
        set: "SelectSeq(<<SUBSET {1, m}>>, LAMBDA s: TRUE)[1]",
        member: "{}",
        found: lazy(8, 12, 16, false),
    },
];

const CONTEXTS: [(&str, &str); 3] = [
    ("Cup", r"S(n) \cup S(n)"),
    ("If", r"IF n = 2 THEN S(n) \cup S(n) ELSE S(n)"),
    ("Let", r"LET T == S(n) IN T \cup T"),
];

fn case(made: &Made, context: &str, init: &str, next: &str) -> Case {
    let body = format!(
        "EXTENDS Integers, Sequences, TLC, Bags, SequencesExt\nVARIABLES n, x, y\n\
         S(m) == {}\nInit == n \\in {{2, 3}} /\\ y = 0 /\\ {init}\nNext == {next}",
        made.set
    );
    let name = format!("{}{context}", made.name);
    Case::new(&name, &body, "INIT Init NEXT Next CHECK_DEADLOCK FALSE")
}

/// Each set in each context, with its counts
fn found() -> impl Iterator<
    Item = (
        &'static Made,
        &'static str,
        &'static str,
        (u64, u64, Compiled),
    ),
> {
    MADE.iter().flat_map(|made| {
        (CONTEXTS.iter().zip(made.found))
            .filter_map(move |(&(context, set), found)| Some((made, context, set, found?)))
    })
}

#[test]
fn init_draws_each_member_as_often_as_tlc() {
    each_gives(
        found().map(|(made, context, set, (distinct, generated, compiled))| {
            let init = format!(r"x \in ({set})");
            let case = case(made, context, &init, r"FALSE /\ UNCHANGED <<n, x, y>>");
            let counts = (distinct, generated, 1);
            let answer = match compiled {
                Counts | UnknownNextForm => Answer::Compiles(End::Pass, counts),
                UnknownForm | UnknownInitForm => {
                    Answer::Declines(End::Pass, counts, Decline::Identity)
                }
                UnknownSize | UnknownInitSize => Answer::Declines(End::Pass, counts, Decline::Set),
            };
            (case, answer)
        }),
    );
}

#[test]
fn next_draws_each_member_as_often_as_tlc() {
    each_gives(
        found().map(|(made, context, set, (distinct, generated, compiled))| {
            let init = format!("x = {}", made.member);
            let next = format!(r"y = 0 /\ y' = 1 /\ n' = n /\ x' \in ({set})");
            let counts = (distinct + 2, generated + 2, 2);
            let answer = match compiled {
                Counts | UnknownInitSize => Answer::Compiles(End::Pass, counts),
                UnknownForm | UnknownNextForm => {
                    Answer::Stops(End::Pass, counts, Some(TrapReason::SetOrder))
                }
                UnknownSize | UnknownInitForm => {
                    Answer::Stops(End::Pass, counts, Some(TrapReason::SetCharge))
                }
            };
            (case(made, context, &init, &next), answer)
        }),
    );
}
