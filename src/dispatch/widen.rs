//! The next wider layout for a check whose value outgrew the last one
//!
//! The compiler guesses the sizes no fact bounds: an integer's room past its open side, the
//! length of a sequence, the members of a sparse set and the element past a CONSTRAINT's cap. A
//! search that meets a value past a guess stops without an answer, and [`Widening::search_again`]
//! alone makes the model of the search that takes its place, whichever mode searches. It compiles that layout before the caller
//! gives up the stopped search, so a check no wider layout holds still ends as that search did.
//! Each layout raises at least one guess, and each guess has a limit, so the searches end.
//! Nothing is carried over: a compiled search is denied every effect, and startup runs once
use super::{ClaimStop, Engine, ExecModel, Source, lower_decline};
use crate::cache::{InputKey, Store, WarmLookup};
use crate::report::{Cause, Output, Room, Step};
use std::num::NonZeroU64;
use std::time::Instant;
use warpspec_abi::{TrapClass, TrapReason, wire::claim::Stop as EngineStop};
use warpspec_gen::pipeline::{
    self, CompileOptions, DeclineReason,
    types::{Guess, Guesses},
};
use warpspec_interp::{CompilerInput, IntegerPolicy, LiveEffects, ReadyRun, Stop};

/// The width of TLC's integers
const MAX_INT_BITS: u32 = 32;
/// The most words an open sequence fills, as `--seq-words` allows
const MAX_SEQ_WORDS: u32 = 16;
/// The first words past the one or two an open sequence gets by its element's width
const FIRST_SEQ_WORDS: u32 = 4;
/// The most members an open sparse set holds, as `--set-cap` allows. A set of a short range of
/// integers can have one bit for each instead, which no set of them outgrows
const MAX_SET_CAP: u32 = 64;

/// A value that did not fit the layout of a search that stopped for it
#[derive(Clone, Copy, Debug)]
pub(super) struct Outgrown {
    site: Option<NonZeroU64>,
    trap: Option<TrapReason>,
}

impl Outgrown {
    /// The value `stop` names, none for a stop no layout changes: a copy count, a recursion too
    /// deep, full storage, a refusal or a failure
    pub(super) fn of(stop: &EngineStop) -> Option<Self> {
        match stop {
            ClaimStop::Encoding { site, reason, .. } => Self::at(Some(*site), *reason),
            ClaimStop::Capacity { .. }
            | ClaimStop::Refusal { .. }
            | ClaimStop::Unsettled { .. }
            | ClaimStop::Fork { .. }
            | ClaimStop::Internal { .. } => None,
        }
    }

    /// A value an invariant computed, which no variable holds
    pub(super) fn in_invariant(trap: Option<TrapReason>) -> Option<Self> {
        Self::at(None, trap)
    }

    fn at(site: Option<NonZeroU64>, trap: Option<TrapReason>) -> Option<Self> {
        let fits_wider = trap.is_none_or(|trap| {
            trap.class() == TrapClass::Encoding && trap != TrapReason::RecursionDepth
        });
        fits_wider.then_some(Self { site, trap })
    }
}

/// A model ready to search, with the key its code is cached under
pub(super) struct Compiled<'a> {
    pub(super) cache_key: Option<InputKey<'a>>,
    pub(super) source: Source,
}

/// What every layout of one check is compiled for
pub(super) struct MadeFor<'c, 'a, 'run> {
    pub(super) engine: Engine,
    pub(super) cache: Option<&'a Store>,
    pub(super) ready: &'c ReadyRun<'run, LiveEffects>,
    pub(super) input: &'c CompilerInput<'c>,
}

/// The layouts one check goes through
pub(super) struct Widening {
    options: CompileOptions,
    /// Why the check keeps its first layout
    fixed: Option<&'static str>,
}

impl Widening {
    /// A check compiled with `options`, whose layout may not change for the reason `fixed` gives
    pub(super) fn new(options: CompileOptions, fixed: Option<&'static str>) -> Self {
        let fixed = match options.no_auto_widen {
            true => Some("--no-auto-widen keeps the first layout"),
            false => fixed,
        };
        Self { options, fixed }
    }

    /// The options of the search that runs now
    pub(super) fn options(&self) -> CompileOptions {
        self.options
    }

    pub(super) fn has_widened(&self) -> bool {
        self.options.wider != pipeline::Room::default()
    }

    /// The model of the next wider layout for the value that `outgrown` the one of `model`, whose
    /// search starts over in the stopped one's place. None where that stop stands. `output` says
    /// what was compiled and why, and nothing of the stopped search may be reported
    pub(super) fn search_again<'a>(
        &mut self,
        outgrown: Outgrown,
        model: &ExecModel,
        made_for: &MadeFor<'_, 'a, '_>,
        output: &mut Output,
    ) -> Result<Option<Compiled<'a>>, Stop> {
        let &MadeFor {
            engine,
            cache,
            ready,
            input,
        } = made_for;
        let mut took = None;
        let integers = input.config.integers;
        let compiled = self.wider(outgrown, &model.guesses(), integers, output, |opts| {
            let cache_key = engine.input_key(cache, ready, input, opts);
            if let WarmLookup::Hit(warm) = engine.warm(cache_key.as_ref(), input, opts) {
                let source = Source::Cached(warm);
                return Ok(Ok(Compiled { cache_key, source }));
            }
            #[cfg(test)]
            super::test_support::record(&super::test_support::current_counter());
            let generating = Instant::now();
            Ok(match engine.compilation(opts).compile(input) {
                Ok(package) => {
                    took = Some(generating.elapsed());
                    let source = Source::Generated(Box::new(package));
                    Ok(Compiled { cache_key, source })
                }
                Err(error) => Err(lower_decline(error)?),
            })
        })?;
        match compiled.as_ref().map(|c| &c.source) {
            Some(Source::Cached(warm)) => output.generated_cached(&warm.model),
            Some(Source::Generated(package)) => {
                output.generated(package, took.unwrap_or_default());
            }
            None => {}
        }
        Ok(compiled)
    }

    /// What `compile` makes of the first wider layout that could hold `outgrown` and compiles,
    /// whose search must take the place of the stopped one. None where there is no such layout,
    /// and the stop stands. `guesses` are the stopped search's, and `output` keeps what was done
    fn wider<T>(
        &mut self,
        outgrown: Outgrown,
        guesses: &Guesses,
        integers: IntegerPolicy,
        output: &mut Output,
        mut compile: impl FnMut(CompileOptions) -> Result<Result<T, DeclineReason>, Stop>,
    ) -> Result<Option<T>, Stop> {
        let Outgrown { site, trap } = outgrown;
        if site.is_some_and(|site| !guesses.layout_decides(site)) {
            return Ok(None);
        }
        let named = site.and_then(|site| guesses.at(site));
        let cause = match named {
            Some(guess) => Cause::Variable(guess.clone()),
            None => Cause::Unnamed(trap),
        };
        let from = room(self.options, integers);
        if let Some(why) = self.fixed {
            output.widened.refuse(cause, from, why.into());
            return Ok(None);
        }
        let all = guesses.all();
        let candidates = candidates(self.options, named.unwrap_or(&all), &all, integers);
        let mut declined = None;
        for options in candidates {
            match compile(options)? {
                Ok(made) => {
                    let to = room(options, integers);
                    self.options = options;
                    output.widened.step(Step { cause, from, to });
                    return Ok(Some(made));
                }
                Err(reason) => {
                    declined.get_or_insert(reason);
                }
            }
        }
        let why = match declined {
            Some(reason) => format!("no wider layout compiles: {reason}"),
            None => at_limit(self.options, named.unwrap_or(&all)),
        };
        output.widened.refuse(cause, from, why);
        Ok(None)
    }
}

/// The layouts to try for a value that outgrew one of `guess`, of all the layout's guesses
/// `all`, in order. Every guess that may be at fault grows at once, then each alone, since
/// one that grows for no need can leave too little room for another. Wider integers leave an
/// open sequence of them fewer elements, so they come with more words if need be. A set that
/// outgrows every list goes to the arena, which has room for any but is slower to work on
fn candidates(
    now: CompileOptions,
    guess: &Guess,
    all: &Guess,
    integers: IntegerPolicy,
) -> Vec<CompileOptions> {
    let raise = |mut options: CompileOptions, kinds: &[bool; 4]| {
        let [int, seq, set, cap] = *kinds;
        if int {
            options.wider.int_bits = more_int(options, integers).or(options.wider.int_bits);
        }
        if seq {
            options.wider.seq_words = more_seq(options).or(options.wider.seq_words);
        }
        if set {
            options.wider.set_cap = more_set(options).or(options.wider.set_cap);
        }
        options.wider.seq_cap |= cap;
        options
    };
    let open = [
        guess.int && more_int(now, integers).is_some(),
        guess.seq && more_seq(now).is_some(),
        guess.set && more_set(now).is_some(),
        guess.seq_cap,
    ];
    let kinds = open.iter().filter(|&&open| open).count();
    let mut tried = vec![];
    if guess.set_range && !now.wider.set_range {
        let mut options = raise(now, &open);
        options.wider.set_range = true;
        tried.push(options);
    }
    if kinds > 0 {
        tried.push(raise(now, &open));
    }
    if open[0] && all.seq {
        let mut options = raise(now, &open);
        while let Some(words) = more_seq(options) {
            options.wider.seq_words = Some(words);
            tried.push(options);
        }
    }
    if kinds > 1 {
        // the order v0.4.0 tried them in: lengths outgrow their guess most often
        for alone in [1, 0, 2, 3] {
            if open[alone] {
                let mut kinds = [false; 4];
                kinds[alone] = true;
                tried.push(raise(now, &kinds));
            }
        }
    }
    if guess.set && !now.wider.set_whole {
        let mut options = now;
        options.wider.set_whole = true;
        tried.push(options);
    }
    tried
}

fn more_int(options: CompileOptions, integers: IntegerPolicy) -> Option<u32> {
    let bits = options.int_room();
    let open = integers == IntegerPolicy::Math && bits < MAX_INT_BITS;
    open.then(|| (bits * 2).min(MAX_INT_BITS))
}

fn room(options: CompileOptions, integers: IntegerPolicy) -> Room {
    Room {
        int_bits: match integers {
            IntegerPolicy::Math => options.int_room(),
            IntegerPolicy::Tlc32 => MAX_INT_BITS,
        },
        seq_words: options.seq_room(),
        set_cap: options.set_room(),
        set_range: options.wider.set_range,
        set_whole: options.wider.set_whole,
        seq_cap: options.cap_room(),
    }
}

fn more_seq(options: CompileOptions) -> Option<u32> {
    match options.seq_room() {
        None => Some(FIRST_SEQ_WORDS),
        Some(words) => (words < MAX_SEQ_WORDS).then(|| (words * 2).min(MAX_SEQ_WORDS)),
    }
}

fn more_set(options: CompileOptions) -> Option<u32> {
    let cap = options.set_room();
    (cap < MAX_SET_CAP).then(|| (cap * 2).min(MAX_SET_CAP))
}

/// Why no layout is wider than `now` for a value that outgrew one of `guess`
fn at_limit(now: CompileOptions, guess: &Guess) -> String {
    let mut limits = vec![];
    if guess.int {
        limits.push(format!(
            "--int-bits is already {MAX_INT_BITS}, the width of TLC's integers"
        ));
    }
    if guess.seq {
        limits.push(format!(
            "--seq-words is already {MAX_SEQ_WORDS}, the most a sequence with no length bound \
             is given; bound it with `Len(s) <= k` in an invariant or CONSTRAINT"
        ));
    }
    if guess.set {
        limits.push(format!(
            "--set-cap is already {}, the most a sparse set with no Cardinality bound is given; \
             bound it with `Cardinality(s) <= k` in an invariant or CONSTRAINT",
            now.set_room()
        ));
    }
    match limits.is_empty() {
        true => "the layout guessed no size that more room would raise".into(),
        false => limits.join("; "),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_abi::wire::claim::Path;

    fn int() -> Guess {
        Guess {
            int: true,
            ..Guess::default()
        }
    }

    fn seq() -> Guess {
        Guess {
            seq: true,
            ..Guess::default()
        }
    }

    fn set() -> Guess {
        Guess {
            set: true,
            ..Guess::default()
        }
    }

    fn every() -> Guess {
        Guess {
            int: true,
            seq: true,
            set: true,
            seq_cap: true,
            ..Guess::default()
        }
    }

    type Sizes = (u32, Option<u32>, u32, bool);

    fn sizes(options: &CompileOptions) -> Sizes {
        let r = options;
        (r.int_room(), r.seq_room(), r.set_room(), r.cap_room())
    }

    fn tried(now: CompileOptions, guess: &Guess, all: &Guess) -> Vec<Sizes> {
        let layouts = candidates(now, guess, all, IntegerPolicy::Math);
        layouts.iter().map(sizes).collect()
    }

    /// Each layout a check goes through for values that outgrow `guess`, if each compiles
    fn steps(mut now: CompileOptions, guess: &Guess) -> Vec<Sizes> {
        let mut steps = vec![];
        while let Some(&next) = candidates(now, guess, guess, IntegerPolicy::Math).first() {
            assert!(steps.len() < 8, "{steps:?}");
            now = next;
            steps.push(sizes(&now));
        }
        assert_eq!(now.wider.set_whole, guess.set, "{guess:?}");
        steps
    }

    #[test]
    fn only_a_value_past_the_layout_starts_a_wider_search() {
        let encoding = |reason| ClaimStop::Encoding {
            site: NonZeroU64::new(1).unwrap(),
            reason,
            stage: None,
        };
        assert!(Outgrown::of(&encoding(None)).is_some());
        for reason in TrapReason::ALL {
            let wider = match reason {
                TrapReason::OutsideUniverse | TrapReason::Capacity | TrapReason::IntervalRoom => {
                    true
                }
                TrapReason::Unsupported
                | TrapReason::SetOrder
                | TrapReason::SetCharge
                | TrapReason::MixedKinds
                | TrapReason::RecursionDepth
                | TrapReason::CoupledSymmetry
                | TrapReason::UnsupportedBuiltin => false,
            };
            let outgrown = Outgrown::of(&encoding(Some(reason)));
            assert_eq!(outgrown.is_some(), wider, "{reason:?}");
        }
        let path: Path = serde_json::from_value(serde_json::json!({
            "initial": {"state": [0], "ordinal": 0}, "steps": []
        }))
        .unwrap();
        assert!(Outgrown::of(&ClaimStop::Fork { path }).is_none());
    }

    #[test]
    fn each_cause_widens_its_own_size_to_its_limit() {
        let start = CompileOptions::default();
        assert_eq!(sizes(&start), (5, None, 16, false));
        assert_eq!(
            steps(start, &int()),
            [
                (10, None, 16, false),
                (20, None, 16, false),
                (32, None, 16, false)
            ]
        );
        assert_eq!(
            steps(start, &seq()),
            [
                (5, Some(4), 16, false),
                (5, Some(8), 16, false),
                (5, Some(16), 16, false)
            ]
        );
        assert_eq!(
            steps(start, &set()),
            [
                (5, None, 32, false),
                (5, None, 64, false),
                // the same room, with each open set in the arena
                (5, None, 64, false)
            ]
        );
        let cap = Guess {
            seq_cap: true,
            ..Guess::default()
        };
        assert_eq!(tried(start, &cap, &every()), [(5, None, 16, true)]);
        assert!(tried(start, &Guess::default(), &every()).is_empty());
    }

    #[test]
    fn a_set_of_a_short_range_gets_a_bit_for_each_value_first() {
        let start = CompileOptions::default();
        let guess = Guess {
            set_range: true,
            ..set()
        };
        let ranges = |now| -> Vec<bool> {
            (candidates(now, &guess, &guess, IntegerPolicy::Math).iter())
                .map(|options| options.wider.set_range)
                .collect()
        };
        // the listed form and the arena are left for a model whose bits take too many words
        assert_eq!(ranges(start), [true, false, false]);
        assert_eq!(
            tried(start, &guess, &guess),
            [
                (5, None, 32, false),
                (5, None, 32, false),
                (5, None, 16, false)
            ]
        );
        let full = CompileOptions {
            set_cap: Some(MAX_SET_CAP),
            ..start
        };
        assert_eq!(ranges(full), [true, false]);
    }

    #[test]
    fn a_size_the_user_gave_is_where_the_widening_starts() {
        let start = CompileOptions {
            int_bits: Some(7),
            seq_words: Some(3),
            set_cap: Some(40),
            ..CompileOptions::default()
        };
        assert_eq!(tried(start, &every(), &every())[0], (14, Some(6), 64, true));
        let widest = CompileOptions {
            int_bits: Some(40),
            seq_words: Some(16),
            set_cap: Some(64),
            wider: pipeline::Room {
                set_whole: true,
                ..pipeline::Room::default()
            },
            ..CompileOptions::default()
        };
        let sized = Guess {
            seq_cap: false,
            ..every()
        };
        assert!(tried(widest, &sized, &sized).is_empty());
        let why = at_limit(widest, &sized);
        for limit in ["32", "Len(s) <= k", "Cardinality(s) <= k"] {
            assert!(why.contains(limit), "{why}");
        }
    }

    #[test]
    fn a_cause_of_several_sizes_falls_back_to_each_alone() {
        let start = CompileOptions::default();
        assert_eq!(
            tried(start, &every(), &every()),
            [
                (10, Some(4), 32, true),
                (10, Some(8), 32, true),
                (10, Some(16), 32, true),
                (5, Some(4), 16, false),
                (10, None, 16, false),
                (5, None, 32, false),
                (5, None, 16, true),
                (5, None, 16, false),
            ]
        );
    }

    #[test]
    fn wider_integers_bring_words_for_the_sequences_they_lengthen() {
        let start = CompileOptions::default();
        let with_seq = Guess { seq: true, ..int() };
        assert_eq!(
            tried(start, &int(), &with_seq),
            [
                (10, None, 16, false),
                (10, Some(4), 16, false),
                (10, Some(8), 16, false),
                (10, Some(16), 16, false),
            ]
        );
        assert_eq!(tried(start, &seq(), &with_seq).len(), 1);
    }

    #[test]
    fn tlcs_integers_are_as_wide_as_a_widening_goes() {
        let start = CompileOptions::default();
        assert!(candidates(start, &int(), &int(), IntegerPolicy::Tlc32).is_empty());
        let seqs = candidates(start, &every(), &every(), IntegerPolicy::Tlc32);
        assert!(seqs.iter().all(|o| o.wider.int_bits.is_none()));
    }
}
