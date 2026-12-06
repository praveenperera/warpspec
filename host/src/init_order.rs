//! Init's states in the order TLC's `DoInitFunctor` meets them (ModelChecker.java): every state
//! Init generates, the ones the CONSTRAINT prunes and the ones that repeat another's
//! fingerprint included, as the generator lists them in `INIT_ORDER`. TLC counts each state
//! generated as Init finds it and checks the new ones then, so the states it generated and
//! found where it stops on an initial state are those up to that state in this order, not
//! the kept states' alone. After an error evaluating an initial state's check TLC computes
//! Init again with every check forced, which [`replay_after_atom_error`] follows

use std::collections::HashSet;

use color_eyre::eyre::{Result, bail};

use crate::generated::{INIT_EVAL_ERROR, INIT_SUFFIX, InvFailure, PrunedFail, Spec, init_eval_error};
use crate::liveness::{InitFailure, atom_error, atom_name};

/// One run of Init's states as `INIT_ORDER` lists it: a count, or an index, above a two-bit tag
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitRun {
    /// This many states, each the next of the model's initial states (`Spec::init`)
    Kept(u64),
    /// This many states TLC checks no differently from one before them, or finds no failure
    /// on: a kept state the initial states hold already, or a pruned one that fails no check
    Skipped(u64),
    /// The pruned state at this index of `SpecMeta::init_pruned`
    Pruned(usize),
    /// This many kept states whose VIEW repeats an earlier initial state's, which the model
    /// does not hold, and which only TLC's replay of Init checks
    ViewRepeat(u64),
}

impl InitRun {
    /// The run an `INIT_ORDER` word names; every word names one
    pub const fn decode(w: u64) -> Self {
        let n = w >> 2;
        match w & 3 {
            0 => Self::Kept(n),
            1 => Self::Skipped(n),
            2 => Self::Pruned(n as usize),
            _ => Self::ViewRepeat(n),
        }
    }

    /// The states the run stands for
    fn len(self) -> u64 {
        match self {
            Self::Kept(n) | Self::Skipped(n) | Self::ViewRepeat(n) => n,
            Self::Pruned(_) => 1,
        }
    }
}

/// Init's order as a model gives it: a generated model's `INIT_ORDER`, or none for a model
/// library and a generator older than it, whose kept states are taken to come first and its
/// failing pruned states after them
#[derive(Clone, Copy, Debug)]
pub struct InitOrder(&'static [u64]);

impl InitOrder {
    /// The order a generated model's `INIT_ORDER` words give
    pub const fn new(words: &'static [u64]) -> Self {
        Self(words)
    }

    /// Whether the model gives its order
    fn known(self) -> bool {
        !self.0.is_empty()
    }

    fn runs(self) -> impl Iterator<Item = InitRun> {
        self.0.iter().map(|&w| InitRun::decode(w))
    }
}

/// One step of Init in TLC's order
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Met {
    /// The kept state at this index of `Spec::init`
    Kept(usize),
    /// The pruned state at this index of `SpecMeta::init_pruned`
    Pruned(usize),
    /// States that need no check
    Skipped,
    /// Kept states whose VIEW repeats an earlier one's, which only a forced check reaches
    ViewRepeat,
}

/// The steps of Init in TLC's order, each with the states TLC generated through it: the
/// model's order, then any kept or pruned state it leaves out, so each is met once. A model
/// that gives no order and whose states do not add up to `init_generated` counts that many
/// at every step, as no order says where its other states come
pub(crate) fn steps<P: Spec>() -> Vec<(Met, u64)> {
    let meta = P::meta();
    let n_kept = P::init().len() as u64;
    let n_pruned = meta.init_pruned.len();
    let mut runs = Vec::new();
    let mut kept = 0u64;
    let mut pruned = vec![false; n_pruned];
    for r in meta.init_order.runs() {
        match r {
            InitRun::Kept(n) => {
                let n = n.min(n_kept - kept);
                kept += n;
                runs.push(InitRun::Kept(n));
            }
            InitRun::Pruned(j) if j < n_pruned && !pruned[j] => {
                pruned[j] = true;
                runs.push(r);
            }
            InitRun::Pruned(_) => runs.push(InitRun::Skipped(1)),
            InitRun::Skipped(_) | InitRun::ViewRepeat(_) => runs.push(r),
        }
    }
    if kept < n_kept {
        runs.push(InitRun::Kept(n_kept - kept));
    }
    runs.extend((0..n_pruned).filter(|&j| !pruned[j]).map(InitRun::Pruned));
    let total: u64 = runs.iter().map(|r| r.len()).sum();
    let exact = meta.init_order.known() || total == meta.init_generated;
    let mut out = Vec::new();
    let (mut generated, mut idx) = (0u64, 0usize);
    let count = |g: u64| if exact { g } else { meta.init_generated };
    for r in runs {
        match r {
            InitRun::Kept(n) => {
                for _ in 0..n {
                    generated += 1;
                    out.push((Met::Kept(idx), count(generated)));
                    idx += 1;
                }
            }
            InitRun::Pruned(j) => {
                generated += 1;
                out.push((Met::Pruned(j), count(generated)));
            }
            InitRun::Skipped(n) if n > 0 => {
                generated += n;
                out.push((Met::Skipped, count(generated)));
            }
            InitRun::ViewRepeat(n) if n > 0 => {
                generated += n;
                out.push((Met::ViewRepeat, count(generated)));
            }
            InitRun::Skipped(_) | InitRun::ViewRepeat(_) => {}
        }
    }
    out
}

/// Where a state comes among Init's: the states TLC generated and found through it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Placed {
    pub generated: u64,
    pub distinct: u64,
}

impl Placed {
    /// Records TLC's totals here, which it prints closing a run that stopped on an error
    /// computing the initial states
    pub(crate) fn record(self) {
        crate::progress::stopped_in_init(self.generated, self.distinct);
    }
}

/// Where the kept state `s`-th to bring a new fingerprint (`fp`) comes, as TLC adds a state
/// to its visited set only the first time it finds its fingerprint
pub(crate) fn place_distinct<P: Spec>(s: usize, fp: impl Fn(&P::St) -> u64) -> Option<Placed> {
    let init = P::init();
    let mut seen = HashSet::new();
    for (m, generated) in steps::<P>() {
        if let Met::Kept(i) = m
            && seen.insert(fp(&init[i]))
            && seen.len() == s + 1
        {
            return Some(Placed { generated, distinct: seen.len() as u64 });
        }
    }
    None
}

/// Where the kept state at index `i` of `Spec::init` comes
pub(crate) fn place_index<P: Spec>(i: usize) -> Option<Placed> {
    let init = P::init();
    let mut seen = HashSet::new();
    for (m, generated) in steps::<P>() {
        if let Met::Kept(k) = m {
            seen.insert(P::fingerprint(&init[k]));
            if k == i {
                return Some(Placed { generated, distinct: seen.len() as u64 });
            }
        }
    }
    None
}

/// Where the first pruned initial state in Init's order that fails comes, by its code in
/// `codes` (the model's `init_pruned`, or none where the pruned states go unchecked): an
/// invariant, and with `props` a PROPERTY's initial predicate, which only the liveness pass
/// checks
pub(crate) fn first_pruned<P: Spec>(codes: &[u32], props: bool) -> Option<Placed> {
    let init = P::init();
    let mut seen = HashSet::new();
    for (m, generated) in steps::<P>() {
        match m {
            Met::Kept(i) => {
                seen.insert(P::fingerprint(&init[i]));
            }
            Met::Pruned(j) if j < codes.len() => {
                let fail = PrunedFail::parse::<P>(codes[j]);
                let counts = match fail {
                    PrunedFail::Invariant(_) => true,
                    PrunedFail::Property { .. } => props,
                    PrunedFail::Truncated => false,
                };
                if counts {
                    return Some(Placed { generated, distinct: seen.len() as u64 });
                }
            }
            Met::Pruned(_) | Met::Skipped | Met::ViewRepeat => {}
        }
    }
    None
}

/// The first initial state that fails an invariant in TLC's order, kept or pruned, with its
/// `invariants_hold` code and where it comes; TLC checks a kept state only the first time it
/// finds its fingerprint
pub(crate) fn first_invariant_failure<P: Spec>() -> Option<(u32, Placed)> {
    let init = P::init();
    let codes = P::meta().init_pruned;
    let mut seen = HashSet::new();
    for (m, generated) in steps::<P>() {
        match m {
            Met::Kept(i) => {
                let s = &init[i];
                if seen.insert(P::fingerprint(s)) {
                    let c = P::invariants_hold(s);
                    if c != 0 {
                        return Some((c, Placed { generated, distinct: seen.len() as u64 }));
                    }
                }
            }
            Met::Pruned(j) => {
                if let PrunedFail::Invariant(c) = PrunedFail::parse::<P>(codes[j]) {
                    return Some((c, Placed { generated, distinct: seen.len() as u64 }));
                }
            }
            Met::Skipped | Met::ViewRepeat => {}
        }
    }
    None
}

/// How the first initial predicate that fails does: `None` when all hold
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Predicate {
    /// The predicate at this index of `live.init` is false
    False,
    /// Evaluating the state atom of this 1-based code raised an error
    Raised(u32),
}

/// The PROPERTIES' initial predicates on `s` alone, as TLC checks them in turn after the
/// invariants, stopping at the first that is false or raises; `None` once all hold, and an
/// error from a model that cannot evaluate them alone
fn predicates<P: Spec>(s: &P::St, bits: &mut [u64]) -> Result<Option<Predicate>> {
    let live = &P::meta().live;
    if live.init.is_empty() {
        return Ok(None);
    }
    bits.fill(0);
    let Some(e) = P::live_init(s, bits) else {
        bail!(
            "the model cannot check the PROPERTIES' initial predicates alone, which TLC checks on the initial state that raised a liveness atom's error as it computes Init again; regenerate the model with this warpspec"
        );
    };
    for &(_, a) in live.init {
        if e == a + 1 {
            return Ok(Some(Predicate::Raised(e)));
        }
        if bits[a as usize / 64] >> (a % 64) & 1 == 0 {
            return Ok(Some(Predicate::False));
        }
    }
    Ok(None)
}

/// Stops the run as TLC stops once the initial state `at` raised the error of tableau atom
/// `atom` (1-based) as TLC added it to the liveness graph. TLC prints the error, then computes
/// Init again to find the expression that raised it (`ModelChecker.modelCheck`), counting the
/// states generated from 0, with every check forced: each state's invariants and initial
/// predicates as it comes, the pruned ones and the ones it found already included, and the
/// tableau's atoms of each kept state it had not yet found. A false check there ends the
/// replay, and the run stops on the atom's error (TLC's exit 255); an error there, as a state's
/// atom, invariant or initial predicate raises or as Init raises after its last state, is the
/// run's error (TLC's exit 75). The run stops on the atom's error too where the replay ends
/// with nothing false or raised
pub(crate) fn replay_after_atom_error<P: Spec>(at: &P::St, atom: u32) -> Result<()> {
    let init = P::init();
    let codes = P::meta().init_pruned;
    let steps = steps::<P>();
    let at_fp = P::fingerprint(at);
    let words = P::meta().live.state_atoms.div_ceil(64).max(1);
    let mut bits = vec![0u64; words];
    // TLC's visited set as the first pass left it: each kept state up to `at`, the first
    // with a new fingerprint each
    let mut seen = HashSet::new();
    for &(m, _) in &steps {
        if let Met::Kept(i) = m {
            let fp = P::fingerprint(&init[i]);
            if seen.insert(fp) && fp == at_fp {
                break;
            }
        }
    }
    let nested_atom = |code: u32| bail!("checker error: {INIT_EVAL_ERROR}: error evaluating liveness atom {}", atom_name::<P>(0, code));
    // how the replay ends on a failed invariant: false ends it on the atom's error, and an
    // error raised is the run's, as a value outside the encoding is warpspec's
    let invariant = |code: u32| -> Result<()> {
        match InvFailure::parse::<P>(code)? {
            InvFailure::EvalError(n) => bail!("checker error: error evaluating invariant {n}{INIT_SUFFIX}"),
            InvFailure::Violated(_) => atom_error::<P>(0, atom, false),
            f @ InvFailure::Overflow(_) => bail!("checker error: {f}"),
        }
    };
    // the states each first reached and checked in this replay, whose forced checks again
    // give what they gave
    let mut checked: HashSet<&[u64]> = HashSet::new();
    for &(m, generated) in &steps {
        let stop = |distinct: usize| Placed { generated, distinct: distinct as u64 }.record();
        match m {
            Met::Kept(i) => {
                let s = &init[i];
                if seen.insert(P::fingerprint(s)) {
                    bits.fill(0);
                    let e = P::live_state(s, true, &mut bits);
                    let bit = |a: u32| bits[a as usize / 64] >> (a % 64) & 1 == 1;
                    match InitFailure::of::<P>(e, || P::invariants_hold(s), bit) {
                        None => {}
                        Some(InitFailure::Found(a) | InitFailure::PropertyError(a)) => {
                            stop(seen.len());
                            return nested_atom(a);
                        }
                        Some(InitFailure::Invariant(c)) => {
                            stop(seen.len());
                            return invariant(c);
                        }
                        Some(InitFailure::Property(_)) => {
                            stop(seen.len());
                            return atom_error::<P>(0, atom, false);
                        }
                    }
                    checked.insert(s.as_ref());
                } else if checked.insert(s.as_ref()) {
                    // found before, so TLC adds nothing, but forces its checks
                    let c = P::invariants_hold(s);
                    if c != 0 {
                        stop(seen.len());
                        return invariant(c);
                    }
                    match predicates::<P>(s, &mut bits)? {
                        None => {}
                        Some(Predicate::Raised(a)) => {
                            stop(seen.len());
                            return nested_atom(a);
                        }
                        Some(Predicate::False) => {
                            stop(seen.len());
                            return atom_error::<P>(0, atom, false);
                        }
                    }
                }
            }
            Met::Pruned(j) => match PrunedFail::parse::<P>(codes[j]) {
                PrunedFail::Invariant(c) => {
                    stop(seen.len());
                    return invariant(c);
                }
                PrunedFail::Property { k, error } => {
                    stop(seen.len());
                    return match error {
                        Some(_) => nested_atom(P::meta().live.init[k].1 + 1),
                        None => atom_error::<P>(0, atom, false),
                    };
                }
                PrunedFail::Truncated => {}
            },
            Met::Skipped => {}
            Met::ViewRepeat => bail!(
                "TLC computes Init again after a liveness atom's error on an initial state, checking the initial states whose VIEW repeats an earlier one's, which this model does not keep, so warpspec cannot tell how that replay ends"
            ),
        }
    }
    Placed { generated: P::meta().init_generated, distinct: seen.len() as u64 }.record();
    init_eval_error::<P>()?;
    atom_error::<P>(0, atom, false)
}
