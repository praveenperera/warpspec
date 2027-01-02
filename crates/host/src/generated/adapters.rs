//! Models that change how another is keyed: [`Wide`] gives one 128-bit keys, and [`Narrow`] runs
//! only what needs 64-bit keys

use super::*;

/// A computation that only a model keyed on the 64-bit fingerprint runs, such as the compact
/// set, the spill tier and the coloring liveness pass, which hold 64-bit keys. A model runs it
/// through [`Spec::narrow`], which a model keyed on 128 bits answers with None
pub trait Narrow<P: Spec> {
    type Out;
    fn run(self) -> Self::Out
    where
        P: Spec<Fp = u64>;
}

/// The model `P` keyed on 128-bit fingerprints (`--fp128`): `P::fingerprint` beside
/// `P::fingerprint_hi`. It behaves exactly as `P` does but for the key its sets hold, so a
/// 64-bit collision that would merge two states keeps them apart
pub struct Wide<P>(std::marker::PhantomData<P>);

impl<P: Spec> Spec for Wide<P> {
    const W: usize = P::W;
    const LIVE: bool = P::LIVE;
    type St = P::St;
    type Fp = Fp128;

    fn words() -> usize {
        P::words()
    }

    fn meta() -> &'static SpecMeta {
        P::meta()
    }

    fn init() -> &'static [Self::St] {
        P::init()
    }

    fn unkeyed_init() -> Vec<warpspec_abi::wire::claim::UnkeyedInit> {
        P::unkeyed_init()
    }

    fn load(w: &[u64]) -> Self::St {
        P::load(w)
    }

    #[inline(always)]
    fn successors<K: GenSink<Self::St>>(s: &Self::St, inline: bool, sink: &mut K) -> u32 {
        P::successors(s, inline, sink)
    }

    #[inline(always)]
    fn invariants_hold(s: &Self::St) -> u32 {
        P::invariants_hold(s)
    }

    fn invariant_failures(s: &Self::St, f: &mut dyn FnMut(u32)) {
        P::invariant_failures(s, f)
    }

    #[inline(always)]
    fn fingerprint(s: &Self::St) -> u64 {
        P::fingerprint(s)
    }

    fn fp128_support() -> Result<()> { P::fp128_support() }

    #[inline(always)]
    fn fingerprint_hi(s: &Self::St) -> u64 {
        P::fingerprint_hi(s)
    }

    #[inline(always)]
    fn fp(s: &Self::St) -> Fp128 {
        // a 128-bit slot whose high word is 0 reads as one an insert has not published yet, so
        // a model whose second hash broke its contract would hang a probe; 0 takes 1's place, as
        // the generated hash's own `if h == 0 { 1 }` does
        Fp128 { lo: P::fingerprint(s), hi: P::fingerprint_hi(s).max(1) }
    }

    fn narrow<V: Narrow<Self>>(_: V) -> Option<V::Out> {
        None
    }

    const STANDARD_SLOT_HASH: bool = P::STANDARD_SLOT_HASH;

    #[inline(always)]
    fn slot_of(fp: u64, cap: u64) -> u64 {
        P::slot_of(fp, cap)
    }

    fn live_state(s: &Self::St, init: bool, out: &mut [u64]) -> u32 {
        P::live_state(s, init, out)
    }

    fn live_step(s: &Self::St, t: &Self::St, real: bool, out: &mut [u64]) -> u32 {
        P::live_step(s, t, real, out)
    }

    fn live_tableau(s: &Self::St, out: &mut [u64]) -> u32 {
        P::live_tableau(s, out)
    }

    fn live_init(s: &Self::St, out: &mut [u64]) -> Option<u32> {
        P::live_init(s, out)
    }

    fn step_fault(s: &Self::St, t: &Self::St) -> u32 {
        P::step_fault(s, t)
    }

    fn compiled_on_demand() -> core::time::Duration {
        P::compiled_on_demand()
    }

    fn atom_fault(s: &Self::St, t: &Self::St, k: u32) -> u32 {
        P::atom_fault(s, t, k)
    }

    fn decode_var(s: &Self::St, i: usize) -> Result<trace::Val> {
        P::decode_var(s, i)
    }

    fn fmt_var(s: &Self::St, i: usize, out: &mut String) -> Result<()> {
        P::fmt_var(s, i, out)
    }

    fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
        P::traced_successors(s, f)
    }

    fn ordered_builds(s: &Self::St, visit: &mut dyn FnMut(OrderedBuild<'_, Self::St>) -> bool) -> OrderedWalk {
        P::ordered_builds(s, visit)
    }

    fn lean_builds<F: FnMut(u32, u32, BuildOutcome, &Self::St) -> bool>(s: &Self::St, visit: &mut F) -> OrderedWalk {
        P::lean_builds(s, visit)
    }

    fn traced_pruned(s: &Self::St, f: &mut dyn FnMut(u32, u32, &[u64])) {
        P::traced_pruned(s, f)
    }

    fn decode_pruned_var(s: &Self::St, k: u32, it: &[u64], i: usize) -> Result<trace::Val> {
        P::decode_pruned_var(s, k, it, i)
    }

    fn decode_init_pruned_var(j: usize, i: usize) -> Result<trace::Val> {
        P::decode_init_pruned_var(j, i)
    }

    fn fmt_pruned_var(s: &Self::St, k: u32, it: &[u64], i: usize, out: &mut String) -> Result<()> {
        P::fmt_pruned_var(s, k, it, i, out)
    }

    fn fmt_init_pruned_var(j: usize, i: usize, out: &mut String) -> Result<()> {
        P::fmt_init_pruned_var(j, i, out)
    }

    fn overflow_action(s: &Self::St, checks: crate::trace::PrunedChecks) -> Option<OverflowAction> {
        P::overflow_action(s, checks)
    }

    fn next_overflow_action(s: &Self::St, checks: crate::trace::PrunedChecks) -> NextOverflow {
        P::next_overflow_action(s, checks)
    }

    fn decode_overflow_var(s: &Self::St, checks: crate::trace::PrunedChecks, i: usize) -> Result<trace::Val> {
        P::decode_overflow_var(s, checks, i)
    }
}

/// The error a mode that keeps 64-bit keys stops a `--fp128` run with, before it searches
pub(crate) fn fp128_refused(mode: &str) -> Report {
    Report::new(crate::HostStop::usage(
        format!("--fp128 keys the visited set on 128-bit fingerprints, which {mode} cannot hold: it keeps 64-bit keys"),
        Some("rerun without --fp128"),
    ))
}

/// Forwards a generated module's `Sink` calls to a `GenSink`
pub struct Adapter<'a, K>(pub &'a mut K);

/// Forwards a generated module's `trace::Visit` calls to a `trace::Builder`
pub struct Visitor(pub trace::Builder);

/// The outcome of a generated decoder, including the unit return of packed fixtures
pub trait DecodeStatus {
    /// Fail before the builder can mistake a decode error for an unprintable value
    fn check(self) -> Result<()>;
}

impl DecodeStatus for () {
    fn check(self) -> Result<()> { Ok(()) }
}

impl<E: std::error::Error + Send + Sync + 'static> DecodeStatus for Result<(), E> {
    fn check(self) -> Result<()> {
        self.map_err(Report::new)
    }
}

impl Visitor {
    /// Build one trace value only after its decoder succeeds
    pub fn decode<S: DecodeStatus>(decode: impl FnOnce(&mut Self) -> S) -> Result<trace::Val> {
        let mut visitor = Self(trace::Builder::default());
        decode(&mut visitor).check()?;
        visitor.0.finish()
    }
}
