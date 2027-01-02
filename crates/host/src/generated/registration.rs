//! The [`models!`](crate::models) macro, which implements [`Spec`](crate::generated::Spec) for each
//! generated module, and the defaults it gives constants an older generator does not write

/// The generated module `$name`'s `SYMMETRY`, or false when it has none: an older generator
/// (`WARPSPEC_GEN`) writes no `SYMMETRY`, and its model must still build. A glob import in
/// the inner block shadows the outer default only when the module has the constant
#[doc(hidden)]
#[macro_export]
macro_rules! symmetry_of {
    ($name:ident) => {{
        #[allow(dead_code)]
        const SYMMETRY: bool = false;
        {
            #[allow(unused_imports)]
            use $name::*;
            SYMMETRY
        }
    }};
}

/// Where generated module `$name`'s Init stops ([`InitStop`]): an older generator writes no
/// `INIT_EVAL_ERROR`, and its model must still build. A glob import in the inner block shadows
/// the outer default only when the module has the constant
#[doc(hidden)]
#[macro_export]
macro_rules! init_stop_of {
    ($name:ident) => {{
        #[allow(dead_code)]
        const INIT_EVAL_ERROR: &str = "";
        #[allow(dead_code)]
        const INIT_CONSTRAINT_ERROR: &str = "";
        #[allow(dead_code)]
        const INIT_GENERATION: Option<$crate::generated::InitGeneration> = None;
        {
            #[allow(unused_imports)]
            use $name::*;
            $crate::generated::InitStop::of($name::INIT_ERROR, INIT_EVAL_ERROR, INIT_CONSTRAINT_ERROR, INIT_GENERATION)
        }
    }};
}

/// The `DENSE_KEY_BITS` of generated module `$name`, 0 when it has none: the generator writes
/// it only for a model whose one word is its own key, and the inner block shadows the outer
/// default only when the module has the constant
#[doc(hidden)]
#[macro_export]
macro_rules! dense_key_bits_of {
    ($name:ident) => {{
        #[allow(dead_code)]
        const DENSE_KEY_BITS: u32 = 0;
        {
            #[allow(unused_imports)]
            use $name::*;
            DENSE_KEY_BITS
        }
    }};
}

/// The [`InternHooks`] of generated module `$name`, None unless it defines `INTERN_HOOKS`:
/// the inner block shadows the outer default only when the module has the constant
#[doc(hidden)]
#[macro_export]
macro_rules! intern_of {
    ($name:ident) => {{
        #[allow(dead_code)]
        const INTERN_HOOKS: Option<(
            fn() -> Result<Vec<u8>, ::warpspec_intern::CheckpointError>,
            fn(&[u8]) -> Result<(), String>,
            fn() -> Option<::warpspec_intern::Unanswered>,
        )> = None;
        {
            #[allow(unused_imports)]
            use $name::*;
            const HOOKS: Option<(
                fn() -> Result<Vec<u8>, ::warpspec_intern::CheckpointError>,
                fn(&[u8]) -> Result<(), String>,
                fn() -> Option<::warpspec_intern::Unanswered>,
            )> = INTERN_HOOKS;
            fn read_checkpoint() -> Result<Vec<u8>, $crate::generated::ArenaUnanswered> {
                let (checkpoint, _, _) = HOOKS.expect("only a module's hooks name this function");
                checkpoint().map_err(|why| $crate::generated::ArenaUnanswered::from_checkpoint(&why))
            }
            fn read_unanswered() -> Option<$crate::generated::ArenaUnanswered> {
                let (_, _, unanswered) = HOOKS?;
                unanswered().as_ref().map($crate::generated::ArenaUnanswered::from_intern)
            }
            match HOOKS {
                Some((_, install, _)) => Some($crate::generated::InternHooks {
                    export: read_checkpoint,
                    install,
                    unanswered: read_unanswered,
                }),
                None => None,
            }
        }
    }};
}

/// Compiles each listed generated module (`name => "path/to/model.rs"`, the path relative
/// to the invoking file) as `pub mod name`, implements [`Spec`] for its `Params`, and
/// defines `pub struct Models`, the [`Registry`] of them all. A model that runs TLC's
/// runtime operators is listed with `[runtime]` after its path, and reaches the runtime
/// (`crate::rt`) as `super::ws_rt`. A model listed as `name as "label" => ...` answers to
/// `label` instead of `name`, in [`SpecMeta::name`] and the registry, so a runner can list
/// it under the name a claim request gives it. Only this package's binary invokes it, since
/// it reads this package's `lean` feature
#[macro_export]
macro_rules! models {
    ($($name:ident $(as $label:literal)? => $path:literal $([$rt:ident])?),* $(,)?) => {
        #[allow(unused_imports)]
        use $crate::rt as ws_rt;

        $(
            #[path = $path]
            pub mod $name;

            impl<K: $crate::generated::GenSink<$name::State>> $name::Sink for $crate::generated::Adapter<'_, K> {
                const PRUNED: bool = true;

                fn generated(&mut self) {
                    self.0.generated();
                }

                fn emit(&mut self, s: &$name::State) {
                    self.0.emit(s);
                }

                fn overflow(&mut self) {
                    self.0.overflow();
                }

                fn pruned(&mut self, code: u32) {
                    self.0.pruned(code);
                }
            }

            impl $name::trace::Visit for $crate::generated::Visitor {
                fn int(&mut self, v: i64) {
                    self.0.int(v);
                }

                fn boolean(&mut self, v: bool) {
                    self.0.boolean(v);
                }

                fn string(&mut self, s: &'static str) {
                    self.0.string(s);
                }

                fn model_value(&mut self, name: &'static str) {
                    self.0.model_value(name);
                }

                fn open(&mut self, k: $name::trace::Kind) {
                    self.0.open(match k {
                        $name::trace::Kind::Set => $crate::trace::Kind::Set,
                        $name::trace::Kind::Seq => $crate::trace::Kind::Seq,
                        $name::trace::Kind::Rec => $crate::trace::Kind::Rec,
                        $name::trace::Kind::Fun => $crate::trace::Kind::Fun,
                    });
                }

                fn field(&mut self, name: &'static str) {
                    self.0.field(name);
                }

                fn close(&mut self) {
                    self.0.close();
                }
            }

            impl $crate::generated::Spec for $name::Params {
                const W: usize = $name::W;
                const LIVE: bool = $name::live::ON;
                type St = $name::State;

                fn meta() -> &'static $crate::generated::SpecMeta {
                    static META: $crate::generated::SpecMeta = $crate::generated::SpecMeta {
                        name: $crate::__model_name!($name $($label)?),
                        code: $crate::generated::ModelCode::Generated(include_bytes!($path)),
                        check_deadlock: $name::CHECK_DEADLOCK,
                        symmetry: $crate::symmetry_of!($name),
                        init_generated: $name::INIT_GENERATED,
                        init_error: $crate::init_stop_of!($name),
                        view: $name::VIEW,
                        invariant_names: $name::INVARIANT_NAMES,
                        inv_one_code: $name::INV_ONE_CODE,
                        dense_key_bits: $crate::dense_key_bits_of!($name),
                        var_names: $name::VAR_NAMES,
                        slot_names: $name::SLOT_NAMES,
                        tlc_action_ids: {
                            #[allow(dead_code)]
                            const TLC_ACTION_IDS: &[u32] = &[];
                            {
                                #[allow(unused_imports)]
                                use $name::*;
                                TLC_ACTION_IDS
                            }
                        },
                        init_pruned: $name::INIT_PRUNED,
                        init_replay: $crate::generated::InitReplay::Indexed($name::INIT_AT),
                        pruned_checks: $name::HAS_PRUNED_CHECKS,
                        live: $crate::generated::LiveMeta {
                            on: $name::live::ON,
                            state_atoms: $name::live::STATE_ATOMS,
                            step_atoms: $name::live::STEP_ATOMS,
                            atom_names: $name::live::ATOM_NAMES,
                            fair: $name::live::FAIR,
                            init: $name::live::INIT,
                            action: $name::live::ACTION,
                            checks: $name::live::CHECKS,
                            tableau: Some($name::live::TABLEAU_ATOMS),
                            solutions: $name::live::SOLUTIONS,
                            safety_sinks: $name::live::SAFETY_SINKS,
                        },
                        intern: $crate::intern_of!($name),
                        runtime: $crate::__runtime_meta!($name $($rt)?),
                        labels_each_copy: true,
                    };
                    &META
                }

                fn init() -> &'static [Self::St] {
                    static ONCE: std::sync::OnceLock<Vec<$name::State>> = std::sync::OnceLock::new();
                    $crate::generated::InitTable::states(&$name::INIT, &ONCE)
                }

                fn unkeyed_init() -> Vec<$crate::generated::UnkeyedInit> {
                    #[allow(dead_code)]
                    const UNKEYED_INIT: fn() -> Vec<$crate::generated::UnkeyedInit> = Vec::new;
                    {
                        #[allow(unused_imports)]
                        use $name::*;
                        UNKEYED_INIT()
                    }
                }

                fn load(w: &[u64]) -> Self::St {
                    assert!(w.len() >= $name::W, "a state takes {} words", $name::W);
                    // SAFETY: w holds at least W words, as asserted
                    unsafe { $name::load(w.as_ptr()) }
                }

                fn successors<K: $crate::generated::GenSink<Self::St>>(s: &Self::St, inline: bool, sink: &mut K) -> u32 {
                    let mut a = $crate::generated::Adapter(sink);
                    // the lean feature leaves out the ablation, a second copy of every action;
                    // the cfg is the invoking crate's, which is this package's runner
                    #[cfg(not(feature = "lean"))]
                    if inline {
                        return $name::successors_inline(s, &$name::Params, &mut a);
                    }
                    let _ = inline;
                    $name::successors(s, &$name::Params, &mut a)
                }

                fn invariants_hold(s: &Self::St) -> u32 {
                    $name::invariants_hold(s, &$name::Params)
                }

                fn invariant_failures(s: &Self::St, f: &mut dyn FnMut(u32)) {
                    for k in 1..=$name::INVARIANT_NAMES.len() as u32 {
                        let code = $name::invariant_failed(s, &$name::Params, k);
                        if code != 0 {
                            f(code);
                        }
                        // TLC stops on an invariant it fails to evaluate, so no later one is
                        // checked to outrank that error
                        if code & ($name::INV_EVAL_ERROR | $name::INV_OVERFLOW) != 0 {
                            return;
                        }
                    }
                }

                fn fingerprint(s: &Self::St) -> u64 {
                    $name::fingerprint(s)
                }

                fn fingerprint_hi(s: &Self::St) -> u64 {
                    $name::fingerprint_hi(s)
                }

                type Fp = u64;

                #[inline(always)]
                fn fp(s: &Self::St) -> u64 {
                    $name::fingerprint(s)
                }

                fn narrow<V: $crate::generated::Narrow<Self>>(v: V) -> Option<V::Out> {
                    Some(v.run())
                }

                fn decode_var(s: &Self::St, i: usize) -> $crate::ModelResult<$crate::trace::Val> {
                    $crate::generated::Visitor::decode(|v| $name::trace::var(s, i, v))
                }

                fn fmt_var(s: &Self::St, i: usize, out: &mut String) -> $crate::ModelResult<()> {
                    Ok($name::trace::fmt_var(s, i, out)?)
                }

                fn ordered_builds(
                    s: &Self::St,
                    visit: &mut dyn FnMut($crate::generated::OrderedBuild<'_, Self::St>) -> bool,
                ) -> $crate::generated::OrderedWalk {
                    struct Builds<'a> {
                        visit: &'a mut dyn FnMut($crate::generated::OrderedBuild<'_, $name::State>) -> bool,
                        end: Option<$crate::generated::OrderedWalk>,
                    }
                    impl Builds<'_> {
                        fn malformed(&mut self) -> bool {
                            self.end = Some($crate::generated::OrderedWalk::Malformed);
                            true
                        }
                    }
                    // the ordered walk reports every build as a build event and nothing else
                    impl $name::TraceSink for Builds<'_> {
                        fn trace_kept(&mut self, _: u32, _: u32, _: &$name::State) -> bool {
                            self.malformed()
                        }
                        fn trace_pruned(&mut self, _: u32, _: u32, _: &[u64]) -> bool {
                            self.malformed()
                        }
                        fn trace_overflow(&mut self, _: u32, _: u64, _: bool, _: &[u64]) -> bool {
                            self.malformed()
                        }
                        fn trace_build(&mut self, slot: u32, copies: u32, outcome: u32, code: u32, site: u64, cursor: &[u64], state: &$name::State) -> bool {
                            if copies == 0 {
                                return self.malformed();
                            }
                            match $crate::generated::BuildOutcome::of_event(outcome, code, site) {
                                Some(outcome) => (self.visit)($crate::generated::OrderedBuild { slot, copies, cursor, outcome, state }),
                                None => self.malformed(),
                            }
                        }
                    }
                    impl $crate::generated::MissingOrderedWalk<$name::State> for Builds<'_> {
                        // the full walk names every build of a model without family cursors
                        // only when it reports no pruned or failed build
                        fn without_walk(&mut self, s: &$name::State) -> u32 {
                            struct Kept<'b, 'a>(&'b mut Builds<'a>);
                            impl $name::TraceSink for Kept<'_, '_> {
                                fn trace_kept(&mut self, slot: u32, copies: u32, state: &$name::State) -> bool {
                                    if copies == 0 {
                                        return self.0.malformed();
                                    }
                                    let outcome = $crate::generated::BuildOutcome::Kept;
                                    (self.0.visit)($crate::generated::OrderedBuild { slot, copies, cursor: &[], outcome, state })
                                }
                                fn trace_pruned(&mut self, _: u32, _: u32, _: &[u64]) -> bool {
                                    self.0.end = Some($crate::generated::OrderedWalk::Missing);
                                    true
                                }
                                fn trace_overflow(&mut self, _: u32, _: u64, _: bool, _: &[u64]) -> bool {
                                    self.0.end = Some($crate::generated::OrderedWalk::Missing);
                                    true
                                }
                                fn trace_build(&mut self, _: u32, _: u32, _: u32, _: u32, _: u64, _: &[u64], _: &$name::State) -> bool {
                                    self.0.malformed()
                                }
                            }
                            if $name::trace::FAMILY {
                                self.end = Some($crate::generated::OrderedWalk::Missing);
                                return 0;
                            }
                            $name::traced_successors(s, &mut Kept(self))
                        }
                    }
                    // a model written before the ordered walk existed has none, and its glob
                    // import below then leaves this stand-in in scope
                    #[allow(dead_code)]
                    fn traced_ordered<S: $crate::generated::MissingOrderedWalk<$name::State>>(s: &$name::State, sink: &mut S) -> u32 {
                        sink.without_walk(s)
                    }
                    let ws_s = s;
                    let mut ws_builds = Builds { visit, end: None };
                    let count = {
                        #[allow(unused_imports)]
                        use $name::*;
                        traced_ordered(ws_s, &mut ws_builds)
                    };
                    ws_builds.end.unwrap_or($crate::generated::OrderedWalk::Walked(count))
                }

                fn traced_successors(s: &Self::St, f: &mut dyn FnMut(u32, &Self::St)) {
                    $name::trace::successors(s, f)
                }

                fn traced_pruned(s: &Self::St, f: &mut dyn FnMut(u32, u32, &[u64])) {
                    $name::trace::pruned(s, f)
                }

                fn decode_pruned_var(s: &Self::St, k: u32, it: &[u64], i: usize) -> $crate::ModelResult<$crate::trace::Val> {
                    $crate::generated::Visitor::decode(|v| $name::trace::pruned_var(s, k, it, i, v))
                }

                fn decode_init_pruned_var(j: usize, i: usize) -> $crate::ModelResult<$crate::trace::Val> {
                    $crate::generated::Visitor::decode(|v| $name::trace::init_pruned_var(j, i, v))
                }

                fn fmt_pruned_var(s: &Self::St, k: u32, it: &[u64], i: usize, out: &mut String) -> $crate::ModelResult<()> {
                    Ok($name::trace::fmt_pruned_var(s, k, it, i, out)?)
                }

                fn fmt_init_pruned_var(j: usize, i: usize, out: &mut String) -> $crate::ModelResult<()> {
                    Ok($name::trace::fmt_init_pruned_var(j, i, out)?)
                }

                fn overflow_action(s: &Self::St, checks: $crate::trace::PrunedChecks) -> Option<$crate::generated::OverflowAction> {
                    let mut first: Option<(u32, $crate::generated::Fault, Option<u64>, $crate::generated::Stage)> = None;
                    // a sequence a pruned successor's capacity cut short leaves the encoding
                    // too where the run checked pruned states, as the search counts it, and
                    // the build Next makes first is the one the search met
                    let cuts = checks == $crate::trace::PrunedChecks::Checked;
                    $name::trace::overflows(s, cuts, |slot, code, site, _| {
                        let fault = $crate::generated::Fault::from_code(code).unwrap_or($crate::generated::Fault::Overflow);
                        // the model's NO_SITE, for a check that names none such as the VIEW's
                        let site = (site != u64::MAX).then_some(site);
                        first.get_or_insert((slot, fault, site, $crate::generated::Stage::of_code(code)));
                    });
                    first.map(|(slot, fault, site, stage)| $crate::generated::OverflowAction::Slot { slot, fault, site, stage })
                }

                fn next_overflow_action(s: &Self::St, checks: $crate::trace::PrunedChecks) -> $crate::generated::NextOverflow {
                    let mut first: Option<(u32, $crate::generated::Fault, Option<u64>)> = None;
                    let cuts = checks == $crate::trace::PrunedChecks::Checked;
                    $name::trace::overflows(s, cuts, |slot, code, site, _| {
                        if $crate::generated::Stage::of_code(code).is_pruning() {
                            return;
                        }
                        let fault = $crate::generated::Fault::from_code(code).unwrap_or($crate::generated::Fault::Overflow);
                        let site = (site != u64::MAX).then_some(site);
                        first.get_or_insert((slot, fault, site));
                    });
                    match first {
                        Some((slot, fault, site)) => $crate::generated::NextOverflow::Action($crate::generated::OverflowAction::Slot {
                            slot,
                            fault,
                            site,
                            stage: $crate::generated::Stage::Next,
                        }),
                        None => $crate::generated::NextOverflow::None,
                    }
                }

                fn decode_overflow_var(s: &Self::St, checks: $crate::trace::PrunedChecks, i: usize) -> $crate::ModelResult<$crate::trace::Val> {
                    let mut first: Option<(u32, u32, Vec<u64>)> = None;
                    let cuts = checks == $crate::trace::PrunedChecks::Checked;
                    $name::trace::overflows(s, cuts, |slot, code, _, it| {
                        first.get_or_insert_with(|| (slot, code, it.to_vec()));
                    });
                    match first {
                        Some((slot, code, it)) if $crate::generated::Stage::of_code(code).is_pruning() => {
                            Self::decode_pruned_var(s, slot, &it, i)
                        }
                        _ => Err($crate::ModelError::msg("no CONSTRAINT or ACTION_CONSTRAINT check stopped a successor Next built from the state")),
                    }
                }

                fn slot_of(fp: u64, cap: u64) -> u64 {
                    $name::slot_of(fp, cap)
                }

                fn live_state(s: &Self::St, init: bool, out: &mut [u64]) -> u32 {
                    $name::live::state(s, init, out)
                }

                fn step_fault(s: &Self::St, t: &Self::St) -> u32 {
                    $name::live::step_fault(s, t)
                }

                fn atom_fault(s: &Self::St, t: &Self::St, k: u32) -> u32 {
                    $name::live::atom_fault(s, t, k)
                }

                fn live_step(s: &Self::St, t: &Self::St, real: bool, out: &mut [u64]) -> u32 {
                    $name::live::step(s, t, real, out)
                }

                fn live_tableau(s: &Self::St, out: &mut [u64]) -> u32 {
                    $name::live::tableau(s, out)
                }

                fn live_init(s: &Self::St, out: &mut [u64]) -> Option<u32> {
                    Some($name::live::init(s, out))
                }
            }
        )*

        /// The generated models compiled in
        pub struct Models;

        impl $crate::generated::Registry for Models {
            const NAMES: &'static [&'static str] = &[$($crate::__model_name!($name $($label)?)),*];

            fn with<F: $crate::generated::WithModel>(name: &str, f: F) -> $crate::ModelResult<F::Out> {
                match name {
                    $($crate::__model_name!($name $($label)?) => Ok(f.run::<$name::Params>()),)*
                    other => {
                        // a registry with no models (`models! {}`) never runs `f`
                        ::core::mem::drop(f);
                        Err($crate::generated::unknown_model(other, Self::NAMES))
                    }
                }
            }
        }
    };
}

/// The name a model `models!` lists answers to: the string it gives after `as`, such as the
/// claim request's model a runner binds to, else the module's identifier
#[doc(hidden)]
#[macro_export]
macro_rules! __model_name {
    ($name:ident) => {
        stringify!($name)
    };
    ($name:ident $label:literal) => {
        $label
    };
}

/// The [`SpecMeta::runtime`] of a model `models!` lists, `[runtime]` or not
#[doc(hidden)]
#[macro_export]
macro_rules! __runtime_meta {
    ($name:ident) => {
        None
    };
    ($name:ident runtime) => {
        Some($crate::rt::RuntimeMeta {
            one_worker: $name::RT_ONE_WORKER,
            prints: $name::RT_PRINTS,
            recovery: {
                #[allow(dead_code)]
                const RT_RECOVERY: Option<(usize, bool, &[u32], (bool, bool))> = None;
                {
                    #[allow(unused_imports)]
                    use $name::*;
                    match RT_RECOVERY {
                        Some((seeds, init_reads, through, (constraints, invariants))) => Some($crate::rt::RecoveryEffects {
                            seeds,
                            init_reads,
                            through,
                            checks: $crate::rt::CheckUses { constraints, invariants },
                            revisits: {
                                #[allow(dead_code)]
                                const RT_REVISITS: Option<(&[i64], &[$crate::rt::Tableau])> = None;
                                {
                                    #[allow(unused_imports)]
                                    use $name::*;
                                    match RT_REVISITS {
                                        Some((counters, tableaux)) => Some($crate::rt::Revisits { counters, tableaux }),
                                        None => None,
                                    }
                                }
                            },
                        }),
                        None => None,
                    }
                }
            },
            start: || {
                $name::rt_start();
            },
        })
    };
}
