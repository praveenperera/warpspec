//! `live_state` and `live_step`: the liveness pass's atoms, which set one bit per atom that
//! holds in a state or on a step, and, under a VIEW, `live_tableau`, the tableaux's atoms alone
//!
//! Only a model whose PROPERTIES need the liveness pass has them, and only that pass calls
//! them, so they are compiled apart from [`crate::CompiledModel`], as the generated Rust
//! model's `live` module keeps them apart from its search

use warpspec_lir::ir::{Int, Liveness, Pass, Ty};
use warpspec_lir::{VerifiedModule, opt};

use crate::Error;
use std::ffi::c_void;

use crate::image::{Code, Export, Image};

/// The optional export that tells the `[][A]_v` conjuncts' errors apart
const FAULT: &str = "live_step_fault";
/// The optional export that evaluates the PROPERTIES' initial predicates alone
const INIT: &str = "live_init";
/// The optional export that tells one atom's errors apart
const ATOM_FAULT: &str = "live_atom_fault";
/// The export, under a VIEW, that evaluates the tableaux's state atoms alone
const TABLEAU: &str = "live_tableau";

/// `live_state(ctx, s, init, out)`: sets bit k of `out` when state atom k holds in `s`, an
/// initial state when `init` is set; returns 0, or 1 + the index of an atom whose evaluation
/// failed. `ctx` is ignored, so the code itself is the model ABI's table entry
pub type LiveStateFn = unsafe extern "C" fn(*mut c_void, *const u64, bool, *mut u64) -> u32;
/// `live_step(ctx, s, t, real, out)`: sets bit k of `out` when step atom k holds on `s -> t`, a
/// transition Next generated when `real` is set; returns as [`LiveStateFn`]
pub type LiveStepFn =
    unsafe extern "C" fn(*mut c_void, *const u64, *const u64, bool, *mut u64) -> u32;
/// `live_step_fault(ctx, s, t)`: the `FAULT_*` code of the first check that fails among the
/// PROPERTY's `[][A]_v` conjuncts on `s -> t`, or 0; `ctx` is ignored, as [`LiveStateFn`]'s
pub type LiveStepFaultFn = unsafe extern "C" fn(*mut c_void, *const u64, *const u64) -> u32;
/// `live_init(ctx, s, out)`: sets bit k of `out` for the state atom k of each PROPERTY's
/// initial predicate that holds in `s`, evaluating no other atom; returns as
/// [`LiveStateFn`]. `ctx` is ignored, as [`LiveStateFn`]'s
pub type LiveInitFn = unsafe extern "C" fn(*mut c_void, *const u64, *mut u64) -> u32;
/// `live_atom_fault(ctx, s, t, k)`: the `FAULT_*` code of the first check that fails in atom
/// `k`, the state atoms counted first: a state atom on `s`, a step atom on `s -> t`; 0 when
/// none does. `ctx` is ignored, as [`LiveStateFn`]'s
pub type LiveAtomFaultFn = unsafe extern "C" fn(*mut c_void, *const u64, *const u64, u32) -> u32;
/// `live_tableau(ctx, s, out)`: sets bit k of `out` for each state atom k the tableaux read
/// that holds in `s`, evaluating no other atom; returns as [`LiveStateFn`] on a state that is
/// not initial. `ctx` is ignored, as [`LiveStateFn`]'s
pub type LiveTableauFn = unsafe extern "C" fn(*mut c_void, *const u64, *mut u64) -> u32;

/// A model's liveness atoms, compiled to native code
pub struct LiveModel {
    _code: Code,
    words: usize,
    state_words: usize,
    step_words: usize,
    state: LiveStateFn,
    step: LiveStepFn,
    step_fault: Option<LiveStepFaultFn>,
    init: Option<LiveInitFn>,
    atom_fault: Option<LiveAtomFaultFn>,
    tableau: Option<LiveTableauFn>,
}

// SAFETY: as CompiledModel's: the code is immutable once finalized
unsafe impl Send for LiveModel {}
unsafe impl Sync for LiveModel {}

/// A model's liveness atoms compiled to relocatable native code and not yet loaded, as
/// [`crate::ModelImage`] is the search's
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiveImage {
    image: Image,
    words: usize,
    state_words: usize,
    step_words: usize,
}

impl LiveImage {
    /// Compiles `m`'s liveness atoms; `None` for a model whose PROPERTIES need no liveness
    /// pass, and an error for one whose atoms did not lower, so a caller never runs the
    /// search without the checks the PROPERTIES ask for. The code of a model with an
    /// interned-value arena loads only against its search's ([`Self::load_in`])
    pub fn compile(m: &VerifiedModule) -> Result<Option<Self>, Error> {
        let live = match &m.live {
            Liveness::Off => return Ok(None),
            Liveness::Unsupported(why) => {
                return Err(Error::new(
                    "live",
                    format!("the liveness atoms did not lower: {why}"),
                ));
            }
            Liveness::Lowered(l) => l,
        };
        let words = |n: u64| Ty::Array(Box::new(Ty::Int(Int::U64)), n);
        let state = words(m.meta.words);
        let (sw, ew) = (live.state_words(), live.step_words());
        for (name, want) in [
            (
                "live_state",
                vec![
                    (Pass::Ref, state.clone()),
                    (Pass::Value, Ty::Bool),
                    (Pass::RefMut, words(sw)),
                ],
            ),
            (
                "live_step",
                vec![
                    (Pass::Ref, state.clone()),
                    (Pass::Ref, state.clone()),
                    (Pass::Value, Ty::Bool),
                    (Pass::RefMut, words(ew)),
                ],
            ),
        ] {
            let f = live
                .funcs
                .iter()
                .find(|f| f.name == name)
                .ok_or_else(|| Error::new(name, "the model has no such function"))?;
            let got: Vec<(Pass, Ty)> = f
                .params
                .iter()
                .map(|p| Some((p.pass, f.locals.get(p.local.0 as usize)?.ty.clone())))
                .collect::<Option<_>>()
                .ok_or_else(|| Error::new(name, "a parameter local undeclared"))?;
            if f.sink || f.ret != Ty::Int(Int::U32) || got != want {
                return Err(Error::new(
                    name,
                    "not the signature the liveness pass calls",
                ));
            }
        }

        let fault = live.funcs.iter().find(|f| f.name == "live_step_fault");
        if let Some(f) = fault {
            let got: Vec<(Pass, Ty)> = f
                .params
                .iter()
                .map(|p| Some((p.pass, f.locals.get(p.local.0 as usize)?.ty.clone())))
                .collect::<Option<_>>()
                .ok_or_else(|| Error::new("live_step_fault", "a parameter local undeclared"))?;
            if f.sink
                || f.ret != Ty::Int(Int::U32)
                || got != [(Pass::Ref, state.clone()), (Pass::Ref, state.clone())]
            {
                return Err(Error::new(
                    "live_step_fault",
                    "not the signature the liveness pass calls",
                ));
            }
        }
        // `live_init` and `live_tableau` both read one state and write the state atoms' bits
        let one_state = |name: &'static str| -> Result<bool, Error> {
            let Some(f) = live.funcs.iter().find(|f| f.name == name) else {
                return Ok(false);
            };
            let got: Vec<(Pass, Ty)> = f
                .params
                .iter()
                .map(|p| Some((p.pass, f.locals.get(p.local.0 as usize)?.ty.clone())))
                .collect::<Option<_>>()
                .ok_or_else(|| Error::new(name, "a parameter local undeclared"))?;
            if f.sink
                || f.ret != Ty::Int(Int::U32)
                || got != [(Pass::Ref, state.clone()), (Pass::RefMut, words(sw))]
            {
                return Err(Error::new(
                    name,
                    "not the signature the liveness pass calls",
                ));
            }
            Ok(true)
        };
        let init = one_state(INIT)?;
        let tableau = one_state(TABLEAU)?;
        let atom_fault = live.funcs.iter().find(|f| f.name == ATOM_FAULT);
        if let Some(f) = atom_fault {
            let got: Vec<(Pass, Ty)> = f
                .params
                .iter()
                .map(|p| Some((p.pass, f.locals.get(p.local.0 as usize)?.ty.clone())))
                .collect::<Option<_>>()
                .ok_or_else(|| Error::new(ATOM_FAULT, "a parameter local undeclared"))?;
            if f.sink
                || f.ret != Ty::Int(Int::U32)
                || got
                    != [
                        (Pass::Ref, state.clone()),
                        (Pass::Ref, state.clone()),
                        (Pass::Value, Ty::Int(Int::U32)),
                    ]
            {
                return Err(Error::new(
                    ATOM_FAULT,
                    "not the signature the liveness pass calls",
                ));
            }
        }
        let mut exports = vec![Export::abi("live_state"), Export::abi("live_step")];
        if fault.is_some() {
            exports.push(Export::abi(FAULT));
        }
        if init {
            exports.push(Export::abi(INIT));
        }
        if tableau {
            exports.push(Export::abi(TABLEAU));
        }
        if atom_fault.is_some() {
            exports.push(Export::abi(ATOM_FAULT));
        }

        // the atoms are ordinary functions of a module without a liveness pass of its own
        let mut with = m.module().clone();
        with.funcs.extend(live.funcs.iter().cloned());
        with.live = Liveness::Off;
        // a model that calls the runtime has no liveness pass, which the generator refuses
        // the atoms call few of the model's functions, so the rest is not optimized again
        let names: Vec<&str> = exports.iter().map(|e| e.name).collect();
        let image = Image::compile(&opt::optimize_reachable(&with, &names), &exports, false)?;
        Ok(Some(LiveImage {
            image,
            words: m.meta.words as usize,
            state_words: sw as usize,
            step_words: ew as usize,
        }))
    }

    /// Maps the code executable, for a model without an interned-value arena
    pub fn load(&self) -> Result<LiveModel, Error> {
        self.load_in(&crate::Hosts::default())
    }

    /// Maps the code executable against `hosts`, whose arena, for a model that has one, must be
    /// the one its search was loaded against, as only that arena reads its states' handles
    pub fn load_in(&self, hosts: &crate::Hosts) -> Result<LiveModel, Error> {
        let jit = self.image.load(hosts)?;
        // SAFETY: the signatures `compile` checked are the ones the image compiled these
        // functions with: a reference is a pointer, a bool an i8, a u32 an i32; an image read
        // back from disk is this build's (`wscode`)
        let (state, step) = unsafe {
            (
                std::mem::transmute::<*const u8, LiveStateFn>(jit.ptr("live_state")?),
                std::mem::transmute::<*const u8, LiveStepFn>(jit.ptr("live_step")?),
            )
        };
        // SAFETY: as above; the image exports it only when `compile` checked its signature
        let step_fault = jit
            .has(FAULT)
            .then(|| jit.ptr(FAULT))
            .transpose()?
            .map(|p| unsafe { std::mem::transmute::<*const u8, LiveStepFaultFn>(p) });
        // SAFETY: as above
        let init = jit
            .has(INIT)
            .then(|| jit.ptr(INIT))
            .transpose()?
            .map(|p| unsafe { std::mem::transmute::<*const u8, LiveInitFn>(p) });
        // SAFETY: as above
        let atom_fault = jit
            .has(ATOM_FAULT)
            .then(|| jit.ptr(ATOM_FAULT))
            .transpose()?
            .map(|p| unsafe { std::mem::transmute::<*const u8, LiveAtomFaultFn>(p) });
        // SAFETY: as above
        let tableau = jit
            .has(TABLEAU)
            .then(|| jit.ptr(TABLEAU))
            .transpose()?
            .map(|p| unsafe { std::mem::transmute::<*const u8, LiveTableauFn>(p) });
        Ok(LiveModel {
            _code: jit.code,
            words: self.words,
            state_words: self.state_words,
            step_words: self.step_words,
            state,
            step,
            step_fault,
            init,
            atom_fault,
            tableau,
        })
    }

    pub(crate) fn parts(&self) -> (&Image, [usize; 3]) {
        (&self.image, [self.words, self.state_words, self.step_words])
    }

    pub(crate) fn from_parts(image: Image, [words, state_words, step_words]: [usize; 3]) -> Self {
        LiveImage {
            image,
            words,
            state_words,
            step_words,
        }
    }
}

impl LiveModel {
    /// Compiles `m`'s liveness atoms and loads them, as [`LiveImage::compile`] says. A model
    /// with an interned-value arena is refused, as only its search's arena reads its states'
    /// handles ([`Self::compile_with`])
    pub fn compile(m: &VerifiedModule) -> Result<Option<Self>, Error> {
        if m.intern.is_some() {
            return Err(Error::new(
                "module",
                "the model's states hold handles into its search's arena, which compile_with takes",
            ));
        }
        Self::compile_with(m, &crate::Hosts::default())
    }

    /// [`Self::compile`] loaded against `hosts`, whose arena is the one the model's search was
    /// loaded against, for a model that has one
    pub fn compile_with(m: &VerifiedModule, hosts: &crate::Hosts) -> Result<Option<Self>, Error> {
        LiveImage::compile(m)?.map(|i| i.load_in(hosts)).transpose()
    }

    /// u64 words of state atom bits `live_state` writes, one at least
    pub fn state_words(&self) -> usize {
        self.state_words
    }

    /// u64 words of step atom bits `live_step` writes, one at least
    pub fn step_words(&self) -> usize {
        self.step_words
    }

    /// The raw functions, valid while `self` lives. Each reads `words` words per state and
    /// ors its bits into `state_words` or `step_words` words at `out`, which the caller zeroes
    pub fn entry_points(&self) -> (LiveStateFn, LiveStepFn) {
        (self.state, self.step)
    }

    /// The raw `live_step_fault`, valid while `self` lives, for a model whose PROPERTY's
    /// `[][A]_v` conjuncts tell their errors apart
    pub fn step_fault_entry(&self) -> Option<LiveStepFaultFn> {
        self.step_fault
    }

    /// The raw `live_init`, valid while `self` lives, for a model whose `live` module
    /// evaluates the PROPERTIES' initial predicates alone
    pub fn init_entry(&self) -> Option<LiveInitFn> {
        self.init
    }

    /// The raw `live_atom_fault`, valid while `self` lives, for a model whose `live` module
    /// tells one atom's errors apart
    pub fn atom_fault_entry(&self) -> Option<LiveAtomFaultFn> {
        self.atom_fault
    }

    /// The raw `live_tableau`, valid while `self` lives, for a model with a VIEW whose
    /// tableaux read state atoms
    pub fn tableau_entry(&self) -> Option<LiveTableauFn> {
        self.tableau
    }

    /// Ors the state atoms the tableaux read that hold in `s` into `out`, evaluating no other
    /// atom; None for a model without `live_tableau`, else as [`LiveModel::live_state`]
    pub fn live_tableau(&self, s: &[u64], out: &mut [u64]) -> Option<u32> {
        assert_eq!(s.len(), self.words, "a state of the model's width");
        assert_eq!(out.len(), self.state_words, "a word per 64 state atoms");
        // SAFETY: `s` holds one state and `out` every state atom's bit
        self.tableau
            .map(|f| unsafe { f(std::ptr::null_mut(), s.as_ptr(), out.as_mut_ptr()) })
    }

    /// The `FAULT_*` code of the first check that fails in atom `k`, the state atoms counted
    /// first, on `s` or the step `s -> t`; 0 when none does or the model has no
    /// `live_atom_fault`
    pub fn atom_fault(&self, s: &[u64], t: &[u64], k: u32) -> u32 {
        assert_eq!(s.len(), self.words, "a state of the model's width");
        assert_eq!(t.len(), self.words, "a state of the model's width");
        // SAFETY: `s` and `t` each hold one state
        self.atom_fault.map_or(0, |f| unsafe {
            f(std::ptr::null_mut(), s.as_ptr(), t.as_ptr(), k)
        })
    }

    /// The `FAULT_*` code of the first check that fails among the PROPERTY's `[][A]_v`
    /// conjuncts on `s -> t`; 0 when none does or the model has no `live_step_fault`
    pub fn step_fault(&self, s: &[u64], t: &[u64]) -> u32 {
        assert_eq!(s.len(), self.words, "a state of the model's width");
        assert_eq!(t.len(), self.words, "a state of the model's width");
        // SAFETY: `s` and `t` each hold one state
        self.step_fault.map_or(0, |f| unsafe {
            f(std::ptr::null_mut(), s.as_ptr(), t.as_ptr())
        })
    }

    /// Ors the state atoms that hold in `s` into `out`; 0, or 1 + the atom whose evaluation
    /// failed
    pub fn live_state(&self, s: &[u64], init: bool, out: &mut [u64]) -> u32 {
        assert_eq!(s.len(), self.words, "a state of the model's width");
        assert_eq!(out.len(), self.state_words, "a word per 64 state atoms");
        // SAFETY: `s` holds one state and `out` every state atom's bit
        unsafe { (self.state)(std::ptr::null_mut(), s.as_ptr(), init, out.as_mut_ptr()) }
    }

    /// Ors the step atoms that hold on `s -> t` into `out`; as [`LiveModel::live_state`]
    pub fn live_step(&self, s: &[u64], t: &[u64], real: bool, out: &mut [u64]) -> u32 {
        assert_eq!(s.len(), self.words, "a state of the model's width");
        assert_eq!(t.len(), self.words, "a state of the model's width");
        assert_eq!(out.len(), self.step_words, "a word per 64 step atoms");
        // SAFETY: `s` and `t` hold one state each and `out` every step atom's bit
        unsafe {
            (self.step)(
                std::ptr::null_mut(),
                s.as_ptr(),
                t.as_ptr(),
                real,
                out.as_mut_ptr(),
            )
        }
    }
}
