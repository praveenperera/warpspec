//! `traced_successors`: each successor with the slot that built it, which counterexample traces
//! replay to name every step's action
//!
//! The search never calls it, so it is compiled apart from [`crate::CompiledModel`], only when
//! a trace is wanted. It walks the slot functions every generated model has, `enabled` and
//! `build` (and `cursor_done` for a model whose slots build one successor per value a cursor
//! walks), as the generated Rust model's `trace::successors` does

use std::ops::ControlFlow;

use warpspec_abi::{COUNT_SHIFT, FORK_SITE, FaultKind, OUTCOME_MASK, build_raw_count};
use warpspec_lir::ir::{
    Arg, Block, ConstVal, Expr, ExprKind, Func, Int, Local, LocalDecl, Module, Param, Pass, Place,
    Stmt, Ty,
};
use warpspec_lir::opt;

use crate::Error;
use crate::image::Code;

/// `ws_enabled_word(s, w)`: word `w` of `enabled(s)`, which returns an array the native
/// signature cannot carry
const ENABLED_WORD: &str = "ws_enabled_word";

type BuildFn = unsafe extern "C" fn(*const u64, *mut u64, u32) -> u32;
type BuildFamFn = unsafe extern "C" fn(*const u64, *mut u64, u32, *mut u64) -> u32;
type CursorDoneFn = unsafe extern "C" fn(*const u64) -> u8;
type EnabledWordFn = unsafe extern "C" fn(*const u64, u64) -> u64;
type PrunedFn = unsafe extern "C" fn(*const u64, u32, *const u64) -> u32;

/// The first build of a state that stops the search, as [`TracedModel::first_failure`] finds
/// it
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FirstFailure {
    /// The build left the state encoding or raised an error: the `FAULT_*` code the model's
    /// `fault` gives (encoding limit for a model without it), the overflow site its failed check left,
    /// and the cursor its slot started from (empty for a slot without one), from which the
    /// model's `pruned_var` decodes the successor a `FAULT_PRUNING` check stopped on
    Overflow {
        slot: u32,
        fault: FaultKind,
        site: u64,
        it: Vec<u64>,
    },
    /// The build's successor was pruned, and its checks failed with the code asked for
    Pruned { slot: u32 },
}

impl FirstFailure {
    pub fn slot(&self) -> u32 {
        match *self {
            Self::Overflow { slot, .. } | Self::Pruned { slot } => slot,
        }
    }
}

/// How a model's slots build their successors
#[derive(Clone, Copy)]
enum Build {
    /// One successor per enabled slot
    Plain(BuildFn),
    /// One per value a cursor of `fam` words walks, until `cursor_done`
    Family {
        build: BuildFamFn,
        done: CursorDoneFn,
        fam: usize,
    },
}

/// A model's `traced_successors`, compiled to native code
pub struct TracedModel {
    _code: Code,
    words: usize,
    mask_words: u64,
    built: u32,
    disabled: u32,
    overflow: u32,
    enabled_word: EnabledWordFn,
    build: Build,
    /// How many slots a model that runs TLC's runtime operators has, as it builds every slot
    /// in order rather than those `enabled` lists, so a slot's guard reads the registers the
    /// slots before it wrote
    every: Option<u64>,
    /// `pruned(s, k, it)` and the `CONSTRAINED` status, for a model lowered with its checks on
    /// the states CONSTRAINT or ACTION_CONSTRAINT prunes
    pruned: Option<(PrunedFn, u32, usize)>,
    /// `fault`, `build`'s checks told apart, for a model that has it
    fault: Option<Build>,
}

// SAFETY: as CompiledModel's: the code is immutable once finalized
unsafe impl Send for TracedModel {}
unsafe impl Sync for TracedModel {}

fn int_const(m: &Module, name: &str) -> Result<i128, Error> {
    m.consts
        .iter()
        .find_map(|c| match (c.name.as_str(), &c.value) {
            (n, ConstVal::Int(v)) if n == name => Some(*v),
            _ => None,
        })
        .ok_or_else(|| Error::new("module", format!("the model has no constant {name}")))
}

impl TracedModel {
    /// Compiles `m`'s traced successors; fails on a model without the slot functions, which
    /// no generator writes, and on one with an interned-value arena, whose states' handles
    /// only the search's arena reads ([`Self::compile_with`])
    pub fn compile(m: &Module) -> Result<Self, Error> {
        if m.intern.is_some() {
            return Err(Error::new(
                "module",
                "the model's states hold handles into its search's arena, which compile_with takes",
            ));
        }
        Self::compile_with(m, &crate::Hosts::new(m, None))
    }

    /// Compiles `m`'s traced successors against `hosts`: the checker's runtime, which a model
    /// that calls it needs, and the arena its search was compiled against
    pub fn compile_with(m: &Module, hosts: &crate::Hosts) -> Result<Self, Error> {
        m.check_action_slots()
            .map_err(|why| Error::new("TLC_ACTION_IDS", why))?;
        let enabled = m
            .func("enabled")
            .ok_or_else(|| Error::new("enabled", "the model has no such function"))?;
        let mask_words = match &enabled.ret {
            Ty::Array(e, n) if **e == Ty::Int(Int::U64) => *n,
            t => return Err(Error::new("enabled", format!("returns {t:?}, not a mask"))),
        };
        if m.func("build").is_none() {
            return Err(Error::new("build", "the model has no such function"));
        }
        let status = |name: &str| {
            u32::try_from(int_const(m, name)?).map_err(|_| Error::new(name, "not a slot status"))
        };
        let built = status("BUILT")?;
        let disabled = status("DISABLED")?;
        let overflow = status("OVERFLOW")?;
        let family = m.func("cursor_done").is_some();
        let fam = if family {
            usize::try_from(int_const(m, "FAM")?)
                .map_err(|_| Error::new("FAM", "not a cursor length"))?
        } else {
            0
        };

        check_build(m, "build", family, fam)?;
        let fault = m.func("fault").is_some();
        if fault {
            check_build(m, "fault", family, fam)?;
        }

        let mut with = opt::optimize(m);
        with.funcs.push(enabled_word(m.meta.words, mask_words));
        let mut exports = vec![ENABLED_WORD, "build"];
        if family {
            exports.push("cursor_done");
        }
        if fault {
            exports.push("fault");
        }
        let pruned = warpspec_abi::trace_recovery::TraceSlots::from_model(
            m.meta.pruned_checks,
            m.meta.pruned_lowered,
            m.func("pruned").is_some(),
        )
        .map_err(|why| Error::new("pruned", why))?
            == warpspec_abi::trace_recovery::TraceSlots::WithPruned;
        // the lowering gives `pruned`'s cursor `FAM` words, or one for a model without them
        let pruned_fam = match int_const(m, "FAM") {
            Ok(n) => usize::try_from(n).map_err(|_| Error::new("FAM", "not a cursor length"))?,
            Err(_) => 1,
        }
        .max(1);
        if pruned {
            check_pruned(m, pruned_fam)?;
            exports.push("pruned");
        }
        let jit = crate::jit(&with, &exports, hosts)?;
        // SAFETY: the signatures below are the ones the image compiled these functions with: a
        // reference is a pointer, a u32 an i32, a bool an i8
        let build = unsafe {
            if family {
                Build::Family {
                    build: std::mem::transmute::<*const u8, BuildFamFn>(jit.ptr("build")?),
                    done: std::mem::transmute::<*const u8, CursorDoneFn>(jit.ptr("cursor_done")?),
                    fam,
                }
            } else {
                Build::Plain(std::mem::transmute::<*const u8, BuildFn>(jit.ptr("build")?))
            }
        };
        let fault = fault.then(|| jit.ptr("fault")).transpose()?;
        // SAFETY: check_build fixed `fault`'s signature to `build`'s
        let fault = fault.map(|p| unsafe {
            match build {
                Build::Family { done, fam, .. } => Build::Family {
                    build: std::mem::transmute::<*const u8, BuildFamFn>(p),
                    done,
                    fam,
                },
                Build::Plain(_) => Build::Plain(std::mem::transmute::<*const u8, BuildFn>(p)),
            }
        });
        // SAFETY: as above
        let enabled_word =
            unsafe { std::mem::transmute::<*const u8, EnabledWordFn>(jit.ptr(ENABLED_WORD)?) };
        let every = if m.meta.runtime {
            Some(
                u64::try_from(int_const(m, "SLOTS")?)
                    .map_err(|_| Error::new("SLOTS", "not a slot count"))?,
            )
        } else {
            None
        };
        let pruned = if pruned {
            // SAFETY: check_pruned fixed the signature the image compiled it with
            let f = unsafe { std::mem::transmute::<*const u8, PrunedFn>(jit.ptr("pruned")?) };
            Some((f, status("CONSTRAINED")?, pruned_fam))
        } else {
            None
        };
        Ok(TracedModel {
            pruned,
            fault,
            _code: jit.code,
            words: m.meta.words as usize,
            mask_words,
            built,
            disabled,
            overflow,
            enabled_word,
            build,
            every,
        })
    }

    /// Calls `f` with each successor of `s` that its slot builds and the CONSTRAINT keeps,
    /// and the slot, in the order `successors` emits them: once per copy it counts
    pub fn traced_successors(&self, s: &[u64], f: &mut dyn FnMut(u32, &[u64])) {
        self.walk(s, &mut |k, t| {
            f(k, t);
            ControlFlow::Continue(())
        });
    }

    /// Calls `f` with the slot, the failure's code and the cursor of each successor of `s` the
    /// CONSTRAINT or ACTION_CONSTRAINT prunes that fails a check TLC still makes on it, in the
    /// order `successors` reports them, as the generated Rust `trace::pruned` does; nothing for
    /// a model compiled without those checks
    pub fn traced_pruned(&self, s: &[u64], f: &mut dyn FnMut(u32, u32, &[u64])) {
        let Some((pruned, constrained, fam)) = self.pruned else {
            return;
        };
        assert_eq!(s.len(), self.words, "a state of the model's width");
        let mut t = vec![0u64; self.words];
        // a model without families passes `pruned` a cursor it never reads
        let mut it = vec![0u64; fam];
        let _ = self.slots(s, &mut |k| {
            match self.build {
                Build::Plain(build) => {
                    t.copy_from_slice(s);
                    // SAFETY: `s` and `t` each hold one state and do not overlap
                    let r = unsafe { build(s.as_ptr(), t.as_mut_ptr(), k) };
                    if r & OUTCOME_MASK == constrained {
                        // SAFETY: `s` holds one state and `it` the cursor's words
                        let code = unsafe { pruned(s.as_ptr(), k, it.as_ptr()) };
                        if code != 0 {
                            f(k, code, &[]);
                        }
                    }
                }
                Build::Family { build, done, .. } => {
                    it.fill(0);
                    loop {
                        let from = it.clone();
                        t.copy_from_slice(s);
                        // SAFETY: as above, and `it` holds the cursor's words
                        let r = unsafe { build(s.as_ptr(), t.as_mut_ptr(), k, it.as_mut_ptr()) };
                        if r & OUTCOME_MASK == constrained {
                            // SAFETY: `s` holds one state and `from` the cursor's words
                            let code = unsafe { pruned(s.as_ptr(), k, from.as_ptr()) };
                            if code != 0 {
                                f(k, code, &from);
                            }
                        }
                        // SAFETY: `it` holds the cursor's words
                        if unsafe { done(it.as_ptr()) } != 0 {
                            break;
                        }
                    }
                }
            }
            ControlFlow::Continue(())
        });
    }

    /// The first build of `s`, in the order `successors` makes them, copy by copy of a
    /// family, that leaves the encoding or raises an error, or whose pruned successor fails
    /// its checks with `pruned_code` when one is given: an earlier copy of a slot stops the
    /// search before a later one of the same slot, as it does any later slot's
    pub fn first_failure(&self, s: &[u64], pruned_code: Option<u32>) -> Option<FirstFailure> {
        self.first_failure_skipping(s, pruned_code, 0)
    }

    /// As [`Self::first_failure`], skipping any build whose `fault` code carries a bit in
    /// `skip_fault_mask` (such as `FAULT_PRUNING`, for checks TLC does not run when
    /// rebuilding a trace's last step)
    pub fn first_failure_skipping(
        &self,
        s: &[u64],
        pruned_code: Option<u32>,
        skip_fault_mask: u32,
    ) -> Option<FirstFailure> {
        assert_eq!(s.len(), self.words, "a state of the model's width");
        let mut t = vec![0u64; self.words];
        // the cursor a family's build starts from, which `fault` and `pruned` start from too
        let fam = match self.build {
            Build::Family { fam, .. } => fam.max(1),
            Build::Plain(_) => 0,
        };
        let pruned_fam = self.pruned.map_or(0, |(_, _, f)| f);
        let mut it = vec![0u64; fam];
        let mut found = None;
        // what the build from `from` that returned `r` and left `t` tells, if it stops the
        // search
        let judge = |k: u32, r: u32, t: &[u64], from: &[u64]| -> Option<FirstFailure> {
            if self.overflows(r) {
                let check = r & OUTCOME_MASK == self.overflow;
                let fault = self
                    .fault
                    .filter(|_| check)
                    .map(|f| {
                        let mut u = s.to_vec();
                        let mut at = from.to_vec();
                        match f {
                            // SAFETY: `s` and `u` each hold one state and do not overlap
                            Build::Plain(f) => unsafe { f(s.as_ptr(), u.as_mut_ptr(), k) },
                            // SAFETY: as above, and `at` holds the cursor's words
                            Build::Family { build: f, .. } => unsafe {
                                f(s.as_ptr(), u.as_mut_ptr(), k, at.as_mut_ptr())
                            },
                        }
                    })
                    .and_then(FaultKind::from_code)
                    .unwrap_or(FaultKind::EncodingLimit);
                if fault.to_code() & skip_fault_mask != 0 {
                    return None;
                }
                // a count past `MULT_MAX` on a build no check of which failed leaves the
                // successor, not a site, in t[0]
                let site = if check { t[0] } else { FORK_SITE };
                return Some(FirstFailure::Overflow {
                    slot: k,
                    fault,
                    site,
                    it: from.to_vec(),
                });
            }
            if build_raw_count(r) == 0 {
                return None;
            }
            let (pruned, constrained, _) = self.pruned?;
            let want = pruned_code?;
            // a model without families passes `pruned` a cursor it never reads
            let cursor = if from.is_empty() {
                vec![0u64; pruned_fam]
            } else {
                from.to_vec()
            };
            // SAFETY: `s` holds one state and `cursor` the cursor's words
            (r & OUTCOME_MASK == constrained
                && unsafe { pruned(s.as_ptr(), k, cursor.as_ptr()) } == want)
                .then_some(FirstFailure::Pruned { slot: k })
        };
        let _ = self.slots(s, &mut |k| {
            match self.build {
                Build::Plain(build) => {
                    t.copy_from_slice(s);
                    // SAFETY: `s` and `t` each hold one state and do not overlap
                    let r = unsafe { build(s.as_ptr(), t.as_mut_ptr(), k) };
                    found = judge(k, r, &t, &[]);
                }
                Build::Family { build, done, .. } => {
                    it.fill(0);
                    loop {
                        let from = it.clone();
                        t.copy_from_slice(s);
                        // SAFETY: as above, and `it` holds the cursor's words
                        let r = unsafe { build(s.as_ptr(), t.as_mut_ptr(), k, it.as_mut_ptr()) };
                        found = judge(k, r, &t, &from);
                        // SAFETY: `it` holds the cursor's words
                        if found.is_some() || unsafe { done(it.as_ptr()) } != 0 {
                            break;
                        }
                    }
                }
            }
            if found.is_some() {
                ControlFlow::Break(())
            } else {
                ControlFlow::Continue(())
            }
        });
        found
    }

    /// Calls `f` with each slot `successors` tries from `s`, in its order, until `f` breaks
    fn slots(&self, s: &[u64], f: &mut dyn FnMut(u32) -> ControlFlow<()>) -> ControlFlow<()> {
        for w in 0..self.mask_words {
            let mut b = match self.every {
                Some(n) if n >= (w + 1) * 64 => u64::MAX,
                Some(n) => (1u64 << n.saturating_sub(w * 64).min(63)) - 1,
                // SAFETY: `s` holds one state and `w` is below the mask's length
                None => unsafe { (self.enabled_word)(s.as_ptr(), w) },
            };
            while b != 0 {
                let k = (w as u32) * 64 + b.trailing_zeros();
                b &= b - 1;
                f(k)?;
            }
        }
        ControlFlow::Continue(())
    }

    /// Whether a build's result `r` stops the run: its status says the successor left the
    /// encoding, or a count past `MULT_MAX`, which `build` packs as 0, says it forks more
    /// copies than a result holds
    fn overflows(&self, r: u32) -> bool {
        let outcome = r & OUTCOME_MASK;
        outcome == self.overflow || (outcome != self.disabled && (r >> COUNT_SHIFT) == 0)
    }

    /// Builds each enabled slot's successors of `s`, calling `f` with the slot and the state
    /// once per copy of each build the CONSTRAINT keeps, until `f` breaks
    fn walk(&self, s: &[u64], f: &mut dyn FnMut(u32, &[u64]) -> ControlFlow<()>) {
        let picks = |r: u32| r & OUTCOME_MASK == self.built;
        assert_eq!(s.len(), self.words, "a state of the model's width");
        let mut t = vec![0u64; self.words];
        let mut it = match self.build {
            Build::Family { fam, .. } => vec![0u64; fam.max(1)],
            Build::Plain(_) => Vec::new(),
        };
        for w in 0..self.mask_words {
            let mut b = match self.every {
                Some(n) if n >= (w + 1) * 64 => u64::MAX,
                Some(n) => (1u64 << n.saturating_sub(w * 64).min(63)) - 1,
                // SAFETY: `s` holds one state and `w` is below the mask's length
                None => unsafe { (self.enabled_word)(s.as_ptr(), w) },
            };
            while b != 0 {
                let k = (w as u32) * 64 + b.trailing_zeros();
                b &= b - 1;
                match self.build {
                    Build::Plain(build) => {
                        t.copy_from_slice(s);
                        // SAFETY: `s` and `t` each hold one state and do not overlap
                        let r = unsafe { build(s.as_ptr(), t.as_mut_ptr(), k) };
                        if picks(r) && copies(k, r, &t, f).is_break() {
                            return;
                        }
                    }
                    Build::Family { build, done, .. } => {
                        it.fill(0);
                        loop {
                            t.copy_from_slice(s);
                            // SAFETY: as above, and `it` holds the cursor's words
                            let r =
                                unsafe { build(s.as_ptr(), t.as_mut_ptr(), k, it.as_mut_ptr()) };
                            if picks(r) && copies(k, r, &t, f).is_break() {
                                return;
                            }
                            // SAFETY: `it` holds the cursor's words
                            if unsafe { done(it.as_ptr()) } != 0 {
                                break;
                            }
                        }
                    }
                }
            }
        }
    }
}

/// Calls `f(k, t)` once for each of the `r >> 2` copies a build's result `r` counts, or once
/// for a count past `MULT_MAX`, which `build` packs as 0, until it breaks
fn copies(
    k: u32,
    r: u32,
    t: &[u64],
    f: &mut dyn FnMut(u32, &[u64]) -> ControlFlow<()>,
) -> ControlFlow<()> {
    for _ in 0..build_raw_count(r).max(1) {
        f(k, t)?;
    }
    ControlFlow::Continue(())
}

/// Checks `enabled`, `build` (or `fault`, named `name`, which takes what `build` does) and
/// `cursor_done` take what `traced_successors` passes them
fn check_build(m: &Module, name: &str, family: bool, fam: usize) -> Result<(), Error> {
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), m.meta.words);
    let cursor = Ty::Array(Box::new(Ty::Int(Int::U64)), fam as u64);
    let sig = |f: &Func| -> Result<Vec<(Pass, Ty)>, Error> {
        f.params
            .iter()
            .map(|p| {
                let d = f.locals.get(p.local.0 as usize).ok_or_else(|| {
                    Error::new(&f.name, format!("parameter local {} undeclared", p.local.0))
                })?;
                Ok((p.pass, d.ty.clone()))
            })
            .collect()
    };
    // ws_enabled_word passes the state by shared reference
    let e = m.func("enabled").expect("checked by the caller");
    if sig(e)? != [(Pass::Ref, state.clone())] || e.sink {
        return Err(Error::new(
            "enabled",
            "not the signature traced successors call",
        ));
    }
    let b = m.func(name).expect("checked by the caller");
    let mut want = vec![
        (Pass::Ref, state.clone()),
        (Pass::RefMut, state),
        (Pass::Value, Ty::Int(Int::U32)),
    ];
    if family {
        want.push((Pass::RefMut, cursor.clone()));
    }
    if sig(b)? != want || b.ret != Ty::Int(Int::U32) || b.sink {
        return Err(Error::new(name, "not the signature traced successors call"));
    }
    if family {
        let d = m.func("cursor_done").expect("checked by the caller");
        if sig(d)? != [(Pass::Ref, cursor)] || d.ret != Ty::Bool || d.sink {
            return Err(Error::new(
                "cursor_done",
                "not the signature traced successors call",
            ));
        }
    }
    Ok(())
}

/// Checks `pruned` takes the state, the slot and the cursor, as `traced_pruned` passes them
fn check_pruned(m: &Module, fam: usize) -> Result<(), Error> {
    let p = m.func("pruned").expect("checked by the caller");
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), m.meta.words);
    let cursor = Ty::Array(Box::new(Ty::Int(Int::U64)), fam as u64);
    let got: Vec<(Pass, Ty)> = p
        .params
        .iter()
        .filter_map(|q| Some((q.pass, p.locals.get(q.local.0 as usize)?.ty.clone())))
        .collect();
    let want = [
        (Pass::Ref, state),
        (Pass::Value, Ty::Int(Int::U32)),
        (Pass::Ref, cursor),
    ];
    if got != want || p.ret != Ty::Int(Int::U32) || p.sink {
        return Err(Error::new(
            "pruned",
            "not the signature traced pruned successors call",
        ));
    }
    Ok(())
}

/// `fn ws_enabled_word(s: &State, w: u64) -> u64 { enabled(s)[w] }`
fn enabled_word(words: u64, mask_words: u64) -> Func {
    let state = Ty::Array(Box::new(Ty::Int(Int::U64)), words);
    let u64_ = Ty::Int(Int::U64);
    let (s, w) = (Local(0), Local(1));
    let mask = Expr {
        kind: ExprKind::Call {
            func: "enabled".into(),
            args: vec![Arg::Place(Place::Local(s))],
            sink: false,
        },
        ty: Ty::Array(Box::new(u64_.clone()), mask_words),
    };
    let word = Expr {
        kind: ExprKind::Index(
            Box::new(mask),
            Box::new(Expr {
                kind: ExprKind::Local(w),
                ty: u64_.clone(),
            }),
        ),
        ty: u64_.clone(),
    };
    Func {
        name: ENABLED_WORD.into(),
        params: vec![
            Param {
                local: s,
                pass: Pass::Ref,
            },
            Param {
                local: w,
                pass: Pass::Value,
            },
        ],
        sink: false,
        ret: u64_.clone(),
        locals: vec![
            LocalDecl {
                name: "s".into(),
                ty: state,
            },
            LocalDecl {
                name: "w".into(),
                ty: u64_,
            },
        ],
        labels: 0,
        body: Block {
            stmts: vec![Stmt::Return(Some(word))],
        },
    }
}
