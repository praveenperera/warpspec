//! The trace walks: every build of a state's successors, in the order `successors` makes them,
//! reported to a trace sink ([`TraceEvent`]) with the slot that made it
//!
//! Counterexample traces replay these walks to name each step's action and to find the build
//! that stopped the search. They are written once here, as LIR functions over the slot
//! functions every generated model has (`enabled`, `build`, and `cursor_done` and `pruned`
//! when it has them), so every backend runs the same walk: the interpreter, Cranelift, the
//! Rust, MSL and CUDA C++ emitters and the PTX kernels each translate these functions as they
//! translate any other, and supply only the sink
//!
//! A walk takes the state and the trace sink and returns what `successors` returns: the copies
//! TLC counts generated, saturating at `u32::MAX` (0 is a deadlock). For each build it reports,
//! in this order and as far as its [`TraceWalk`] asks:
//!
//! - [`TraceEvent::Kept`] once per copy TLC counts of a successor the CONSTRAINT keeps
//! - [`TraceEvent::Overflow`] for a build that stops the search: a failed check, or a count
//!   past `MULT_MAX`, which `build` packs as 0 and which counts as one copy
//! - [`TraceEvent::Pruned`] for a successor the CONSTRAINT or ACTION_CONSTRAINT pruned that
//!   fails a check TLC still makes on it, in a model lowered with those checks
//!
//! The ordered walk ([`TraceWalk::Ordered`]) instead reports every enabled build once, as a
//! [`TraceEvent::Build`] carrying the cursor before the build, the successor's words and the
//! [`TracedBuild`] outcome the walk decides from the packed result: a pruned successor with
//! the code of its checks (0 when they pass, and always 0 in a model without them), a failed
//! check with its `fault` code and site, or a count past `MULT_MAX`. It is the one source of
//! the ordered build records every GPU trace device writes
//!
//! A sink event is a bool: true stops the walk, which returns at once

use warpspec_abi::TracedBuild;
use warpspec_abi::trace_recovery::TraceSlots;

use crate::ir::{
    Arg, BinOp, Block, ConstVal, Expr, ExprKind, Func, Int, Intrinsic, Local, LocalDecl, Module,
    Param, Pass, Place, SinkCall, Stmt, TraceEvent, Ty,
};
use crate::verify::{MODULE, VerifyError, malformed};

/// The fault-lookup helper written beside the trace walks: runs the model's `fault` slot
/// function with a uniform signature when the model defines it, else returns
/// [`warpspec_abi::FAULT_OVERFLOW`]
pub const TRACE_FAULT_FN: &str = "trace_fault";

/// Whether `name` is one of the trace functions [`walks`] generates
pub fn is_generated(name: &str) -> bool {
    TraceWalk::from_name(name).is_some() || name == TRACE_FAULT_FN
}

/// Which builds' events a walk reports
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TraceWalk {
    /// Kept successors, overflows, and the failed checks on pruned successors: `pruned` runs
    /// on each pruned successor
    Full,
    /// Kept successors and overflows only: `pruned` never runs, so a walk that needs no
    /// pruned successor evaluates nothing `successors`' slots would not
    Builds,
    /// Every enabled build in order, one [`TraceEvent::Build`] each, for the ordered trace:
    /// `pruned` runs on each pruned successor and `fault` on each failed check
    Ordered,
}

impl TraceWalk {
    /// Every walk, in the order [`walks`] gives them
    pub const ALL: [TraceWalk; 3] = [TraceWalk::Full, TraceWalk::Builds, TraceWalk::Ordered];

    /// The walk's function name, which no model function may take
    pub const fn name(self) -> &'static str {
        match self {
            TraceWalk::Full => "traced_successors",
            TraceWalk::Builds => "traced_builds",
            TraceWalk::Ordered => "traced_ordered",
        }
    }

    /// The walk a function name names
    pub fn from_name(name: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|w| w.name() == name)
    }
}

/// A trace event as a sink receives it, its operands evaluated
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event<'a> {
    /// A successor slot `slot` built and the CONSTRAINT keeps, with the copies of it TLC
    /// counts, each of which `successors` emits
    Kept {
        slot: u32,
        copies: u32,
        state: &'a [u64],
    },
    /// A build of slot `slot` that stops the search: a failed check (`check`), which left
    /// `site` in the successor's first word, else a count past `MULT_MAX` at `FORK_SITE`
    Overflow {
        slot: u32,
        site: u64,
        check: bool,
        cursor: &'a [u64],
    },
    /// A pruned successor of slot `slot` that fails a check TLC still makes on it with `code`
    Pruned {
        slot: u32,
        code: u32,
        cursor: &'a [u64],
    },
    /// An enabled build of slot `slot` from the cursor `cursor`, as the ordered walk reports
    /// it: `copies` copies TLC counts of what `outcome` says it is
    Build {
        slot: u32,
        copies: u32,
        outcome: Outcome,
        cursor: &'a [u64],
        state: &'a [u64],
    },
}

pub use warpspec_abi::trace_recovery::BuildOutcome as Outcome;

impl Event<'_> {
    /// The slot whose build the event reports
    pub fn slot(&self) -> u32 {
        match *self {
            Event::Kept { slot, .. }
            | Event::Overflow { slot, .. }
            | Event::Pruned { slot, .. }
            | Event::Build { slot, .. } => slot,
        }
    }
}

/// How a model's slots build their successors, read from its slot functions' signatures
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlotShape {
    /// u64 words of a state
    pub words: u64,
    /// u64 words of `enabled`'s mask
    pub mask_words: u64,
    /// Words of the cursor each event carries: a family slot's cursor, `pruned`'s otherwise,
    /// 1 when neither has one
    pub famw: u64,
    /// Whether the slots build one successor per value a cursor walks (`cursor_done`)
    pub family: bool,
    /// Whether the model defines `fault` to tell failed build checks apart
    pub has_fault: bool,
    /// The fault walk rebuilds the concrete row for a failed projection
    pub view: bool,
    /// Whether the walk checks pruned successors (`pruned`)
    pub pruned: bool,
    /// The slots of a model that calls the checker's runtime, which builds every slot in order
    /// rather than those `enabled` lists, so a slot's guard reads the registers the slots
    /// before it wrote
    pub every: Option<u32>,
}

fn u64_array(n: u64) -> Ty {
    Ty::Array(Box::new(Ty::Int(Int::U64)), n)
}

fn int_const(m: &Module, name: &str) -> Option<i128> {
    m.consts
        .iter()
        .find_map(|c| match (c.name.as_str(), &c.value) {
            (n, ConstVal::Int(v)) if n == name => Some(*v),
            _ => None,
        })
}

/// A function's parameters as (pass, type)
fn sig(f: &Func) -> Result<Vec<(Pass, Ty)>, VerifyError> {
    f.params
        .iter()
        .map(|p| {
            let d = f.locals.get(p.local.0 as usize).ok_or_else(|| {
                malformed(&f.name)(format!("parameter local {} undeclared", p.local.0))
            })?;
            Ok((p.pass, d.ty.clone()))
        })
        .collect()
}

impl SlotShape {
    /// The shape of `m`'s slot functions, or why a walk cannot be written over them: a model
    /// without them, which no generator writes, refused under the function or constant at fault
    pub fn of(m: &Module) -> Result<Self, VerifyError> {
        let module = malformed(MODULE);
        m.check_action_slots().map_err(&module)?;
        // the walks rely on the packed build result being the ABI's
        for (name, want) in [
            ("BUILT", warpspec_abi::BUILT),
            ("CONSTRAINED", warpspec_abi::CONSTRAINED),
            ("DISABLED", warpspec_abi::DISABLED),
            ("OVERFLOW", warpspec_abi::OVERFLOW),
        ] {
            if let Some(v) = int_const(m, name)
                && v != i128::from(want)
            {
                return Err(malformed(name)(format!(
                    "the model's {name} is {v}, not the ABI's {want}"
                )));
            }
        }
        let words = m.meta.words;
        if words == 0 {
            // a walk reads an overflow site from a successor's first word
            return Err(module("slot functions over states of no words".into()));
        }
        let state = u64_array(words);
        let get = |name: &str| {
            m.func(name)
                .ok_or_else(|| module(format!("the model has no {name}")))
        };
        let enabled = get("enabled")?;
        let mask_words = match &enabled.ret {
            Ty::Array(e, n) if **e == Ty::Int(Int::U64) => *n,
            t => {
                return Err(malformed("enabled")(format!(
                    "enabled returns {t:?}, not a mask"
                )));
            }
        };
        // a slot is a u32 `w * 64 + bit` over the mask's words
        if mask_words > u64::from(u32::MAX) / 64 + 1 {
            return Err(malformed("enabled")(format!(
                "a mask of {mask_words} words, past u32 slots"
            )));
        }
        if sig(enabled)? != [(Pass::Ref, state.clone())] || enabled.sink {
            return Err(malformed("enabled")(
                "enabled is not enabled(s: &State) -> mask".into(),
            ));
        }
        get("build")?;
        let family = m.func("cursor_done").is_some();
        let fam = int_const(m, "FAM");
        let famw = if family {
            let fam = fam.ok_or_else(|| module("the model has cursor_done but no FAM".into()))?;
            u64::try_from(fam)
                .map_err(|_| malformed("FAM")("FAM out of range".into()))?
                .max(1)
        } else {
            1
        };
        let cursor = u64_array(famw);
        let mut want = vec![
            (Pass::Ref, state.clone()),
            (Pass::RefMut, state.clone()),
            (Pass::Value, Ty::Int(Int::U32)),
        ];
        if family {
            want.push((Pass::RefMut, cursor.clone()));
        }
        for name in ["build", "fault"] {
            let Some(f) = m.func(name) else { continue };
            if sig(f)? != want || f.ret != Ty::Int(Int::U32) || f.sink {
                return Err(malformed(name)(format!(
                    "{name} is not {name}(s: &State, t: &mut State, k: u32{}) -> u32",
                    if family { ", it: &mut Cursor" } else { "" }
                )));
            }
        }
        if family {
            let d = get("cursor_done")?;
            if sig(d)? != [(Pass::Ref, cursor.clone())] || d.ret != Ty::Bool || d.sink {
                return Err(malformed("cursor_done")(
                    "cursor_done is not cursor_done(it: &Cursor) -> bool".into(),
                ));
            }
        }
        let pruned = TraceSlots::from_model(
            m.meta.pruned_checks,
            m.meta.pruned_lowered,
            m.func("pruned").is_some(),
        )
        .map_err(|e| module(e.into()))?
            == TraceSlots::WithPruned;
        if pruned {
            let p = get("pruned")?;
            let want = [
                (Pass::Ref, state),
                (Pass::Value, Ty::Int(Int::U32)),
                (Pass::Ref, cursor),
            ];
            if sig(p)? != want || p.ret != Ty::Int(Int::U32) || p.sink {
                return Err(malformed("pruned")(format!(
                    "pruned is not pruned(s: &State, k: u32, it: &[u64; {famw}]) -> u32"
                )));
            }
        }
        let every = if m.meta.runtime {
            let n = int_const(m, "SLOTS")
                .ok_or_else(|| module("a runtime model without SLOTS".into()))?;
            Some(u32::try_from(n).map_err(|_| malformed("SLOTS")("SLOTS out of range".into()))?)
        } else {
            None
        };
        Ok(SlotShape {
            words,
            mask_words,
            famw,
            family,
            has_fault: m.func("fault").is_some(),
            view: m.meta.view,
            pruned,
            every,
        })
    }
}

/// The trace walks of a model of slot shape `shape`, one per [`TraceWalk`] in
/// [`TraceWalk::ALL`]'s order, plus [`TRACE_FAULT_FN`]
pub fn walks(shape: &SlotShape) -> Vec<Func> {
    let mut out: Vec<Func> = TraceWalk::ALL.into_iter().map(|w| walk(shape, w)).collect();
    out.push(trace_fault(shape));
    out
}

/// Uniform fault lookup over `shape`: copies the state (and cursor for a family model) into
/// scratch locals and calls `fault`, or returns `FAULT_OVERFLOW` when the model has no `fault`
fn trace_fault(shape: &SlotShape) -> Func {
    let u32t = Ty::Int(Int::U32);
    let state = u64_array(shape.words);
    let cursor = u64_array(shape.famw);
    let mut w = W {
        shape,
        locals: Vec::new(),
    };
    let s = w.local("s", state.clone());
    let k = w.local("k", u32t.clone());
    let from = w.local("from", cursor.clone());
    let stmts = if shape.has_fault {
        let t = w.local("t", state);
        let mut stmts = vec![Stmt::Let {
            local: t,
            init: w.get(s),
        }];
        let mut args = vec![
            Arg::Place(place(s)),
            Arg::Place(place(t)),
            Arg::Value(w.get(k)),
        ];
        if shape.family {
            let it = w.local("it", cursor);
            stmts.push(Stmt::Let {
                local: it,
                init: w.get(from),
            });
            args.push(Arg::Place(place(it)));
        }
        let code = w.call("fault", args, u32t.clone());
        stmts.push(Stmt::Return(Some(code)));
        stmts
    } else {
        vec![Stmt::Return(Some(u32_(warpspec_abi::FAULT_OVERFLOW)))]
    };
    Func {
        name: TRACE_FAULT_FN.into(),
        params: vec![
            Param {
                local: s,
                pass: Pass::Ref,
            },
            Param {
                local: k,
                pass: Pass::Value,
            },
            Param {
                local: from,
                pass: Pass::Ref,
            },
        ],
        sink: false,
        ret: u32t,
        locals: w.locals,
        labels: 0,
        body: Block { stmts },
    }
}

/// The locals of a walk, by role
struct L {
    s: Local,
    n: Local,
    k: Local,
    t: Local,
    from: Local,
    it: Local,
    r: Local,
    c: Local,
    j: Local,
    wide: Local,
    code: Local,
    o: Local,
    site: Local,
    m: Local,
    w: Local,
    b: Local,
}

/// Expression constructors over one walk's locals
struct W<'a> {
    shape: &'a SlotShape,
    locals: Vec<LocalDecl>,
}

fn e(kind: ExprKind, ty: Ty) -> Expr {
    Expr { kind, ty }
}

fn u32_(v: u32) -> Expr {
    e(ExprKind::Int(i128::from(v)), Ty::Int(Int::U32))
}

fn u64_(v: u64) -> Expr {
    e(ExprKind::Int(i128::from(v)), Ty::Int(Int::U64))
}

fn bin(op: BinOp, a: Expr, b: Expr) -> Expr {
    let ty = if op.is_cmp() || matches!(op, BinOp::And | BinOp::Or) {
        Ty::Bool
    } else {
        a.ty.clone()
    };
    e(ExprKind::Binary(op, Box::new(a), Box::new(b)), ty)
}

fn place(l: Local) -> Place {
    Place::Local(l)
}

impl W<'_> {
    fn local(&mut self, name: &str, ty: Ty) -> Local {
        self.locals.push(LocalDecl {
            name: name.into(),
            ty,
        });
        Local(self.locals.len() as u32 - 1)
    }

    fn get(&self, l: Local) -> Expr {
        e(ExprKind::Local(l), self.locals[l.0 as usize].ty.clone())
    }

    fn call(&self, func: &str, args: Vec<Arg>, ret: Ty) -> Expr {
        e(
            ExprKind::Call {
                func: func.into(),
                args,
                sink: false,
            },
            ret,
        )
    }

    fn event(&self, ev: TraceEvent) -> Expr {
        e(ExprKind::Sink(SinkCall::Trace(ev)), Ty::Bool)
    }

    /// `if <event> { return n; }`
    fn report(&self, l: &L, ev: TraceEvent) -> Stmt {
        Stmt::If {
            cond: self.event(ev),
            then: Block {
                stmts: vec![Stmt::Return(Some(self.get(l.n)))],
            },
            els: None,
        }
    }

    fn assign(&self, l: Local, value: Expr) -> Stmt {
        Stmt::Assign {
            place: place(l),
            value,
        }
    }

    /// What one build reports: `r` holds its packed result, `t` its successor and `from` the
    /// cursor it started from
    fn judge(&mut self, l: &L, walk: TraceWalk) -> Vec<Stmt> {
        let (mask, shift) = TraceSlots::PACKING;
        let is = |w: &Self, v: u32| bin(BinOp::Eq, w.get(l.c), u32_(v));
        let mut out = vec![
            Stmt::Let {
                local: l.c,
                init: e(
                    ExprKind::Select(
                        Box::new(bin(
                            BinOp::Eq,
                            self.get(l.r),
                            u32_(warpspec_abi::INTERMEDIATE),
                        )),
                        Box::new(u32_(warpspec_abi::INTERMEDIATE)),
                        Box::new(bin(BinOp::BitAnd, self.get(l.r), u32_(mask))),
                    ),
                    Ty::Int(Int::U32),
                ),
            },
            Stmt::Let {
                local: l.j,
                init: bin(BinOp::Shr, self.get(l.r), u32_(shift)),
            },
            // a count past MULT_MAX, which `build` packs as 0, is one copy and an overflow
            Stmt::Let {
                local: l.wide,
                init: bin(
                    BinOp::And,
                    bin(BinOp::Ne, self.get(l.c), u32_(warpspec_abi::DISABLED)),
                    bin(BinOp::Eq, self.get(l.j), u32_(0)),
                ),
            },
            Stmt::If {
                cond: self.get(l.wide),
                then: Block {
                    stmts: vec![self.assign(l.j, u32_(1))],
                },
                els: None,
            },
            // `successors` returns the copies counted, saturating so builds that together
            // count past a u32 never wrap to a deadlock's 0
            Stmt::If {
                cond: bin(BinOp::Ne, self.get(l.c), u32_(warpspec_abi::DISABLED)),
                then: Block {
                    stmts: vec![self.assign(
                        l.n,
                        e(
                            ExprKind::Select(
                                Box::new(bin(
                                    BinOp::Gt,
                                    self.get(l.n),
                                    bin(BinOp::Sub, u32_(u32::MAX), self.get(l.j)),
                                )),
                                Box::new(u32_(u32::MAX)),
                                Box::new(bin(BinOp::Add, self.get(l.n), self.get(l.j))),
                            ),
                            Ty::Int(Int::U32),
                        ),
                    )],
                },
                els: None,
            },
        ];
        if walk == TraceWalk::Ordered {
            out.push(Stmt::If {
                cond: bin(BinOp::Ne, self.get(l.c), u32_(warpspec_abi::DISABLED)),
                then: Block {
                    stmts: self.ordered(l),
                },
                els: None,
            });
            return out;
        }
        // a kept successor with the copies TLC counts, in one event, so a sink that only
        // counts them never loops over up to MULT_MAX copies
        let kept = TraceEvent::Kept {
            slot: Box::new(self.get(l.k)),
            copies: Box::new(self.get(l.j)),
            state: Box::new(self.get(l.t)),
        };
        out.push(Stmt::If {
            cond: is(self, warpspec_abi::BUILT),
            then: Block {
                stmts: vec![self.report(l, kept)],
            },
            els: None,
        });
        // a failed check leaves its overflow site in the successor's first word; a count past
        // MULT_MAX on a build no check of which failed leaves the successor there instead
        let check = is(self, warpspec_abi::OVERFLOW);
        let first = e(
            ExprKind::Index(Box::new(self.get(l.t)), Box::new(u64_(0))),
            Ty::Int(Int::U64),
        );
        let site = e(
            ExprKind::Select(
                Box::new(check.clone()),
                Box::new(first),
                Box::new(u64_(TraceSlots::FORK_SITE)),
            ),
            Ty::Int(Int::U64),
        );
        let overflow = TraceEvent::Overflow {
            slot: Box::new(self.get(l.k)),
            site: Box::new(site),
            check: Box::new(check.clone()),
            cursor: Box::new(self.get(l.from)),
        };
        out.push(Stmt::If {
            cond: bin(BinOp::Or, check, self.get(l.wide)),
            then: Block {
                stmts: vec![self.report(l, overflow)],
            },
            els: None,
        });
        if walk == TraceWalk::Full && self.shape.pruned {
            let code = self.call(
                "pruned",
                vec![
                    Arg::Place(place(l.s)),
                    Arg::Value(self.get(l.k)),
                    Arg::Place(place(l.from)),
                ],
                Ty::Int(Int::U32),
            );
            let pruned = TraceEvent::Pruned {
                slot: Box::new(self.get(l.k)),
                code: Box::new(self.get(l.code)),
                cursor: Box::new(self.get(l.from)),
            };
            out.push(Stmt::If {
                cond: is(self, warpspec_abi::CONSTRAINED),
                then: Block {
                    stmts: vec![
                        Stmt::Let {
                            local: l.code,
                            init: code,
                        },
                        Stmt::If {
                            cond: bin(BinOp::Ne, self.get(l.code), u32_(0)),
                            then: Block {
                                stmts: vec![self.report(l, pruned)],
                            },
                            els: None,
                        },
                    ],
                },
                els: None,
            });
        }
        out
    }

    /// What the ordered walk reports of one enabled build: its outcome, decided here once
    /// from the packed result, with the code and site that outcome reads, in one event
    fn ordered(&mut self, l: &L) -> Vec<Stmt> {
        let (u32t, u64t) = (Ty::Int(Int::U32), Ty::Int(Int::U64));
        let is = |w: &Self, v: u32| bin(BinOp::Eq, w.get(l.c), u32_(v));
        let outcome = |b: TracedBuild| u32_(b.as_wire());
        let fault = self.call(
            TRACE_FAULT_FN,
            vec![
                Arg::Place(place(l.s)),
                Arg::Value(self.get(l.k)),
                Arg::Place(place(l.from)),
            ],
            u32t.clone(),
        );
        let first = e(
            ExprKind::Index(Box::new(self.get(l.t)), Box::new(u64_(0))),
            u64t,
        );
        // save the site before the fault walk restores the concrete successor it replaced
        let mut failed = vec![
            self.assign(l.o, outcome(TracedBuild::Failed)),
            self.assign(l.site, first),
        ];
        let fault = if self.shape.view && self.shape.has_fault {
            failed.push(self.assign(l.t, self.get(l.s)));
            let mut args = vec![
                Arg::Place(place(l.s)),
                Arg::Place(place(l.t)),
                Arg::Value(self.get(l.k)),
            ];
            if self.shape.family {
                let cursor = self.local("failed_cursor", u64_array(self.shape.famw));
                failed.push(Stmt::Let {
                    local: cursor,
                    init: self.get(l.from),
                });
                args.push(Arg::Place(place(cursor)));
            }
            self.call("fault", args, u32t.clone())
        } else {
            fault
        };
        failed.push(self.assign(l.code, fault));
        // a count past MULT_MAX on a build no check of which failed is one copy at FORK_SITE
        let fork = vec![
            self.assign(l.o, outcome(TracedBuild::Fork)),
            self.assign(l.site, u64_(TraceSlots::FORK_SITE)),
        ];
        // a pruned successor's checks run where the model makes them; else it passes them
        let mut pruned = vec![self.assign(l.o, outcome(TracedBuild::Pruned))];
        if self.shape.pruned {
            pruned.push(self.assign(
                l.code,
                self.call(
                    "pruned",
                    vec![
                        Arg::Place(place(l.s)),
                        Arg::Value(self.get(l.k)),
                        Arg::Place(place(l.from)),
                    ],
                    u32t,
                ),
            ));
        }
        let build = TraceEvent::Build {
            slot: Box::new(self.get(l.k)),
            copies: Box::new(self.get(l.j)),
            outcome: Box::new(self.get(l.o)),
            code: Box::new(self.get(l.code)),
            site: Box::new(self.get(l.site)),
            cursor: Box::new(self.get(l.from)),
            state: Box::new(self.get(l.t)),
        };
        vec![
            Stmt::Let {
                local: l.o,
                init: outcome(TracedBuild::Kept),
            },
            Stmt::Let {
                local: l.code,
                init: u32_(0),
            },
            Stmt::Let {
                local: l.site,
                init: u64_(warpspec_abi::NO_SITE),
            },
            Stmt::If {
                cond: is(self, warpspec_abi::OVERFLOW),
                then: Block { stmts: failed },
                els: Some(Block {
                    stmts: vec![Stmt::If {
                        cond: self.get(l.wide),
                        then: Block { stmts: fork },
                        els: Some(Block {
                            stmts: vec![Stmt::If {
                                cond: is(self, warpspec_abi::CONSTRAINED),
                                then: Block { stmts: pruned },
                                els: Some(Block {
                                    stmts: vec![Stmt::If {
                                        cond: is(self, warpspec_abi::INTERMEDIATE),
                                        then: Block {
                                            stmts: vec![
                                                self.assign(
                                                    l.o,
                                                    outcome(TracedBuild::Intermediate),
                                                ),
                                            ],
                                        },
                                        els: None,
                                    }],
                                }),
                            }],
                        }),
                    }],
                }),
            },
            self.report(l, build),
        ]
    }

    /// Every build of slot `k`: one, or one per value a family's cursor walks
    fn slot(&mut self, l: &L, walk: TraceWalk) -> Vec<Stmt> {
        let shape = *self.shape;
        let zeros = || e(ExprKind::Fill(Box::new(u64_(0))), u64_array(shape.famw));
        let mut args = vec![
            Arg::Place(place(l.s)),
            Arg::Place(place(l.t)),
            Arg::Value(self.get(l.k)),
        ];
        if shape.family {
            args.push(Arg::Place(place(l.it)));
        }
        let build = vec![
            Stmt::Let {
                local: l.t,
                init: self.get(l.s),
            },
            Stmt::Let {
                local: l.r,
                init: self.call("build", args, Ty::Int(Int::U32)),
            },
        ];
        let judge = self.judge(l, walk);
        if !shape.family {
            let mut out = vec![Stmt::Let {
                local: l.from,
                init: zeros(),
            }];
            out.extend(build);
            out.extend(judge);
            return out;
        }
        let done = self.call("cursor_done", vec![Arg::Place(place(l.it))], Ty::Bool);
        let mut body = vec![Stmt::Let {
            local: l.from,
            init: self.get(l.it),
        }];
        body.extend(build);
        body.extend(judge);
        body.push(Stmt::If {
            cond: done,
            then: Block {
                stmts: vec![Stmt::Break],
            },
            els: None,
        });
        vec![
            Stmt::Let {
                local: l.it,
                init: zeros(),
            },
            Stmt::Loop {
                body: Block { stmts: body },
            },
        ]
    }
}

/// The walk `walk` over slots of shape `shape`
fn walk(shape: &SlotShape, walk: TraceWalk) -> Func {
    let (u32t, u64t, state) = (Ty::Int(Int::U32), Ty::Int(Int::U64), u64_array(shape.words));
    let mut w = W {
        shape,
        locals: Vec::new(),
    };
    let l = L {
        s: w.local("s", state.clone()),
        n: w.local("n", u32t.clone()),
        k: w.local("k", u32t.clone()),
        t: w.local("t", state),
        from: w.local("from", u64_array(shape.famw)),
        it: w.local("it", u64_array(shape.famw)),
        r: w.local("r", u32t.clone()),
        c: w.local("c", u32t.clone()),
        j: w.local("j", u32t.clone()),
        wide: w.local("wide", Ty::Bool),
        code: w.local("code", u32t.clone()),
        o: w.local("o", u32t.clone()),
        site: w.local("site", u64t.clone()),
        m: w.local("m", u64_array(shape.mask_words)),
        w: w.local("w", u64t.clone()),
        b: w.local("b", u64t.clone()),
    };
    let slot = w.slot(&l, walk);
    let mut stmts = vec![Stmt::Let {
        local: l.n,
        init: u32_(0),
    }];
    match shape.every {
        Some(slots) => {
            let mut body = slot;
            body.push(w.assign(l.k, bin(BinOp::Add, w.get(l.k), u32_(1))));
            stmts.push(Stmt::Let {
                local: l.k,
                init: u32_(0),
            });
            stmts.push(Stmt::While {
                cond: bin(BinOp::Lt, w.get(l.k), u32_(slots)),
                body: Block { stmts: body },
            });
        }
        None => {
            let mask = w.call(
                "enabled",
                vec![Arg::Place(place(l.s))],
                w.locals[l.m.0 as usize].ty.clone(),
            );
            // k = (w as u32) * 64 + b.trailing_zeros(); b &= b - 1
            let k = bin(
                BinOp::Add,
                bin(
                    BinOp::Mul,
                    e(ExprKind::Cast(Box::new(w.get(l.w))), u32t.clone()),
                    u32_(64),
                ),
                e(
                    ExprKind::Intrinsic(Intrinsic::TrailingZeros, vec![w.get(l.b)]),
                    u32t,
                ),
            );
            let mut bits = vec![
                Stmt::Let {
                    local: l.k,
                    init: k,
                },
                w.assign(
                    l.b,
                    bin(
                        BinOp::BitAnd,
                        w.get(l.b),
                        bin(BinOp::Sub, w.get(l.b), u64_(1)),
                    ),
                ),
            ];
            bits.extend(slot);
            let word = e(
                ExprKind::Index(Box::new(w.get(l.m)), Box::new(w.get(l.w))),
                u64t,
            );
            stmts.extend([
                Stmt::Let {
                    local: l.m,
                    init: mask,
                },
                Stmt::Let {
                    local: l.w,
                    init: u64_(0),
                },
                Stmt::While {
                    cond: bin(BinOp::Lt, w.get(l.w), u64_(shape.mask_words)),
                    body: Block {
                        stmts: vec![
                            Stmt::Let {
                                local: l.b,
                                init: word,
                            },
                            Stmt::While {
                                cond: bin(BinOp::Ne, w.get(l.b), u64_(0)),
                                body: Block { stmts: bits },
                            },
                            w.assign(l.w, bin(BinOp::Add, w.get(l.w), u64_(1))),
                        ],
                    },
                },
            ]);
        }
    }
    stmts.push(Stmt::Return(Some(w.get(l.n))));
    Func {
        name: walk.name().into(),
        params: vec![Param {
            local: l.s,
            pass: Pass::Ref,
        }],
        sink: true,
        ret: Ty::Int(Int::U32),
        locals: w.locals,
        labels: 0,
        body: Block { stmts },
    }
}
