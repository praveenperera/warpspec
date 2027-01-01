//! The three trace walks over one family slot and one plain failure: what each reports of every
//! kind of build, in order, and how a sink, an index past a table or a short state ends one

use warpspec_abi::{BUILT, CONSTRAINED, COUNT_SHIFT, DISABLED, FORK_SITE, OVERFLOW};
use warpspec_lir::build::{ModuleBuilder, StagedVal as V};
use warpspec_lir::interp::{Error, Interp, Sink, Value};
use warpspec_lir::ir::{Int, Module, Pass, Ty};
use warpspec_lir::opt::optimize;
use warpspec_lir::traced::{Event, Outcome, TraceWalk};
use warpspec_lir::{VerifiedModule, verify};

const U32: Ty = Ty::Int(Int::U32);
const FAULT: u32 = 5;
const PRUNED: u32 = 7;
const SITE: u64 = 99;

fn word() -> Ty {
    Ty::Array(Box::new(Ty::Int(Int::U64)), 1)
}

/// What slot 0 builds at each cursor: two copies kept, one pruned, an intermediate one, a
/// disabled one and a count past the packed field
const BUILDS: [u32; 5] = [
    2 << COUNT_SHIFT | BUILT,
    1 << COUNT_SHIFT | CONSTRAINED,
    1 << COUNT_SHIFT | DISABLED,
    DISABLED,
    BUILT,
];

/// Two slots: 0 walks [`BUILDS`] from the offset in the state's word, writing `10 + cursor`, and
/// 1 fails a check at [`SITE`]
fn model() -> Module {
    let mut m = ModuleBuilder::new();
    m.set_init(1, vec![0], 1);
    let meta = m.meta_mut();
    meta.tlc_action_ids = vec![0, 1];
    meta.pruned_checks = true;
    meta.pruned_lowered = true;
    meta.pruned_property = warpspec_abi::PRUNED_PROPERTY;
    meta.pruned_truncated = warpspec_abi::PRUNED_TRUNCATED;
    m.add_abi_model_consts().unwrap();
    for (name, n) in [("W", 1), ("SLOTS", 2), ("MASK_WORDS", 1), ("FAM", 1)] {
        m.add_u64_const(name, n).unwrap();
    }
    m.add_u32_table("BUILDS", &BUILDS).unwrap();
    m.func("enabled", word(), false, |f| {
        f.param("s", word(), Pass::Ref)?;
        f.body().ret(V::fill(V::u64(0b11), 1))
    })
    .unwrap();
    for name in ["build", "fault"] {
        m.func(name, U32, false, |f| {
            let s = f.param("s", word(), Pass::Ref)?;
            let t = f.param("t", word(), Pass::RefMut)?;
            let k = f.param("k", U32, Pass::Value)?;
            let it = f.param("it", word(), Pass::RefMut)?;
            let mut b = f.body();
            if name == "fault" {
                return b.ret(V::u32(FAULT));
            }
            b.if_then(k.get().eq(V::u32(1))?, |b| {
                b.assign(t.place(), V::fill(V::u64(SITE), 1))?;
                b.ret(V::u32(1 << COUNT_SHIFT | OVERFLOW))
            })?;
            let at = b.let_val("at", it.get().index(V::u64(0))?)?.get();
            b.assign(t.place(), V::fill(at.clone().wrapping_add(V::u64(10))?, 1))?;
            let next = at.clone().wrapping_add(V::u64(1))?;
            b.assign(
                it.place(),
                V::fill(next.rem_trunc(V::u64(BUILDS.len() as u64))?, 1),
            )?;
            let from = at.wrapping_add(s.get().index(V::u64(0))?)?;
            b.ret(b.const_val("BUILDS")?.index(from)?)
        })
        .unwrap();
    }
    m.func("cursor_done", Ty::Bool, false, |f| {
        let it = f.param("it", word(), Pass::Ref)?;
        f.body().ret(it.get().index(V::u64(0))?.eq(V::u64(0))?)
    })
    .unwrap();
    m.func("pruned", U32, false, |f| {
        f.param("s", word(), Pass::Ref)?;
        f.param("k", U32, Pass::Value)?;
        f.param("it", word(), Pass::Ref)?;
        f.body().ret(V::u32(PRUNED))
    })
    .unwrap();
    m.finish().unwrap()
}

/// The raw and the optimized model, which must report the same events
fn models() -> [VerifiedModule; 2] {
    let raw = model();
    [verify(optimize(&raw)).unwrap(), verify(raw).unwrap()]
}

/// The events a walk reported, which stops it after `limit` of them
struct Rows {
    limit: usize,
    rows: Vec<String>,
}

impl Sink for Rows {
    fn generated(&mut self) {
        panic!("a walk reports no generated event");
    }
    fn overflow(&mut self) {
        panic!("a walk reports no search overflow");
    }
    fn emit(&mut self, _: Value) {
        panic!("a walk emits no successor");
    }
    fn pruned(&mut self, _: u32) {
        panic!("a walk reports no search pruning");
    }
    fn trace(&mut self, ev: Event<'_>) -> Result<bool, Error> {
        self.rows.push(format!("{ev:?}"));
        Ok(self.rows.len() == self.limit)
    }
}

fn run(
    m: &VerifiedModule,
    walk: TraceWalk,
    state: &[u64],
    limit: usize,
) -> (Result<u32, Error>, Vec<String>) {
    let mut sink = Rows {
        limit,
        rows: Vec::new(),
    };
    let state = state.iter().map(|&w| Value::int(Int::U64, w.into()));
    let ret = Interp::new(m).unwrap().call(
        walk.name(),
        &mut [Value::Array(state.collect())],
        Some(&mut sink),
    );
    let count = ret.map(|v| u32::try_from(v.bits().unwrap()).unwrap());
    (count, sink.rows)
}

/// Each walk's events in order, and the copies counted when a sink stops at each
fn expected(walk: TraceWalk) -> (Vec<String>, Vec<u32>) {
    let kept = Event::Kept {
        slot: 0,
        copies: 2,
        state: &[10],
    };
    let pruned = Event::Pruned {
        slot: 0,
        code: PRUNED,
        cursor: &[1],
    };
    // a count past the field is one copy, kept before the overflow it stops the search with
    let one = Event::Kept {
        slot: 0,
        copies: 1,
        state: &[14],
    };
    let fork = Event::Overflow {
        slot: 0,
        site: FORK_SITE,
        check: false,
        cursor: &[4],
    };
    let failed = Event::Overflow {
        slot: 1,
        site: SITE,
        check: true,
        cursor: &[0],
    };
    let build = |slot, copies, outcome, cursor, state| Event::Build {
        slot,
        copies,
        outcome,
        cursor,
        state,
    };
    let (events, counts) = match walk {
        TraceWalk::Full => (vec![kept, pruned, one, fork, failed], vec![2, 3, 5, 5, 6]),
        TraceWalk::Builds => (vec![kept, one, fork, failed], vec![2, 5, 5, 6]),
        TraceWalk::Ordered => (
            vec![
                build(0, 2, Outcome::Kept, &[0], &[10]),
                build(0, 1, Outcome::Pruned { code: PRUNED }, &[1], &[11]),
                build(0, 1, Outcome::Intermediate, &[2], &[12]),
                build(0, 1, Outcome::Fork, &[4], &[14]),
                build(
                    1,
                    1,
                    Outcome::Failed {
                        fault: FAULT,
                        site: SITE,
                    },
                    &[0],
                    &[SITE],
                ),
            ],
            vec![2, 3, 4, 5, 6],
        ),
    };
    let rows = events.iter().map(|e| format!("{e:?}")).collect();
    (rows, counts)
}

#[test]
fn each_walk_reports_its_builds_in_order() {
    for m in models() {
        for walk in TraceWalk::ALL {
            let (rows, _) = expected(walk);
            assert_eq!(run(&m, walk, &[0], 0), (Ok(6), rows), "{walk:?}");
        }
    }
}

#[test]
fn a_sink_stops_each_walk_at_any_event() {
    for m in models() {
        for walk in TraceWalk::ALL {
            let (rows, counts) = expected(walk);
            for (k, count) in counts.into_iter().enumerate() {
                let want = (Ok(count), rows[..=k].to_vec());
                assert_eq!(run(&m, walk, &[0], k + 1), want, "{walk:?} at {k}");
            }
        }
    }
}

/// From offset 4 only the first build, a count past the field, is in the table: the next index
/// traps after its events, and from offset 5 nothing is reported
#[test]
fn an_index_past_the_table_ends_each_walk_where_it_traps() {
    let past = || {
        Err(Error::Panic(
            "index out of bounds: the len is 5 but the index is 5".into(),
        ))
    };
    for m in models() {
        for walk in TraceWalk::ALL {
            let first = match walk {
                TraceWalk::Full | TraceWalk::Builds => vec![
                    Event::Kept {
                        slot: 0,
                        copies: 1,
                        state: &[10],
                    },
                    Event::Overflow {
                        slot: 0,
                        site: FORK_SITE,
                        check: false,
                        cursor: &[0],
                    },
                ],
                TraceWalk::Ordered => vec![Event::Build {
                    slot: 0,
                    copies: 1,
                    outcome: Outcome::Fork,
                    cursor: &[0],
                    state: &[10],
                }],
            };
            let first = first.iter().map(|e| format!("{e:?}")).collect();
            assert_eq!(run(&m, walk, &[4], 0), (past(), first), "{walk:?}");
            assert_eq!(run(&m, walk, &[5], 0), (past(), vec![]), "{walk:?}");
        }
    }
}

#[test]
fn a_state_of_another_width_starts_no_walk() {
    for m in models() {
        for walk in TraceWalk::ALL {
            for state in [&[][..], &[0, 0]] {
                let (ret, rows) = run(&m, walk, state, 0);
                assert!(matches!(ret, Err(Error::Malformed(_))), "{walk:?}: {ret:?}");
                assert_eq!(rows, Vec::<String>::new());
            }
        }
    }
}
