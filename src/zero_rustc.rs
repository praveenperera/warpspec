mod replay;
pub mod search;
pub use replay::Outcome;
use search::{End, Event, Model};
use std::fmt::Display;
use std::{fs, process::Command};
use warpspec_cranelift::{CompiledModel, SinkEvent, StateBuf};
use warpspec_interp::{InitCount, Stats, Stop};
use warpspec_lir::VerifiedModule;

pub struct Found {
    pub stats: Stats,
    pub end: End,
    pub path: Vec<Vec<u64>>,
    seen: Vec<Vec<u64>>,
}
struct Jit(CompiledModel);
impl Model for Jit {
    fn invariant(&self, s: &[u64]) -> u32 {
        self.0.invariants_hold(s)
    }
    fn expand(&self, s: &[u64], events: &mut Vec<Event>) -> u32 {
        let mut out = StateBuf::new(s.len());
        let n = self.0.successors(s, &mut out);
        let mut states = out.states();
        if out.events().is_empty() {
            for t in states {
                events.push(Event::Generated);
                events.push(Event::Kept(t.to_vec()))
            }
        } else {
            for e in out.events() {
                match e {
                    SinkEvent::Kept => {
                        events.push(Event::Generated);
                        events.push(Event::Kept(
                            states.next().expect("one state per kept event").to_vec(),
                        ))
                    }
                    SinkEvent::Constrained => events.push(Event::Generated),
                    SinkEvent::Overflow => events.push(Event::Fault),
                    SinkEvent::Pruned(c) => events.push(Event::Pruned(*c)),
                }
            }
        }
        n
    }
}

fn error(e: impl Display) -> Stop {
    Stop::Unsupported(e.to_string())
}
pub fn run(m: &VerifiedModule, rustc: bool, keep_seen: bool) -> Result<Found, Stop> {
    let meta = &m.meta;
    let words = meta.words as usize;
    let (generated, distinct, depth, initial, widest_level, queue, end, mut path) = if rustc {
        let result = rust(m, keep_seen)?;
        let mut lines = result.lines();
        let fields = lines
            .next()
            .unwrap_or_default()
            .split_whitespace()
            .collect::<Vec<_>>();
        let [g, d, h, i, w, q, k, c] = fields.as_slice() else {
            return Err(error("invalid runner result"));
        };
        let end = match (*k, c.parse::<u32>().map_err(error)?) {
            ("passed", 0) => End::Passed,
            ("invariant", code) => End::Invariant(code),
            ("pruned", code) => End::Pruned(code),
            ("deadlock", 0) => End::Deadlock,
            ("fault", 0) => End::Fault,
            _ => return Err(error("invalid runner outcome")),
        };
        let mut path = vec![];
        for line in lines {
            let state = line
                .split_whitespace()
                .map(str::parse)
                .collect::<Result<Vec<u64>, _>>()
                .map_err(error)?;
            if state.len() != words {
                return Err(error("invalid runner state"));
            }
            path.push(state)
        }
        (
            g.parse().map_err(error)?,
            d.parse().map_err(error)?,
            h.parse().map_err(error)?,
            i.parse().map_err(error)?,
            w.parse().map_err(error)?,
            q.parse().map_err(error)?,
            end,
            path,
        )
    } else {
        let jit = Jit(CompiledModel::compile(m).map_err(error)?);
        let r = search::search(
            &jit,
            &meta.init,
            words,
            meta.init_generated,
            meta.check_deadlock,
        );
        let mut path = vec![];
        if keep_seen {
            path.extend(r.states.iter().map(|(s, _)| s.clone()));
        }
        let mut last = r.last;
        while let Some(j) = last {
            let (s, p) = &r.states[j];
            path.push(s.clone());
            last = *p
        }
        (
            r.generated,
            r.states.len() as u64,
            r.depth,
            r.initial,
            r.widest,
            r.queue,
            r.end,
            path,
        )
    };
    // both runners emit the optional discovery set before the reversed witness
    let seen = if keep_seen {
        let n = usize::try_from(distinct).map_err(error)?;
        if path.len() < n {
            return Err(error("incomplete compiled seen states"));
        }
        let witness = path.split_off(n);
        std::mem::replace(&mut path, witness)
    } else {
        Vec::new()
    };
    path.reverse();
    if (end == End::Passed) != path.is_empty() {
        return Err(error("invalid compiled witness length"));
    }
    Ok(Found {
        seen,
        stats: Stats {
            generated,
            distinct,
            depth,
            widest_level,
            queue,
            init: Some(InitCount {
                generated: meta.init_generated,
                distinct: initial,
            }),
            ..Stats::default()
        },
        end,
        path,
    })
}

fn rust(m: &VerifiedModule, keep_seen: bool) -> Result<String, Stop> {
    let source = warpspec_lir::rust_emit::emit_rust_with(
        m,
        &warpspec_lir::rust_emit::RustOptions {
            emit_pruned_trace: false,
            ..Default::default()
        },
    )
    .map_err(|e| error(format!("{e:?}")))?;
    let meta = &m.meta;
    let source = source.code;
    let driver = include_str!("zero_rustc/rust_model.rs");
    let search = include_str!("zero_rustc/search.rs");
    let code = format!(
        "{source}\nmod search {{\n{search}\n}}\n{driver}\nfn main(){{driver::run(&{:?},{},{},{},{keep_seen});}}",
        meta.init, meta.words, meta.init_generated, meta.check_deadlock
    );
    let temp = crate::download::TempDir(
        crate::upgrade::create_private_dir(&std::env::temp_dir(), "warpspec-model-")
            .map_err(error)?,
    );
    let dir = temp.path();
    let run = || {
        let src = dir.join("model.rs");
        let exe = dir.join(format!("runner{}", std::env::consts::EXE_SUFFIX));
        fs::write(&src, code).map_err(error)?;
        let build = Command::new("rustc")
            .arg("--edition=2024")
            .arg("-O")
            .arg(src)
            .arg("-o")
            .arg(&exe)
            .output()
            .map_err(error)?;
        if !build.status.success() {
            return Err(error(String::from_utf8_lossy(&build.stderr)));
        }
        let out = Command::new(exe).output().map_err(error)?;
        if !out.status.success() {
            return Err(error(String::from_utf8_lossy(&out.stderr)));
        }
        String::from_utf8(out.stdout).map_err(error)
    };
    run()
}

impl Found {
    pub fn canonical_states(
        &self,
        layout: &warpspec_trace::Layout,
        tree: &warpspec_value::canon::Tree,
    ) -> Result<Vec<Vec<warpspec_value::canon::CanonValue>>, Stop> {
        if self.seen.len() as u64 != self.stats.distinct {
            return Err(error("incomplete compiled seen states"));
        }
        Self::decode(&self.seen, layout, tree)
    }
    fn decode(
        states: &[Vec<u64>],
        layout: &warpspec_trace::Layout,
        tree: &warpspec_value::canon::Tree,
    ) -> Result<Vec<Vec<warpspec_value::canon::CanonValue>>, Stop> {
        states
            .iter()
            .map(|s| {
                layout
                    .try_decode(s)
                    .map_err(error)?
                    .into_iter()
                    .map(|(_, v)| val_to_canon(v, tree))
                    .collect()
            })
            .collect()
    }
}

pub(super) fn val_to_canon(
    v: warpspec_trace::Val,
    tree: &warpspec_value::canon::Tree,
) -> Result<warpspec_value::canon::CanonValue, Stop> {
    use warpspec_trace::Val;
    let ranked = |s: &str| {
        tree.names()
            .get(s)
            .ok_or_else(|| error(format!("unranked compiled name {s:?}")))
    };
    match v {
        Val::Int(i) => Ok(tree.int(i.try_into().map_err(error)?)),
        Val::Bool(b) => Ok(tree.bool(b)),
        Val::Str(s) => tree.str(ranked(&s)?).map_err(error),
        Val::Model(s) => tree.model(ranked(&s)?).map_err(error),
        Val::Set(xs) => {
            let members = xs
                .into_iter()
                .map(|x| val_to_canon(x, tree))
                .collect::<Result<Vec<_>, _>>()?;
            tree.set(members).map_err(error)
        }
        Val::Seq(xs) => {
            let elems = xs
                .into_iter()
                .map(|x| val_to_canon(x, tree))
                .collect::<Result<Vec<_>, _>>()?;
            tree.seq(elems).map_err(error)
        }
        Val::Rec(fs) => {
            let fields = fs
                .into_iter()
                .map(|(k, x)| Ok((ranked(&k)?, val_to_canon(x, tree)?)))
                .collect::<Result<Vec<_>, Stop>>()?;
            tree.record(fields).map_err(error)
        }
        Val::Fun(kvs) => {
            let graph = kvs
                .into_iter()
                .map(|(k, x)| Ok((val_to_canon(k, tree)?, val_to_canon(x, tree)?)))
                .collect::<Result<Vec<_>, Stop>>()?;
            tree.function(graph).map_err(error)
        }
    }
}
