//! TLC and CommunityModules operators that TLC implements in Java, evaluated in Rust when
//! the model is generated
//!
//! TLC evaluates an ASSUME, and every constant-level definition without parameters, once
//! before it computes a state. The operators here act on those evaluations the way TLC's
//! Java does: `ToString` formats a value as TLC prints it, `RandomElement` draws from a
//! seeded generator, `IOEnv` reads the generator's environment, the Json and CSV operators
//! read and write files, `Print` and `PrintT` print, and `TLCGet` and `TLCSet` read and
//! write TLC's registers and its configuration. Each draw, print and register write happens
//! inside a frame (an ASSUME, or a definition without parameters), which keeps it only when
//! the frame's value is a constant the generator memoizes for the whole model, as TLC
//! computes such a value once. A frame whose value depends on the state is evaluated again
//! for each state by TLC, so a draw inside it is refused and its prints are dropped with a
//! note. What an operator does for each state (`TLCGet("level")`, a register written while
//! exploring, printing a state's value) is refused here with the operator's name

use crate::cv::{CV, EVAL_ERROR, R, Sym, eval_error};
use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};

/// What `TLCGet("config")` reports and where file operators resolve relative paths
#[derive(Clone, Debug)]
pub struct Config {
    /// The seed `RandomElement` draws from, which `TLCGet("config").seed` reports
    pub seed: u64,
    /// The cfg's CHECK_DEADLOCK
    pub deadlock: bool,
    /// The directory relative file names are resolved against, TLC's working directory
    pub io_dir: PathBuf,
    /// The contents files had before an earlier generator run over the same inputs wrote
    /// them (`None` for a file that did not exist), read in place of the files, so this run
    /// sees what that one saw
    pub replay: Option<Snapshot>,
    /// Variables `IOEnv` reports differently from this process's environment, which the
    /// caller set for the generator alone (`None` removes one)
    pub env: Vec<(String, Option<String>)>,
}

/// What a POSTCONDITION reads of the run it follows, as TLC's `Tool.checkPostCondition`
/// evaluates it once the run ends: with no current state (`TLCState.Empty`) and the run's
/// counts and counterexample
#[derive(Clone, Debug)]
pub struct PostRun {
    /// `TLCGet(key)` for each count the run reports (`distinct`, `diameter`, `stats`...):
    /// the value, or an error: TLC's own (an `eval_error`) where TLC fails reading it in
    /// this mode, else why warpspec does not have it, which leaves the POSTCONDITION
    /// unchecked
    pub counts: BTreeMap<String, R<CV>>,
    /// `TLCGet("config")`
    pub config: Option<CV>,
    /// `TLCExt!CounterExample`, `[action |-> {...}, state |-> {...}]`, or why the run has
    /// none to give, such as a violation found under `--no-trace`
    pub counterexample: R<CV>,
    /// The spec's variables, which `TLCExt!Trace` names as undefined there
    pub vars: Vec<String>,
}

/// TLC's `CounterExample` of a run that found no violation: `[action |-> {}, state |-> {}]`
pub fn no_counterexample() -> CV {
    CV::rec(vec![
        ("action".into(), CV::set(Vec::new())),
        ("state".into(), CV::set(Vec::new())),
    ])
}

impl Default for Config {
    fn default() -> Self {
        Self {
            seed: 0,
            deadlock: true,
            io_dir: PathBuf::from("."),
            replay: None,
            env: Vec::new(),
        }
    }
}

/// What kind of evaluation a frame is, which decides what `TLCGet` reads there
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FrameKind {
    /// An ASSUME, which TLC evaluates with constant control: `TLCGet("level")` is 0 there
    Assume,
    /// A definition without parameters, constant when its value is memoized
    Def,
    /// A POSTCONDITION, which TLC evaluates once after the run with constant control and
    /// the run's counts (`PostRun`)
    PostCondition,
}

/// One evaluation that TLC performs once when its value is constant
struct Frame {
    kind: FrameKind,
    /// The generator state of the enclosing frame, restored when this one ends
    outer_rng: u64,
    /// The operator that drew a value TLC computes anew at each evaluation (`RandomElement`,
    /// `JavaTime`) inside the frame, not yet settled by a constant frame
    drawn: Option<&'static str>,
    /// Lines printed inside the frame, kept when it settles
    prints: Vec<String>,
    /// Register writes inside the frame, kept when it settles
    writes: Vec<(CV, CV)>,
    /// Whether the frame read or wrote something TLC computes per evaluation (a search count
    /// or a register), so its value must not be memoized for the whole model
    volatile: bool,
    /// The operator behind a value read inside the frame that a definition drew once, which
    /// a definition the cfg substitutes for a constant draws again for itself
    via: Option<&'static str>,
}

/// What a frame left behind, which the caller turns into a memo decision
pub struct Leave {
    /// Whether the frame's value may be memoized for the whole model
    pub memoize: bool,
}

/// A file write an ASSUME or a constant definition made, performed once the model is
/// generated
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Write {
    pub path: PathBuf,
    pub text: String,
    pub append: bool,
    /// Whether the write creates missing parent directories, as the Json module's do and
    /// CSVWrite does not
    pub mkdir: bool,
}

/// What each file a run wrote held before it: `Ok(None)` when it did not exist, `Err` with
/// the error reading it gave
pub type Snapshot = BTreeMap<PathBuf, Result<Option<String>, String>>;

/// What evaluating the constants did outside the model: lines printed, files written, and
/// what was read from outside the spec, so a cached generation must not stand in for it
#[derive(Clone, Debug, Default)]
pub struct Io {
    /// Lines TLC prints before its search, in order
    pub printed: Vec<String>,
    /// File writes, in order
    pub writes: Vec<Write>,
    /// What the evaluation read or did that another run may see differently, such as
    /// `reads the environment (IOEnv)` or `writes out.csv`
    pub effects: Vec<String>,
}

impl Io {
    /// Performs the file writes, returning what each written file held before (`None` when
    /// it did not exist), which a later run over the same inputs reads instead
    pub fn apply(&self) -> R<Snapshot> {
        use std::io::Write as _;
        let mut before = Snapshot::new();
        for w in &self.writes {
            if !before.contains_key(&w.path) {
                // a file this run could not have read either, such as one not in UTF-8, is
                // kept as the error a read gives
                let text = match std::fs::read_to_string(&w.path) {
                    Ok(t) => Ok(Some(t)),
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
                    Err(e) => Err(e.to_string()),
                };
                before.insert(w.path.clone(), text);
            }
        }
        for w in &self.writes {
            if let Some(dir) = w.path.parent()
                && w.mkdir
                && !dir.as_os_str().is_empty()
            {
                std::fs::create_dir_all(dir).map_err(|e| format!("{}: {e}", dir.display()))?;
            }
            let r = if w.append {
                std::fs::OpenOptions::new()
                    .create(true)
                    .append(true)
                    .open(&w.path)
                    .and_then(|mut f| f.write_all(w.text.as_bytes()))
            } else {
                std::fs::write(&w.path, &w.text)
            };
            r.map_err(|e| format!("{}: {e}", w.path.display()))?;
        }
        Ok(before)
    }
}

thread_local! {
    /// What the round whose ASSUME failed printed and wrote: TLC has done both by then, so
    /// they stand although the generation fails
    static FAILED_IO: RefCell<Option<Io>> = const { RefCell::new(None) };
}

/// What the generation round that stopped on a failed ASSUME printed and wrote, emptied
pub fn failed_io() -> Option<Io> {
    FAILED_IO.with(|f| f.borrow_mut().take())
}

/// The generation-time state of the Java-implemented operators
#[derive(Default)]
pub struct Builtins {
    config: Config,
    /// SplitMix64 state
    rng: Cell<u64>,
    frames: RefCell<Vec<Frame>>,
    /// TLC's registers as `TLCSet` left them in the ASSUMEs, by index or `"s:"` name
    registers: RefCell<BTreeMap<CV, CV>>,
    /// Lines printed by settled frames, file writes and effects
    io: RefCell<Io>,
    /// Notes for the model's header, such as a print that is not shown
    notes: RefCell<Vec<String>>,
    env: RefCell<Option<CV>>,
    /// Whether the definitions TLC computes before the ASSUMEs are being evaluated, where a
    /// file write happens as in an ASSUME
    startup: Cell<bool>,
    /// Whether a builtin failed the way TLC's Java fails, since the last `take_failed`
    failed: Cell<bool>,
    /// Memoized definitions whose value came from a draw, with the operator that drew
    drawn: RefCell<BTreeMap<String, &'static str>>,
    /// How many register reads and writes and draws there have been, which TLC performs at
    /// each evaluation, so a value computed while this changed must not be reused
    uncached: Cell<u64>,
    /// How many times a substituted definition has been evaluated afresh, which names each
    /// evaluation's random stream
    fresh: Cell<u64>,
    /// Whether definitions are being evaluated again rather than read from their values, as
    /// TLC computes a definition the cfg substitutes for a constant
    redrawing: Cell<bool>,
    /// Memoized definitions that read a value another definition drew, with the operator
    /// that drew it
    via: RefCell<BTreeMap<String, &'static str>>,
    /// The run a POSTCONDITION follows, which `TLCGet` and `TLCExt!CounterExample` read
    /// inside a `FrameKind::PostCondition` frame
    post: std::cell::OnceCell<PostRun>,
}

/// The TLC module's operators, evaluated natively unless a definition of the same name
/// shadows them
pub const TLC_OPS: &[&str] = &[
    "ToString",
    "RandomElement",
    "TLCGet",
    "TLCSet",
    "TLCEval",
    "JavaTime",
    "SortSeq",
    "Permutations",
];

impl Builtins {
    pub fn new(config: Config) -> Self {
        Self {
            rng: Cell::new(config.seed),
            config,
            ..Default::default()
        }
    }

    /// Starts a frame of `kind` evaluating `name`; every `enter` is matched by a `leave`.
    /// Each frame draws from its own stream, seeded by the seed and `name`, so what a
    /// definition draws does not depend on which definition the generator evaluates first
    pub fn enter(&self, kind: FrameKind, name: &str) {
        let outer_rng = self.rng.get();
        let mut h = self.config.seed ^ 0xcbf2_9ce4_8422_2325;
        for b in name.bytes() {
            h = (h ^ b as u64).wrapping_mul(0x0100_0000_01b3);
        }
        self.rng.set(h);
        self.frames.borrow_mut().push(Frame {
            kind,
            outer_rng,
            drawn: None,
            prints: Vec::new(),
            writes: Vec::new(),
            volatile: false,
            via: None,
        });
    }

    /// Ends the innermost frame. `constant` says whether its value is a constant that holds
    /// for the whole model; `name` names it for errors and notes. A frame that is not
    /// constant but drew a value TLC computes at each evaluation is refused, as TLC would
    /// draw again for each state
    pub fn leave(&self, constant: bool, name: &str) -> R<Leave> {
        let mut frames = self.frames.borrow_mut();
        let f = frames.pop().expect("leave without enter");
        self.rng.set(f.outer_rng);
        let settled = matches!(f.kind, FrameKind::Assume | FrameKind::PostCondition)
            || (constant && !f.volatile);
        // a constant frame that only read a count, inside an ASSUME, settles with the ASSUME
        if let Some(op) = f.drawn
            && !settled
            && (!constant || frames.is_empty())
        {
            // the frame is evaluated again for each state, where TLC draws again
            return Err(per_state(
                op,
                &format!(
                    "a new value each time TLC evaluates {name}, whose value depends on the state"
                ),
            ));
        }
        if let Some(op) = f.drawn
            && settled
            && f.kind == FrameKind::Def
        {
            self.drawn.borrow_mut().insert(name.to_string(), op);
        }
        if let Some(op) = f.via
            && settled
            && f.kind == FrameKind::Def
        {
            self.via.borrow_mut().insert(name.to_string(), op);
        }
        match frames.last_mut() {
            // an enclosing frame settles or drops these with its own value
            Some(up) if !settled => {
                up.volatile |= f.volatile;
                up.drawn = up.drawn.or(f.drawn);
                up.via = up.via.or(f.via);
                up.prints.extend(f.prints);
                up.writes.extend(f.writes);
            }
            Some(up) => {
                up.volatile |= f.volatile;
                // a settled definition's draw is a value drawn once that the enclosing frame
                // reads
                up.via = up
                    .via
                    .or(f.via)
                    .or(f.drawn.filter(|_| f.kind == FrameKind::Def));
                up.prints.extend(f.prints);
                up.writes.extend(f.writes);
            }
            None if settled => {
                if !f.prints.is_empty() {
                    self.effect("prints".into());
                }
                self.io.borrow_mut().printed.extend(f.prints);
                self.registers.borrow_mut().extend(f.writes);
            }
            None => {
                if !f.prints.is_empty() {
                    self.note(format!(
                        "Print in {name} not shown: TLC prints it each time it evaluates {name}, for each state"
                    ));
                }
            }
        }
        Ok(Leave {
            memoize: constant && !f.volatile,
        })
    }

    /// Whether an ASSUME encloses the current evaluation, which TLC evaluates with constant
    /// control
    pub fn in_assume(&self) -> bool {
        self.frames
            .borrow()
            .iter()
            .any(|f| f.kind == FrameKind::Assume)
    }

    /// The run a POSTCONDITION encloses the current evaluation of, if one does
    fn post(&self) -> Option<&PostRun> {
        let inside = self
            .frames
            .borrow()
            .iter()
            .any(|f| f.kind == FrameKind::PostCondition);
        self.post.get().filter(|_| inside)
    }

    /// Sets the run the POSTCONDITIONs evaluated from now on follow
    pub fn set_post(&self, run: PostRun) {
        let _ = self.post.set(run);
    }

    fn in_frame(&self) -> bool {
        !self.frames.borrow().is_empty()
    }

    /// Marks the evaluation of the definitions TLC computes before the ASSUMEs
    pub fn set_startup(&self, on: bool) {
        self.startup.set(on);
    }

    /// Whether a file write or `TLCSet("exit")` happens here, as TLC performs it once: in an
    /// ASSUME, or in a definition TLC computes before the ASSUMEs
    pub fn performs_effects(&self) -> bool {
        self.startup.get() || self.in_assume() || self.post().is_some()
    }

    /// Whether a builtin failed the way TLC's Java fails since the last call, which makes an
    /// ASSUME false rather than unchecked
    pub fn take_failed(&self) -> bool {
        self.failed.replace(false)
    }

    /// `m`, recorded as a failure of TLC's evaluation when it is one
    pub fn fail(&self, m: String) -> String {
        if m.starts_with(EVAL_ERROR) {
            self.failed.set(true);
        }
        m
    }

    /// Keeps what this round printed and wrote for [`failed_io`], as an ASSUME failed
    pub fn stash_io(&self) {
        let io = self.take_io();
        FAILED_IO.with(|f| *f.borrow_mut() = Some(io));
    }

    /// Refuses constant `c`, which the cfg substitutes by definition `def`, when `def` drew
    /// its value outside an ASSUME: TLC evaluates a substituted definition at each use and
    /// draws again, though it computes `def` itself once
    pub fn substituted(&self, c: &str, def: &str) -> R<()> {
        match self.drawn.borrow().get(def) {
            Some(op) if !self.in_assume() => Err(per_state(
                op,
                &format!(
                    "a new value each time TLC evaluates {c}, which the cfg substitutes by {def}"
                ),
            )),
            _ => Ok(()),
        }
    }

    /// Marks the innermost frame as holding a value TLC computes anew at each evaluation
    fn mark_drawn(&self, op: &'static str) {
        self.uncached.set(self.uncached.get() + 1);
        if let Some(f) = self.frames.borrow_mut().last_mut() {
            f.drawn = f.drawn.or(Some(op));
        }
    }

    /// Sets whether definitions are evaluated again instead of read from their values,
    /// returning what it was
    pub fn redraw(&self, on: bool) -> bool {
        self.redrawing.replace(on)
    }

    /// Whether definitions are evaluated again instead of read from their values
    pub fn redrawing(&self) -> bool {
        self.redrawing.get()
    }

    /// The name of one more evaluation of `def`, whose draws come from a stream no other
    /// evaluation uses
    pub fn redraw_name(&self, def: &str) -> String {
        let k = self.fresh.get();
        self.fresh.set(k + 1);
        format!("{def} #{k}")
    }

    /// Whether `def`'s value read a value another definition drew, so it changes when that
    /// definition draws again
    pub fn draws_via(&self, def: &str) -> bool {
        self.via.borrow().contains_key(def)
    }

    /// Notes that the innermost frame read the memoized value of `def`, which may have come
    /// from a draw
    pub fn read_def(&self, def: &str) {
        let op = (self.drawn.borrow().get(def).copied()).or(self.via.borrow().get(def).copied());
        if let Some(op) = op
            && let Some(f) = self.frames.borrow_mut().last_mut()
        {
            f.via = f.via.or(Some(op));
        }
    }

    /// A count that changes whenever an evaluation reads or sets a register or draws, so a
    /// cache of a value computed while it changed would hand out a stale register or a draw
    /// TLC makes again
    pub fn uncached(&self) -> u64 {
        self.uncached.get()
    }

    /// Whether `def` drew its value, so TLC draws again wherever it evaluates it anew
    pub fn drew(&self, def: &str) -> bool {
        self.drawn.borrow().contains_key(def)
    }

    /// The name of a fresh evaluation of `def`, substituted for `c`, whose draws come from a
    /// stream no other evaluation uses
    pub fn fresh_name(&self, c: &str, def: &str) -> String {
        let k = self.fresh.get();
        self.fresh.set(k + 1);
        format!("{c} <- {def} #{k}")
    }

    fn note(&self, n: String) {
        let mut notes = self.notes.borrow_mut();
        if !notes.contains(&n) {
            notes.push(n);
        }
    }

    /// What the constants printed, wrote and read so far, emptied
    pub fn take_io(&self) -> Io {
        std::mem::take(&mut self.io.borrow_mut())
    }

    fn effect(&self, e: String) {
        let mut io = self.io.borrow_mut();
        if !io.effects.contains(&e) {
            io.effects.push(e);
        }
    }

    /// Notes for the model's header, emptied
    pub fn take_notes(&self) -> Vec<String> {
        std::mem::take(&mut self.notes.borrow_mut())
    }

    fn next_u64(&self) -> u64 {
        // SplitMix64, as the simulator's walks use
        let s = self.rng.get().wrapping_add(0x9e37_79b9_7f4a_7c15);
        self.rng.set(s);
        let mut z = s;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&self, n: u64) -> u64 {
        self.next_u64() % n
    }

    /// Records a print: kept with its frame, or noted as not shown outside every frame
    fn print(&self, line: String, op: &str) {
        match self.frames.borrow_mut().last_mut() {
            Some(f) => f.prints.push(line),
            None => self.note(format!(
                "{op} evaluated for each state is not printed: the generator prints only what the ASSUMEs and constant definitions print"
            )),
        }
    }

    /// `PrintT(v)`, TRUE
    pub fn print_t(&self, v: &CV) -> CV {
        self.print(to_tlc_string(v), "PrintT");
        CV::Bool(true)
    }

    /// `Print(out, v)`, which is `v`
    pub fn print2(&self, out: &CV, v: &CV) -> CV {
        self.print(
            format!("{}  {}", to_tlc_string(out), to_tlc_string(v)),
            "Print",
        );
        v.clone()
    }

    /// Notes that a print outside every frame, whose value is known only for each state, is
    /// not shown
    pub fn print_skipped(&self, op: &str) {
        if !self.in_frame() {
            self.note(format!(
                "{op} evaluated for each state is not printed: the generator prints only what the ASSUMEs and constant definitions print"
            ));
        }
    }

    /// Whether `PrintT` and `Print` should evaluate and print their argument here
    pub fn prints_here(&self) -> bool {
        self.in_frame()
    }

    /// A TLC module operator `op` applied to constant `args`, or `None` when `op` is not one
    /// this evaluates (or takes other arguments)
    pub fn tlc(&self, op: &str, args: &[CV]) -> Option<R<CV>> {
        self.tlc_op(op, args).map(|r| r.map_err(|m| self.fail(m)))
    }

    fn tlc_op(&self, op: &str, args: &[CV]) -> Option<R<CV>> {
        Some(match (op, args) {
            ("ToString", [v]) => Ok(CV::Str(to_tlc_string(v))),
            ("TLCEval", [v]) => Ok(v.clone()),
            ("Permutations", [s]) => permutations(s),
            ("RandomElement", [s]) => self.random_element(s),
            ("TLCGet", [k]) => self.tlc_get(k),
            ("TLCSet", [k, v]) => self.tlc_set(k, v),
            _ => return None,
        })
    }

    /// The value of zero-arity TLC operator `name`, or `None`
    pub fn tlc_name(&self, name: &str) -> Option<R<CV>> {
        match name {
            "JavaTime" => Some(if self.in_frame() {
                // a cached generation would freeze the time TLC reads on every run, and a
                // definition whose value depends on the state reads it again for each state
                self.effect("reads the time (JavaTime)".into());
                self.mark_drawn("JavaTime");
                let secs = std::time::SystemTime::now()
                    .duration_since(std::time::UNIX_EPOCH)
                    .map(|d| d.as_secs())
                    .unwrap_or(0);
                // TLC keeps the low 31 bits of a 32-bit int
                Ok(CV::Int((secs as u32 & 0x7fff_ffff) as i64))
            } else {
                Err(per_state(
                    "JavaTime",
                    "the wall-clock time TLC reads for each state",
                ))
            }),
            _ => None,
        }
    }

    /// Whether `op` (`Module!Op`, or `TLCSet("exit")`) writes a file or stops TLC and gives
    /// TRUE, so a call the generator cannot perform can stop the run where it is reached
    /// instead of refusing the model
    pub fn is_effect(op: &str) -> bool {
        matches!(
            op,
            "Json!JsonSerialize"
                | "Json!ndJsonSerialize"
                | "CSV!CSVWrite"
                | "IOUtils!IOSerialize"
                | "IOUtils!Serialize"
                | "TLCSet(\"exit\")"
        )
    }

    /// Notes that evaluating effect `op` for a state stops the run, as the caller raises a
    /// check there
    pub fn trap(&self, op: &str) {
        self.note(format!(
            "{op} for a state stops the run with an evaluation error where it is reached: TLC performs it each time, which the generator does only in an ASSUME"
        ));
    }

    /// The error for TLC module operator `op` applied to a value known only at run time
    pub fn runtime_refusal(op: &str) -> Option<String> {
        TLC_OPS.contains(&op).then(|| {
            per_state(
                op,
                "a value known only for each state, which TLC computes in Java as it explores",
            )
        })
    }

    fn random_element(&self, s: &CV) -> R<CV> {
        if !self.in_frame() {
            return Err(per_state(
                "RandomElement",
                "a new value each time TLC evaluates it, for each state",
            ));
        }
        let v = self.draw(s)?;
        self.mark_drawn("RandomElement");
        Ok(v)
    }

    /// A member of finite set `s` drawn the way TLC's RandomElement draws one: a function,
    /// record or tuple set by drawing each component, `SUBSET b` by each member of `b` with
    /// probability 1/2, and any other set uniformly from its members
    fn draw(&self, s: &CV) -> R<CV> {
        match s {
            CV::Set(xs) if xs.is_empty() => {
                Err(eval_error("RandomElement of the empty set".into()))
            }
            CV::Set(xs) => Ok(xs[self.below(xs.len() as u64) as usize].clone()),
            CV::Sym(sym) => match &**sym {
                Sym::FuncSet(d, c) => {
                    let mut kv = Vec::new();
                    for k in d.elems()? {
                        kv.push((k, self.draw(c)?));
                    }
                    Ok(CV::fun(kv))
                }
                Sym::RecSet(fs) => {
                    let mut out = Vec::new();
                    for (n, x) in fs {
                        out.push((n.clone(), self.draw(x)?));
                    }
                    Ok(CV::rec(out))
                }
                Sym::Product(ss) => {
                    let mut out = Vec::new();
                    for x in ss {
                        out.push(self.draw(x)?);
                    }
                    Ok(CV::Tup(out))
                }
                Sym::Subset(b) => {
                    let base = b.elems()?;
                    let mut out = Vec::new();
                    for x in base {
                        if self.next_u64() >> 63 == 1 {
                            out.push(x);
                        }
                    }
                    Ok(CV::set(out))
                }
                Sym::Perms(b) => {
                    let mut xs = b.elems()?;
                    let domain = xs.clone();
                    // Fisher-Yates
                    for i in (1..xs.len()).rev() {
                        let j = self.below(i as u64 + 1) as usize;
                        xs.swap(i, j);
                    }
                    Ok(CV::fun(domain.into_iter().zip(xs).collect()))
                }
                _ => Err(eval_error(format!("RandomElement of the infinite set {s}"))),
            },
            _ => Err(eval_error(format!("RandomElement of a non-set {s}"))),
        }
    }

    fn tlc_get(&self, k: &CV) -> R<CV> {
        // a POSTCONDITION reads the counts of the run that ended, at level 0
        if let (Some(post), CV::Str(s)) = (self.post(), k) {
            let got = match s.as_str() {
                "level" => Some(Ok(CV::Int(0))),
                "config" => post.config.clone().map(Ok),
                _ => post.counts.get(s).cloned(),
            };
            if let Some(r) = got {
                self.volatile();
                return r;
            }
        }
        match k {
            CV::Int(i) if *i >= 0 => {
                if !self.in_assume() {
                    return Err(per_state(
                        "TLCGet",
                        "a register TLC keeps for each worker as it explores",
                    ));
                }
                self.volatile();
                self.register(k)
                    .ok_or_else(|| eval_error(format!("TLCGet({i}) of a register never set")))
            }
            CV::Str(s) => match s.as_str() {
                "config" => Ok(self.config()),
                "level" | "diameter" | "distinct" | "generated" | "queue" | "duration" => {
                    if !self.in_assume() {
                        return Err(per_state(
                            &format!("TLCGet(\"{s}\")"),
                            "a count of the search TLC keeps as it explores",
                        ));
                    }
                    self.volatile();
                    // TLC computes no state before the ASSUMEs, so every count is 0
                    Ok(CV::Int(0))
                }
                _ if s.starts_with("s:") => {
                    if !self.in_assume() {
                        return Err(per_state(
                            &format!("TLCGet(\"{s}\")"),
                            "a register TLC keeps for each worker as it explores",
                        ));
                    }
                    self.volatile();
                    self.register(k).ok_or_else(|| {
                        eval_error(format!("TLCGet(\"{s}\") of a register never set"))
                    })
                }
                // a Java system property; the generator has none, so TLC's default, the key
                _ if s.starts_with("-D") => Ok(CV::Str(s.clone())),
                _ => Err(format!("TLCGet(\"{s}\") is not supported")),
            },
            _ => Err(eval_error(format!("TLCGet of {k}"))),
        }
    }

    fn register(&self, k: &CV) -> Option<CV> {
        let pending = self
            .frames
            .borrow()
            .iter()
            .rev()
            .flat_map(|f| f.writes.iter().rev())
            .find(|(w, _)| w == k)
            .map(|(_, v)| v.clone());
        pending.or_else(|| self.registers.borrow().get(k).cloned())
    }

    /// Marks the frames enclosing this evaluation as reading something TLC computes per
    /// evaluation, so none of them is memoized
    fn volatile(&self) {
        self.uncached.set(self.uncached.get() + 1);
        for f in self.frames.borrow_mut().iter_mut() {
            f.volatile = true;
        }
    }

    fn tlc_set(&self, k: &CV, v: &CV) -> R<CV> {
        let valid = matches!(k, CV::Int(i) if *i >= 0)
            || matches!(k, CV::Str(s) if s.starts_with("s:") || s == "exit" || s == "pause");
        if !valid {
            return Err(eval_error(format!("TLCSet of {k}")));
        }
        if !self.in_assume() {
            return Err(per_state(
                "TLCSet",
                "a register TLC writes for each worker as it explores",
            ));
        }
        // TLC computes a definition that sets a register at each use, as TLCSet is not constant
        self.volatile();
        // TLCSet("exit", TRUE) stops a search, and there is none yet
        if matches!(k, CV::Int(_)) || matches!(k, CV::Str(s) if s.starts_with("s:")) {
            self.frames
                .borrow_mut()
                .last_mut()
                .expect("in an ASSUME")
                .writes
                .push((k.clone(), v.clone()));
        }
        Ok(CV::Bool(true))
    }

    /// `TLCGet("config")`: TLC's breadth-first search, as the generated model runs it
    fn config(&self) -> CV {
        if let Some(c) = self.post().and_then(|p| p.config.clone()) {
            return c;
        }
        CV::rec(vec![
            ("mode".into(), CV::Str("bfs".into())),
            ("deadlock".into(), CV::Bool(self.config.deadlock)),
            ("worker".into(), CV::Int(1)),
            ("seed".into(), CV::Str(self.config.seed.to_string())),
            ("fingerprint".into(), CV::Str("0".into())),
            ("install".into(), CV::Str(String::new())),
        ])
    }

    /// A CommunityModules operator that TLC implements in Java, by its qualified name
    /// `Module!Op`, applied to constant `args`; `None` when the generator does not compute it
    pub fn java(&self, op: &str, args: &[CV]) -> Option<R<CV>> {
        self.java_op(op, args).map(|r| r.map_err(|m| self.fail(m)))
    }

    fn java_op(&self, op: &str, args: &[CV]) -> Option<R<CV>> {
        Some(match (op, args) {
            ("SequencesExt!SetToSeq", [s]) => s.elems().map(CV::Tup),
            ("IOUtils!IOEnv", []) => Ok(self.env()),
            ("IOUtils!atoi", [CV::Str(s)]) => s
                .parse::<i32>()
                .map(|i| CV::Int(i as i64))
                .map_err(|_| eval_error(format!("atoi of \"{s}\""))),
            ("IOUtils!atoi", [v]) => Err(eval_error(format!("atoi of a non-string {v}"))),
            ("Json!ToJson", [v]) => json_node(v).map(|j| CV::Str(j.0)),
            ("Json!ToJsonArray", [v]) => json_array(v).map(|j| CV::Str(j.0)),
            ("Json!ToJsonObject", [v]) => json_object(v).map(|j| CV::Str(j.0)),
            ("Json!JsonSerialize", [CV::Str(p), v]) => self.json_serialize(p, v),
            ("Json!ndJsonSerialize", [CV::Str(p), v]) => self.nd_json_serialize(p, v),
            ("Json!JsonDeserialize", [CV::Str(p)]) => self.json_deserialize(p),
            ("Json!ndJsonDeserialize", [CV::Str(p)]) => self.nd_json_deserialize(p),
            ("CSV!CSVWrite", [CV::Str(t), v, CV::Str(p)]) => self.csv_write(t, v, p),
            // the run's counterexample in a POSTCONDITION, and TLC's empty one in an ASSUME,
            // before the run; TLC does not fold a definition that reads it into a constant
            ("TLCExt!CounterExample", []) => {
                if let Some(p) = self.post() {
                    self.volatile();
                    return Some(p.counterexample.clone());
                }
                if !self.in_assume() {
                    return Some(Err(per_state(
                        "TLCExt!CounterExample",
                        "the counterexample of the run, which TLC reads in a POSTCONDITION",
                    )));
                }
                self.volatile();
                Ok(no_counterexample())
            }
            ("TLCExt!ToTrace", [ce]) => to_trace(ce),
            // TLC evaluates a POSTCONDITION with no state, so Trace fails there
            ("TLCExt!Trace", []) if self.post().is_some() => {
                let vars = &self.post.get().expect("in a postcondition").vars;
                Err(eval_error(format!(
                    "In evaluating TLCExt!Trace, the state is not completely specified yet (variable{} {} undefined).",
                    if vars.len() > 1 { "s" } else { "" },
                    vars.join(", ")
                )))
            }
            _ => return None,
        })
    }

    fn env(&self) -> CV {
        self.effect("reads the environment (IOEnv)".into());
        self.env
            .borrow_mut()
            .get_or_insert_with(|| {
                let mut vars: BTreeMap<String, String> = std::env::vars_os()
                    .map(|(k, v)| {
                        (
                            k.to_string_lossy().into_owned(),
                            v.to_string_lossy().into_owned(),
                        )
                    })
                    .collect();
                for (k, v) in &self.config.env {
                    match v {
                        Some(v) => vars.insert(k.clone(), v.clone()),
                        None => vars.remove(k),
                    };
                }
                CV::rec(vars.into_iter().map(|(k, v)| (k, CV::Str(v))).collect())
            })
            .clone()
    }

    /// `p` resolved against the I/O directory as the system resolves it: a `..` steps out
    /// of what the name before it links to, and fails after a directory that is neither on
    /// disk nor made by a write recorded before. Whatever part exists is spelled canonically,
    /// so two spellings of one file, through `..` or a link, are one file to the writes
    fn path(&self, p: &str, op: &str) -> R<PathBuf> {
        use std::path::Component;
        let raw = Path::new(p);
        // absolute, so a `..` past the I/O directory's own name, such as `../data.json`
        // from the default `.`, steps into its parent
        let full = if raw.is_absolute() {
            raw.to_path_buf()
        } else {
            let joined = self.config.io_dir.join(raw);
            std::path::absolute(&joined).unwrap_or(joined)
        };
        let missing = || eval_error(format!("{op}: {p}: No such file or directory"));
        let mut cur = PathBuf::new();
        for c in full.components() {
            match c {
                Component::CurDir => {}
                Component::ParentDir => {
                    if cur.is_dir() {
                        cur = cur.canonicalize().map_err(|_| missing())?;
                    } else if !self.made_dir(&on_disk(&cur)) {
                        return Err(missing());
                    }
                    cur.pop();
                }
                c => cur.push(c),
            }
        }
        Ok(on_disk(&cur))
    }

    /// Whether a recorded write that makes its directories makes `dir`
    fn made_dir(&self, dir: &Path) -> bool {
        self.io
            .borrow()
            .writes
            .iter()
            .any(|w| w.mkdir && w.path != dir && w.path.starts_with(dir))
    }

    /// Whether a file write happens here: in an ASSUME or a definition TLC computes before
    /// the ASSUMEs, whose evaluation TLC performs exactly once
    fn writes_here(&self, op: &str) -> R<()> {
        if self.performs_effects() {
            Ok(())
        } else {
            Err(per_state(
                op,
                "a file TLC writes each time it evaluates the call, which the generator does only before the search",
            ))
        }
    }

    /// Records a file write, which the generator performs once the model is generated:
    /// `compile` may run several times, and a write must happen once
    fn write_file(&self, path: &str, text: &str, append: bool, mkdir: bool, op: &str) -> R<()> {
        self.writes_here(op)?;
        let p = self.path(path, op)?;
        // CSVWrite opens the file where it is, which fails without its directory
        if !mkdir
            && let Some(dir) = p.parent()
            && !dir.as_os_str().is_empty()
            && !dir.is_dir()
            && !self.made_dir(dir)
        {
            return Err(eval_error(format!(
                "{op}: {}: no such directory",
                p.display()
            )));
        }
        if p.is_dir() {
            return Err(eval_error(format!("{op}: {}: is a directory", p.display())));
        }
        self.effect(format!("writes {}", p.display()));
        self.io.borrow_mut().writes.push(Write {
            path: p,
            text: text.to_string(),
            append,
            mkdir,
        });
        Ok(())
    }

    /// The text of file `p` before this run's writes: what an earlier run over the same
    /// inputs saw, when this run replays it, or else the file
    fn base_text(&self, p: &Path) -> std::io::Result<String> {
        match self.config.replay.as_ref().and_then(|r| r.get(p)) {
            Some(Ok(Some(t))) => Ok(t.clone()),
            Some(Ok(None)) => Err(std::io::ErrorKind::NotFound.into()),
            Some(Err(e)) => Err(std::io::Error::other(e.clone())),
            None => std::fs::read_to_string(p),
        }
    }

    /// The text of a file, as the writes recorded so far leave it
    fn read_file(&self, path: &str, op: &str) -> R<String> {
        let p = self.path(path, op)?;
        self.effect(format!("reads {}", p.display()));
        let io = self.io.borrow();
        let last_full = io.writes.iter().rposition(|w| w.path == p && !w.append);
        let mut text = match last_full {
            Some(i) => io.writes[i].text.clone(),
            None => match self.base_text(&p) {
                Ok(t) => t,
                Err(e)
                    if e.kind() == std::io::ErrorKind::NotFound
                        && io.writes.iter().any(|w| w.path == p) =>
                {
                    String::new()
                }
                Err(e) => return Err(eval_error(format!("{op}: {}: {e}", p.display()))),
            },
        };
        for w in &io.writes[last_full.map_or(0, |i| i + 1)..] {
            if w.path == p {
                text.push_str(&w.text);
            }
        }
        Ok(text)
    }

    fn json_serialize(&self, path: &str, v: &CV) -> R<CV> {
        if !matches!(v, CV::Tup(_) | CV::Rec(_)) {
            return Err(eval_error(format!(
                "JsonSerialize of {v}, which is not a sequence or record"
            )));
        }
        let text = json_node(v)?.0;
        self.write_file(path, &text, false, true, "JsonSerialize")?;
        Ok(CV::Bool(true))
    }

    fn nd_json_serialize(&self, path: &str, v: &CV) -> R<CV> {
        let CV::Tup(xs) = v else {
            return Err(eval_error(format!(
                "ndJsonSerialize of {v}, which is not a sequence"
            )));
        };
        let mut text = String::new();
        for x in xs {
            text.push_str(&json_node(x)?.0);
            text.push('\n');
        }
        self.write_file(path, &text, false, true, "ndJsonSerialize")?;
        Ok(CV::Bool(true))
    }

    fn json_deserialize(&self, path: &str) -> R<CV> {
        let text = self.read_file(path, "JsonDeserialize")?;
        let j: serde_json::Value = serde_json::from_str(&text)
            .map_err(|e| eval_error(format!("JsonDeserialize: {path}: {e}")))?;
        from_json(&j)
    }

    fn nd_json_deserialize(&self, path: &str) -> R<CV> {
        let text = self.read_file(path, "ndJsonDeserialize")?;
        let mut out = Vec::new();
        for (i, line) in text.lines().enumerate() {
            // empty lines are skipped, as the ndjson spec says
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            let j: serde_json::Value = serde_json::from_str(line).map_err(|e| {
                eval_error(format!("ndJsonDeserialize: {path}: line {}: {e}", i + 1))
            })?;
            out.push(from_json(&j)?);
        }
        Ok(CV::Tup(out))
    }

    fn csv_write(&self, template: &str, v: &CV, path: &str) -> R<CV> {
        let CV::Tup(xs) = v else {
            return Err(eval_error(format!(
                "CSVWrite of {v}, which is not a sequence"
            )));
        };
        let params: Vec<String> = xs.iter().map(to_tlc_string).collect();
        let mut line = java_format(template, &params)?;
        line.push_str(if cfg!(windows) { "\r\n" } else { "\n" });
        self.write_file(path, &line, true, false, "CSVWrite")?;
        Ok(CV::Bool(true))
    }
}

/// `p` with its longest part on disk spelled canonically, links resolved, and the rest as
/// given
fn on_disk(p: &Path) -> PathBuf {
    let mut base = p.to_path_buf();
    let mut rest = Vec::new();
    loop {
        if let Ok(mut c) = base.canonicalize() {
            for r in rest.iter().rev() {
                c.push(r);
            }
            return c;
        }
        match (base.file_name().map(|f| f.to_os_string()), base.parent()) {
            (Some(f), Some(up)) => {
                rest.push(f);
                base = up.to_path_buf();
            }
            _ => return p.to_path_buf(),
        }
    }
}

/// What every refusal of an operator TLC evaluates for each state says, so the generator
/// can add where the spec calls it
pub const PER_STATE: &str = "the generated model does not track it yet";

/// The refusal of operator `op`, which reads or writes `what`
fn per_state(op: &str, what: &str) -> String {
    format!(
        "{op} needs {what}; {PER_STATE} (move the call into an ASSUME or a constant definition, or check this spec with TLC)"
    )
}

/// The text to look for in the spec to find the call a refusal names: the operator and, for
/// `TLCGet("level")`, its string argument
pub fn refused_call(msg: &str) -> Option<String> {
    if !msg.contains(PER_STATE) {
        return None;
    }
    // the refusal follows the context it was raised in, such as `invariant Inv: `
    let rest = msg[..msg.find(PER_STATE)?].rsplit(": ").next()?;
    let name: String = rest
        .chars()
        .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
        .collect();
    if name.is_empty() {
        return None;
    }
    let after = &rest[name.len()..];
    Some(match after.strip_prefix("(\"") {
        Some(arg) => format!("{name}(\"{}\")", arg.split('"').next()?),
        None => name,
    })
}

/// `Permutations(s)`: every bijection on a constant finite set, listed for at most
/// `LISTED_PERMUTATIONS` elements and held as `Permutations(s)` past that, so membership and
/// `Cardinality` need no listing
pub fn permutations(s: &CV) -> R<CV> {
    let xs = s.elems()?;
    if xs.len() > LISTED_PERMUTATIONS {
        return Ok(CV::Sym(Box::new(Sym::Perms(CV::Set(xs)))));
    }
    let mut perms: Vec<Vec<usize>> = vec![vec![]];
    for _ in 0..xs.len() {
        let mut next = Vec::new();
        for p in &perms {
            for i in (0..xs.len()).filter(|i| !p.contains(i)) {
                next.push([p.clone(), vec![i]].concat());
            }
        }
        perms = next;
    }
    Ok(CV::set(
        perms
            .into_iter()
            .map(|p| {
                CV::fun(
                    xs.iter()
                        .cloned()
                        .zip(p.into_iter().map(|i| xs[i].clone()))
                        .collect(),
                )
            })
            .collect(),
    ))
}

/// The most elements a set may have for `Permutations` of it to be listed (8! = 40,320)
pub const LISTED_PERMUTATIONS: usize = 8;

/// `SortSeq(s, Op)` as TLC's Java computes it: an insertion sort that moves each element
/// before its predecessor while `less(element, predecessor)` holds
pub fn sort_seq(xs: Vec<CV>, mut less: impl FnMut(&CV, &CV) -> R<bool>) -> R<CV> {
    let mut out: Vec<CV> = Vec::with_capacity(xs.len());
    for x in xs {
        let mut j = out.len();
        while j > 0 && less(&x, &out[j - 1])? {
            j -= 1;
        }
        out.insert(j, x);
    }
    Ok(CV::Tup(out))
}

/// `v` as TLC's `ToString` and `PrintT` write it
pub fn to_tlc_string(v: &CV) -> String {
    let mut s = String::new();
    write_tlc(&mut s, v);
    s
}

fn write_tlc(o: &mut String, v: &CV) {
    let list = |o: &mut String, xs: &[CV], open: &str, close: &str| {
        o.push_str(open);
        for (i, x) in xs.iter().enumerate() {
            if i > 0 {
                o.push_str(", ");
            }
            write_tlc(o, x);
        }
        o.push_str(close);
    };
    match v {
        CV::Bool(b) => o.push_str(if *b { "TRUE" } else { "FALSE" }),
        CV::Int(i) => {
            let _ = write!(o, "{i}");
        }
        CV::Str(s) => {
            o.push('"');
            for c in s.chars() {
                match c {
                    '"' => o.push_str("\\\""),
                    '\\' => o.push_str("\\\\"),
                    '\t' => o.push_str("\\t"),
                    '\n' => o.push_str("\\n"),
                    '\u{c}' => o.push_str("\\f"),
                    '\r' => o.push_str("\\r"),
                    c => o.push(c),
                }
            }
            o.push('"');
        }
        CV::Model(m) => o.push_str(m),
        CV::Tup(xs) => list(o, xs, "<<", ">>"),
        CV::Set(xs) => list(o, xs, "{", "}"),
        CV::Rec(fs) => {
            o.push('[');
            for (i, (n, x)) in fs.iter().enumerate() {
                if i > 0 {
                    o.push_str(", ");
                }
                let _ = write!(o, "{n} |-> ");
                write_tlc(o, x);
            }
            o.push(']');
        }
        CV::Fun(kv) => {
            o.push('(');
            for (i, (k, x)) in kv.iter().enumerate() {
                if i > 0 {
                    o.push_str(" @@ ");
                }
                write_tlc(o, k);
                o.push_str(" :> ");
                write_tlc(o, x);
            }
            o.push(')');
        }
        // TLC lists a finite set it holds described, such as [S -> T], when it prints it
        CV::Sym(s) => match v.elems() {
            Ok(xs) => list(o, &xs, "{", "}"),
            Err(_) => write_sym(o, s),
        },
    }
}

fn write_sym(o: &mut String, s: &Sym) {
    let join = |o: &mut String, xs: &[CV], sep: &str| {
        for (i, x) in xs.iter().enumerate() {
            if i > 0 {
                o.push_str(sep);
            }
            write_tlc(o, x);
        }
    };
    match s {
        Sym::Nat => o.push_str("Nat"),
        Sym::Int => o.push_str("Int"),
        Sym::Str => o.push_str("STRING"),
        Sym::Seq(e) => {
            o.push_str("Seq(");
            write_tlc(o, e);
            o.push(')');
        }
        Sym::FuncSet(d, c) => {
            o.push('[');
            write_tlc(o, d);
            o.push_str(" -> ");
            write_tlc(o, c);
            o.push(']');
        }
        Sym::Subset(b) => {
            o.push_str("SUBSET ");
            write_tlc(o, b);
        }
        Sym::RecSet(fs) => {
            o.push('[');
            for (i, (n, x)) in fs.iter().enumerate() {
                if i > 0 {
                    o.push_str(", ");
                }
                let _ = write!(o, "{n} : ");
                write_tlc(o, x);
            }
            o.push(']');
        }
        Sym::Product(xs) => join(o, xs, " \\X "),
        Sym::Cup(xs) => join(o, xs, " \\cup "),
        Sym::Diff(a, b) => {
            write_tlc(o, a);
            o.push_str(" \\ ");
            write_tlc(o, b);
        }
        Sym::Perms(b) => {
            o.push_str("Permutations(");
            write_tlc(o, b);
            o.push(')');
        }
    }
}

/// JSON text, as Gson writes it compactly
pub struct Json(pub String);

fn json_string(o: &mut String, s: &str) {
    o.push('"');
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            '\n' => o.push_str("\\n"),
            '\r' => o.push_str("\\r"),
            '\t' => o.push_str("\\t"),
            '\u{8}' => o.push_str("\\b"),
            '\u{c}' => o.push_str("\\f"),
            // Gson escapes the JavaScript line terminators too
            '\u{2028}' | '\u{2029}' => {
                let _ = write!(o, "\\u{:04x}", c as u32);
            }
            c if (c as u32) < 0x20 => {
                let _ = write!(o, "\\u{:04x}", c as u32);
            }
            c => o.push(c),
        }
    }
    o.push('"');
}

/// `v` as the Json module's `getNode` converts it: records and functions as objects (a
/// function on 1..n as an array), sequences and sets as arrays, model values as strings
fn json_node(v: &CV) -> R<Json> {
    let mut o = String::new();
    write_json(&mut o, v)?;
    Ok(Json(o))
}

fn write_json(o: &mut String, v: &CV) -> R<()> {
    match v {
        CV::Bool(b) => o.push_str(if *b { "true" } else { "false" }),
        CV::Int(i) => {
            let _ = write!(o, "{i}");
        }
        CV::Str(s) | CV::Model(s) => json_string(o, s),
        CV::Tup(xs) => write_json_array(o, xs)?,
        CV::Set(_) | CV::Sym(_) => write_json_array(o, &v.elems()?)?,
        CV::Rec(_) | CV::Fun(_) => write_json_object(o, v)?,
    }
    Ok(())
}

fn write_json_array(o: &mut String, xs: &[CV]) -> R<()> {
    o.push('[');
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            o.push(',');
        }
        write_json(o, x)?;
    }
    o.push(']');
    Ok(())
}

/// A record or function as a JSON object: a key that is not a string is written as TLC
/// prints it, and a tuple's keys are its 0-based positions, as `getObjectNode` writes them
fn write_json_object(o: &mut String, v: &CV) -> R<()> {
    let pairs: Vec<(String, CV)> = match v {
        CV::Rec(fs) => fs.clone(),
        CV::Tup(xs) => xs
            .iter()
            .enumerate()
            .map(|(i, x)| (i.to_string(), x.clone()))
            .collect(),
        CV::Fun(kv) => kv
            .iter()
            .map(|(k, x)| {
                let key = match k {
                    CV::Str(s) => s.clone(),
                    k => to_tlc_string(k),
                };
                (key, x.clone())
            })
            .collect(),
        _ => return Err(eval_error(format!("{v} as a JSON object"))),
    };
    o.push('{');
    for (i, (k, x)) in pairs.iter().enumerate() {
        if i > 0 {
            o.push(',');
        }
        json_string(o, k);
        o.push(':');
        write_json(o, x)?;
    }
    o.push('}');
    Ok(())
}

fn json_array(v: &CV) -> R<Json> {
    let mut o = String::new();
    match v {
        CV::Tup(xs) => write_json_array(&mut o, xs)?,
        CV::Set(_) | CV::Sym(_) => write_json_array(&mut o, &v.elems()?)?,
        // a function that is not a sequence is an object, as `getArrayNode` falls back to;
        // a record it cannot convert
        CV::Fun(_) => write_json_object(&mut o, v)?,
        _ => return Err(eval_error(format!("ToJsonArray of {v}"))),
    }
    Ok(Json(o))
}

fn json_object(v: &CV) -> R<Json> {
    let mut o = String::new();
    write_json_object(&mut o, v)?;
    Ok(Json(o))
}

/// A JSON value as the Json module reads it: arrays as sequences, objects as records,
/// numbers as 32-bit integers (see [`gson_int`])
fn from_json(j: &serde_json::Value) -> R<CV> {
    use serde_json::Value as J;
    Ok(match j {
        J::Array(xs) => CV::Tup(xs.iter().map(from_json).collect::<R<_>>()?),
        J::Object(m) => CV::rec(
            m.iter()
                .map(|(k, v)| Ok((k.clone(), from_json(v)?)))
                .collect::<R<_>>()?,
        ),
        J::Bool(b) => CV::Bool(*b),
        J::String(s) => CV::Str(s.clone()),
        J::Number(n) => CV::Int(gson_int(n)),
        J::Null => return Err(eval_error("JSON null has no TLA+ value".into())),
    })
}

/// A JSON number as Gson's `getAsInt` reads it: an integer narrowed to its low 32 bits, and
/// any other number's integer part narrowed the same way, so 1.9 is 1
fn gson_int(n: &serde_json::Number) -> i64 {
    if let Some(i) = n.as_i64() {
        return i64::from(i as i32);
    }
    if let Some(u) = n.as_u64() {
        return i64::from(u as u32 as i32);
    }
    // the remainder keeps the low 32 bits of the integer part exactly
    let f = n.as_f64().unwrap_or(0.0).trunc() % 4_294_967_296.0;
    i64::from(f as i64 as i32)
}

/// Java's `String.format(template, params)` for the string parameters CSVWrite passes:
/// `%[index$][flags][width][.precision]conversion`, where `index` is a position or `<` for
/// the last one used. A string takes `s`, `b` (true) and `h` (its hash in hex), each
/// upper-cased as `S`, `B` and `H`, with only the `-` flag; `%%` and `%n` take none. Any
/// other conversion, or a flag a string cannot take, fails with the message Java's does
fn java_format(template: &str, params: &[String]) -> R<String> {
    let fail = |m: String| eval_error(format!("CSVWrite: {m}"));
    let mut out = String::new();
    let mut next = 0usize;
    let mut last: Option<usize> = None;
    let cs: Vec<char> = template.chars().collect();
    let mut i = 0;
    while i < cs.len() {
        if cs[i] != '%' {
            out.push(cs[i]);
            i += 1;
            continue;
        }
        let start = i;
        i += 1;
        let digits = |i: &mut usize| {
            let from = *i;
            while *i < cs.len() && cs[*i].is_ascii_digit() {
                *i += 1;
            }
            cs[from..*i].iter().collect::<String>()
        };
        // an explicit index is digits followed by `$`; otherwise the digits are flags and width
        let mut index = None;
        let save = i;
        let d = digits(&mut i);
        if !d.is_empty() && cs.get(i) == Some(&'$') {
            i += 1;
            index = Some(d);
        } else {
            i = save;
        }
        let mut flags = String::new();
        while let Some(&f) = cs.get(i).filter(|f| "-#+ 0,(<".contains(**f)) {
            if flags.contains(f) {
                return Err(fail(format!("Flags = '{f}'")));
            }
            flags.push(f);
            i += 1;
        }
        let width = digits(&mut i);
        let precision = if cs.get(i) == Some(&'.') {
            i += 1;
            Some(digits(&mut i))
        } else {
            None
        };
        let Some(&conv) = cs.get(i) else {
            return Err(fail(format!(
                "Format specifier '{}'",
                cs[start..].iter().collect::<String>()
            )));
        };
        i += 1;
        let spec: String = cs[start..i].iter().collect();
        // Java reads both as an int, and a width it would pad to gigabytes is refused here
        // rather than allocated
        const MAX_PAD: usize = 1 << 20;
        let bounded = |n: &str| -> R<usize> {
            match n.parse::<i32>() {
                Ok(v) if (v as usize) <= MAX_PAD => Ok(v as usize),
                Ok(_) => Err(fail(format!(
                    "width or precision {n} is past the {MAX_PAD} the generator writes"
                ))),
                Err(_) => Err(fail(n.to_string())),
            }
        };
        let width = if width.is_empty() {
            None
        } else {
            Some(bounded(&width)?)
        };
        let precision = match precision {
            // `%.s` names no precision, so Java reads the `.` as the conversion
            Some(p) if p.is_empty() => return Err(fail("Conversion = '.'".into())),
            Some(p) => Some(bounded(&p)?),
            None => None,
        };
        let left = flags.contains('-');
        if left && width.is_none() {
            return Err(fail(spec));
        }
        let pad = |text: String| match width {
            Some(w) if text.chars().count() < w => {
                let fill = " ".repeat(w - text.chars().count());
                if left { text + &fill } else { fill + &text }
            }
            _ => text,
        };
        match conv {
            '%' | 'n' => {
                if let Some(f) = flags.chars().find(|f| *f != '-') {
                    return Err(fail(format!("Flags = '{f}'")));
                }
                if let Some(p) = precision {
                    return Err(fail(p.to_string()));
                }
                if conv == 'n' {
                    if let Some(w) = width {
                        return Err(fail(w.to_string()));
                    }
                    out.push_str(if cfg!(windows) { "\r\n" } else { "\n" });
                } else {
                    out.push_str(&pad("%".into()));
                }
            }
            's' | 'S' | 'b' | 'B' | 'h' | 'H' => {
                // `#` needs a Formattable, which no string is
                if let Some(f) = flags.chars().find(|f| !"-<".contains(*f)) {
                    return Err(fail(format!("Conversion = {conv}, Flags = {f}")));
                }
                let at = if flags.contains('<') {
                    last
                } else if let Some(n) = &index {
                    n.parse::<usize>().ok().and_then(|n| n.checked_sub(1))
                } else {
                    next += 1;
                    Some(next - 1)
                };
                let Some(p) = at.and_then(|a| params.get(a)) else {
                    return Err(fail(format!("Format specifier '{spec}'")));
                };
                last = at;
                let text = match conv.to_ascii_lowercase() {
                    's' => p.clone(),
                    'b' => "true".into(),
                    _ => {
                        let h = p
                            .encode_utf16()
                            .fold(0i32, |h, u| h.wrapping_mul(31).wrapping_add(i32::from(u)));
                        format!("{:x}", h as u32)
                    }
                };
                let text = match precision {
                    Some(n) => text.chars().take(n).collect(),
                    None => text,
                };
                let text = if conv.is_ascii_uppercase() {
                    text.to_uppercase()
                } else {
                    text
                };
                out.push_str(&pad(text));
            }
            'c' | 'C' | 'd' | 'o' | 'x' | 'X' | 'e' | 'E' | 'f' | 'g' | 'G' | 'a' | 'A' | 't'
            | 'T' => return Err(fail(format!("{conv} != java.lang.String"))),
            c => return Err(fail(format!("Conversion = '{c}'"))),
        }
    }
    Ok(out)
}

/// `TLCExt!ToTrace(ce)`: the states of a `CounterExample` in order, `<<s_1, ..., s_n>>`
fn to_trace(ce: &CV) -> R<CV> {
    let not_one = || {
        eval_error(format!(
            "The first argument of ToTrace should be a CounterExample, but instead it is:\n{}",
            to_tlc_string(ce)
        ))
    };
    let CV::Rec(fields) = ce else {
        return Err(not_one());
    };
    let states = fields
        .iter()
        .find(|(f, _)| f == "state")
        .map(|(_, v)| v)
        .ok_or_else(not_one)?;
    let mut numbered = Vec::new();
    for s in states.elems()? {
        match s {
            CV::Tup(p) if p.len() == 2 => match &p[0] {
                CV::Int(i) => numbered.push((*i, p[1].clone())),
                _ => return Err(not_one()),
            },
            _ => return Err(not_one()),
        }
    }
    numbered.sort_by_key(|(i, _)| *i);
    Ok(CV::Tup(numbered.into_iter().map(|(_, s)| s).collect()))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A relative path resolves against the I/O directory's absolute form, so `..` from the
    /// default `.` names a file beside the working directory
    #[test]
    fn a_parent_path_from_the_default_directory_resolves() {
        let b = Builtins::new(Config::default());
        let cwd = std::env::current_dir().unwrap().canonicalize().unwrap();
        let p = b.path("../data.json", "JsonDeserialize").unwrap();
        assert_eq!(p, cwd.parent().unwrap().join("data.json"));
    }

    fn s(x: &str) -> CV {
        CV::Str(x.into())
    }

    #[test]
    fn to_string_follows_tlc() {
        let v = CV::Tup(vec![
            CV::Int(1),
            s("a\"b"),
            CV::set(vec![CV::Int(2), CV::Int(1)]),
            CV::rec(vec![
                ("b".into(), CV::Bool(true)),
                ("a".into(), CV::Model("m".into())),
            ]),
            CV::fun(vec![(CV::Int(2), s("x")), (CV::Int(3), s("y"))]),
            CV::Tup(vec![]),
        ]);
        assert_eq!(
            to_tlc_string(&v),
            r#"<<1, "a\"b", {1, 2}, [a |-> m, b |-> TRUE], (2 :> "x" @@ 3 :> "y"), <<>>>>"#
        );
    }

    #[test]
    fn sort_seq_is_tlc_insertion_sort() {
        let xs = vec![CV::Int(3), CV::Int(1), CV::Int(2), CV::Int(1)];
        let lt = |a: &CV, b: &CV| Ok(a.as_int()? < b.as_int()?);
        assert_eq!(
            sort_seq(xs.clone(), lt).unwrap(),
            CV::Tup(vec![CV::Int(1), CV::Int(1), CV::Int(2), CV::Int(3)])
        );
        // with <=, an element moves past equal predecessors, so equal elements swap
        let tagged: Vec<CV> = [(1, "a"), (0, "b"), (1, "c")]
            .iter()
            .map(|(k, t)| CV::Tup(vec![CV::Int(*k), s(t)]))
            .collect();
        let le =
            |a: &CV, b: &CV| Ok(a.apply(&CV::Int(1))?.as_int()? <= b.apply(&CV::Int(1))?.as_int()?);
        let CV::Tup(out) = sort_seq(tagged, le).unwrap() else {
            panic!()
        };
        let tags: Vec<CV> = out.iter().map(|x| x.apply(&CV::Int(2)).unwrap()).collect();
        assert_eq!(tags, vec![s("b"), s("c"), s("a")]);
    }

    #[test]
    fn random_element_is_seeded_and_needs_a_frame() {
        let draw = |seed| {
            let b = Builtins::new(Config {
                seed,
                ..Config::default()
            });
            b.enter(FrameKind::Assume, "ASSUME");
            let set = CV::Sym(Box::new(Sym::Subset(CV::set(
                (1..=40).map(CV::Int).collect(),
            ))));
            let v = b
                .tlc("RandomElement", std::slice::from_ref(&set))
                .unwrap()
                .unwrap();
            assert!(v.member(&set).unwrap());
            b.leave(true, "ASSUME").unwrap();
            v
        };
        assert_eq!(draw(7), draw(7));
        assert_ne!(draw(7), draw(8));

        let b = Builtins::default();
        let err = b
            .tlc("RandomElement", &[CV::set(vec![CV::Int(1)])])
            .unwrap()
            .unwrap_err();
        assert!(err.contains("for each state"), "{err}");
        // a draw in a frame whose value turns out to depend on the state is refused
        b.enter(FrameKind::Def, "D");
        b.tlc("RandomElement", &[CV::set(vec![CV::Int(1)])])
            .unwrap()
            .unwrap();
        let err = b.leave(false, "Pick").err().unwrap();
        assert!(err.contains("each time TLC evaluates Pick"), "{err}");
        assert_eq!(
            refused_call(&format!("invariant Inv: {err}")).as_deref(),
            Some("RandomElement")
        );
    }

    #[test]
    fn prints_and_registers_settle_with_their_frame() {
        let b = Builtins::default();
        b.enter(FrameKind::Assume, "ASSUME");
        b.print_t(&s("hi"));
        assert_eq!(
            b.tlc("TLCSet", &[CV::Int(1), CV::Int(5)]).unwrap(),
            Ok(CV::Bool(true))
        );
        assert_eq!(b.tlc("TLCGet", &[CV::Int(1)]).unwrap(), Ok(CV::Int(5)));
        assert_eq!(b.tlc("TLCGet", &[s("level")]).unwrap(), Ok(CV::Int(0)));
        b.leave(true, "ASSUME 1").unwrap();
        assert_eq!(b.take_io().printed, vec!["\"hi\"".to_string()]);

        // a frame that depends on the state drops its print, noting it
        b.enter(FrameKind::Def, "D");
        b.print2(&s("x"), &CV::Int(1));
        b.leave(false, "Inv").unwrap();
        assert!(b.take_io().printed.is_empty());
        assert!(b.take_notes()[0].contains("Print in Inv not shown"));

        // TLCGet("level") outside an ASSUME is refused, and inside a definition evaluated
        // from an ASSUME it keeps the definition from being memoized
        let err = b.tlc("TLCGet", &[s("level")]).unwrap().unwrap_err();
        assert_eq!(
            refused_call(&format!("CONSTRAINT 1: {err}")).as_deref(),
            Some("TLCGet(\"level\")")
        );
        b.enter(FrameKind::Assume, "ASSUME");
        b.enter(FrameKind::Def, "D");
        b.tlc("TLCGet", &[s("level")]).unwrap().unwrap();
        assert!(!b.leave(true, "Lvl").unwrap().memoize);
        b.leave(true, "ASSUME 2").unwrap();
    }

    #[test]
    fn json_round_trips_as_the_json_module_does() {
        let v = CV::rec(vec![
            ("n".into(), CV::Int(3)),
            ("s".into(), CV::set(vec![CV::Int(2), CV::Int(1)])),
            ("t".into(), CV::Tup(vec![s("a\nb"), CV::Bool(false)])),
            ("f".into(), CV::fun(vec![(CV::Int(2), CV::Int(0))])),
        ]);
        let j = json_node(&v).unwrap().0;
        assert_eq!(j, r#"{"f":{"2":0},"n":3,"s":[1,2],"t":["a\nb",false]}"#);
        let back = from_json(&serde_json::from_str(&j).unwrap()).unwrap();
        // sets come back as sequences and functions as records, as in TLC
        assert_eq!(back.field("n").unwrap(), CV::Int(3));
        assert_eq!(
            back.field("s").unwrap(),
            CV::Tup(vec![CV::Int(1), CV::Int(2)])
        );
        assert_eq!(
            back.field("f").unwrap(),
            CV::rec(vec![("2".into(), CV::Int(0))])
        );
    }

    #[test]
    fn java_format_takes_positional_and_sequential_strings() {
        let ps = vec!["{1, 2}".to_string(), "10".to_string()];
        assert_eq!(java_format("%1$s#%2$s", &ps).unwrap(), "{1, 2}#10");
        assert_eq!(java_format("%s,%s 100%%", &ps).unwrap(), "{1, 2},10 100%");
        assert!(java_format("%d", &ps).is_err());
    }

    #[test]
    fn permutations_past_eight_elements_stay_described() {
        let nine = CV::set((1..=9).map(CV::Int).collect());
        let p = permutations(&nine).unwrap();
        assert!(matches!(&p, CV::Sym(s) if matches!(**s, Sym::Perms(_))));
        let id = CV::Tup((1..=9).map(CV::Int).collect());
        let mut swapped: Vec<CV> = (1..=9).map(CV::Int).collect();
        swapped.swap(0, 8);
        assert!(id.member(&p).unwrap());
        assert!(CV::Tup(swapped).member(&p).unwrap());
        let mut dup: Vec<CV> = (1..=9).map(CV::Int).collect();
        dup[0] = CV::Int(2);
        assert!(!CV::Tup(dup).member(&p).unwrap());
        assert_eq!(
            permutations(&CV::set(vec![CV::Int(1), CV::Int(2)]))
                .unwrap()
                .elems()
                .unwrap()
                .len(),
            2
        );
    }
}
