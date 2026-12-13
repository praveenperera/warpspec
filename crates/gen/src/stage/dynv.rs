//! Values with no packed shape, held as handles into the model's interned arena
//!
//! A state variable typed `Ty::Dyn` stores a 32-bit handle (`warpspec_intern::gm`). Reading
//! it stages a `V::H`, and an operation with a `V::H` operand lifts its other operands into
//! the arena and calls the runtime there, so the value stays a handle until something needs
//! a packed scalar (an integer to add, a Boolean to branch on, a variable of a packed type to
//! store into). Every runtime call returns its result with whether it succeeded, raised as
//! TLC's evaluation error where the evaluation reaches it. Quantifiers, CHOOSE, set filters
//! and maps, and function constructors over a handle's members become runtime loops, each
//! one `let` whose block walks the members and stops where TLC stops
//!
//! Constants the model needs as handles are interned at generation time into the
//! generator's own arena, in order; the model replays the same steps (`seed`) when its
//! arena is created, so the ids written into the generated code name the same values

use super::*;
use warpspec_intern::gm::{SeedOp, encode_seed, seed_op};
use warpspec_intern::{InternArena, NameOrder};

/// The constants a model interns, in the order its seed replays them
pub struct Seeds {
    arena: InternArena,
    /// The names in TLC's order, which the model's arena orders strings and model values by
    order: Vec<String>,
    pub ops: Vec<(SeedOp, u32)>,
    vals: HashMap<CV, u32>,
    strs: HashMap<String, u32>,
    /// Each universe whose members a model looks up as handles, with its table's index
    pub tables: Vec<(Rc<Univ>, Vec<u32>)>,
    /// Each lazily tested constant set, with its index
    pub lazies: Vec<(CV, String)>,
}

impl Default for Seeds {
    fn default() -> Self {
        Seeds::new(&TlcOrder::default())
    }
}

impl Seeds {
    /// No constants yet, ordering names as TLC does in this model
    pub fn new(order: &TlcOrder) -> Self {
        let names = order.names();
        Seeds {
            arena: InternArena::new().with_order(NameOrder::new(names.iter().map(String::as_str))),
            order: names,
            ops: Vec::new(),
            vals: HashMap::new(),
            strs: HashMap::new(),
            tables: Vec::new(),
            lazies: Vec::new(),
        }
    }

    /// Orders the arena by `order` as TLC's startup closed it, the strings it made included;
    /// refused once a constant is interned in another order, whose handles would disagree
    pub fn reorder(&mut self, order: &TlcOrder) -> Result<(), String> {
        let names = order.names();
        if names == self.order {
            return Ok(());
        }
        if !(self.ops.is_empty()
            && self.vals.is_empty()
            && self.strs.is_empty()
            && self.tables.is_empty()
            && self.lazies.is_empty())
        {
            return Err(
                "the model interned constants before TLC's startup made its last string, so its arena may not order them as TLC does".into(),
            );
        }
        *self = Seeds::new(order);
        Ok(())
    }
}

/// What a model holding interned handles adds to its generated code
pub struct Prelude {
    pub order: Vec<String>,
    pub ops: Vec<(SeedOp, u32)>,
    pub tables: Vec<Vec<u32>>,
    pub lazies: Vec<String>,
}

impl Seeds {
    /// The seed and tables to emit
    pub fn prelude(self) -> Prelude {
        Prelude {
            order: self.order,
            ops: self.ops,
            tables: self.tables.into_iter().map(|(_, t)| t).collect(),
            lazies: self.lazies.into_iter().map(|(_, c)| c).collect(),
        }
    }

    /// The model's arena, its seed and its lookup tables, as Rust
    pub fn emit(p: &Prelude) -> String {
        let mut o = String::from(
            "
#[allow(unused_imports)]
use ::warpspec_intern::gm;
#[allow(unused_imports)]
use ::warpspec_intern::InternArena;

/// The state holds handles into the model's interned arena, so a checkpoint saves the arena
/// (its snapshot, and how to restore one) along with the states
pub const INTERN_HOOKS: Option<(fn() -> Vec<u8>, fn(&[u8]) -> Result<(), String>)> =
    Some((intern_export, intern_install));

static ARENA: gm::Model = gm::Model::new(&ORDER);

/// The model's interned values, seeded on first use
#[inline]
pub fn arena() -> &'static InternArena {
    ARENA.get(seed)
}

/// The arena's contents, for a checkpoint
pub fn intern_export() -> Vec<u8> {
    ARENA.export(seed)
}

/// Restores a checkpoint's arena before the model first uses its own
pub fn intern_install(bytes: &[u8]) -> Result<(), String> {
    ARENA.install(bytes, seed)
}

/// Interns the constants the generator interned, in its order, so each gets the id the
/// code below names it by
fn seed(a: &InternArena) {
    gm::seed_stream(a, &SEED, &SEED_STR);
}
",
        );
        let (stream, strs) = encode_seed(&p.ops);
        let nums: Vec<String> = stream.iter().map(|x| x.to_string()).collect();
        o.push_str(&format!(
            "\n/// The seed's steps (`gm::encode_seed`)\nstatic SEED: [u32; {}] = [{}];\n",
            nums.len(),
            nums.join(", ")
        ));
        let names: Vec<String> = p.order.iter().map(|x| crate::text::str_lit(x)).collect();
        o.push_str(&format!(
            "/// The names TLC interns, in its order, which orders the arena's strings and model values\nstatic ORDER: [&str; {}] = [{}];\n",
            names.len(),
            names.join(", ")
        ));
        let lits: Vec<String> = strs.iter().map(|x| crate::text::str_lit(x)).collect();
        o.push_str(&format!(
            "/// The seed's strings\nstatic SEED_STR: [&str; {}] = [{}];\n",
            lits.len(),
            lits.join(", ")
        ));
        for (k, t) in p.tables.iter().enumerate() {
            let xs: Vec<String> = t.iter().map(|x| x.to_string()).collect();
            o.push_str(&format!(
                "\n/// A universe's members as handles, by index\nstatic UH{k}: [u32; {}] = [{}];\n",
                t.len(),
                xs.join(", ")
            ));
        }
        for (k, c) in p.lazies.iter().enumerate() {
            o.push_str(&format!(
                "\n/// A set tested for membership without listing it\nfn lazy{k}() -> &'static gm::Lazy {{\n    static L: std::sync::OnceLock<gm::Lazy> = std::sync::OnceLock::new();\n    L.get_or_init(|| {c})\n}}\n"
            ));
        }
        o
    }

    fn run(&mut self, op: SeedOp) -> R<u32> {
        let raw = seed_op(&self.arena, &op).map_err(|e| format!("interning a constant: {e}"))?;
        self.ops.push((op, raw));
        Ok(raw)
    }
}

/// The loops over bounds' sets `hs`, outermost first: TLC varies the first bound fastest,
/// so it is the innermost loop, which decides where a short-circuit stops and which error
/// is reached first
fn tlc_levels(bounds: &[Bound], hs: Vec<String>) -> Vec<(&Bound, String)> {
    bounds.iter().zip(hs).rev().collect()
}

/// How a loop over a handle's members combines its body's values
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Fold {
    /// `\A`: TRUE until a member fails the body, where it stops
    All,
    /// `\E`: FALSE until a member satisfies the body, where it stops
    Any,
    /// CHOOSE: the first member that satisfies the body, TLC's error when none does
    Choose,
    /// `{x \in S : P}`: the members that satisfy the body
    Filter,
    /// `{e : x \in S}`: the body's values
    Map,
    /// `[x \in S |-> e]`: each member with the body's value
    Fun,
    /// `SelectSeq(s, Test)`: the elements of a sequence that satisfy the body, in order
    Select,
    /// The sum of the body's integers, as an `\E` forks TLC's successor walk once per witness
    Sum,
    /// The product of the body's integers, as an action-level `\A` forks it, its members
    /// walked as the `Walk` says
    Prod(Walk),
}

/// The order a loop over a handle's members walks them in
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Walk {
    /// TLC's order of the set's members
    InOrder,
    /// The first member, then the rest last first, as TLC walks an action-level `\A`
    /// before every variable is assigned (`gm::forall_walk`)
    FirstThenReverse,
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>>>
    Gen<'a, B, C>
{
    /// Whether the model holds interned values at all, so no other model pays for the
    /// checks that look for them
    pub fn interned(&self) -> bool {
        self.layout.as_ref().is_some_and(Layout::uses_arena)
    }

    /// A family slot's loop level over the members of the handle `h` (`act::family`): the
    /// member the level is at, and the level. Its cursor is the index of the member after the
    /// current one, 0 past the last
    pub fn h_level(&self, cx: &mut Cx, h: &str, site: usize) -> (V, Level) {
        let j = cx.family.len();
        cx.arena_calls += 1;
        // a witness search's loop steps a cursor of its own (`Gen::witness_loop`)
        let it = cx.cursor.clone().unwrap_or_else(|| "it".into());
        let ms = self.t(cx, "(&[u32], bool)", format!("gm::members(arena(), {h})"));
        self.check(
            cx,
            format!("{ms}.1"),
            Kind::Error(crate::stage::Raise::Core),
        );
        let n = self.t(cx, "u64", format!("{ms}.0.len() as u64"));
        let at = self.t(
            cx,
            "u64",
            format!("if {it}[{j}] == 0 {{ 0 }} else {{ {it}[{j}] - 1 }}"),
        );
        let cur = self.t(
            cx,
            "u32",
            format!("{ms}.0.get({at} as usize).copied().unwrap_or(0)"),
        );
        let level = self.loop_level(
            site,
            cur.clone(),
            format!("{n} > 0"),
            format!("if {at} + 1 < {n} {{ {at} + 2 }} else {{ 0 }}"),
        );
        (V::H(cur), level)
    }

    /// A Boolean read from the arena where `v` is a handle
    pub fn unh_bool(&self, cx: &mut Cx, v: V) -> V {
        match v {
            V::H(h) => self.h_bool(cx, &h),
            v => v,
        }
    }

    /// The handle literal of constant `c`, interned into the seed on first use
    pub fn h_const(&self, c: &CV) -> R<String> {
        Ok(format!("{}u32", self.h_seed(c)?))
    }

    /// The id of constant `c` in the seed, its parts seeded first
    fn h_seed(&self, c: &CV) -> R<u32> {
        if let Some(raw) = self.seeds.borrow().vals.get(c) {
            return Ok(*raw);
        }
        let list = |xs: &[CV]| xs.iter().map(|x| self.h_seed(x)).collect::<R<Vec<_>>>();
        let op = match c {
            CV::Bool(b) => SeedOp::Bool(*b),
            CV::Int(i) => SeedOp::Int(
                i32::try_from(*i).map_err(|_| format!("{i} is outside TLC's 32-bit integers"))?,
            ),
            CV::Str(x) => SeedOp::Str(x.clone()),
            CV::Model(m) => SeedOp::Model(m.clone()),
            CV::Tup(xs) => SeedOp::Seq(list(xs)?),
            CV::Rec(fs) => SeedOp::Rec(
                fs.iter()
                    .map(|(n, x)| Ok((self.h_str(n)?, self.h_seed(x)?)))
                    .collect::<R<_>>()?,
            ),
            CV::Fun(kv) => SeedOp::Func(
                kv.iter()
                    .map(|(k, x)| Ok((self.h_seed(k)?, self.h_seed(x)?)))
                    .collect::<R<_>>()?,
            ),
            CV::Set(xs) => SeedOp::Set(list(xs)?),
            CV::Sym(_) => {
                // a set with no finite listing has no handle
                let xs = c.elems()?;
                if xs.len() > MAX_RANGE {
                    return Err(format!(
                        "interning a constant set of {} members, over the {MAX_RANGE} the generator lists",
                        xs.len()
                    ).into());
                }
                SeedOp::Set(list(&xs)?)
            }
        };
        let mut s = self.seeds.borrow_mut();
        let raw = s.run(op)?;
        s.vals.insert(c.clone(), raw);
        Ok(raw)
    }

    /// The seeded string id of a record field name
    pub fn h_str(&self, n: &str) -> R<u32> {
        let mut s = self.seeds.borrow_mut();
        if let Some(raw) = s.strs.get(n) {
            return Ok(*raw);
        }
        let raw = s.run(SeedOp::Field(n.to_string()))?;
        s.strs.insert(n.to_string(), raw);
        Ok(raw)
    }

    /// The model's table of each member of `u` as a handle, by universe index
    fn h_table(&self, u: &Rc<Univ>) -> R<String> {
        if let Some(k) = self
            .seeds
            .borrow()
            .tables
            .iter()
            .position(|(w, _)| Rc::ptr_eq(w, u) || **w == **u)
        {
            return Ok(format!("UH{k}"));
        }
        let mut hs = Vec::new();
        for x in &u.list {
            let lit = self.h_const(x)?;
            hs.push(lit.trim_end_matches("u32").parse::<u32>().unwrap());
        }
        let mut s = self.seeds.borrow_mut();
        s.tables.push((u.clone(), hs));
        Ok(format!("UH{}", s.tables.len() - 1))
    }

    /// Calls `gm::f` with the arena, binding `(value, ok)` and raising TLC's error where the
    /// evaluation reaches a failure; the value's temp. Inside an arm TLC may skip, the call
    /// runs only where TLC evaluates it, since a call can intern a new string and so rank it
    /// before strings TLC builds first
    pub fn h_call(&self, cx: &mut Cx, ty: &str, f: &str, args: impl Into<ArenaArgs>) -> String {
        self.h_call_raising(cx, ty, f, args, crate::stage::Raise::Core)
    }

    /// [`Self::h_call`] for an operator whose failure TLC raises as `raise` says, such as a
    /// standard module's `Len` or `Head`
    pub fn h_call_raising(
        &self,
        cx: &mut Cx,
        ty: &str,
        f: &str,
        args: impl Into<ArenaArgs>,
        raise: crate::stage::Raise,
    ) -> String {
        self.h_call_kind(cx, ty, f, args, Kind::Error(raise))
    }

    /// [`Self::h_call`] recording a check of explicit `kind` (evaluation error or encoding limit)
    pub fn h_call_kind(
        &self,
        cx: &mut Cx,
        ty: &str,
        f: &str,
        args: impl Into<ArenaArgs>,
        kind: Kind,
    ) -> String {
        let t = self.h_try(cx, ty, f, args);
        self.check(cx, format!("{t}.1"), kind);
        self.t(cx, ty, format!("{t}.0"))
    }

    /// `h_call` without the check: the temp of the call's `(value, ok)`, for a caller that
    /// decides itself where a failure is TLC's error
    pub fn h_try(&self, cx: &mut Cx, ty: &str, f: &str, args: impl Into<ArenaArgs>) -> String {
        cx.arena_calls += 1;
        let args = args.into().0;
        let guard = self.conds_guard(cx).map(StageExpr::raw);
        if guard.is_some() {
            self.mark_guarded()
        }
        let expr =
            match warpspec_lir::ir::ArenaFn::from_name(f) {
                Some(op) if op.fallible() => {
                    use warpspec_lir::ir::Ty as Output;
                    debug_assert_eq!(
                        op.sig().1.tuple().and_then(|fields| fields.first()).map(
                            |field| match field {
                                Output::Bool => "bool",
                                Output::Int(i) => i.rust_name(),
                                _ => "aggregate",
                            }
                        ),
                        Some(ty),
                        "{op:?}"
                    );
                    StageExpr::runtime(expr::RuntimeOp::Call {
                        op,
                        args: args.into_iter().map(StageExpr::raw).collect(),
                        guard,
                    })
                }
                _ => {
                    let unread = match ty {
                        "u32" => "gm::boolean(arena(), false)",
                        "bool" => "false",
                        _ => "Default::default()",
                    };
                    StageExpr::raw(expr::arena_call(
                        f,
                        &args.join(", "),
                        guard.as_ref(),
                        unread,
                    ))
                }
            };
        self.bind_expr(cx, &format!("({ty}, bool)"), expr)
    }

    /// `f`, lifting a function's value, staged where its key is in the domain, `held`: its
    /// arena calls run and its checks are raised only there, and outside it the value's bits
    /// are not read. The handle built is read only where `held` holds too, so with no conds
    /// around it the staging is no more guarded than before (`mark_guarded`)
    fn lift_held<T>(&self, cx: &mut Cx, held: &str, f: impl FnOnce(&mut Cx) -> R<T>) -> R<T> {
        if held == "true" {
            return f(cx);
        }
        let (outer, guarded) = (cx.conds.is_empty(), self.guarded_code.get());
        let r = Self::under(cx, held, true, f);
        if outer {
            self.guarded_code.set(guarded);
        }
        r
    }

    /// `v` as a handle expression: a constant's seeded id, or code that interns it
    pub fn lift(&self, cx: &mut Cx, v: &V) -> R<String> {
        self.lose_forms(v);
        Ok(match v {
            V::H(h) => h.clone(),
            V::C(c) => self.h_const(c)?,
            V::I(e) => self.h_call(cx, "u32", "int", e),
            V::B(e) => {
                let (t, f) = (
                    self.h_const(&CV::Bool(true))?,
                    self.h_const(&CV::Bool(false))?,
                );
                self.t(cx, "u32", format!("if {e} {{ {t} }} else {{ {f} }}"))
            }
            V::E(u, code) => {
                let tab = self.h_table(u)?;
                // in an arm TLC may skip the code may be any bits, so it stays in the table
                if cx.conds.is_empty() {
                    self.t(cx, "u32", format!("{tab}[({code}) as usize]"))
                } else {
                    let last = u.len().saturating_sub(1);
                    self.t(cx, "u32", format!("{tab}[(({code}) as usize).min({last})]"))
                }
            }
            V::Tup(xs) => {
                let hs = xs.iter().map(|x| self.lift(cx, x)).collect::<R<Vec<_>>>()?;
                self.h_call(cx, "u32", "seq_of", &format!("&[{}]", hs.join(", ")))
            }
            V::Rec(fs) => {
                let mut parts = Vec::new();
                for (n, x) in fs {
                    let id = self.h_str(n)?;
                    parts.push(format!("({id}u32, {})", self.lift(cx, x)?));
                }
                self.h_call(cx, "u32", "rec_of", &format!("&[{}]", parts.join(", ")))
            }
            V::Fun(kv) => {
                let mut parts = Vec::new();
                for (k, x) in kv {
                    parts.push(format!("({}, {})", self.h_const(k)?, self.lift(cx, x)?));
                }
                self.h_call(cx, "u32", "fun_of", &format!("&[{}]", parts.join(", ")))
            }
            V::Seq(t, code, _) => {
                let Ty::Seq { cap, .. } = &**t else {
                    unreachable!()
                };
                let len = self.seq_len(cx, t, code);
                let mut hs = Vec::new();
                for k in 1..=cap.unwrap_or(0) {
                    let x = self.seq_at(cx, t, code, &V::C(CV::Int(k as i64)))?;
                    hs.push(self.lift(cx, &x)?);
                }
                let n = iv(&len)?;
                // in an arm TLC may skip the length may be any bits, so it stays in the elements
                let n = if cx.conds.is_empty() {
                    format!("({n}).max(0) as usize")
                } else {
                    format!("(({n}).max(0) as usize).min({})", hs.len())
                };
                self.h_call(cx, "u32", "seq_of", &format!("&[{}][..{n}]", hs.join(", ")))
            }
            V::Set(u, ws) => {
                let tab = self.h_table(u)?;
                let mut pushes = String::new();
                for (c, (code, may)) in ws.iter().enumerate() {
                    if *may == 0 {
                        continue;
                    }
                    pushes.push_str(&format!(
                        "let mut b = ({code}) & {may:#x}u64; while b != 0 {{ let i = b.trailing_zeros() as usize; b &= b - 1; m.push({tab}[{} + i]); }} ",
                        64 * c
                    ));
                }
                self.h_call(
                    cx,
                    "u32",
                    "set_of",
                    &format!("&{{ let mut m: Vec<u32> = Vec::new(); {pushes}m }}"),
                )
            }
            V::Elems(xs) => {
                let hs = xs.iter().map(|x| self.lift(cx, x)).collect::<R<Vec<_>>>()?;
                self.h_call(cx, "u32", "set_of", &format!("&[{}]", hs.join(", ")))
            }
            V::X(sx) if let SetX::Guarded(ms) = &**sx => {
                let V::H(h) = self.h_guarded(cx, ms.clone())? else {
                    unreachable!()
                };
                h
            }
            // a sparse set's used slots are its members
            V::Sparse(..) => {
                let ms = self.sp_members(cx, v)?;
                let V::H(h) = self.h_guarded(cx, ms)? else {
                    unreachable!()
                };
                h
            }
            V::RtFun(_, es) => {
                let mut pushes = String::new();
                for (k, held, x) in es {
                    let gc = match held {
                        V::C(CV::Bool(false)) => continue,
                        V::C(CV::Bool(true)) => "true".to_string(),
                        g => bv(g)?,
                    };
                    // a value outside the domain may be any bits, so it is lifted only there
                    let (kh, xh) =
                        self.lift_held(cx, &gc, |cx| Ok((self.lift(cx, k)?, self.lift(cx, x)?)))?;
                    pushes.push_str(&format!("if {gc} {{ m.push(({kh}, {xh})); }} "));
                }
                self.h_call(
                    cx,
                    "u32",
                    "fun_of",
                    &format!("&{{ let mut m: Vec<(u32, u32)> = Vec::new(); {pushes}m }}"),
                )
            }
            // SUBSET of a set of interned values, listed only where something ranges over it
            V::X(sx) if let SetX::Subset(inner) = &**sx => {
                let h = self.lift(cx, inner)?;
                self.h_call(cx, "u32", "powerset", &h)
            }
            V::X(_) => {
                let m = self.materialize(cx, v)?;
                if matches!(m, V::X(_)) {
                    return Err(format!("interning a described set {v:?}").into());
                }
                self.lift(cx, &m)?
            }
            V::Map {
                keys, dom, vals, ..
            } => {
                let mut pushes = String::new();
                for (i, (k, x)) in keys.list.iter().zip(vals).enumerate() {
                    let (code, may) = &dom[i / 64];
                    if may >> (i % 64) & 1 == 0 {
                        continue;
                    }
                    let kh = self.h_const(k)?;
                    let held = self.t(cx, "bool", format!("(({code}) >> {}) & 1 != 0", i % 64));
                    // a value outside the domain may be any bits, so it is lifted only there
                    let xh = self.lift_held(cx, &held, |cx| self.lift(cx, x))?;
                    pushes.push_str(&format!("if {held} {{ m.push(({kh}, {xh})); }} "));
                }
                self.h_call(
                    cx,
                    "u32",
                    "fun_of",
                    &format!("&{{ let mut m: Vec<(u32, u32)> = Vec::new(); {pushes}m }}"),
                )
            }
            V::Var(u, code, fields) => {
                cx.arena_calls += 1;
                // one record per field set, picked by the shape index
                let mut arms = String::new();
                for (i, shape) in u.list.iter().enumerate() {
                    let names = shape.elems()?;
                    let mut parts = Vec::new();
                    for (n, x) in fields {
                        if !names.contains(&CV::Str(n.clone())) {
                            continue;
                        }
                        let id = self.h_str(n)?;
                        parts.push(format!("({id}u32, {})", self.lift(cx, x)?));
                    }
                    arms.push_str(&format!(
                        "{i} => gm::rec_of(arena(), &[{}]), ",
                        parts.join(", ")
                    ));
                }
                let t = self.t(
                    cx,
                    "(u32, bool)",
                    format!("match ({code}) as usize {{ {arms}_ => (0u32, false) }}"),
                );
                self.check(cx, format!("{t}.1"), Kind::Error(crate::stage::Raise::Core));
                self.t(cx, "u32", format!("{t}.0"))
            }
        })
    }

    /// The handle `h` decoded as a packed value of type `t`, for a packed variable or
    /// operation; a value the type cannot hold stops the run as an overflow
    pub fn unlift(&self, cx: &mut Cx, t: &Ty, h: &str) -> R<V> {
        Ok(match t {
            Ty::Dyn => V::H(h.to_string()),
            Ty::Int { .. } => {
                let i = self.h_call(cx, "i64", "get_int", h);
                self.ti(cx, i, Some((i32::MIN as i64, i32::MAX as i64)))
            }
            Ty::Bool => V::B(self.h_call(cx, "bool", "get_bool", h)),
            Ty::Enum(u) => {
                let tab = self.h_table(u)?;
                // a plain loop rather than a closure, so the LIR frontend lowers it; the first
                // match's index, or u64::MAX when the handle is no member
                let at = self.t(
                    cx,
                    "u64",
                    format!(
                        "{{ let mut i = 0usize; let mut at = u64::MAX; while at == u64::MAX && i < {tab}.len() {{ if {tab}[i] == {h} {{ at = i as u64; }} i += 1; }} at }}"
                    ),
                );
                let k = overflow(Why::EncodingLimit, "enum", "a value of its universe");
                self.check(cx, format!("{at} != u64::MAX"), k);
                V::E(
                    u.clone(),
                    self.t(cx, "u64", format!("{at} & {:#x}", mask(64))),
                )
            }
            Ty::Set(u) => {
                cx.arena_calls += 1;
                let tab = self.h_table(u)?;
                let ms = self.t(cx, "(&[u32], bool)", format!("gm::members(arena(), {h})"));
                self.check(
                    cx,
                    format!("{ms}.1"),
                    Kind::Error(crate::stage::Raise::Core),
                );
                let mut ws = Vec::new();
                for c in 0..u.words() {
                    let n = (u.len() - 64 * c).min(64);
                    // each member's first index in the universe by a plain loop, so the LIR
                    // frontend lowers it; a member outside the universe clears `all`
                    let w = self.t(
                        cx,
                        "(u64, bool)",
                        format!(
                            "{{ let mut w = 0u64; let mut all = true; for &x in {ms}.0 {{ let mut i = 0usize; let mut found = false; while !found && i < {tab}.len() {{ if {tab}[i] == x {{ found = true; }} else {{ i += 1; }} }} if !found {{ all = false; }} else if i / 64 == {c} {{ w |= 1u64 << (i % 64); }} }} (w, all) }}"
                        ),
                    );
                    let k = overflow(Why::EncodingLimit, "set", "members of its universe");
                    self.check(cx, format!("{w}.1"), k);
                    ws.push((self.t(cx, "u64", format!("{w}.0")), mask(n as u32)));
                }
                V::Set(u.clone(), ws)
            }
            Ty::Rec(fs) => {
                let mut out = Vec::new();
                for (n, ft) in fs {
                    let id = self.h_str(n)?;
                    let x = self.h_call(cx, "u32", "field", [h.to_string(), format!("{id}u32")]);
                    out.push((n.clone(), self.unlift(cx, ft, &x)?));
                }
                V::Rec(out)
            }
            Ty::Fun(kv) => {
                let mut out = Vec::new();
                for (k, ft) in kv {
                    let kh = self.h_const(k)?;
                    let x = self.h_call(cx, "u32", "apply", [h.to_string(), kh.to_string()]);
                    out.push((k.clone(), self.unlift(cx, ft, &x)?));
                }
                V::Fun(out)
            }
            Ty::Seq { elem, cap, .. } => {
                let cap = cap.unwrap_or(0);
                let n = self.h_call(cx, "i64", "len", h);
                let k = overflow(Why::SeqLen, "sequence", format!("at most {cap} elements"));
                self.check(cx, format!("{n} <= {cap}"), k);
                let es = self.t(cx, "(&[u32], bool)", format!("gm::elems(arena(), {h})"));
                let fls = self.h_const(&CV::Bool(false))?;
                let mut xs = Vec::new();
                for k in 0..cap {
                    let x = self.t(
                        cx,
                        "u32",
                        format!("{es}.0.get({k}).copied().unwrap_or({fls})"),
                    );
                    let inside = self.t(cx, "bool", format!("{k} < {n}"));
                    // an element past the length is never read, so its decoding raises nothing
                    cx.conds.push(inside);
                    let d = self.unlift(cx, elem, &x);
                    cx.conds.pop();
                    xs.push(d?);
                }
                let len = self.ti(cx, n, Some((0, cap as i64)));
                self.seq_cons_runtime(cx, t, &len, &xs)?
            }
            Ty::Var { .. } | Ty::Map { .. } | Ty::Sparse { .. } => {
                return Err(format!(
                    "decoding an interned value into a packed {t:?}, which the generator does not support yet"
                ).into());
            }
        })
    }

    /// The packed sequence of type `t` holding the first `len` of `xs`
    fn seq_cons_runtime(&self, cx: &mut Cx, t: &Ty, len: &V, xs: &[V]) -> R<V> {
        let Ty::Seq { elem, cap, .. } = t else {
            unreachable!()
        };
        let cap = cap.unwrap_or(0);
        let w = Word::of(t);
        let lw = clog2(cap as u128 + 1);
        let ew = elem.width()?;
        let mut parts = vec![w.up(&format!("({}) as u64", iv(len)?))];
        for (k, x) in xs.iter().enumerate() {
            let inside = self.t(cx, "bool", format!("{k} < {}", iv(len)?));
            cx.conds.push(inside.clone());
            let e = self.encode(cx, elem, x);
            cx.conds.pop();
            let e = w.up(&format!("({})", e?));
            parts.push(format!(
                "(if {inside} {{ {e} << ({lw} + {ew} * {k}) }} else {{ {} }})",
                w.zero()
            ));
        }
        Ok(V::Seq(
            Rc::new(t.clone()),
            self.t(cx, &w.ty(), parts.join(" | ")),
            self.untracked_repr(),
        ))
    }

    /// Whether either value is a handle, so an operation on the two runs in the arena
    pub fn any_h(a: &V, b: &V) -> bool {
        matches!(a, V::H(_)) || matches!(b, V::H(_))
    }

    /// Whether `v` is a set only the arena can list: a handle, or SUBSET of one
    pub fn h_set(v: &V) -> bool {
        match v {
            V::H(_) => true,
            V::X(sx) => matches!(&**sx, SetX::Subset(V::H(_))),
            _ => false,
        }
    }

    /// Whether `v` holds a handle anywhere, so it has no static layout
    pub fn holds_h(v: &V) -> bool {
        match v {
            V::H(_) => true,
            V::Rec(fs) => fs.iter().any(|(_, x)| Self::holds_h(x)),
            V::Fun(kv) => kv.iter().any(|(_, x)| Self::holds_h(x)),
            V::Tup(xs) | V::Elems(xs) => xs.iter().any(Self::holds_h),
            V::X(sx) => match &**sx {
                SetX::Guarded(xs) => xs.iter().any(|(x, _)| Self::holds_h(x)),
                SetX::Cap(a, b) | SetX::Diff(a, b) | SetX::Cup(a, b) => {
                    Self::holds_h(a) || Self::holds_h(b)
                }
                SetX::Union(s) => Self::holds_h(s),
                _ => false,
            },
            _ => false,
        }
    }

    /// The interned set of the values `v` whose condition `g` holds, each lifted only where
    /// its condition holds
    pub fn h_guarded(&self, cx: &mut Cx, picked: Vec<(V, V)>) -> R<V> {
        let mut acc = self.h_const(&CV::Set(Vec::new()))?;
        for (v, g) in picked {
            let add = |cx: &mut Cx, acc: &str| -> R<String> {
                let h = self.lift(cx, &v)?;
                let one = self.h_call(cx, "u32", "set_of", &format!("&[{h}]"));
                Ok(self.h_call(cx, "u32", "union", [acc.to_string(), one.to_string()]))
            };
            acc = match &g {
                V::C(CV::Bool(false)) => continue,
                V::C(CV::Bool(true)) => add(cx, &acc)?,
                g => {
                    let gc = bv(g)?;
                    let u = Self::under(cx, &gc, true, |cx| add(cx, &acc))?;
                    self.t(cx, "u32", format!("if {gc} {{ {u} }} else {{ {acc} }}"))
                }
            };
        }
        Ok(V::H(acc))
    }

    /// `a = b` in the arena
    pub fn h_eq(&self, cx: &mut Cx, a: &V, b: &V) -> R<V> {
        let (x, y) = (self.lift(cx, a)?, self.lift(cx, b)?);
        Ok(V::B(self.h_call(
            cx,
            "bool",
            "eq",
            [x.to_string(), y.to_string()],
        )))
    }

    /// `x \in s` where either is a handle, or `s` is a constant with no listing
    pub fn h_mem(&self, cx: &mut Cx, x: &V, s: &V) -> R<V> {
        let is_rec_set = matches!(s, V::C(CV::Sym(sym)) if matches!(&**sym, Sym::RecSet(_)))
            || matches!(s, V::X(sx) if matches!(&**sx, SetX::RecSet(_)));
        if is_rec_set {
            match x {
                V::Map {
                    keys, dom, repr, ..
                } if repr.interval() != Intv::No => {
                    self.record_check(cx, keys, dom, &repr.interval())?;
                }
                V::Seq(_, _, repr) if repr.interval() != Intv::No => {
                    self.raise_intv_to_rcd(cx, &repr.interval(), "a record set")?;
                }
                V::H(h) => match self.fcn_repr(x).interval() {
                    Intv::No => {}
                    Intv::Yes => {
                        let empty_h = self.lift(cx, &V::C(CV::Tup(vec![])))?;
                        self.check(cx, format!("{h} != {empty_h}"), Kind::Error(Raise::Core));
                    }
                    Intv::Unknown | Intv::Cond(_) => {
                        return Err(unknown_form("when testing membership in a record set").into());
                    }
                },
                _ => {}
            }
        }
        let xh = self.lift(cx, x)?;
        if let Some(c) = self.const_cv(s)
            && self.tests_lazily(&c)?
        {
            let l = self.h_lazy(&c)?;
            let raise = lazy_mem_raise(&c);
            return Ok(V::B(self.h_call_raising(
                cx,
                "bool",
                "mem_lazy",
                [xh.to_string(), l.to_string()],
                raise,
            )));
        }
        let sh = self.lift(cx, s)?;
        Ok(V::B(self.h_call(
            cx,
            "bool",
            "mem",
            [xh.to_string(), sh.to_string()],
        )))
    }

    /// Whether membership in the constant set `c` is tested from its description rather than
    /// by listing it in the arena: a set with no finite listing, or a described one such as
    /// a set of records, whose listing may run to thousands of values
    fn tests_lazily(&self, c: &CV) -> R<bool> {
        match c {
            // listing a described set only to learn it is listable can exhaust memory
            CV::Sym(s) if !matches!(&**s, Sym::Diff(..) | Sym::Perms(_) | Sym::Interval(..)) => {
                Ok(true)
            }
            _ => Ok(c.elems().is_err() || c.is_finite_shape() != Some(true)),
        }
    }

    /// `x \subseteq c` for the interned set `x` and a constant `c` tested lazily
    pub fn h_subseteq(&self, cx: &mut Cx, x: &V, y: &V) -> R<V> {
        let a = self.lift(cx, x)?;
        if let Some(c) = self.const_cv(y)
            && self.tests_lazily(&c)?
        {
            let l = self.h_lazy(&c)?;
            return Ok(V::B(self.h_call(
                cx,
                "bool",
                "subseteq_lazy",
                [a.to_string(), l.to_string()],
            )));
        }
        let b = self.lift(cx, y)?;
        Ok(V::B(self.h_call(
            cx,
            "bool",
            "subseteq",
            [a.to_string(), b.to_string()],
        )))
    }

    /// A constant set as the model's lazily tested set
    pub(super) fn h_lazy(&self, c: &CV) -> R<String> {
        if let Some(k) = self.seeds.borrow().lazies.iter().position(|(x, _)| x == c) {
            return Ok(format!("lazy{k}()"));
        }
        let code = self.lazy_code(c)?;
        let mut s = self.seeds.borrow_mut();
        s.lazies.push((c.clone(), code));
        Ok(format!("lazy{}()", s.lazies.len() - 1))
    }

    fn lazy_code(&self, c: &CV) -> R<String> {
        let b = |c: &CV| -> R<String> { Ok(format!("Box::new({})", self.lazy_code(c)?)) };
        Ok(match c {
            CV::Sym(s) => match &**s {
                Sym::Nat => "gm::Lazy::Nat".into(),
                Sym::Int => "gm::Lazy::Int".into(),
                Sym::Str => "gm::Lazy::Str".into(),
                Sym::Any => "gm::Lazy::Any".into(),
                Sym::Seq(x) => format!("gm::Lazy::Seq({})", b(x)?),
                Sym::Subset(x) => format!("gm::Lazy::Subset({})", b(x)?),
                Sym::FuncSet(d, r) => format!("gm::Lazy::FuncSet({}, {})", b(d)?, b(r)?),
                Sym::Product(xs) => format!(
                    "gm::Lazy::Product(vec![{}])",
                    xs.iter()
                        .map(|x| self.lazy_code(x))
                        .collect::<R<Vec<_>>>()?
                        .join(", ")
                ),
                Sym::RecSet(fs) => {
                    let mut fs = fs.clone();
                    crate::cv::sort_fields(&mut fs);
                    let mut parts = Vec::new();
                    for (n, x) in &fs {
                        parts.push(format!("({}u32, {})", self.h_str(n)?, self.lazy_code(x)?));
                    }
                    format!("gm::Lazy::RecSet(vec![{}])", parts.join(", "))
                }
                Sym::Cup(xs) => {
                    let mut it = xs.iter().rev();
                    let mut acc = self.lazy_code(it.next().ok_or("an empty union")?)?;
                    for x in it {
                        acc = format!(
                            "gm::Lazy::Cup(Box::new({}), Box::new({acc}))",
                            self.lazy_code(x)?
                        );
                    }
                    acc
                }
                Sym::Diff(..) | Sym::Perms(_) | Sym::Interval(..) | Sym::Unlisted(_) => {
                    return Err(format!(
                        "membership of an interned value in {c}, which the generator does not test lazily"
                    ).into());
                }
            },
            _ => format!("gm::Lazy::Fin({})", self.h_const(c)?),
        })
    }

    /// A set operation `\cup`, `\cap` or `\` in the arena
    pub fn h_set_op(&self, cx: &mut Cx, op: &str, a: &V, b: &V) -> R<V> {
        let (x, y) = (self.lift(cx, a)?, self.lift(cx, b)?);
        let f = match op {
            "\\cup" => "union",
            "\\cap" => "inter",
            _ => "diff",
        };
        Ok(V::H(self.h_call(
            cx,
            "u32",
            f,
            [x.to_string(), y.to_string()],
        )))
    }

    /// The integer a handle holds, raising `kind` if the handle is not an integer
    pub fn h_int_with(&self, cx: &mut Cx, h: &str, kind: Kind) -> V {
        let i = self.h_call_kind(cx, "i64", "get_int", h, kind);
        // its range is unknown, as an arithmetic result's can be, so storing it into a packed
        // variable widens that variable from what Next is seen to reach rather than to all
        // of TLC's integers
        self.ti(cx, i, None)
    }

    /// A handle as a packed scalar where one is needed: an integer or a Boolean by what
    /// the arena holds, or the handle itself
    pub fn h_bool(&self, cx: &mut Cx, h: &str) -> V {
        V::B(self.h_call(cx, "bool", "get_bool", h))
    }

    /// Stages `body` once per member of the handle `s` (or per element of a sequence, for
    /// `Fold::Select`) in a runtime loop, combining the values as `fold` says. The body is
    /// staged in a context of its own whose checks become the loop's: the first member whose
    /// evaluation raises one stops the loop, and the loop raises it where it is evaluated
    pub fn h_loop(
        &self,
        cx: &mut Cx,
        s: &str,
        fold: Fold,
        body: impl FnOnce(&mut Cx, V) -> R<V>,
    ) -> R<V> {
        let n = self.tmp.get();
        self.tmp.set(n + 1);
        let elem = crate::stage::temp::Temp(n).to_string();
        let mut sub = cx.clone();
        sub.stmts = Stmts::default();
        sub.checks = Vec::new();
        sub.narrowing = Vec::new();
        sub.check_ix = HashMap::new();
        sub.check_floor = 0;
        sub.err_at = Vec::new();
        sub.logs = Vec::new();
        sub.guard_tmps = HashMap::new();
        sub.raised = 0;
        sub.unlogged = 0;
        // the loop raises the body's checks again in its own predicate scope, which maps them
        sub.pred_scopes = Vec::new();
        // each iteration evaluates the body's effects again, so each has numbers of its own
        let it = format!("it{n}");
        sub.fx_salt = Some(match &cx.fx_salt {
            Some(outer) => format!("rt::fx_at({outer}, {it} as u64)"),
            None => format!("{it} as u64"),
        });
        let r = body(&mut sub, V::H(elem.clone()))?;
        // a map's or function's value is interned inside the loop, with its checks
        let image = match fold {
            Fold::Map | Fold::Fun => Some(self.lift(&mut sub, &r)?),
            _ => None,
        };
        // an action inside the loop would fork or assign, which one loop cannot hold
        if sub.assigns.len() != cx.assigns.len()
            || sub.family.len() != cx.family.len()
            || sub.mult.len() != cx.mult.len()
            || sub.failed.is_some()
            || sub.dead
        {
            return Err("an action inside a quantifier over a set of interned values".into());
        }
        cx.vars_read.extend(sub.vars_read);
        // one flag for each kind the body raises, so an overflow keeps its own site; flag 0 is
        // reserved for `step_raise` (`Raise::Module` for `SelectSeq`, `Raise::Core` otherwise),
        // which `loop_int` and `loop_bool` clear
        let step_raise = if fold == Fold::Select {
            crate::stage::Raise::Module
        } else {
            crate::stage::Raise::Core
        };
        let mut oks: Vec<(Kind, bool)> = vec![(Kind::Error(step_raise), false)];
        for (_, k) in &sub.checks {
            match oks.iter_mut().find(|(kind, _)| kind == k) {
                Some((_, used)) => *used = true,
                None => oks.push((*k, true)),
            }
        }
        let has_post_check = !matches!(fold, Fold::All | Fold::Any | Fold::Sum | Fold::Prod(_));
        let (ty, t) = if matches!(fold, Fold::All | Fold::Any) && !matches!(r, V::H(_)) {
            let checks = sub
                .checks
                .iter()
                .map(|(c, k)| {
                    (
                        StageExpr::raw(c.code()),
                        oks.iter().position(|(kind, _)| kind == k).unwrap(),
                    )
                })
                .collect();
            let op = expr::RuntimeOp::Quantify {
                all: fold == Fold::All,
                domain: StageExpr::raw(s),
                elem: Temp(n),
                body: sub.stmts.into_vec(),
                checks,
                flags: oks.len(),
                predicate: StageExpr::raw(bv(&r)?),
            };
            let annotation = format!("(bool, bool, bool, {})", vec!["bool"; oks.len()].join(", "));
            (
                "bool",
                self.fresh_expr(cx, &annotation, StageExpr::runtime(op)),
            )
        } else {
            // check in exact `sub.checks` evaluation order so the first failing check (e.g. a
            // standard-module error before a core error, or an Assert before an error) breaks the
            // loop and sets only its own flag
            let mut stmts = crate::stage::Stmt::join_rendered(&sub.stmts);
            let mut run_idx: Option<usize> = None;
            let mut run_cs: Vec<String> = Vec::new();
            let flush_run = |stmts: &mut String, idx: &mut Option<usize>, cs: &mut Vec<String>| {
                if let Some(k) = idx.take() {
                    stmts.push_str(&format!(
                        " if !({}) {{ ok{k} = false; break; }}",
                        cs.join(" && ")
                    ));
                    cs.clear();
                }
            };
            for (c, k) in &sub.checks {
                let idx = oks.iter().position(|(kind, _)| kind == k).unwrap();
                if run_idx != Some(idx) {
                    flush_run(&mut stmts, &mut run_idx, &mut run_cs);
                    run_idx = Some(idx);
                }
                run_cs.push(format!("({c})"));
            }
            flush_run(&mut stmts, &mut run_idx, &mut run_cs);
            let src = if fold == Fold::Select {
                "elems"
            } else {
                "members"
            };
            let walk = match fold {
                Fold::Prod(Walk::FirstThenReverse) => "gm::forall_walk(ms)",
                _ => "ms.iter()",
            };
            let (init, step, out) = match fold {
                Fold::All => (
                    "true",
                    format!("if !({}) {{ acc = false; break; }}", self.loop_bool(&r)?),
                    "",
                ),
                Fold::Any => (
                    "false",
                    format!("if {} {{ acc = true; break; }}", self.loop_bool(&r)?),
                    "",
                ),
                Fold::Choose => (
                    "u32::MAX",
                    format!("if {} {{ acc = {elem}; break; }}", self.loop_bool(&r)?),
                    "",
                ),
                Fold::Filter => (
                    "Vec::new()",
                    format!("if {} {{ acc.push({elem}); }}", self.loop_bool(&r)?),
                    "gm::set_of(arena(), &acc)",
                ),
                Fold::Select => (
                    "Vec::new()",
                    format!("if {} {{ acc.push({elem}); }}", self.loop_bool(&r)?),
                    "gm::seq_of(arena(), &acc)",
                ),
                Fold::Map => (
                    "Vec::new()",
                    format!("acc.push({});", image.as_deref().unwrap()),
                    "gm::set_of(arena(), &acc)",
                ),
                Fold::Fun => (
                    "Vec::new()",
                    format!("acc.push(({elem}, {}));", image.as_deref().unwrap()),
                    "gm::fun_of(arena(), &acc)",
                ),
                Fold::Sum => (
                    "0i64",
                    format!("acc = acc.saturating_add({});", self.loop_int(&r)?),
                    "",
                ),
                // an instance with no branch ends the action, as TLC stops evaluating `\A` there
                Fold::Prod(_) => (
                    "1i64",
                    format!(
                        "acc = acc.saturating_mul({}); if acc == 0 {{ break; }}",
                        self.loop_int(&r)?
                    ),
                    "",
                ),
            };
            let (ty, ret) = match fold {
                Fold::All | Fold::Any => ("bool", "(acc, true)".to_string()),
                Fold::Sum | Fold::Prod(_) => ("i64", "(acc, true)".to_string()),
                Fold::Choose => (
                    "u32",
                    // no member satisfies the body: TLC's error
                    "if acc == u32::MAX { (0u32, false) } else { (acc, true) }".to_string(),
                ),
                _ => ("u32", out.to_string()),
            };
            let flags = (0..oks.len()).map(|k| format!("ok{k}")).collect::<Vec<_>>();
            let annotation = format!("({ty}, bool, bool, {})", vec!["bool"; oks.len()].join(", "));
            let code = format!(
                "{{ let (ms, okm) = gm::{src}(arena(), {s}); let mut acc = {init}; {} for ({it}, &{elem}) in {walk}.enumerate() {{ {stmts} {step} }} let (r, okr) = {ret}; (r, okm, okr, {}) }}",
                flags
                    .iter()
                    .map(|f| format!("let mut {f} = true;"))
                    .collect::<Vec<_>>()
                    .join(" "),
                flags.join(", ")
            );
            (ty, self.fresh(cx, &annotation, code))
        };
        // check in TLC's exact evaluation order:
        // 1. opening the domain set/sequence (`okm`, before the loop)
        // 2. the body's own checks (`ok0..`, raised during iteration before any post-loop sentinel)
        // 3. post-loop finalization (`okr`: `CHOOSE` no-witness or `set_of`/`fun_of`/`seq_of`)
        self.check(cx, format!("{t}.1"), Kind::Error(step_raise));
        // a step that reads a Boolean or an integer from a handle fails where the member's
        // value is not one, which is TLC's error too
        let step_raises = matches!(r, V::H(_)) && !matches!(fold, Fold::Map | Fold::Fun);
        // only the kinds the body raises, so a slot that cannot prune is not taken for one
        // that can
        for (k, (kind, used)) in oks.iter().enumerate() {
            if *used || (k == 0 && step_raises) {
                self.check(cx, format!("{t}.{}", k + 3), *kind);
            }
        }
        if has_post_check {
            self.check(cx, format!("{t}.2"), Kind::Error(crate::stage::Raise::Core));
        }
        // a product of instances that each yield at most one branch yields at most one
        let hi = match fold {
            Fold::Prod(_) if self.irange(&r).is_some_and(|(lo, hi)| lo >= 0 && hi <= 1) => 1,
            _ => i64::MAX,
        };
        Ok(match ty {
            "bool" => V::B(self.t(cx, "bool", format!("{t}.0"))),
            "i64" => self.ti(cx, format!("{t}.0"), Some((0, hi))),
            _ => V::H(self.t(cx, "u32", format!("{t}.0"))),
        })
    }

    /// A loop body's integer as code, read from the arena when it is a handle
    fn loop_int(&self, r: &V) -> R<String> {
        match r {
            V::H(h) => Ok(format!(
                "{{ let (i, ok) = gm::get_int(arena(), {h}); if !ok {{ ok0 = false; break; }} i }}"
            )),
            V::C(CV::Int(i)) => Ok(format!("{i}i64")),
            V::I(c) => Ok(c.clone()),
            _ => Err(format!("a fork count that is no integer: {r:?}").into()),
        }
    }

    /// A loop body's Boolean as code, read from the arena when it is a handle
    fn loop_bool(&self, r: &V) -> R<String> {
        match r {
            V::H(h) => Ok(format!(
                "{{ let (b, ok) = gm::get_bool(arena(), {h}); if !ok {{ ok0 = false; break; }} b }}"
            )),
            _ => bv(r),
        }
    }
}

/// Which TLC error class `gm::mem_lazy` raises when testing a runtime handle against `c`:
/// `Nat`, `Int`, `STRING` throw a standard-module `EvalException` (exit 255); `Seq(e)` throws
/// a module error on a non-sequence and propagates `e`'s own error on elements (so `Seq(Nat)`
/// is always `Module`, while `Seq(S)` for a non-module `S` can raise either `Module` or `Core`
/// and is therefore `Unknown`); composite sets wrap inner exceptions in `FingerprintException`
/// (exit 75, `Core`)
fn lazy_mem_raise(c: &CV) -> Raise {
    match c {
        CV::Sym(s) => match &**s {
            Sym::Nat | Sym::Int | Sym::Str => Raise::Module,
            Sym::Seq(e) => match lazy_mem_raise(e) {
                Raise::Module => Raise::Module,
                _ => Raise::Unknown,
            },
            Sym::Unlisted(inner) => lazy_mem_raise(inner),
            Sym::Subset(_)
            | Sym::FuncSet(..)
            | Sym::RecSet(_)
            | Sym::Product(_)
            | Sym::Cup(_)
            | Sym::Diff(..)
            | Sym::Interval(..)
            | Sym::Perms(_)
            | Sym::Any => Raise::Core,
        },
        _ => Raise::Core,
    }
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>>>
    Gen<'a, B, C>
{
    /// A quantifier, CHOOSE, set filter, set map or function constructor with a bound over
    /// a set of interned values, as runtime loops over the members; None when no bound's
    /// set is a handle, the bounds' sets then staged again as usual
    pub fn h_binder(&self, cx: &mut Cx, env: &Env<'a>, e: &'a Ast) -> R<Option<V>> {
        let (bounds, fold, body): (&'a [Bound], Fold, &'a Ast) = match e {
            Ast::Quant(true, bs, body) => (bs, Fold::All, body),
            Ast::Quant(false, bs, body) => (bs, Fold::Any, body),
            Ast::Choose(b, body) => (std::slice::from_ref(&**b), Fold::Choose, body),
            Ast::SetFilter(b, p) => (std::slice::from_ref(&**b), Fold::Filter, p),
            Ast::SetMap(x, bs) => (bs, Fold::Map, x),
            Ast::FuncCons(bs, body) => (bs, Fold::Fun, body),
            _ => return Ok(None),
        };
        // TLC computes every bound's set, an error in a later one included
        let mut probe = cx.clone();
        let sets = self.bound_sets(&mut probe, env, bounds)?;
        // a set literal whose members have no listing is interned too, in a model with an
        // arena, since no bitset holds it
        let unlisted =
            |s: &V| self.interned() && matches!(s, V::Elems(_)) && self.elems_univ(&[s]).is_none();
        if !sets.iter().any(|s| Self::h_set(s) || unlisted(s)) {
            return Ok(None);
        }
        *cx = probe;
        let mut hs = Vec::new();
        for s in &sets {
            hs.push(self.lift(cx, s)?);
        }
        if fold == Fold::Fun && bounds.len() > 1 {
            return Err("a function constructor with several bounds over interned sets".into());
        }
        // a filter's predicate raises its errors where TLC evaluates it, as `ev_set_filter`
        // stages them
        let scope = match fold {
            Fold::Filter => self.filter_held(env, &bounds[0].set, &sets[0]).2,
            _ => PredRaise::Own,
        };
        let eagerness = (fold == Fold::Fun)
            .then(|| super::DomEagerness::of(&self.carry_domains(cx, env, bounds, sets)));
        let rt_before = self.rt.mark();
        let r = cx.in_pred_scope(scope, |cx| {
            match self.h_nest(cx, env, &tlc_levels(bounds, hs), fold, body, eagerness) {
                Err(m) if m.is_tlc_error() => match cx.pred_raise().message(m) {
                    Some(m) => Err(m),
                    None => Err(
                        "an error in the predicate of a filter TLC keeps lazy, which TLC raises \
                         only where and if it lists or tests the set"
                            .into(),
                    ),
                },
                r => r,
            }
        })?;
        self.refuse_unplaced_effects(scope, rt_before)?;
        Ok(Some(r))
    }

    /// The number of branches `\E` (`all` false) or `\A` over `bounds` forks TLC's successor
    /// walk into (`Gen::mult`), counted by runtime loops when a bound's set is interned
    pub fn h_mult(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        all: bool,
        bounds: &'a [Bound],
        body: &'a Ast,
    ) -> R<Option<V>> {
        let mut probe = cx.clone();
        let sets = self.bound_sets(&mut probe, env, bounds)?;
        // a set literal whose members have no listing is interned too, in a model with an
        // arena, since no bitset holds it
        let unlisted =
            |s: &V| self.interned() && matches!(s, V::Elems(_)) && self.elems_univ(&[s]).is_none();
        if !sets.iter().any(|s| Self::h_set(s) || unlisted(s)) {
            return Ok(None);
        }
        *cx = probe;
        let mut hs = Vec::new();
        for s in &sets {
            hs.push(self.lift(cx, s)?);
        }
        // TLC walks an action-level \A's one bound first-then-reverse before every variable
        // is assigned, and in order after; several bounds nest loops that walk in order,
        // which `act::enumerate_folded` does not take for an order that can show
        let fold = if !all {
            Fold::Sum
        } else if hs.len() == 1 && !self.all_assigned(cx) {
            Fold::Prod(Walk::FirstThenReverse)
        } else {
            Fold::Prod(Walk::InOrder)
        };
        self.h_count(cx, env, &tlc_levels(bounds, hs), fold, body)
            .map(Some)
    }

    fn h_count(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        levels: &[(&'a Bound, String)],
        fold: Fold,
        body: &'a Ast,
    ) -> R<V> {
        let ((b, s), rest) = levels.split_first().unwrap();
        self.h_loop(cx, s, fold, |sub, x| {
            let env2 = self.h_bind(sub, env, b, &x)?;
            if rest.is_empty() {
                self.mult(sub, &env2, body)
            } else {
                self.h_count(sub, &env2, rest, fold, body)
            }
        })
    }

    /// `Len`, `Head`, `Tail`, `Append`, `SubSeq` or `Range` with an interned operand, in the arena;
    /// None for any other operator
    pub fn h_seq_op(&self, cx: &mut Cx, n: &str, a: &[V]) -> R<Option<V>> {
        // Sequences' operators raise their errors as the module's; Functions' Range, written
        // in TLA+, raises its evaluator's
        use crate::stage::Raise::Module;
        Ok(Some(match (n, a) {
            ("Len", [s]) => {
                let s = self.lift(cx, s)?;
                let l = self.h_call_raising(cx, "i64", "len", &s, Module);
                self.ti(cx, l, Some((0, i64::from(i32::MAX))))
            }
            ("Range", [f]) => {
                let f = self.lift(cx, f)?;
                V::H(self.h_call(cx, "u32", "range", &f))
            }
            ("Head", [s]) => {
                let s = self.lift(cx, s)?;
                V::H(self.h_call_raising(cx, "u32", "head", &s, Module))
            }
            ("Tail", [s]) => {
                let s = self.lift(cx, s)?;
                V::H(self.h_call_raising(cx, "u32", "tail", &s, Module))
            }
            ("Append", [s, x]) => {
                let (s, x) = (self.lift(cx, s)?, self.lift(cx, x)?);
                V::H(self.h_call_raising(
                    cx,
                    "u32",
                    "append",
                    [s.to_string(), x.to_string()],
                    Module,
                ))
            }
            ("SubSeq", [s, m, k]) => {
                let s = self.lift(cx, s)?;
                let (m, k) = (self.h_int_code(cx, m)?, self.h_int_code(cx, k)?);
                V::H(self.h_call_raising(
                    cx,
                    "u32",
                    "subseq",
                    [s.to_string(), m.to_string(), k.to_string()],
                    Module,
                ))
            }
            _ => return Ok(None),
        }))
    }

    /// An integer operand's code for a standard-module sequence op, read from the arena when it
    /// is a handle
    fn h_int_code(&self, cx: &mut Cx, v: &V) -> R<String> {
        match v {
            V::H(h) => iv(&self.h_int_with(cx, h, Kind::Error(crate::stage::Raise::Module))),
            v => iv(v),
        }
    }

    /// Whether branch `br` already holds every variable's next value, as a liveness step
    /// atom's does, so an action inside it only tests the successor
    pub fn all_assigned(&self, br: &Cx) -> bool {
        match &self.layout {
            Some(l) => !l.vars.is_empty() && l.vars.iter().all(|(n, _)| br.assigns.contains_key(n)),
            None => self.vars.iter().all(|n| br.assigns.contains_key(n)),
        }
    }

    /// Whether a bound's set is one only the arena lists, staged on a copy of `br`
    pub fn h_bounds(&self, br: &Cx, env: &Env<'a>, bounds: &'a [Bound]) -> R<bool> {
        let mut probe = br.clone();
        for b in bounds {
            if Self::h_set(&self.ev(&mut probe, env, &b.set)?) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// `\E` over `bounds` as the last step of an action searched for a witness (`ENABLED`,
    /// a liveness atom), when a bound's set is interned: the action is enabled where some
    /// member's instance of `body` is, from the branch `br` so far, so the instances are
    /// searched by a runtime loop and the `\E` becomes the branch's guard, returned with the
    /// branch. None when no bound's set is interned
    pub fn h_witness(
        &self,
        br: &Cx,
        env: &Env<'a>,
        bounds: &'a [Bound],
        body: &'a Ast,
    ) -> R<Option<(Cx, V)>> {
        let mut b0 = br.clone();
        let sets = self.bound_sets(&mut b0, env, bounds)?;
        if !sets.iter().any(Self::h_set) {
            return Ok(None);
        }
        let mut hs = Vec::new();
        for s in &sets {
            hs.push(self.lift(&mut b0, s)?);
        }
        let g = self.h_witness_nest(&mut b0, env, &tlc_levels(bounds, hs), body)?;
        // each witness the loop found compared the subscript of an `ENABLED <<A>>_v`
        b0.compared = std::mem::take(&mut b0.changed);
        Ok(Some((b0, g)))
    }

    fn h_witness_nest(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        levels: &[(&'a Bound, String)],
        body: &'a Ast,
    ) -> R<V> {
        let ((b, s), rest) = levels.split_first().unwrap();
        self.h_loop(cx, s, Fold::Any, |sub, x| {
            let env2 = self.h_bind(sub, env, b, &x)?;
            if !rest.is_empty() {
                return self.h_witness_nest(sub, &env2, rest, body);
            }
            // the instance's branches, searched in order as `enabled` searches an action's
            let mut start = sub.clone();
            start.used_prime = false;
            let brs = self.enumerate(body, &env2, start)?;
            let mut seen: HashSet<crate::stage::Stmt> = sub.stmts.iter().cloned().collect();
            let mut acc = V::C(CV::Bool(false));
            for mut b in brs {
                // an `ENABLED <<A>>_v` takes a witness of A only where its step changes v,
                // and the loop's guard is all that leaves it, so v is compared here
                let mut changed = None;
                if b.changed && !b.dead && b.failed.is_none() {
                    match self.enabled_changed(&mut b)? {
                        Some(c) => changed = Some(c),
                        None if b.failed.is_none() => b.dead = true,
                        None => {}
                    }
                }
                for st in &b.stmts {
                    if seen.insert(st.clone()) {
                        sub.stmts.push(st.clone());
                    }
                }
                let mut g = V::C(CV::Bool(true));
                for c in b.pre.iter().chain(&b.post) {
                    g = self.and(sub, g, V::B(c.to_string()))?;
                }
                let open = self.not(sub, acc.clone())?;
                for (c, k) in self.witness_checks(sub, &b, &g, &open)? {
                    self.push_check(sub, c, k);
                }
                if b.dead || b.failed.is_some() {
                    continue;
                }
                if let Some(c) = changed {
                    g = self.and(sub, g, c)?;
                }
                acc = self.or(sub, acc, g)?;
                if matches!(acc, V::C(CV::Bool(true))) {
                    break;
                }
            }
            Ok(acc)
        })
    }

    /// `[f EXCEPT ![key]... = e]` on the interned function `f`: the new value, with `@` the
    /// old one, is staged only where `key` is in `DOMAIN f`, and elsewhere `f` is unchanged
    pub(super) fn h_except(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        f: &str,
        key: &V,
        rest: &[V],
        e: &'a Ast,
    ) -> R<V> {
        let k = self.lift(cx, key)?;
        let dom = self.h_call(cx, "u32", "domain", f);
        let has = self.h_call(cx, "bool", "mem", [k.to_string(), dom.to_string()]);
        let upd = Self::under(cx, &has, true, |cx| -> R<String> {
            let old = self.h_call(cx, "u32", "apply", [f.to_string(), k.to_string()]);
            let new = self.except_at(cx, env, V::H(old), rest, e, &[])?;
            let nh = self.lift(cx, &new)?;
            Ok(self.h_call(
                cx,
                "u32",
                "except",
                [f.to_string(), k.to_string(), nh.to_string()],
            ))
        })?;
        Ok(V::H(self.t(
            cx,
            "u32",
            format!("if {has} {{ {upd} }} else {{ {f} }}"),
        )))
    }

    /// The loop for bound `levels[0]` over its set's handle, the rest nested inside it
    fn h_nest(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        levels: &[(&'a Bound, String)],
        fold: Fold,
        body: &'a Ast,
        eagerness: Option<crate::stage::DomEagerness>,
    ) -> R<V> {
        let ((b, s), rest) = levels.split_first().unwrap();
        let inner_fold = match fold {
            // a nested set map's images are sets of images, unioned below
            Fold::Map if !rest.is_empty() => Fold::Map,
            f => f,
        };
        let r = self.h_loop(cx, s, inner_fold, |sub, x| {
            let env2 = self.h_bind(sub, env, b, &x)?;
            if rest.is_empty() {
                if let Some(eagerness) = eagerness {
                    self.with_func_body(sub, eagerness, |sub| self.ev(sub, &env2, body))
                } else {
                    self.ev(sub, &env2, body)
                }
            } else {
                self.h_nest(sub, &env2, rest, fold, body, eagerness)
            }
        })?;
        if fold == Fold::Map && !rest.is_empty() {
            let V::H(h) = &r else { unreachable!() };
            return Ok(V::H(self.h_call(cx, "u32", "big_union", h)));
        }
        Ok(r)
    }

    /// `env` with bound `b`'s names bound to member `x`: the member itself, or its
    /// components for a tuple bound
    fn h_bind(&self, cx: &mut Cx, env: &Env<'a>, b: &'a Bound, x: &V) -> R<Env<'a>> {
        if !b.tuple {
            let [n] = b.names.as_slice() else {
                return Err("a bound naming several values without a tuple".into());
            };
            return Ok(bind(env, n, Bind::Val(x.clone())));
        }
        let V::H(h) = x else { unreachable!() };
        // TLC binds `<<a, b>>` only to a tuple of exactly as many elements
        let n = b.names.len();
        let fits = self.t(cx, "bool", format!("gm::is_tuple(arena(), {h}, {n})"));
        self.check(cx, fits, Kind::Error(crate::stage::Raise::Core));
        let mut env2 = env.clone();
        for (i, n) in b.names.iter().enumerate() {
            let k = self.h_const(&CV::Int(i as i64 + 1))?;
            let c = self.h_call(cx, "u32", "apply", [h.to_string(), k.to_string()]);
            env2 = bind(&env2, n, Bind::Val(V::H(c)));
        }
        Ok(env2)
    }
}

/// Arena operands kept separate until the Rust backend renders the call
pub struct ArenaArgs(Vec<String>);
impl From<&str> for ArenaArgs {
    fn from(x: &str) -> Self {
        Self(vec![x.into()])
    }
}
impl From<&String> for ArenaArgs {
    fn from(x: &String) -> Self {
        Self(vec![x.clone()])
    }
}
impl<const N: usize> From<[String; N]> for ArenaArgs {
    fn from(xs: [String; N]) -> Self {
        Self(xs.into())
    }
}
