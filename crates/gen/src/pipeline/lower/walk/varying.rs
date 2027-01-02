//! Values held whole, as handles into the run's arena
//!
//! A value goes from its register form to the arena part by part, and only its live parts: a
//! key a function lacks, a position past a sequence's length and the payloads of the other
//! record alternatives hold zeros that name no value, and the arena refuses a handle it never
//! gave out. The way back checks at each part that the value has the form asked for

use crate::pipeline::DeclineRule;
use warpspec_lir::build::{BlockBuilder, BuildError, StagedLocal, StagedVal};
use warpspec_lir::ir::{ArenaFn, Int, LazySet};
use warpspec_value::canon::Held;

use super::graph::Graph;
use super::iterate::mirrored;
use super::{CoreVal, Ctx, FaultSiteId, LR, Role, bug, carry, u64v};
use crate::pipeline::core_ir::{ArenaOp, SetOp};
use crate::pipeline::lower::arena::discard_buffer;
use crate::pipeline::lower::compare::same_handle;
use crate::pipeline::lower::mask::Bits;
use crate::pipeline::lower::rep::{Keys, Kind, Rep, index};

/// Where a conversion or an operation that fails stops: the site of the check it is, none for a
/// value no form holds
pub(super) type At = Option<FaultSiteId>;

impl Ctx<'_> {
    /// The answer of an arena operation, stopping at `site` where it has none
    pub(super) fn arena(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        op: ArenaFn,
        args: Vec<StagedVal>,
        site: At,
    ) -> LR<StagedVal> {
        self.needs_arena()?;
        let result = b.let_val("arena", StagedVal::arena(op, args)?)?;
        self.guard_fail(b, result.get().field(1)?, site)?;
        Ok(result.get().field(0)?)
    }

    fn needs_arena(&self) -> LR<()> {
        if !self.u().has_arena() {
            return (self.l).no(
                DeclineRule::IncompatibleRegisterForm,
                "a value conversion that needs the runner's arena",
            );
        }
        match self.role {
            Role::InitialView => (self.l).no(
                DeclineRule::IncompatibleRegisterForm,
                "a VIEW computation that needs the runner's arena",
            ),
            Role::Slot(_)
            | Role::Fault
            | Role::LiveAtom(_)
            | Role::Check(_)
            | Role::Atom(_)
            | Role::Fingerprint
            | Role::Region(_) => Ok(()),
        }
    }

    /// `op` on `args`, which fails at `site` where TLC does
    pub(super) fn on_arena(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        (op, held): (ArenaOp, Held),
        args: &[CoreVal],
        site: FaultSiteId,
    ) -> LR<StagedVal> {
        let mut xs = (args.iter().zip(op.sorts().0))
            .map(|(v, sort)| self.operand_in(b, v, &Rep::of(sort, self.u())?))
            .collect::<LR<Vec<_>>>()?;
        let site = Some(site);
        let mut membership = |set| -> LR<ArenaFn> {
            let Some(seed) = &self.u().seed else {
                return bug("lazy membership without an arena");
            };
            xs.push(StagedVal::u32(seed.borrow_mut().lazy_index(set)?));
            Ok(ArenaFn::MemLazy)
        };
        let f = match op {
            ArenaOp::Eq { reflexive: false } => ArenaFn::Eq,
            ArenaOp::Eq { reflexive: true } => {
                let x = b.share("left_handle", xs[0].clone())?;
                let y = b.share("right_handle", xs[1].clone())?;
                let equal = b.let_val("equal", same_handle(&x, &y)?)?;
                let xs = vec![x, y, StagedVal::u32(held.bits())];
                carry(|held| {
                    b.if_then(equal.get().logical_not()?, |b| {
                        let checked = held.hold(self.arena(b, ArenaFn::Eq, xs, site))?;
                        b.assign_local(&equal, checked)
                    })
                })?;
                return Ok(equal.get());
            }
            ArenaOp::InNatSeq => membership(LazySet::Seq(Box::new(LazySet::Nat)))?,
            ArenaOp::ProductArity(n) => membership(LazySet::Product(vec![LazySet::Any; n]))?,
            ArenaOp::RecordKey => membership(LazySet::Str)?,
            ArenaOp::IsABag => ArenaFn::IsABag,
            ArenaOp::In => ArenaFn::Mem,
            ArenaOp::SubsetEq => ArenaFn::Subseteq,
            ArenaOp::IsInjective => ArenaFn::IsInjective,
            ArenaOp::Combine(SetOp::Union) => ArenaFn::Union,
            ArenaOp::Combine(SetOp::Intersect) => ArenaFn::Inter,
            ArenaOp::Combine(SetOp::Difference) => ArenaFn::Diff,
            ArenaOp::Interval => ArenaFn::Interval,
            ArenaOp::Flatten => ArenaFn::BigUnion,
            ArenaOp::Power => ArenaFn::Powerset,
            ArenaOp::SetSize | ArenaOp::Card => ArenaFn::Card,
            ArenaOp::IsEmptySet => {
                self.needs_arena()?;
                return Ok(xs[0].clone().eq(xs[1].clone())?);
            }
            ArenaOp::IsSet => {
                self.needs_arena()?;
                return Ok(StagedVal::arena(ArenaFn::Card, xs)?.field(1)?);
            }
            ArenaOp::First => {
                let set = self.arena(b, ArenaFn::Members, xs, site)?;
                self.guard_fail(b, set.clone().field(1)?.ne(u64v(0))?, site)?;
                return Ok(StagedVal::arena(ArenaFn::At, vec![set.field(0)?, u64v(0)])?);
            }
            ArenaOp::Domain | ArenaOp::ModuleDomain => ArenaFn::Domain,
            ArenaOp::TupleLen => {
                let seq = self.arena(b, ArenaFn::Elems, xs, site)?;
                return Ok(seq.field(1)?.cast(Int::I64)?);
            }
            ArenaOp::Len => ArenaFn::Len,
            ArenaOp::Head => ArenaFn::Head,
            ArenaOp::Tail => ArenaFn::Tail,
            ArenaOp::Append => ArenaFn::Append,
            ArenaOp::Concat => ArenaFn::Concat,
            ArenaOp::SubSeq => ArenaFn::Subseq,
            ArenaOp::Apply => ArenaFn::Apply,
            ArenaOp::Except => ArenaFn::Except,
            ArenaOp::Single => ArenaFn::Single,
            ArenaOp::Merge => ArenaFn::FuncMerge,
        };
        if f.compares() {
            xs.push(StagedVal::u32(held.bits()));
        }
        self.arena(b, f, xs, site)
    }

    /// `v` in the form `to`, stopping at `site` where it has none
    pub(super) fn convert(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        v: &CoreVal,
        to: &Rep,
        site: FaultSiteId,
    ) -> LR<StagedVal> {
        match v {
            CoreVal::Static(_) => self.operand(v, to),
            CoreVal::Dynamic(..) => {
                let from = self.rep_of(v)?;
                let x = self.operand(v, &from)?;
                self.recast(b, &from, x, to, Some(site))
            }
        }
    }

    /// The register value `x` of form `from` in the form `to`
    pub(super) fn recast(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        from: &Rep,
        x: StagedVal,
        to: &Rep,
        site: At,
    ) -> LR<StagedVal> {
        if from == to {
            return Ok(x);
        }
        let x = b.share("part", x)?;
        let fields = |b: &mut BlockBuilder<'_, '_>, pairs: Vec<(&Rep, &Rep)>| {
            let mut parts = Vec::with_capacity(pairs.len());
            for (i, (r, to)) in pairs.into_iter().enumerate() {
                let part = x.clone().field(index(i)?)?;
                parts.push(self.recast(b, r, part, to, site)?);
            }
            Ok(StagedVal::tuple(parts))
        };
        match (from, to) {
            (_, Rep::Handle) => self.interned(b, from, x),
            (Rep::Handle, _) => self.typed(b, x, to, site),
            (Rep::Tuple(rs), Rep::Tuple(ts)) if rs.len() == ts.len() => {
                fields(b, rs.iter().zip(ts).collect())
            }
            (Rep::Record(rs), Rep::Record(ts)) if same_names(rs, ts) => fields(
                b,
                rs.iter().zip(ts).map(|((_, r), (_, t))| (r, t)).collect(),
            ),
            (Rep::Record(rs), Rep::Variants(rows)) => {
                let row = |row: &Rep| matches!(row, Rep::Record(ts) if same_names(rs, ts));
                let Some(tag) = rows.iter().position(row) else {
                    return self.l.no(
                        DeclineRule::IncompatibleRegisterForm,
                        "a record of a shape its alternatives lack",
                    );
                };
                let x = self.recast(b, from, x, &rows[tag], site)?;
                Ok(Rep::variant(rows, tag, x, self.u())?)
            }
            (Rep::Members(fr, fcap), Rep::Members(tr, tcap)) => {
                let len = b.share("len", x.clone().field(0)?)?;
                if *fcap > *tcap {
                    self.guard_fail(b, len.clone().le(u64v(u64::from(*tcap)))?, None)?;
                }
                // a form of no members has none in any form
                if *fcap == 0 || *tcap == 0 {
                    return Ok(to.zero(self.u())?);
                }
                let out = b.let_val("set_dst", to.zero(self.u())?)?;
                b.assign(out.place().field(0)?, len.clone())?;
                carry(|held| {
                    b.for_range_val("i", u64v(0), len, |b, i| {
                        let item = x.clone().field(1)?.index(i.clone())?;
                        let item = held.hold(self.recast(b, fr, item, tr, site))?;
                        b.assign(out.place().field(1)?.index(i)?, item)
                    })
                })?;
                Ok(out.get())
            }
            (Rep::Seq(fe, fspec), Rep::Seq(te, tspec)) => {
                let u = self.u();
                let len = match fspec.pack {
                    Some(fid) => b.share("len", u.seq_pack(fid).len(&x)?)?,
                    None => b.share("len", x.clone().field(0)?)?,
                };
                if fspec.cap > tspec.cap {
                    self.guard_fail(b, len.clone().le(u64v(u64::from(tspec.cap)))?, None)?;
                }
                let out = b.let_val("seq_dst", to.zero(u)?)?;
                if let Some(tid) = tspec.pack {
                    let tpack = u.seq_pack(tid);
                    carry(|held| {
                        b.for_range_val("i", u64v(0), len, |b, i| {
                            let item = match fspec.pack {
                                Some(fid) => u.seq_pack(fid).get(b, &x, i.clone())?,
                                None => x.clone().field(1)?.index(i.clone())?,
                            };
                            let item = held.hold(self.recast(b, fe, item, te, site))?;
                            if !tpack.elem.always_fits() {
                                let ok = tpack.elem.fits(&item)?;
                                held.hold(self.guard_fail(b, ok, None))?;
                            }
                            let code = tpack.elem.encode(&item)?;
                            let updated = tpack.push_raw(b, &out.get(), &i, code)?;
                            b.assign_local(&out, updated)
                        })
                    })?;
                } else {
                    b.assign(out.place().field(0)?, len.clone())?;
                    carry(|held| {
                        b.for_range_val("i", u64v(0), len, |b, i| {
                            let item = match fspec.pack {
                                Some(fid) => u.seq_pack(fid).get(b, &x, i.clone())?,
                                None => x.clone().field(1)?.index(i.clone())?,
                            };
                            let item = held.hold(self.recast(b, fe, item, te, site))?;
                            b.assign(out.place().field(1)?.index(i)?, item)
                        })
                    })?;
                }
                Ok(out.get())
            }
            (Rep::Seq(fe, fspec), Rep::Tuple(ts)) if ts.len() <= fspec.cap as usize => {
                let u = self.u();
                let len = match fspec.pack {
                    Some(fid) => u.seq_pack(fid).len(&x)?,
                    None => x.clone().field(0)?,
                };
                self.guard_fail(b, len.eq(u64v(ts.len() as u64))?, site)?;
                let mut parts = Vec::with_capacity(ts.len());
                for (i, tr) in ts.iter().enumerate() {
                    let item = match fspec.pack {
                        Some(fid) => u.seq_pack(fid).get_const(b, &x, i)?,
                        None => x.clone().field(1)?.index(u64v(i as u64))?,
                    };
                    parts.push(self.recast(b, fe, item, tr, site)?);
                }
                Ok(StagedVal::tuple(parts))
            }
            (Rep::Tuple(rs), Rep::Seq(e, spec)) if rs.len() <= spec.cap as usize => {
                let mut parts = Vec::with_capacity(rs.len());
                for (i, r) in rs.iter().enumerate() {
                    let item = x.clone().field(index(i)?)?;
                    parts.push(self.recast(b, r, item, e, site)?);
                }
                match spec.pack {
                    Some(id) => self
                        .u()
                        .seq_pack(id)
                        .pack_elems(b, &parts, &|b, ok| self.guard_fail(b, ok, None)),
                    None => Ok(Rep::seq(e, spec.cap, parts, self.u())?),
                }
            }
            (Rep::Fun(keys, r), Rep::Fun(to_keys, t)) if keys == to_keys => {
                self.recast_entries(b, &x, *keys, (r, t), site)
            }
            _ => {
                let whole = self.interned(b, from, x)?;
                let whole = b.share("whole", whole)?;
                self.typed(b, whole, to, site)
            }
        }
    }

    /// The handle of the register value `x` of form `rep`
    pub(super) fn interned(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        x: StagedVal,
    ) -> LR<StagedVal> {
        self.needs_arena()?;
        self.intern_part(b, rep, x, &[])
    }

    fn intern_part(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        rep: &Rep,
        x: StagedVal,
        parents: &[StagedLocal],
    ) -> LR<StagedVal> {
        let u = self.u();
        let with_buffer = |out: &StagedLocal| {
            let mut active = parents.to_vec();
            active.push(out.clone());
            active
        };
        let push = |b: &mut BlockBuilder<'_, '_>, active: &[StagedLocal], r: &Rep, x: StagedVal| {
            let part = self.intern_part(b, r, x, active)?;
            let out = active.last().expect("a literal's buffer");
            Ok::<_, super::Stop>(b.arena_stmt(ArenaFn::VecPush, vec![out.get(), part])?)
        };
        match rep {
            Rep::Handle => Ok(x),
            Rep::Bool => {
                let values = u.values(Kind::Bool);
                let no = StagedVal::u32(u.handle(&values[0])?);
                let yes = StagedVal::u32(u.handle(&values[1])?);
                Ok(StagedVal::select(x, yes, no)?)
            }
            Rep::Int => self.intern_call(b, ArenaFn::Int, x, parents),
            Rep::Atom(k) => {
                let Some(table) = u.handles(Keys::Scalar(*k)) else {
                    return self.l.no(
                        DeclineRule::IncompatibleRegisterForm,
                        "an atom with no handle table",
                    );
                };
                let table = b.const_val(&table)?;
                Ok(table.index(x.cast(Int::U64)?)?)
            }
            Rep::Set(_) | Rep::Mask(_) | Rep::Members(..) => {
                let x = b.share("set", x)?;
                if let Some(handle) = self.small_set_handle(rep, &x)? {
                    return Ok(handle);
                }
                let out = self.buffer(b)?;
                let active = with_buffer(&out);
                let elem = self.elem_rep(rep)?;
                self.each_value(b, rep, &x, &|b, member| push(b, &active, &elem, member))?;
                self.intern_call(b, ArenaFn::SetOfVec, out.get(), parents)
            }
            Rep::Seq(e, spec) => {
                let x = b.share("seq", x)?;
                let out = self.buffer(b)?;
                let active = with_buffer(&out);
                if let Some(id) = spec.pack {
                    let pack = u.seq_pack(id);
                    let len = pack.len(&x)?;
                    carry(|held| {
                        b.for_range_val("i", u64v(0), len, |b, i| {
                            let item = pack.get(b, &x, i)?;
                            held.hold(push(b, &active, e, item))
                        })
                    })?;
                } else {
                    carry(|held| {
                        b.for_range_val("i", u64v(0), x.clone().field(0)?, |b, i| {
                            held.hold(push(b, &active, e, x.clone().field(1)?.index(i)?))
                        })
                    })?;
                }
                self.intern_call(b, ArenaFn::SeqOfVec, out.get(), parents)
            }
            Rep::Tuple(rs) => {
                let mut parts = Vec::with_capacity(rs.len());
                for (i, r) in rs.iter().enumerate() {
                    let part = self.intern_part(b, r, x.clone().field(index(i)?)?, parents)?;
                    parts.push(b.share("handle", part)?);
                }
                let out = self.buffer(b)?;
                for part in parts {
                    b.arena_stmt(ArenaFn::VecPush, vec![out.get(), part])?;
                }
                self.intern_call(b, ArenaFn::SeqOfVec, out.get(), parents)
            }
            Rep::Record(fs) => {
                let mut parts = Vec::with_capacity(fs.len());
                for (i, (name, r)) in fs.iter().enumerate() {
                    let part = self.intern_part(b, r, x.clone().field(index(i)?)?, parents)?;
                    parts.push((StagedVal::u32(u.field(name)?), b.share("handle", part)?));
                }
                let out = self.buffer(b)?;
                for (name, part) in parts {
                    b.arena_stmt(ArenaFn::VecPush2, vec![out.get(), name, part])?;
                }
                self.intern_call(b, ArenaFn::RecOfVec, out.get(), parents)
            }
            Rep::Variants(rows) => {
                let out = b.let_val("whole", StagedVal::u32(0))?;
                for (tag, row) in rows.iter().enumerate() {
                    let here = x.clone().field(0)?.eq(StagedVal::u32(index(tag)?))?;
                    let payload = x.clone().field(index(tag + 1)?)?;
                    carry(|held| {
                        b.if_then(here, |b| {
                            let part = held.hold(self.intern_part(b, row, payload, parents))?;
                            b.assign_local(&out, part)
                        })
                    })?;
                }
                Ok(out.get())
            }
            Rep::Fun(k, r) => {
                let x = b.share("fun", x)?;
                let out = self.buffer(b)?;
                let active = with_buffer(&out);
                let n = u.keys(*k).len();
                if let Some(table) = u.handles(*k) {
                    carry(|held| {
                        b.for_range_val("i", u64v(0), u64v(n as u64), |b, i| {
                            let has = u.present(*k).has(x.clone().field(0)?, &i)?;
                            b.if_then(has, |b| {
                                let key = b.const_val(&table)?.index(i.clone())?;
                                let part = x.clone().field(1)?.index(i)?;
                                let part = held.hold(self.intern_part(b, r, part, &active))?;
                                b.arena_stmt(ArenaFn::VecPush2, vec![out.get(), key, part])
                            })
                        })
                    })?;
                }
                self.intern_call(b, ArenaFn::FunOfVec, out.get(), parents)
            }
            Rep::Graph(..) => {
                let Some(graph) = Graph::of(rep) else {
                    return bug("a listed function without entries");
                };
                let x = b.share("fun", x)?;
                let out = self.buffer(b)?;
                let active = with_buffer(&out);
                carry(|held| {
                    b.for_range_val("i", u64v(0), x.clone().field(0)?, |b, i| {
                        let key = held.hold(Graph::key_at(&x, i.clone()))?;
                        let key = held.hold(self.intern_part(b, graph.key, key, &active))?;
                        let key = b.share("handle", key)?;
                        let part = held.hold(Graph::value_at(&x, i))?;
                        let part = held.hold(self.intern_part(b, graph.range, part, &active))?;
                        b.arena_stmt(ArenaFn::VecPush2, vec![out.get(), key, part])
                    })
                })?;
                self.intern_call(b, ArenaFn::FunOfVec, out.get(), parents)
            }
        }
    }

    /// Read a small closed set's seeded handle directly from the packed mask.
    fn small_set_handle(&self, rep: &Rep, x: &StagedVal) -> LR<Option<StagedVal>> {
        let u = self.u();
        let members = match rep {
            Rep::Set(k) => u.values(*k),
            Rep::Mask(id) => u.universe(*id).values(),
            Rep::Handle
            | Rep::Bool
            | Rep::Int
            | Rep::Atom(_)
            | Rep::Members(..)
            | Rep::Tuple(_)
            | Rep::Record(_)
            | Rep::Variants(_)
            | Rep::Fun(..)
            | Rep::Graph(..)
            | Rep::Seq(..) => return Ok(None),
        };
        let Some(seed) = &u.seed else {
            return bug("set interning without an arena");
        };
        let handles = seed
            .borrow_mut()
            .small_sets(self.l.tree, members)
            .map_err(|e| BuildError::InvalidLayout(e.to_string()))?;
        let Some(handles) = handles else {
            return Ok(None);
        };
        let Some(bits) = Bits::of(rep, x, u)? else {
            return bug("a packed set without its mask");
        };
        let mut handle = StagedVal::u32(handles[0]);
        let bits = &bits.words()[0];
        for (i, &h) in handles.iter().enumerate().skip(1) {
            handle =
                StagedVal::select(bits.clone().eq(u64v(i as u64))?, StagedVal::u32(h), handle)?;
        }
        Ok(Some(handle))
    }

    /// A consuming call has already released its own buffer when it reports failure.
    /// Unwind the enclosing buffers before leaving the generated walk.
    fn intern_call(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        op: ArenaFn,
        arg: StagedVal,
        parents: &[StagedLocal],
    ) -> LR<StagedVal> {
        let mut args = vec![arg];
        // a register form lists its parts in order, each comparable with the next
        if op.compares() {
            args.push(StagedVal::u32(Held::ANY.bits()));
        }
        if parents.is_empty() {
            return self.arena(b, op, args, None);
        }
        let result = b.let_val("arena", StagedVal::arena(op, args)?)?;
        carry(|held| {
            b.guard(result.get().field(1)?, |b| {
                for parent in parents.iter().rev() {
                    discard_buffer(b, parent.get())?;
                }
                held.hold(self.fail(b, None))
            })
        })?;
        Ok(result.get().field(0)?)
    }

    /// A new buffer of handles, which one call that takes it consumes
    pub(super) fn buffer(&self, b: &mut BlockBuilder<'_, '_>) -> LR<StagedLocal> {
        self.needs_arena()?;
        Ok(b.let_val("buffer", StagedVal::arena(ArenaFn::VecNew, vec![])?)?)
    }

    /// The value with the handle `x` in the form `rep`, stopping at `site` where it has none
    pub(super) fn typed(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: StagedVal,
        rep: &Rep,
        site: At,
    ) -> LR<StagedVal> {
        self.needs_arena()?;
        let u = self.u();
        match rep {
            Rep::Handle => Ok(x),
            Rep::Bool => self.arena(b, ArenaFn::GetBool, vec![x], site),
            Rep::Int => self.arena(b, ArenaFn::GetInt, vec![x], site),
            Rep::Atom(k) => {
                let at = self.known(b, x, Keys::Scalar(*k), site)?;
                Ok(at.cast(Int::U32)?)
            }
            Rep::Set(_) | Rep::Mask(_) | Rep::Members(..) => {
                let out = b.let_val("set", rep.zero(u)?)?;
                let elem = self.elem_rep(rep)?;
                self.each_whole(b, ArenaFn::Members, x, site, &|b, _, member| {
                    let member = self.typed(b, member, &elem, site)?;
                    let member = b.share("member", member)?;
                    self.collect_value(b, &out, rep, &elem, member)
                })?;
                Ok(out.get())
            }
            Rep::Seq(e, spec) => {
                let out = b.let_val("seq", rep.zero(u)?)?;
                let xs = self.arena(b, ArenaFn::Elems, vec![x], site)?;
                let n = xs.clone().field(1)?;
                self.guard_fail(b, n.clone().le(u64v(u64::from(spec.cap)))?, None)?;
                if let Some(id) = spec.pack {
                    let pack = u.seq_pack(id);
                    self.each_at(b, xs, false, &|b, i, x| {
                        let x = self.typed(b, x, e, site)?;
                        if !pack.elem.always_fits() {
                            self.guard_fail(b, pack.elem.fits(&x)?, None)?;
                        }
                        let code = pack.elem.encode(&x)?;
                        let updated = pack.push_raw(b, &out.get(), &i, code)?;
                        Ok(b.assign_local(&out, updated)?)
                    })?;
                } else {
                    b.assign(out.place().field(0)?, n)?;
                    self.each_at(b, xs, false, &|b, i, x| {
                        let x = self.typed(b, x, e, site)?;
                        Ok(b.assign(out.place().field(1)?.index(i)?, x)?)
                    })?;
                }
                Ok(out.get())
            }
            Rep::Tuple(rs) => {
                let xs = self.arena(b, ArenaFn::Elems, vec![x], site)?;
                self.guard_fail(b, xs.clone().field(1)?.eq(u64v(rs.len() as u64))?, site)?;
                let mut parts = Vec::with_capacity(rs.len());
                for (i, r) in rs.iter().enumerate() {
                    let part =
                        StagedVal::arena(ArenaFn::At, vec![xs.clone().field(0)?, u64v(i as u64)])?;
                    let part = b.share("whole", part)?;
                    parts.push(self.typed(b, part, r, site)?);
                }
                Ok(StagedVal::tuple(parts))
            }
            Rep::Record(fs) => {
                let dom = self.arena(b, ArenaFn::Domain, vec![x.clone()], site)?;
                self.guard_fail(b, dom.eq(self.names(fs)?)?, site)?;
                self.fields(b, x, fs, site)
            }
            Rep::Variants(rows) => {
                let dom = self.arena(b, ArenaFn::Domain, vec![x.clone()], site)?;
                let out = b.let_val("record", rep.zero(u)?)?;
                let found = b.let_val("found", StagedVal::bool(false))?;
                for (tag, row) in rows.iter().enumerate() {
                    let Rep::Record(fs) = row else {
                        return bug("a variant that is no record");
                    };
                    let here = dom.clone().eq(self.names(fs)?)?;
                    carry(|held| {
                        b.if_then(here, |b| {
                            let row = held.hold(self.fields(b, x.clone(), fs, site))?;
                            b.assign_local(&found, StagedVal::bool(true))?;
                            b.assign_local(&out, Rep::variant(rows, tag, row, u)?)
                        })
                    })?;
                }
                self.guard_fail(b, found.get(), site)?;
                Ok(out.get())
            }
            Rep::Graph(..) => {
                let Some(graph) = Graph::of(rep) else {
                    return bug("a listed function without entries");
                };
                let out = b.let_val("fun", rep.zero(u)?)?;
                let dom = self.arena(b, ArenaFn::Domain, vec![x.clone()], site)?;
                self.each_whole(b, ArenaFn::Members, dom, site, &|b, _, key| {
                    let any = StagedVal::u32(Held::ANY.bits());
                    let apply = vec![x.clone(), key.clone(), any];
                    let part = self.arena(b, ArenaFn::Apply, apply, site)?;
                    let key = self.typed(b, key, graph.key, site)?;
                    let part = self.typed(b, part, graph.range, site)?;
                    self.enter(b, graph, &out, key, part)
                })?;
                Ok(out.get())
            }
            Rep::Fun(k, r) => {
                let out = b.let_val("fun", rep.zero(u)?)?;
                let dom = self.arena(b, ArenaFn::Domain, vec![x.clone()], site)?;
                self.each_whole(b, ArenaFn::Members, dom, site, &|b, _, key| {
                    let at = self.known(b, key.clone(), *k, site)?;
                    let any = StagedVal::u32(Held::ANY.bits());
                    let part = self.arena(b, ArenaFn::Apply, vec![x.clone(), key, any], site)?;
                    let part = self.typed(b, part, r, site)?;
                    b.assign(out.place().field(1)?.index(at.clone())?, part)?;
                    let (place, held) = (out.place().field(0)?, out.get().field(0)?);
                    Ok(u.present(*k).add(b, place, held, &at)?)
                })?;
                Ok(out.get())
            }
        }
    }

    /// The fields `fs` of the record with the handle `x`, which has them all
    fn fields(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: StagedVal,
        fs: &[(String, Rep)],
        site: At,
    ) -> LR<StagedVal> {
        let mut parts = Vec::with_capacity(fs.len());
        for (name, r) in fs {
            let name = StagedVal::u32(self.u().field(name)?);
            let part = self.arena(b, ArenaFn::Field, vec![x.clone(), name], site)?;
            parts.push(self.typed(b, part, r, site)?);
        }
        Ok(StagedVal::tuple(parts))
    }

    /// The handle of the set of the names of `fs`
    fn names(&self, fs: &[(String, Rep)]) -> LR<StagedVal> {
        let tree = self.l.tree;
        let names = fs.iter().map(|(n, _)| tree.str(tree.names().get(n)?).ok());
        let Some(domain) = names
            .collect::<Option<_>>()
            .and_then(|xs| tree.set(xs).ok())
        else {
            return bug("a record on unranked names");
        };
        Ok(StagedVal::u32(self.u().handle(&domain)?))
    }

    /// The position among `keys` of the value with the handle `x`, which stops at `site` where
    /// it is none of them
    fn known(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        x: StagedVal,
        keys: Keys,
        site: At,
    ) -> LR<StagedVal> {
        let n = self.u().keys(keys).len();
        let at = b.let_val("at", u64v(n as u64))?;
        if let Some(table) = self.u().handles(keys) {
            b.for_range_val("i", u64v(0), u64v(n as u64), |b, i| {
                let same = b.const_val(&table)?.index(i.clone())?.eq(x)?;
                b.if_then(same, |b| {
                    b.assign_local(&at, i)?;
                    b.break_loop()
                })
            })?;
        }
        self.guard_fail(b, at.get().lt(u64v(n as u64))?, site)?;
        Ok(at.get())
    }

    /// Runs `body` on the place and handle of each part `list` gives of `x`, in order
    pub(super) fn each_whole(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        list: ArenaFn,
        x: StagedVal,
        site: At,
        body: &dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal, StagedVal) -> LR<()>,
    ) -> LR<()> {
        let xs = self.arena(b, list, vec![x], site)?;
        self.each_at(b, xs, false, body)
    }

    /// Runs `body` on the place and handle of each part in the slice `xs`, from the last one
    /// where `back` is set
    pub(super) fn each_at(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        xs: StagedVal,
        back: bool,
        body: &dyn Fn(&mut BlockBuilder<'_, '_>, StagedVal, StagedVal) -> LR<()>,
    ) -> LR<()> {
        carry(|held| {
            let len = xs.clone().field(1)?;
            b.for_range_val("i", u64v(0), len.clone(), |b, i| {
                let i = if back { mirrored(len, i)? } else { i };
                let x = StagedVal::arena(ArenaFn::At, vec![xs.field(0)?, i.clone()])?;
                let x = b.share("whole", x)?;
                held.hold(body(b, i, x))
            })
        })
    }

    /// The one of `alternatives` whose condition holds, in the form `rep`. Each is converted
    /// where it is chosen, as the others may name no value
    pub(super) fn one_of(
        &self,
        b: &mut BlockBuilder<'_, '_>,
        alternatives: Vec<(StagedVal, &Rep, StagedVal)>,
        rep: &Rep,
    ) -> LR<StagedVal> {
        let zero = rep.zero(self.u())?;
        if alternatives.iter().all(|(_, r, _)| *r == rep) {
            return Ok((alternatives.into_iter().rev())
                .try_fold(zero, |acc, (here, _, x)| StagedVal::select(here, x, acc))?);
        }
        let out = b.let_val("chosen", zero)?;
        for (here, r, x) in alternatives {
            carry(|held| {
                b.if_then(here, |b| {
                    let x = held.hold(self.recast(b, r, x, rep, None))?;
                    b.assign_local(&out, x)
                })
            })?;
        }
        Ok(out.get())
    }
}

/// Whether two records have the same fields
fn same_names(xs: &[(String, Rep)], ys: &[(String, Rep)]) -> bool {
    xs.len() == ys.len() && xs.iter().zip(ys).all(|((x, _), (y, _))| x == y)
}
