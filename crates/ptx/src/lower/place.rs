//! Locals and the places inside them: registers or local memory, and constants read in place

use warpspec_lir::analysis::leaf_count;
use warpspec_lir::ir::{Const, ConstVal, Expr, ExprKind, Func, Local, Place, Ty};

use crate::isa::{Cmp, Inst, It, Mt, Op2, PLogic, Reg, Space, Src, Sym};
use crate::lower::layout::{field_offset, is_wide, mem_type, scalar_class, size_align};
use crate::lower::value::Val;
use crate::lower::{PICK_LIMIT, R, Tr, VARS_LIMIT};
use crate::wide::{self, Wide};

/// A local's registers, one per scalar leaf, two for a 128-bit one
#[derive(Clone, Debug)]
pub(super) enum Vars {
    Leaf(Reg),
    Wide(Wide),
    Node(Vec<Vars>),
    Unit,
}

impl Vars {
    /// The registers of a value, taken as a local's own: only for a value nothing writes again
    pub(super) fn of(v: &Val) -> Vars {
        match v {
            Val::S(r) => Vars::Leaf(*r),
            Val::W(w) => Vars::Wide(*w),
            Val::Agg(p) => Vars::Node(p.iter().map(Vars::of).collect()),
            Val::Unit => Vars::Unit,
        }
    }
}

/// A place in memory: base, a byte offset known only at run time, and a constant one
#[derive(Clone, Debug)]
pub(super) struct Mem {
    base: Sym,
    sp: Space,
    dynoff: Option<Reg>,
    pub(super) off: u64,
}

impl Mem {
    pub(super) fn at(&self, off: u64) -> Mem {
        Mem {
            off: self.off + off,
            ..self.clone()
        }
    }
}

/// Where a local or a place is
#[derive(Clone, Debug)]
pub(super) enum Loc {
    Vars(Vars),
    Mem(Mem),
}

/// What a place-like expression reads
#[derive(Clone, Debug)]
pub(super) enum Src2<'m> {
    Loc(Loc),
    /// Part of a constant, `off` bytes into it
    Const {
        c: &'m Const,
        val: &'m ConstVal,
        off: u64,
    },
    /// A value already computed
    Val(Val),
}

impl<'m> Tr<'_, 'm> {
    pub(super) fn is_shared(&self, p: &Place) -> bool {
        self.frame().shared[p.root().0 as usize]
    }

    /// Refuses a write to `p`, or a mutable borrow of it, when it lies behind a shared
    /// reference: the caller's state is `&` and must come back unchanged
    pub(super) fn writable(&self, p: &Place) -> R<()> {
        if self.is_shared(p) {
            let l = p.root();
            let name = &self.frame().f.locals[l.0 as usize].name;
            return Err(format!("a write through the shared reference {name}"));
        }
        Ok(())
    }

    pub(super) fn declare_ret(&mut self, t: &Ty) -> R<Option<Loc>> {
        Ok(match t {
            Ty::Unit => None,
            t => Some(self.storage(t, false)?),
        })
    }

    fn declare(&mut self, t: &Ty) -> R<Vars> {
        Ok(match t {
            Ty::Int(i) if is_wide(*i) => Vars::Wide(wide::var(self.b)),
            Ty::Bool | Ty::Int(_) => {
                let c = scalar_class(t).ok_or_else(|| format!("a local of type {t:?}"))?;
                Vars::Leaf(self.b.reg(c))
            }
            Ty::Unit => Vars::Unit,
            Ty::Array(e, n) => Vars::Node((0..*n).map(|_| self.declare(e)).collect::<R<_>>()?),
            Ty::Tuple(ts) => Vars::Node(ts.iter().map(|t| self.declare(t)).collect::<R<_>>()?),
        })
    }

    fn buffer(&mut self, t: &Ty) -> R<Mem> {
        let (size, align) = size_align(t)?;
        Ok(Mem {
            base: self.b.local(size, align.max(8)),
            sp: Space::Local,
            dynoff: None,
            off: 0,
        })
    }

    // block results and join values have the same register limit as named locals
    pub(super) fn storage(&mut self, t: &Ty, indexed: bool) -> R<Loc> {
        let leaves = leaf_count(t);
        Ok(
            if leaves > VARS_LIMIT || (indexed && !t.is_scalar() && leaves > 0) {
                Loc::Mem(self.buffer(t)?)
            } else {
                Loc::Vars(self.declare(t)?)
            },
        )
    }

    /// The storage of local `l` of the current frame, made on its first declaration
    pub(super) fn new_local(&mut self, l: Local, t: &Ty) -> R<Loc> {
        let i = l.0 as usize;
        if let Some(loc) = self.frame().locals.get(i).ok_or("an undeclared local")? {
            return Ok(loc.clone());
        }
        let loc = self.storage(t, self.frame().mem[i])?;
        self.frame_mut().locals[i] = Some(loc.clone());
        Ok(loc)
    }

    pub(super) fn local(&self, l: Local) -> R<Loc> {
        let f = self.frame();
        f.locals
            .get(l.0 as usize)
            .cloned()
            .flatten()
            .ok_or_else(|| format!("local {} used before its declaration", self.local_name(l)))
    }

    fn local_name(&self, l: Local) -> String {
        self.frame()
            .f
            .locals
            .get(l.0 as usize)
            .map_or_else(|| format!("#{}", l.0), |d| d.name.clone())
    }

    pub(super) fn local_ty(&self, l: Local) -> R<&'m Ty> {
        let f: &'m Func = self.frame().f;
        f.locals
            .get(l.0 as usize)
            .map(|d| &d.ty)
            .ok_or_else(|| format!("unknown local {}", l.0))
    }

    /// The value in `v`, copied into fresh registers so a later write to the local leaves it
    fn read_vars(&mut self, v: &Vars) -> Val {
        match v {
            Vars::Leaf(x) => Val::S(self.b.copy(*x)),
            Vars::Wide(w) => Val::W(wide::copy(self.b, *w)),
            Vars::Node(ch) => Val::Agg(ch.iter().map(|c| self.read_vars(c)).collect()),
            Vars::Unit => Val::Unit,
        }
    }

    fn write_vars(&mut self, v: &Vars, val: Val) -> R<()> {
        match (v, val) {
            (Vars::Leaf(x), Val::S(s)) => {
                if x.class != s.class {
                    return Err("a value of another register class".into());
                }
                self.b.push(Inst::Mov {
                    d: *x,
                    a: Src::Reg(s),
                });
                Ok(())
            }
            (Vars::Wide(d), Val::W(x)) => {
                wide::mov(self.b, *d, x);
                Ok(())
            }
            (Vars::Node(ch), Val::Agg(parts)) if ch.len() == parts.len() => {
                for (c, p) in ch.iter().zip(parts) {
                    self.write_vars(c, p)?;
                }
                Ok(())
            }
            (Vars::Unit, _) => Ok(()),
            _ => Err("a value that does not fit its place".into()),
        }
    }

    pub(super) fn read(&mut self, loc: &Loc, t: &Ty) -> R<Val> {
        match loc {
            Loc::Vars(v) => Ok(self.read_vars(v)),
            Loc::Mem(m) => self.load(m, t),
        }
    }

    pub(super) fn write(&mut self, loc: &Loc, t: &Ty, v: Val) -> R<()> {
        match loc {
            Loc::Vars(vars) => self.write_vars(vars, v),
            Loc::Mem(m) => self.store(m, t, v),
        }
    }

    /// The register holding `m`'s address, less its constant offset
    fn addr(&mut self, m: &Mem) -> Reg {
        let p = self.b.addr(m.base.clone());
        match m.dynoff {
            Some(d) => self.b.op2(Op2::Add, It::U64, p, d),
            None => p,
        }
    }

    fn load(&mut self, m: &Mem, t: &Ty) -> R<Val> {
        Ok(match t {
            Ty::Int(i) if is_wide(*i) => {
                let a = self.addr(m);
                let lo = self.b.ld(m.sp, Mt::U64, a, m.off as i64);
                let hi = self.b.ld(m.sp, Mt::U64, a, m.off as i64 + 8);
                Val::W(Wide { lo, hi })
            }
            Ty::Bool | Ty::Int(_) => {
                let a = self.addr(m);
                let mt = mem_type(t)?;
                let v = self.b.ld(m.sp, mt, a, m.off as i64);
                Val::S(if *t == Ty::Bool {
                    self.b.setp(Cmp::Ne, It::U32, v, 0)
                } else {
                    v
                })
            }
            Ty::Unit => Val::Unit,
            Ty::Array(e, n) => {
                let (stride, _) = size_align(e)?;
                let mut parts = Vec::new();
                for k in 0..*n {
                    parts.push(self.load(&m.at(stride * k), e)?);
                }
                Val::Agg(parts)
            }
            Ty::Tuple(ts) => {
                let mut parts = Vec::new();
                for (j, t) in ts.iter().enumerate() {
                    parts.push(self.load(&m.at(field_offset(ts, j)?), t)?);
                }
                Val::Agg(parts)
            }
        })
    }

    pub(super) fn store(&mut self, m: &Mem, t: &Ty, v: Val) -> R<()> {
        match (t, v) {
            (Ty::Int(i), Val::W(x)) if is_wide(*i) => {
                let a = self.addr(m);
                for (k, h) in [x.lo, x.hi].into_iter().enumerate() {
                    self.b.push(Inst::St {
                        sp: m.sp,
                        mt: Mt::U64,
                        a,
                        off: m.off as i64 + 8 * k as i64,
                        v: Src::Reg(h),
                    });
                }
                Ok(())
            }
            (Ty::Bool | Ty::Int(_), Val::S(x)) => {
                let a = self.addr(m);
                let mt = mem_type(t)?;
                let x = if *t == Ty::Bool {
                    self.b.selp(It::U32, 1, 0, x)
                } else {
                    x
                };
                self.b.push(Inst::St {
                    sp: m.sp,
                    mt,
                    a,
                    off: m.off as i64,
                    v: Src::Reg(x),
                });
                Ok(())
            }
            (Ty::Unit, _) => Ok(()),
            (Ty::Array(e, n), Val::Agg(parts)) if parts.len() as u64 == *n => {
                let (stride, _) = size_align(e)?;
                for (k, p) in parts.into_iter().enumerate() {
                    self.store(&m.at(stride * k as u64), e, p)?;
                }
                Ok(())
            }
            (Ty::Tuple(ts), Val::Agg(parts)) if parts.len() == ts.len() => {
                for (j, (t, p)) in ts.iter().zip(parts).enumerate() {
                    self.store(&m.at(field_offset(ts, j)?), t, p)?;
                }
                Ok(())
            }
            _ => Err(format!("a value that is not a {t:?}")),
        }
    }

    /// Where `p` is and its type, for a write or a reference
    pub(super) fn place(&mut self, p: &'m Place) -> R<(Loc, Ty)> {
        match p {
            Place::Local(l) => Ok((self.local(*l)?, self.local_ty(*l)?.clone())),
            Place::Index(b, i) => {
                let (loc, t) = self.place(b)?;
                let (et, n) = t.array().ok_or("an index into a non-array")?;
                let et = et.clone();
                match self.index_src(Src2::Loc(loc), &et, n, i, true)? {
                    Src2::Loc(l) => Ok((l, et)),
                    _ => Err("an indexed place that is not a place".into()),
                }
            }
            Place::Field(b, j) => {
                let (loc, t) = self.place(b)?;
                let Ty::Tuple(ts) = &t else {
                    return Err("a field of a non-tuple".into());
                };
                let ft = ts.get(*j as usize).ok_or("a field out of range")?.clone();
                match self.field_src(Src2::Loc(loc), ts, *j as usize)? {
                    Src2::Loc(l) => Ok((l, ft)),
                    _ => Err("a field place that is not a place".into()),
                }
            }
        }
    }

    /// An index expression as a 64-bit index, trapping when out of `n`, as Rust panics, which the
    /// predicate beside it says
    fn index_value(&mut self, i: &'m Expr, n: u64) -> R<(Reg, Reg)> {
        let it = i.ty.int().ok_or("an index that is not an integer")?;
        let v = self.eval(i)?;
        let mut high = None;
        let v = match (it.bits(), it.signed()) {
            (128, _) => {
                let v = v.w()?;
                // Past 64 bits, or negative, is out of range of any array.
                high = Some(self.b.setp(Cmp::Ne, It::U64, v.hi, 0u64));
                v.lo
            }
            (64, _) => v.s()?,
            (_, signed) => self
                .b
                .cvt(It::of(true, signed), It::of(false, signed), v.s()?),
        };
        let mut oob = self.b.setp(Cmp::Ge, It::U64, v, n);
        if let Some(high) = high {
            oob = self.b.plogic(PLogic::Or, high, oob);
        }
        self.trap.when(self.b, oob);
        Ok((v, oob))
    }

    /// Element `i` of the array `s` (of `n` elements of type `et`); `write` when the result
    /// must stay a place
    pub(super) fn index_src(
        &mut self,
        s: Src2<'m>,
        et: &Ty,
        n: u64,
        i: &'m Expr,
        write: bool,
    ) -> R<Src2<'m>> {
        let (stride, _) = size_align(et)?;
        if let ExprKind::Int(c) = i.kind {
            let k = match u64::try_from(c).ok().filter(|&k| k < n) {
                Some(k) => k,
                // Rust panics here whenever this runs, which may be never, so the code traps
                // and goes on with element 0
                None if n > 0 => {
                    self.trap.always(self.b);
                    0
                }
                None => return Err(format!("index {c} into an empty array")),
            };
            return Ok(match s {
                Src2::Loc(Loc::Vars(Vars::Node(ch))) => {
                    Src2::Loc(Loc::Vars(ch[k as usize].clone()))
                }
                Src2::Loc(Loc::Mem(m)) => Src2::Loc(Loc::Mem(m.at(stride * k))),
                Src2::Const {
                    c,
                    val: ConstVal::Array(vs),
                    off,
                } => Src2::Const {
                    c,
                    val: &vs[k as usize],
                    off: off + stride * k,
                },
                Src2::Val(Val::Agg(parts)) => Src2::Val(parts[k as usize].clone()),
                _ => return Err("an index into a non-array".into()),
            });
        }
        let (idx, oob) = self.index_value(i, n)?;
        if n == 0 {
            return Ok(Src2::Loc(self.storage(et, true)?));
        }
        let arr = Ty::Array(Box::new(et.clone()), n);
        let small = leaf_count(&arr) <= PICK_LIMIT;
        // a pick reads its registers whatever the index
        let picks = small && !matches!(s, Src2::Loc(Loc::Mem(_)) | Src2::Const { .. });
        let idx = if picks {
            idx
        } else {
            self.b.selp(It::U64, 0u64, idx, oob)
        };
        Ok(match s {
            Src2::Loc(Loc::Mem(m)) => Src2::Loc(Loc::Mem(self.offset(m, idx, stride))),
            Src2::Const { c, off, .. } => {
                let k = self.data.of(c)?;
                let m = Mem {
                    base: Sym::Data(k),
                    sp: Space::GlobalNc,
                    dynoff: None,
                    off,
                };
                Src2::Loc(Loc::Mem(self.offset(m, idx, stride)))
            }
            Src2::Loc(Loc::Vars(_)) if write => {
                return Err(
                    "an index not known at compile time into a local kept in registers".into(),
                );
            }
            Src2::Loc(Loc::Vars(v)) => {
                let val = self.read_vars(&v);
                self.pick_or_spill(val, &arr, idx, stride, small)?
            }
            Src2::Val(val) => self.pick_or_spill(val, &arr, idx, stride, small)?,
        })
    }

    pub(super) fn offset(&mut self, m: Mem, idx: Reg, stride: u64) -> Mem {
        let d = self.b.op2(Op2::Mul, It::U64, idx, stride);
        let dynoff = match m.dynoff {
            Some(o) => self.b.op2(Op2::Add, It::U64, o, d),
            None => d,
        };
        Mem {
            dynoff: Some(dynoff),
            ..m
        }
    }

    /// Element `idx` of the array value `val`: picked with selects when small, else read back
    /// from a local copy
    fn pick_or_spill(
        &mut self,
        val: Val,
        arr: &Ty,
        idx: Reg,
        stride: u64,
        small: bool,
    ) -> R<Src2<'m>> {
        let parts = val.parts()?.to_vec();
        if small {
            let mut res = parts
                .last()
                .cloned()
                .ok_or("an index into an empty array")?;
            for k in (0..parts.len() - 1).rev() {
                let hit = self.b.setp(Cmp::Eq, It::U64, idx, k as u64);
                res = self.select_val(hit, &parts[k], &res)?;
            }
            return Ok(Src2::Val(res));
        }
        let m = self.buffer(arr)?;
        self.store(&m, arr, val)?;
        Ok(Src2::Loc(Loc::Mem(self.offset(m, idx, stride))))
    }

    fn field_src(&mut self, s: Src2<'m>, ts: &[Ty], j: usize) -> R<Src2<'m>> {
        if j >= ts.len() {
            return Err("a field out of range".into());
        }
        Ok(match s {
            Src2::Loc(Loc::Vars(Vars::Node(ch))) => Src2::Loc(Loc::Vars(ch[j].clone())),
            Src2::Loc(Loc::Mem(m)) => Src2::Loc(Loc::Mem(m.at(field_offset(ts, j)?))),
            Src2::Const {
                c,
                val: ConstVal::Tuple(vs),
                off,
            } => Src2::Const {
                c,
                val: &vs[j],
                off: off + field_offset(ts, j)?,
            },
            Src2::Val(Val::Agg(parts)) => Src2::Val(parts[j].clone()),
            _ => return Err("a field of a non-tuple".into()),
        })
    }

    /// What a place-like expression (a local, a constant, or an index or field of one)
    /// reads, or `None` for any other expression
    pub(super) fn expr_src(&mut self, e: &'m Expr) -> R<Option<Src2<'m>>> {
        Ok(match &e.kind {
            ExprKind::Local(l) => Some(Src2::Loc(self.local(*l)?)),
            ExprKind::Const(n) => {
                let c: &'m Const = self
                    .cx
                    .consts
                    .get(n.as_str())
                    .copied()
                    .ok_or_else(|| format!("unknown constant {n}"))?;
                Some(Src2::Const {
                    c,
                    val: &c.value,
                    off: 0,
                })
            }
            ExprKind::Index(a, i) => {
                let Some(s) = self.expr_src(a)? else {
                    return Ok(None);
                };
                let (et, n) = a.ty.array().ok_or("an index into a non-array")?;
                Some(self.index_src(s, et, n, i, false)?)
            }
            ExprKind::Field(b, j) => {
                let Some(s) = self.expr_src(b)? else {
                    return Ok(None);
                };
                let Ty::Tuple(ts) = &b.ty else {
                    return Err("a field of a non-tuple".into());
                };
                Some(self.field_src(s, ts, *j as usize)?)
            }
            _ => None,
        })
    }

    pub(super) fn read_src(&mut self, s: Src2<'m>, t: &Ty) -> R<Val> {
        match s {
            Src2::Loc(l) => self.read(&l, t),
            Src2::Const { val, .. } => self.const_val(val, t),
            Src2::Val(v) => Ok(v),
        }
    }
}
