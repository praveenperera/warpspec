//! Sparse sets: subsets of a universe too wide for a bitset (`Ty::Sparse`)
//!
//! A sparse set is staged as `V::Sparse`: the packed type of its members, a member count
//! and one slot per member it may hold. Each slot holds a member's order key (its packed
//! code with the leaves reordered so comparing keys compares values as TLC does), sorted
//! ascending in the first `count` slots, the rest zero, so equal sets stage and pack the
//! same and ranging over the slots follows value order. Operations that rebuild a set go
//! through the generated `sp_build_K_L` and `sp_keep_K` helpers,
//! one per slot count, whose loops run over constant bounds, so they inline with no calls on
//! the GPU and lower to MSL, which has no const generics. Each call records its sizes in
//! `Gen::sparse` as it is staged, and the model defines the helpers from that record alone

use super::*;
use crate::stage::BindTy;
use crate::ty::{KeySeg, MAX_SET_CAP};
use crate::univ::Staged;

/// The value of a literal key or count, such as `12u64` or `0x1fu64`
pub(super) fn lit(s: &Root) -> Option<u64> {
    s.constant_word()
}

/// The most members a set operand of a sparse set operation may list, past which no sparse
/// set could hold the result
const MAX_ITEMS: usize = 4 * MAX_SET_CAP;

/// Most members an enum leaf may hold to inline a reversible TLC-order lookup tree
const MAX_TLC_PERM_ENUM: usize = 32;

/// One leaf of a packed value as it is placed in a reversible TLC-order key
enum TlcKeySeg {
    /// `w` bits at `off` in the packed code, already ascending in TLC order
    Bits { off: u32, w: u32 },
    /// `w` bits at `off` in the packed code, mapped to/from TLC rank by `fwd`/`inv`
    Perm {
        off: u32,
        w: u32,
        fwd: Vec<usize>,
        inv: Vec<usize>,
    },
    /// Bitset of `n` members at `off` whose universe is already listed in TLC order
    Set { off: u32, n: u32 },
}

impl TlcKeySeg {
    fn width(&self) -> u32 {
        match *self {
            TlcKeySeg::Bits { w, .. } | TlcKeySeg::Perm { w, .. } => w,
            TlcKeySeg::Set { off, n } => KeySeg::Set { off, n }.width(),
        }
    }
}

/// Binary `if`-tree lookup of `table[v]` for `0 <= v < table.len()`
fn pick_perm(v: &Root, table: &[usize], lo: usize) -> Root {
    if table.len() == 1 {
        return Root::u64(table[0]);
    }
    let mid = table.len() / 2;
    Root::from(&v)
        .binary(BinOp::Lt, Root::u64(lo + mid))
        .select(
            Root::from(&pick_perm(v, &table[..mid], lo)),
            Root::from(&pick_perm(v, &table[mid..], lo + mid)),
        )
}

/// The sparse-set helpers the staged code calls: `sp_build_K_L` by (K slots, L candidates)
/// and `sp_keep_K` by K slots. A call staged on a branch that is later dropped still counts,
/// which only defines a helper nothing calls
#[derive(Default)]
pub struct SparseHelpers {
    /// Each `sp_build_K_L` called, as (K, L)
    pub build: BTreeSet<(usize, usize)>,
    /// Each `sp_keep_K` called, as K
    pub keep: BTreeSet<usize>,
}

fn key_perm(t: &Ty) -> R<Vec<(KeySeg, u32)>> {
    t.key_perm()
}

/// Whether every leaf's key is its code bits in place, so key and code are one
fn key_is_code(perm: &[(KeySeg, u32)]) -> bool {
    perm.iter()
        .all(|(s, d)| matches!(s, KeySeg::Bits { off, .. } if off == d))
}

/// The `n` low bits of `b` in reverse order
fn rev_bits(b: u64, n: u32) -> u64 {
    b.reverse_bits() >> (64 - n)
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// The order key of the packed code `code` of type `t`, as a Rust expression; `code`
    /// must be a temp or literal, as it may be read once per leaf
    pub(super) fn key_expr(t: &Ty, code: &Root) -> R<Root> {
        if let Some(c) = lit(code) {
            return Ok(Root::u64(Self::key_bits(t, c)?));
        }
        let perm = key_perm(t)?;
        if key_is_code(&perm) {
            return Ok(code.clone());
        }
        let parts: Vec<Root> = perm
            .iter()
            .map(|(s, d)| match *s {
                KeySeg::Bits { off, w } => Root::from(&code)
                    .binary(BinOp::Shr, Root::from(&off))
                    .binary(BinOp::BitAnd, Root::u64(mask(w)))
                    .binary(BinOp::Shl, Root::from(&d)),
                KeySeg::Set { off, n } => {
                    let (m, b) = (
                        mask(n),
                        Root::from(&code)
                            .binary(BinOp::Shr, Root::from(&off))
                            .binary(BinOp::BitAnd, Root::u64(mask(n))),
                    );
                    Root::from(&b)
                        .count_ones()
                        .cast(Int::U64)
                        .binary(BinOp::Shl, Root::from(&n))
                        .binary(
                            BinOp::BitOr,
                            Root::from(&b)
                                .reverse_bits()
                                .binary(BinOp::Shr, Root::from(64 - n))
                                .not()
                                .binary(BinOp::BitAnd, Root::u64(m)),
                        )
                        .binary(BinOp::Shl, Root::from(&d))
                }
            })
            .collect();
        Ok(Root::combine(&parts, BinOp::BitOr))
    }

    /// The packed code of the order key `key` of type `t`, as a Rust expression
    pub(crate) fn code_expr(t: &Ty, key: &Root) -> R<Root> {
        if let Some(k) = lit(key) {
            return Ok(Root::u64(Self::code_bits(t, k)?));
        }
        let perm = key_perm(t)?;
        if key_is_code(&perm) {
            return Ok(key.clone());
        }
        let parts: Vec<Root> = perm
            .iter()
            .map(|(s, d)| match *s {
                KeySeg::Bits { off, w } => Root::from(&key)
                    .binary(BinOp::Shr, Root::from(&d))
                    .binary(BinOp::BitAnd, Root::u64(mask(w)))
                    .binary(BinOp::Shl, Root::from(&off)),
                KeySeg::Set { off, n } => Root::from(&key)
                    .binary(BinOp::Shr, Root::from(&d))
                    .not()
                    .binary(BinOp::BitAnd, Root::u64(mask(n)))
                    .reverse_bits()
                    .binary(BinOp::Shr, Root::from(64 - n))
                    .binary(BinOp::Shl, Root::from(&off)),
            })
            .collect();
        Ok(Root::combine(&parts, BinOp::BitOr))
    }

    /// The order key of a constant packed code
    pub(crate) fn key_bits(t: &Ty, code: u64) -> R<u64> {
        Ok(key_perm(t)?.iter().fold(0, |k, (s, d)| {
            k | match *s {
                KeySeg::Bits { off, w } => ((code >> off) & mask(w)) << d,
                KeySeg::Set { off, n } => {
                    let b = (code >> off) & mask(n);
                    (((b.count_ones() as u64) << n) | (!rev_bits(b, n) & mask(n))) << d
                }
            }
        }))
    }

    /// The packed code of a constant order key, `key_bits` undone
    pub(crate) fn code_bits(t: &Ty, key: u64) -> R<u64> {
        Ok(key_perm(t)?.iter().fold(0, |c, (s, d)| {
            c | match *s {
                KeySeg::Bits { off, w } => ((key >> d) & mask(w)) << off,
                KeySeg::Set { off, n } => rev_bits(!(key >> d) & mask(n), n) << off,
            }
        }))
    }

    /// The order key of a constant member, or None when type `t` cannot hold it
    pub(crate) fn key_const(&self, t: &Ty, x: &Value) -> Option<u64> {
        // a member's code fits a word, as key_segments checks
        let code = u64::try_from(self.encode_const(t, x).ok()?).ok()?;
        Self::key_bits(t, code).ok()
    }

    /// Each slot of a sparse set as (member, whether the slot holds one), one per slot that
    /// may be used
    pub(super) fn sp_members(&self, cx: &mut Cx, s: &V) -> R<Vec<(V, V)>> {
        let V::Sparse(t, n, ks) = s else {
            return Err(format!("expected a sparse set, got {s:?}").into());
        };
        let mut out = Vec::new();
        for (i, k) in ks.iter().enumerate() {
            let g = self.slot_used(cx, n, i);
            // a slot known to be unused holds padding, not a member, which must not be
            // re-encoded or tested; such slots follow every used one
            if matches!(g, V::C(Value::Bool(false))) {
                continue;
            }
            // a literal key converts to a literal code, which decodes to constants
            let e = Self::code_expr(t, k)?;
            let code = if e == *k || lit(&e).is_some() {
                e
            } else {
                self.t(cx, BindTy::U64, e)
            };
            let x = self.decode(cx, t, &code)?;
            out.push((x, g));
        }
        Ok(out)
    }

    /// Leaves of `t` ordered most-significant first in TLC's value order (`TlcOrder`), or
    /// None where TLC's order is unknown, can stop on incomparable values, or is not keyed
    fn tlc_key_segments(&self, t: &Ty) -> Option<Vec<TlcKeySeg>> {
        fn walk(ord: &TlcOrder, t: &Ty, base: u32, out: &mut Vec<TlcKeySeg>) -> Option<()> {
            match t {
                Ty::Int { .. } | Ty::Bool => {
                    let w = t.width().ok()?;
                    if w > 0 {
                        out.push(TlcKeySeg::Bits { off: base, w });
                    }
                }
                Ty::Enum(u) => {
                    if sort_stops(&u.list, ord) {
                        return None;
                    }
                    let refs: Vec<&Value> = u.list.iter().collect();
                    let order = ord.members(&refs)?;
                    let w = t.width().ok()?;
                    if w > 0 {
                        if order.iter().enumerate().all(|(i, &j)| i == j) {
                            out.push(TlcKeySeg::Bits { off: base, w });
                        } else if u.len() <= MAX_TLC_PERM_ENUM {
                            let mut fwd = vec![0usize; u.len()];
                            for (rank, &code) in order.iter().enumerate() {
                                fwd[code] = rank;
                            }
                            out.push(TlcKeySeg::Perm {
                                off: base,
                                w,
                                fwd,
                                inv: order,
                            });
                        } else {
                            return None;
                        }
                    }
                }
                Ty::Set(u) => {
                    if sort_stops(&u.list, ord) {
                        return None;
                    }
                    let refs: Vec<&Value> = u.list.iter().collect();
                    let order = ord.members(&refs)?;
                    if !order.iter().enumerate().all(|(i, &j)| i == j) {
                        return None;
                    }
                    if !u.is_empty() {
                        out.push(TlcKeySeg::Set {
                            off: base,
                            n: u.len() as u32,
                        });
                    }
                }
                Ty::Rec(_) | Ty::Fun(_) | Ty::Var { .. } => {
                    let mut off = base;
                    let kids: Vec<(Value, &Ty)> = match t {
                        Ty::Rec(fs) => fs.iter().map(|(n, t)| (ord.string(n.clone()), t)).collect(),
                        Ty::Fun(kv) => kv.iter().map(|(k, t)| (k.clone(), t)).collect(),
                        Ty::Var { shapes, fields } => {
                            let w = crate::ty::clog2(shapes.len() as u128);
                            if w > 0 {
                                let order = var_shape_order(shapes, ord)?;
                                if order.iter().enumerate().all(|(i, &j)| i == j) {
                                    out.push(TlcKeySeg::Bits { off, w });
                                } else if shapes.len() <= MAX_TLC_PERM_ENUM {
                                    let mut fwd = vec![0usize; shapes.len()];
                                    for (rank, &code) in order.iter().enumerate() {
                                        fwd[code] = rank;
                                    }
                                    out.push(TlcKeySeg::Perm {
                                        off,
                                        w,
                                        fwd,
                                        inv: order,
                                    });
                                } else {
                                    return None;
                                }
                            }
                            off += w;
                            fields
                                .iter()
                                .map(|(n, t)| (ord.string(n.clone()), t))
                                .collect()
                        }
                        _ => unreachable!(),
                    };
                    let mut placed = Vec::new();
                    for (k, ft) in kids {
                        placed.push((k, ft, off));
                        off += ft.width().ok()?;
                    }
                    let keys: Vec<Value> = placed.iter().map(|(k, _, _)| k.clone()).collect();
                    if sort_stops(&keys, ord) {
                        return None;
                    }
                    let key_refs: Vec<&Value> = keys.iter().collect();
                    let order = ord.members(&key_refs)?;
                    for i in order {
                        let (_, ft, off) = placed[i];
                        walk(ord, ft, off, out)?;
                    }
                }
                Ty::Sparse { .. } | Ty::Seq { .. } | Ty::Map { .. } | Ty::Dyn => return None,
            }
            Some(())
        }
        if t.width().ok()? > 64 {
            return None;
        }
        let mut out = Vec::new();
        walk(&self.order, t, 0, &mut out)?;
        let kw: u32 = out.iter().map(TlcKeySeg::width).sum();
        if kw > 64 {
            return None;
        }
        Some(out)
    }

    /// Each leaf of a member's reversible TLC-order key with the bit offset it lands at
    fn tlc_key_perm(&self, t: &Ty) -> Option<Vec<(TlcKeySeg, u32)>> {
        let segs = self.tlc_key_segments(t)?;
        let total: u32 = segs.iter().map(TlcKeySeg::width).sum();
        let mut out = Vec::new();
        let mut used = 0;
        for seg in segs {
            used += seg.width();
            out.push((seg, total - used));
        }
        Some(out)
    }

    fn tlc_key_bits(perm: &[(TlcKeySeg, u32)], code: u64) -> u64 {
        perm.iter().fold(0, |k, (seg, d)| {
            k | match seg {
                TlcKeySeg::Bits { off, w } => ((code >> off) & mask(*w)) << d,
                TlcKeySeg::Perm { off, w, fwd, .. } => {
                    let idx = ((code >> off) & mask(*w)) as usize;
                    let mapped = fwd.get(idx).copied().unwrap_or(0) as u64;
                    mapped << d
                }
                TlcKeySeg::Set { off, n } => {
                    let b = (code >> off) & mask(*n);
                    (((b.count_ones() as u64) << n) | (!rev_bits(b, *n) & mask(*n))) << d
                }
            }
        })
    }

    fn tlc_code_bits(perm: &[(TlcKeySeg, u32)], key: u64) -> u64 {
        perm.iter().fold(0, |c, (seg, d)| {
            c | match seg {
                TlcKeySeg::Bits { off, w } => ((key >> d) & mask(*w)) << off,
                TlcKeySeg::Perm { off, w, inv, .. } => {
                    let rank = ((key >> d) & mask(*w)) as usize;
                    let mapped = inv.get(rank).copied().unwrap_or(0) as u64;
                    mapped << off
                }
                TlcKeySeg::Set { off, n } => rev_bits(!(key >> d) & mask(*n), *n) << off,
            }
        })
    }

    fn tlc_key_expr(&self, cx: &mut Cx, perm: &[(TlcKeySeg, u32)], code: &Root) -> Root {
        if let Some(c) = lit(code) {
            return Root::u64(Self::tlc_key_bits(perm, c));
        }
        if perm.is_empty() {
            return Root::u64(0);
        }
        let parts: Vec<Root> = perm
            .iter()
            .map(|(seg, d)| match seg {
                TlcKeySeg::Bits { off, w } => Root::from(&code)
                    .binary(BinOp::Shr, Root::from(&off))
                    .binary(BinOp::BitAnd, Root::u64(mask(*w)))
                    .binary(BinOp::Shl, Root::from(&d)),
                TlcKeySeg::Perm { off, w, fwd, .. } => {
                    let idx = self.t(
                        cx,
                        BindTy::U64,
                        Root::from(&code)
                            .binary(BinOp::Shr, Root::from(&off))
                            .binary(BinOp::BitAnd, Root::u64(mask(*w))),
                    );
                    let mapped = self.t(cx, BindTy::U64, pick_perm(&idx, fwd, 0));
                    Root::from(&mapped).binary(BinOp::Shl, Root::from(&d))
                }
                TlcKeySeg::Set { off, n } => {
                    let (m, b) = (
                        mask(*n),
                        Root::from(&code)
                            .binary(BinOp::Shr, Root::from(&off))
                            .binary(BinOp::BitAnd, Root::u64(mask(*n))),
                    );
                    Root::from(&b)
                        .count_ones()
                        .cast(Int::U64)
                        .binary(BinOp::Shl, Root::from(&n))
                        .binary(
                            BinOp::BitOr,
                            Root::from(&b)
                                .reverse_bits()
                                .binary(BinOp::Shr, Root::from(64 - n))
                                .not()
                                .binary(BinOp::BitAnd, Root::u64(m)),
                        )
                        .binary(BinOp::Shl, Root::from(&d))
                }
            })
            .collect();
        self.t(cx, BindTy::U64, Root::combine(&parts, BinOp::BitOr))
    }

    fn tlc_code_expr(&self, cx: &mut Cx, perm: &[(TlcKeySeg, u32)], key: &Root) -> Root {
        if let Some(k) = lit(key) {
            return Root::u64(Self::tlc_code_bits(perm, k));
        }
        if perm.is_empty() {
            return Root::u64(0);
        }
        let parts: Vec<Root> = perm
            .iter()
            .map(|(seg, d)| match seg {
                TlcKeySeg::Bits { off, w } => Root::from(&key)
                    .binary(BinOp::Shr, Root::from(&d))
                    .binary(BinOp::BitAnd, Root::u64(mask(*w)))
                    .binary(BinOp::Shl, Root::from(&off)),
                TlcKeySeg::Perm { off, w, inv, .. } => {
                    let rank = self.t(
                        cx,
                        BindTy::U64,
                        Root::from(&key)
                            .binary(BinOp::Shr, Root::from(&d))
                            .binary(BinOp::BitAnd, Root::u64(mask(*w))),
                    );
                    let mapped = self.t(cx, BindTy::U64, pick_perm(&rank, inv, 0));
                    Root::from(&mapped).binary(BinOp::Shl, Root::from(&off))
                }
                TlcKeySeg::Set { off, n } => Root::from(&key)
                    .binary(BinOp::Shr, Root::from(&d))
                    .not()
                    .binary(BinOp::BitAnd, Root::u64(mask(*n)))
                    .reverse_bits()
                    .binary(BinOp::Shr, Root::from(64 - n))
                    .binary(BinOp::Shl, Root::from(&off)),
            })
            .collect();
        self.t(cx, BindTy::U64, Root::combine(&parts, BinOp::BitOr))
    }

    /// A sparse key need not follow TLC order, but its members must be comparable
    pub(super) fn sp_check_sort(&self, cx: &mut Cx, s: &V) -> R<()> {
        let V::Sparse(t, n, ks) = s else {
            unreachable!()
        };
        if ks.len() > 1 && lit(n).is_none_or(|c| c > 1) && self.tlc_key_segments(t).is_none() {
            // a mixed enum may still have a sortable constant subset
            self.sp_members_tlc(cx, s)?;
        }
        Ok(())
    }

    /// Each slot of a sparse set as (member, whether the slot holds one), in TLC's value order
    /// (`TlcOrder`). Reorders runtime slots through a reversible TLC-order key when packed
    /// order can disagree with TLC's interning order, and refuses shapes whose TLC order is
    /// not known or cannot be keyed
    pub(super) fn sp_members_tlc(&self, cx: &mut Cx, s: &V) -> R<Vec<(V, V)>> {
        let V::Sparse(t, n, ks) = s else {
            return Err(format!("expected a sparse set, got {s:?}").into());
        };
        if ks.len() <= 1 || lit(n).is_some_and(|c| c <= 1) {
            return self.sp_members(cx, s);
        }
        if let Some(c) = lit(n) {
            let c = (c as usize).min(ks.len());
            if ks[..c].iter().all(|k| lit(k).is_some()) {
                let mut ms = self.sp_members(cx, s)?;
                if ms.len() <= 1 {
                    return Ok(ms);
                }
                if let Some(cands) = ms
                    .iter()
                    .map(|(x, _)| match x {
                        V::C(v) => Some(v.clone()),
                        _ => None,
                    })
                    .collect::<Option<Vec<Value>>>()
                {
                    if sort_stops(&cands, &self.order) {
                        return Err(
                            "ranging over a sparse set that holds members TLC cannot compare"
                                .to_string()
                                .into(),
                        );
                    }
                    if !self.in_tlc_order(cands.iter()) {
                        let refs: Vec<&Value> = cands.iter().collect();
                        let order = self.order.members(&refs).ok_or_else(|| {
                            "ranging over a sparse set holding strings or model values in an order that depends on when TLC interned them, which is not known"
                                .to_string()
                        })?;
                        let mut slots: Vec<Option<(V, V)>> = ms.into_iter().map(Some).collect();
                        ms = order.into_iter().filter_map(|i| slots[i].take()).collect();
                    }
                    return Ok(ms);
                }
            }
        }
        if packs_in_tlc_order(t, &self.order) {
            return self.sp_members(cx, s);
        }
        let Some(perm) = self.tlc_key_perm(t) else {
            return Err(
                "ranging over a sparse set whose members' TLC order is not known or cannot be keyed"
                    .to_string().into(),
            );
        };
        let cap = ks.len();
        let mut items = Vec::new();
        for (i, k) in ks.iter().enumerate() {
            let g = self.slot_used(cx, n, i);
            if matches!(g, V::C(Value::Bool(false))) {
                continue;
            }
            let e = Self::code_expr(t, k)?;
            let code = if e == *k || lit(&e).is_some() {
                e
            } else {
                self.t(cx, BindTy::U64, e)
            };
            let tk = self.tlc_key_expr(cx, &perm, &code);
            items.push((tk, g));
        }
        let sorted = self.sp_build(cx, t, items, cap, sp_overflow(&self.round.sites))?;
        let V::Sparse(_, sn, sks) = &sorted else {
            unreachable!()
        };
        let mut out = Vec::new();
        for (i, tk) in sks.iter().enumerate() {
            let g = self.slot_used(cx, sn, i);
            if matches!(g, V::C(Value::Bool(false))) {
                continue;
            }
            let code = self.tlc_code_expr(cx, &perm, tk);
            let x = self.decode(cx, t, &code)?;
            out.push((x, g));
        }
        Ok(out)
    }

    /// Whether slot `i` of a set of `n` members holds one
    pub(super) fn slot_used(&self, cx: &mut Cx, n: &Root, i: usize) -> V {
        match lit(n) {
            Some(c) => V::C(Value::Bool((i as u64) < c)),
            None => V::B(self.t(
                cx,
                BindTy::Bool,
                Root::from(&n).binary(BinOp::Gt, Root::from(&i)),
            )),
        }
    }

    /// Whether type `t` can hold `v`, as a Boolean, raising no check
    pub(super) fn sp_fits(&self, cx: &mut Cx, t: &Ty, v: &V) -> R<V> {
        use V::*;
        // how TLC holds a stored set leaves its members, which decide the fit, as they are
        let v = untagged(v);
        Ok(match (t, v) {
            (_, C(c)) => C(Value::Bool(self.encode_const(t, c).is_ok())),
            (Ty::Enum(u), E(w, _)) if u == w => C(Value::Bool(true)),
            // the members of the value's universe the type holds
            (_, E(w, _)) => {
                let fit: Vec<Value> = w
                    .list
                    .iter()
                    .filter(|x| self.encode_const(t, x).is_ok())
                    .cloned()
                    .collect();
                if fit.len() == w.len() {
                    C(Value::Bool(true))
                } else {
                    self.holds(cx, v, &C(Value::set_entries(fit)))?
                }
            }
            (
                Ty::Int {
                    lo: Some(lo),
                    hi: Some(hi),
                    ..
                },
                I(_),
            ) => {
                let lo_ok = self.arith(cx, ">=", v.clone(), C(Value::Int(*lo)))?;
                let hi_ok = self.arith(cx, "<=", v.clone(), C(Value::Int(*hi)))?;
                self.and(cx, lo_ok, hi_ok)?
            }
            (Ty::Bool, B(_)) => C(Value::Bool(true)),
            (Ty::Enum(u), _) => self.holds(cx, v, &C(Value::set_entries(u.list.clone())))?,
            (Ty::Rec(_) | Ty::Var { .. }, Var(..)) | (Ty::Var { .. }, _) => {
                self.sp_fits_rec(cx, t, v)?
            }
            (Ty::Fun(_), Var(..)) => {
                return Err(
                    format!("a variant record tested against a sparse set of {t:?}").into(),
                );
            }
            // a bitset fits when it holds nothing outside the type's universe
            (Ty::Set(tu), Set(u, ws)) => {
                let mut acc = C(Value::Bool(true));
                for (i, y) in u.list.iter().enumerate() {
                    let (code, m) = &ws[i / 64];
                    if tu.idx.contains_key(y) || m >> (i % 64) & 1 == 0 {
                        continue;
                    }
                    let bit = self.bit(cx, code, (i % 64) as u32);
                    let clear = self.not(cx, bit)?;
                    acc = self.and(cx, acc, clear)?;
                }
                acc
            }
            (Ty::Set(tu), Elems(xs)) => {
                let all = C(Value::set_entries(tu.list.clone()));
                let mut acc = C(Value::Bool(true));
                for x in xs {
                    let inside = self.holds(cx, x, &all)?;
                    acc = self.and(cx, acc, inside)?;
                }
                acc
            }
            (Ty::Rec(_) | Ty::Fun(_), _) => {
                let kv: Vec<(Value, &Ty)> = match t {
                    Ty::Rec(fs) => fs
                        .iter()
                        .map(|(n, t)| (self.order.string(n.clone()), t))
                        .collect(),
                    Ty::Fun(kv) => kv.iter().map(|(k, t)| (k.clone(), t)).collect(),
                    _ => unreachable!(),
                };
                let Some(g) = graph(&self.order, v) else {
                    return Ok(C(Value::Bool(false)));
                };
                if g.len() != kv.len() || g.iter().zip(&kv).any(|((a, _), (b, _))| a != b) {
                    return Ok(C(Value::Bool(false)));
                }
                let mut acc = C(Value::Bool(true));
                for ((_, x), (_, ft)) in g.iter().zip(&kv) {
                    let ok = self.sp_fits(cx, ft, x)?;
                    acc = self.and(cx, acc, ok)?;
                }
                acc
            }
            // a set held lazily may be any set, so whether it fits is not "no"
            (_, X(_)) => {
                return Err(format!(
                    "a lazily held set {v:?} tested against a sparse set of {t:?}"
                )
                .into());
            }
            _ => C(Value::Bool(false)),
        })
    }

    /// Whether the record `v`, whose field set may vary, fits the record type `t` (`Ty::Rec`
    /// or `Ty::Var`): it has one of the type's field sets and each of its fields fits
    fn sp_fits_rec(&self, cx: &mut Cx, t: &Ty, v: &V) -> R<V> {
        use V::C;
        let (shapes, fields): (Vec<Value>, &[(String, Ty)]) = match t {
            Ty::Rec(fs) => (
                vec![
                    self.order.tracker.stage_set(
                        fs.iter()
                            .map(|(n, _)| self.order.string(n.clone()))
                            .collect(),
                    ),
                ],
                fs,
            ),
            Ty::Var { shapes, fields } => (shapes.list.clone(), fields),
            _ => unreachable!(),
        };
        let Some((shape, vf)) = rec_parts(&self.order, v) else {
            return Ok(C(Value::Bool(false)));
        };
        let have = match &shape {
            V::E(u, _) => u.list.clone(),
            V::C(c) => vec![c.clone()],
            _ => unreachable!(),
        };
        let mut acc = C(Value::Bool(false));
        for sh in have {
            if !shapes.contains(&sh) {
                continue;
            }
            let mut ok = self.eq(cx, &shape, &C(sh.clone()))?;
            // a model value the record may be instead has no fields to fit
            let names = if crate::ty::is_atom_shape(&sh) {
                vec![]
            } else {
                sh.elems()?
            };
            for n in names {
                let Value::Str(n) = n else {
                    return Err(format!("a field set holding {n:?}").into());
                };
                let (Some((_, ft)), Some((_, x))) = (
                    fields.iter().find(|(m, _)| *m == n),
                    vf.iter().find(|(m, _)| *m == n),
                ) else {
                    return Err(format!("field {n} of no shape").into());
                };
                let fits = match &ok {
                    V::B(g) => Self::under(cx, g, true, |cx| self.sp_fits(cx, ft, x))?,
                    _ => self.sp_fits(cx, ft, x)?,
                };
                ok = self.and(cx, ok, fits)?;
            }
            acc = self.or(cx, acc, ok)?;
        }
        Ok(acc)
    }

    /// The order key of `v` as a member of type `t`; a value the type cannot hold stops the
    /// run as an overflow, where the guards `cx` holds say it is reached
    pub(super) fn sp_key(&self, cx: &mut Cx, t: &Ty, v: &V) -> R<Root> {
        if let V::C(c) = v {
            return match self.key_const(t, c) {
                Some(k) => Ok(Root::u64(k)),
                None => {
                    let k = self.round.sites.overflow(
                        Why::EncodingLimit,
                        "set",
                        "members its keys encode",
                    );
                    self.check(cx, false.into(), k);
                    Ok(Root::u64(0))
                }
            };
        }
        let code = self.encode(cx, t, v)?;
        let code = if lit(&code).is_some() {
            code
        } else {
            self.t(cx, BindTy::U64, code)
        };
        let k = Self::key_expr(t, &code)?;
        Ok(if k == code {
            k
        } else {
            self.t(cx, BindTy::U64, k)
        })
    }

    /// Whether the sparse set `s` holds the member whose key in its type is `key`
    pub(super) fn sp_has(&self, cx: &mut Cx, s: &V, key: &Root) -> R<V> {
        let V::Sparse(_, n, ks) = s else {
            unreachable!()
        };
        let mut hits = Vec::new();
        for (i, k) in ks.iter().enumerate() {
            let used = self.slot_used(cx, n, i);
            if matches!(used, V::C(Value::Bool(false))) {
                continue;
            }
            let same = match (lit(k), lit(key)) {
                (Some(a), Some(b)) => V::C(Value::Bool(a == b)),
                _ => V::B(self.t(
                    cx,
                    BindTy::Bool,
                    Root::from(&k).binary(BinOp::Eq, Root::from(&key)),
                )),
            };
            hits.push(self.and(cx, used, same)?);
        }
        self.any(cx, hits)
    }

    /// `x \in s` for a sparse set `s`
    pub(super) fn sp_mem(&self, cx: &mut Cx, x: &V, s: &V) -> R<V> {
        let V::Sparse(t, n, _) = s else {
            unreachable!()
        };
        let x = &self.sp_member(cx, x.clone())?;
        // TLC compares `x` with the members and stops on a Boolean, integer or string
        // compared with a value of another of those kinds, so `TRUE \in s` for a nonempty
        // set of integers is its error rather than FALSE, as is a record whose field clashes
        // so with a member's that TLC reaches
        if clashes(&self.order, t, x) {
            if lit(n) != Some(0) {
                let mut err = V::C(Value::Bool(false));
                for (m, g) in self.sp_members(cx, s)? {
                    let c = self.tlc_clash(cx, t, x, &m)?;
                    let hit = self.and(cx, g, c)?;
                    err = self.or(cx, err, hit)?;
                }
                let ok = self.not(cx, err)?;
                self.check(cx, bv(&ok)?, Kind::Error(crate::stage::Raise::Core));
            }
            // a variant record that may hold a record without the clash may be a member
            if surely_clashes(&self.order, t, x) {
                return Ok(V::C(Value::Bool(false)));
            }
        }
        let ok = self.sp_fits(cx, t, x)?;
        let key = match &ok {
            V::C(Value::Bool(false)) => return Ok(ok),
            V::C(_) => self.sp_key(cx, t, x)?,
            V::B(g) => Self::under(cx, g, true, |cx| self.sp_key(cx, t, x))?,
            _ => unreachable!(),
        };
        let has = self.sp_has(cx, s, &key)?;
        self.and(cx, ok, has)
    }

    /// The members of set `v` as (key in type `t`, whether it is a member); a member `t`
    /// cannot hold stops the run as an overflow where it is one
    pub(super) fn sp_items(&self, cx: &mut Cx, v: &V, t: &Rc<Ty>) -> R<Vec<(Root, V)>> {
        let mut out = Vec::new();
        match v {
            V::Sparse(t2, n, ks) if t2 == t => {
                for (i, k) in ks.iter().enumerate() {
                    let g = self.slot_used(cx, n, i);
                    if !matches!(g, V::C(Value::Bool(false))) {
                        out.push((k.clone(), g));
                    }
                }
            }
            V::Sparse(..) => {
                for (x, g) in self.sp_members(cx, v)? {
                    let k = match &g {
                        V::B(c) => Self::under(cx, c, true, |cx| self.sp_key(cx, t, &x))?,
                        _ => self.sp_key(cx, t, &x)?,
                    };
                    out.push((k, g));
                }
            }
            V::C(c) => {
                let xs = c.elems()?;
                if xs.len() > MAX_ITEMS {
                    return Err(format!(
                        "a constant set of {} members meets a sparse set, past the {MAX_ITEMS} the generator unrolls",
                        xs.len()
                    ).into());
                }
                for x in xs {
                    out.push((self.sp_key(cx, t, &V::C(x))?, V::C(Value::Bool(true))));
                }
            }
            V::Elems(xs) => {
                for x in xs {
                    out.push((self.sp_key(cx, t, x)?, V::C(Value::Bool(true))));
                }
            }
            // each member keyed only where its guard holds, so a value it takes elsewhere
            // raises no overflow
            V::X(sx) if let SetX::Guarded(ms) = &**sx => {
                for (x, g) in ms {
                    let k = match g {
                        V::C(Value::Bool(false)) => continue,
                        V::B(c) => Self::under(cx, c, true, |cx| self.sp_key(cx, t, x))?,
                        _ => self.sp_key(cx, t, x)?,
                    };
                    out.push((k, g.clone()));
                }
            }
            V::Set(..) | V::X(_) | V::E(..) => {
                let dom = self.domain_of(cx, v)?;
                if dom.len() > MAX_ITEMS * 64 {
                    return Err(
                        format!("a set of up to {} members meets a sparse set", dom.len()).into(),
                    );
                }
                for (x, g) in dom {
                    let k = match &g {
                        V::B(c) => {
                            Self::under(cx, c, true, |cx| self.sp_key(cx, t, &V::C(x.clone())))?
                        }
                        _ => self.sp_key(cx, t, &V::C(x))?,
                    };
                    out.push((k, g));
                }
            }
            _ => return Err(format!("expected a set, got {v:?}").into()),
        }
        Ok(out)
    }

    /// The sparse set of type `t` holding the keys whose guards hold, with room for `cap`
    /// members; more stops the run as `kind` says
    pub(super) fn sp_build(
        &self,
        cx: &mut Cx,
        t: &Rc<Ty>,
        items: Vec<(Root, V)>,
        cap: usize,
        kind: Kind,
    ) -> R<V> {
        let items: Vec<(Root, V)> = items
            .into_iter()
            .filter(|(_, g)| !matches!(g, V::C(Value::Bool(false))))
            .collect();
        let all_lit: Option<Vec<u64>> = items
            .iter()
            .map(|(k, g)| {
                matches!(g, V::C(Value::Bool(true)))
                    .then(|| lit(k))
                    .flatten()
            })
            .collect();
        if let Some(mut keys) = all_lit {
            keys.sort();
            keys.dedup();
            if keys.len() > cap {
                self.check(cx, false.into(), kind);
                keys.truncate(cap);
            }
            let n = keys.len();
            let mut ks: Vec<Root> = keys.into_iter().map(Root::u64).collect();
            ks.resize(cap, Root::u64(0));
            return Ok(V::Sparse(t.clone(), Root::u64(n), ks));
        }
        let l = items.len();
        let keys: Vec<&Root> = items.iter().map(|(k, _)| k).collect();
        let mut guards = Vec::new();
        for (_, g) in &items {
            guards.push(bv(g)?);
        }
        self.sparse.borrow_mut().build.insert((cap, l));
        let op = expr::RuntimeOp::SparseBuild {
            cap,
            keys: keys.into_iter().map(StageExpr::from).collect(),
            guards: guards.into_iter().map(StageExpr::from).collect(),
        };
        let r = self.bind_expr(
            cx,
            BindTy::Tuple([BindTy::Words(cap), BindTy::U64, BindTy::Bool].into()),
            StageExpr::runtime(op),
        );
        if l > cap {
            self.check(cx, Root::from(&r).field(2).not(), kind);
        }
        let n = self.t(cx, BindTy::U64, Root::from(&r).field(1));
        let ks = (0..cap)
            .map(|i| {
                self.t(
                    cx,
                    BindTy::U64,
                    Root::from(&r).field(0).index(Root::from(&i)),
                )
            })
            .collect();
        Ok(V::Sparse(t.clone(), n, ks))
    }

    /// The members of sparse set `s` whose `keep` entry holds, `keep` having one entry per
    /// leading slot that already says the slot is used
    pub(super) fn sp_keep(&self, cx: &mut Cx, s: &V, mut keep: Vec<V>) -> R<V> {
        let V::Sparse(t, _, ks) = s else {
            unreachable!()
        };
        let cap = ks.len();
        // slots known unused trail the used ones and have no member, so they keep nothing
        if keep.len() > cap {
            return Err(format!("{} keep entries for {cap} slots", keep.len()).into());
        }
        keep.resize(cap, V::C(Value::Bool(false)));
        if keep.iter().all(|k| matches!(k, V::C(Value::Bool(false)))) {
            return Ok(V::Sparse(t.clone(), Root::u64(0), vec![Root::u64(0); cap]));
        }
        let mut gs = Vec::new();
        for k in &keep {
            gs.push(bv(k)?);
        }
        self.sparse.borrow_mut().keep.insert(cap);
        let op = expr::RuntimeOp::SparseKeep {
            keys: ks.iter().map(StageExpr::from).collect(),
            guards: gs.into_iter().map(StageExpr::from).collect(),
        };
        let r = self.bind_expr(
            cx,
            BindTy::Tuple([BindTy::Words(cap), BindTy::U64].into()),
            StageExpr::runtime(op),
        );
        let n = self.t(cx, BindTy::U64, Root::from(&r).field(1));
        let out = (0..cap)
            .map(|i| {
                self.t(
                    cx,
                    BindTy::U64,
                    Root::from(&r).field(0).index(Root::from(&i)),
                )
            })
            .collect();
        Ok(V::Sparse(t.clone(), n, out))
    }

    /// One slot's keep entry: the slot is used and `p` holds of its member
    pub(super) fn sp_slot_keep(
        &self,
        cx: &mut Cx,
        s: &V,
        mut p: impl FnMut(&Self, &mut Cx, &V) -> R<V>,
    ) -> R<Vec<V>> {
        let V::Sparse(_, n, ks) = s else {
            unreachable!()
        };
        let members = self.sp_members(cx, s)?;
        let mut keep = vec![V::C(Value::Bool(false)); ks.len()];
        let mut it = members.into_iter();
        for (i, slot) in keep.iter_mut().enumerate() {
            let used = self.slot_used(cx, n, i);
            if matches!(used, V::C(Value::Bool(false))) {
                continue;
            }
            let (x, g) = it.next().expect("a used slot has a member");
            let ok = match &g {
                V::B(c) => Self::under(cx, c, true, |cx| p(self, cx, &x))?,
                _ => p(self, cx, &x)?,
            };
            *slot = self.and(cx, g, ok)?;
        }
        Ok(keep)
    }

    /// The packed type of a member of a sparse set: `ty_of`, and also constant sets, records
    /// and tuples, which only a sparse set's members are typed from
    pub(super) fn sp_ty_of(&self, x: &V) -> Option<Ty> {
        match x {
            V::C(c @ (Value::Set(_) | Value::Rec(_, _) | Value::Seq(_, _))) => {
                Ty::elem_of(&self.order, std::slice::from_ref(c)).ok()
            }
            V::Rec(fs) => Some(Ty::Rec(
                fs.iter()
                    .map(|(n, x)| Some((n.clone(), self.sp_ty_of(x)?)))
                    .collect::<Option<_>>()?,
            )),
            V::Tup(xs) => Some(Ty::Fun(
                xs.iter()
                    .enumerate()
                    .map(|(i, x)| Some((Value::Int(i as i64 + 1), self.sp_ty_of(x)?)))
                    .collect::<Option<_>>()?,
            )),
            _ => self.ty_of(x),
        }
    }

    /// The packed type of a set's members, for one sparse operand: its own, or one listing
    /// the members of a constant, literal or bitset
    pub(super) fn sp_elem_ty(&self, v: &V) -> R<Option<Ty>> {
        Ok(match v {
            V::Sparse(t, ..) => Some((**t).clone()),
            V::C(c) => {
                let xs = c.elems()?;
                if xs.is_empty() {
                    None
                } else {
                    Some(Ty::elem_of(&self.order, &xs)?)
                }
            }
            V::Set(u, _) if !u.is_empty() => Some(Ty::elem_of(&self.order, &u.list)?),
            V::Set(..) => None,
            V::Elems(_) | V::X(_) => {
                let xs: Vec<&V> = match v {
                    V::Elems(xs) => xs.iter().collect(),
                    V::X(sx) if let SetX::Guarded(ms) = &**sx => ms
                        .iter()
                        .filter(|(_, g)| !matches!(g, V::C(Value::Bool(false))))
                        .map(|(x, _)| x)
                        .collect(),
                    _ => return Err(format!("{v:?} has no member type for a sparse set").into()),
                };
                let mut acc: Option<Ty> = None;
                for x in xs {
                    let t = self
                        .sp_ty_of(x)
                        .ok_or_else(|| format!("a member {x:?} with no packed type"))?;
                    acc = Some(match acc {
                        None => t,
                        Some(a) => self
                            .ty_join(&a, &t)
                            .ok_or_else(|| format!("members of types {a:?} and {t:?}"))?,
                    });
                }
                acc
            }
            _ => return Err(format!("{v:?} has no member type for a sparse set").into()),
        })
    }

    /// The member type of an operation's sparse result, holding both operands' members
    pub(super) fn sp_join(&self, vs: &[&V]) -> R<Rc<Ty>> {
        let mut acc: Option<Ty> = None;
        for v in vs {
            let Some(t) = self.sp_elem_ty(v)? else {
                continue;
            };
            acc = Some(match acc {
                None => t,
                Some(a) => self
                    .ty_join(&a, &t)
                    .ok_or_else(|| format!("sparse set members of types {a:?} and {t:?}"))?,
            });
        }
        let t = acc.ok_or("a sparse set operation with no member type")?;
        t.key_segments()?;
        Ok(Rc::new(t))
    }

    /// `v` as a sparse set of type `t` with room for `cap` members, more stopping the run
    /// as `kind` says
    pub(super) fn to_sparse(&self, cx: &mut Cx, v: &V, t: &Rc<Ty>, cap: usize, kind: Kind) -> R<V> {
        if let V::Sparse(t2, n, ks) = v
            && t2 == t
        {
            if ks.len() <= cap {
                let mut ks = ks.clone();
                ks.resize(cap, Root::u64(0));
                return Ok(V::Sparse(t.clone(), n.clone(), ks));
            }
            // the slots past `cap` are zero once the count fits
            if lit(n).is_none_or(|c| c as usize > cap) {
                self.check(cx, Root::from(&n).binary(BinOp::Le, Root::from(&cap)), kind);
            }
            return Ok(V::Sparse(t.clone(), n.clone(), ks[..cap].to_vec()));
        }
        // a union of another member type, such as `msgs \cup {[to |-> t]}` whose record
        // takes values the variable's type does not list: its operands are rekeyed into `t`
        // and built again, so the variable's own slots keep their keys, and the union's
        // rekeying and build go unused. A member `t` cannot hold still stops the run as it
        // would, as do more than `cap` members
        if let V::Sparse(t2, n, _) = v
            && t2 != t
            && self.sp_parts.borrow().contains_key(n)
        {
            let items = self.sp_part_items(cx, v, t)?;
            return self.sp_build(cx, t, items, cap, kind);
        }
        // a set of another member type with more slots than `cap`, such as a union built
        // wider than the variable it is stored into: its members are its first `count`
        // slots, so once the count fits only the first `cap` are rekeyed. A member `t`
        // cannot hold still stops the run as it would, as do more than `cap` members
        if let V::Sparse(t2, n, ks) = v
            && ks.len() > cap
        {
            if lit(n).is_none_or(|c| c as usize > cap) {
                self.check(cx, Root::from(&n).binary(BinOp::Le, Root::from(&cap)), kind);
            }
            let head = V::Sparse(t2.clone(), n.clone(), ks[..cap].to_vec());
            let items = self.sp_items(cx, &head, t)?;
            return self.sp_build(cx, t, items, cap, kind);
        }
        let items = self.sp_items(cx, v, t)?;
        self.sp_build(cx, t, items, cap, kind)
    }

    /// `sp_items` of `v` in type `t`, through the operands of a union of another member type,
    /// and of any such union among them
    fn sp_part_items(&self, cx: &mut Cx, v: &V, t: &Rc<Ty>) -> R<Vec<(Root, V)>> {
        let parts = match v {
            V::Sparse(t2, n, _) if t2 != t => self.sp_parts.borrow().get(n).cloned(),
            _ => None,
        };
        let Some(parts) = parts else {
            return self.sp_items(cx, v, t);
        };
        let mut items = Vec::new();
        for p in &parts {
            items.extend(self.sp_part_items(cx, p, t)?);
        }
        Ok(items)
    }

    /// How many members `v` may hold, as a sparse operand
    pub(super) fn sp_room(&self, v: &V) -> R<usize> {
        Ok(match v {
            V::Sparse(_, _, ks) => ks.len(),
            V::C(c) => c.elems()?.len(),
            V::Elems(xs) => xs.len(),
            V::X(sx) if let SetX::Guarded(ms) = &**sx => ms.len(),
            V::Set(u, _) => u.len(),
            _ => MAX_ITEMS,
        })
    }

    /// A member `x` a sparse set packs: a lazy set form, such as `S \ T` of a product, is
    /// listed, as TLC lists it when it normalizes the set holding it
    fn sp_member(&self, cx: &mut Cx, x: V) -> R<V> {
        match x {
            V::X(_) => self.materialize(cx, &x),
            x => Ok(x),
        }
    }

    /// `v` as an operand whose members a sparse set packs: a literal's members each as
    /// `sp_member` gives them
    fn sp_operand(&self, cx: &mut Cx, v: V) -> R<V> {
        let V::Elems(xs) = v else {
            return Ok(v);
        };
        let xs = xs
            .into_iter()
            .map(|x| self.sp_member(cx, x))
            .collect::<R<_>>()?;
        Ok(V::Elems(xs))
    }

    /// `a op b` for \cup, \cap and \ where an operand is a sparse set
    pub(super) fn sp_set_op(&self, cx: &mut Cx, op: &str, a: V, b: V, eager_cup: bool) -> R<V> {
        match op {
            "\\cup" => {
                let (a, b) = (self.sp_operand(cx, a)?, self.sp_operand(cx, b)?);
                // a bitset over the assigned state variable's universe too wide to list beside
                // the sparse set's slots in one sparse set takes the sparse set's members
                // instead, each tested against that universe as `to_mask` tests them, so the
                // union is a bitset over it and a member outside it stops the run as an
                // overflow, as storing into the variable would anyway. Transient unions (such
                // as in an invariant) are not forced into an unrelated variable's universe so
                // a member outside that universe cannot cause a false overflow
                let wide = |s: &V, other: &V| -> R<Option<Rc<Univ>>> {
                    Ok(match s {
                        V::Set(u, _)
                            if u.len().saturating_add(self.sp_room(other)?) > MAX_ITEMS
                                && self.assigning_univ(u) =>
                        {
                            Some(u.clone())
                        }
                        _ => None,
                    })
                };
                if let Some(u) = wide(&a, &b)? {
                    return self.set_op_in(cx, op, a, b, u, eager_cup);
                }
                if let Some(u) = wide(&b, &a)? {
                    return self.set_op_in(cx, op, b, a, u, eager_cup);
                }
                let t = self.sp_join(&[&a, &b])?;
                let mut items = self.sp_items(cx, &a, &t)?;
                items.extend(self.sp_items(cx, &b, &t)?);
                if items.is_empty() {
                    return Ok(V::C(Value::set_entries(vec![])));
                }
                let cap = items.len().min(MAX_ITEMS);
                let u = self.sp_build(cx, &t, items, cap, sp_overflow(&self.round.sites))?;
                if let V::Sparse(_, n, _) = &u
                    && lit(n).is_none()
                {
                    self.sp_parts.borrow_mut().insert(n.clone(), vec![a, b]);
                }
                Ok(u)
            }
            "\\cap" if !matches!(a, V::Sparse(..)) => self.sp_set_op(cx, op, b, a, eager_cup),
            _ if matches!(a, V::Sparse(..)) => {
                let keep_in = op == "\\cap";
                let keep = self.sp_slot_keep(cx, &a, |g, cx, x| {
                    let inside = g.mem(cx, x, &b)?;
                    if keep_in {
                        Ok(inside)
                    } else {
                        g.not(cx, inside)
                    }
                })?;
                self.sp_keep(cx, &a, keep)
            }
            // guarded members less a sparse set: each member under its guard and the test
            // that the sparse set lacks it, which TLC makes only of the members a holds
            _ if let V::X(sx) = &a
                && let SetX::Guarded(ms) = &**sx =>
            {
                let mut out = Vec::new();
                for (x, g) in ms {
                    let inside = match g {
                        V::C(Value::Bool(false)) => continue,
                        V::B(c) => Self::under(cx, c, true, |cx| self.sp_mem(cx, x, &b))?,
                        _ => self.sp_mem(cx, x, &b)?,
                    };
                    let lack = self.not(cx, inside)?;
                    let keep = self.and(cx, g.clone(), lack)?;
                    if !matches!(keep, V::C(Value::Bool(false))) {
                        out.push((x.clone(), keep));
                    }
                }
                Ok(V::X(Box::new(SetX::Guarded(out))))
            }
            // a set that is not sparse less a sparse one: a's own kind of set, less each
            // member the sparse one holds. TLC tests only a's members against b, so a value
            // a may hold but does not raises none of the errors the test may
            _ => {
                let mut picked = Vec::new();
                for (x, g) in self.domain_of(cx, &a)? {
                    let x_in = V::C(x.clone());
                    let inside = match &g {
                        V::C(Value::Bool(false)) => {
                            picked.push((x, g));
                            continue;
                        }
                        V::B(c) => Self::under(cx, c, true, |cx| self.sp_mem(cx, &x_in, &b))?,
                        _ => self.sp_mem(cx, &x_in, &b)?,
                    };
                    let out = self.not(cx, inside)?;
                    picked.push((x, self.and(cx, g, out)?));
                }
                self.set_from_bits(cx, &a, picked)
            }
        }
    }

    /// `x \subseteq y` where either is a sparse set
    pub(super) fn sp_subseteq(&self, cx: &mut Cx, x: &V, y: &V) -> R<V> {
        if let V::Sparse(t, _, ks) = x {
            if let V::Sparse(t2, n2, ks2) = y
                && t == t2
            {
                let y = V::Sparse(t2.clone(), n2.clone(), ks2.clone());
                let V::Sparse(_, n, _) = x else {
                    unreachable!()
                };
                let mut acc = V::C(Value::Bool(true));
                for (i, k) in ks.iter().enumerate() {
                    let used = self.slot_used(cx, n, i);
                    if matches!(used, V::C(Value::Bool(false))) {
                        continue;
                    }
                    let has = self.sp_has(cx, &y, k)?;
                    let unused = self.not(cx, used)?;
                    let ok = self.or(cx, unused, has)?;
                    acc = self.and(cx, acc, ok)?;
                }
                return Ok(acc);
            }
            let members = self.sp_members(cx, x)?;
            return self.subseteq_walk(cx, members, |g, cx, e| g.mem(cx, e, y));
        }
        // y is sparse: more members than it has room for never fit, unless one TLC tests on
        // the way may stop it with an error
        let V::Sparse(t, _, ks) = y else {
            unreachable!()
        };
        if let V::C(c) = x {
            let xs = c.elems()?;
            if xs.len() > ks.len() && !xs.iter().any(|e| clashes(&self.order, t, &V::C(e.clone())))
            {
                return Ok(V::C(Value::Bool(false)));
            }
        }
        let members: Vec<(V, V)> = match x {
            V::Elems(xs) => xs
                .iter()
                .map(|e| (e.clone(), V::C(Value::Bool(true))))
                .collect(),
            _ => self
                .domain_of(cx, x)?
                .into_iter()
                .map(|(e, g)| (V::C(e), g))
                .collect(),
        };
        self.subseteq_walk(cx, members, |g, cx, e| g.sp_mem(cx, e, y))
    }

    /// `x \subseteq y` from x's `members` (each with whether x holds it), in TLC's order, as
    /// TLC tests it: each member x holds against y with `inside`, stopping at the first y
    /// lacks, so a value x does not hold, or one after that, raises none of the errors
    /// testing it may
    fn subseteq_walk(
        &self,
        cx: &mut Cx,
        members: Vec<(V, V)>,
        inside: impl Fn(&Self, &mut Cx, &V) -> R<V>,
    ) -> R<V> {
        let mut acc = V::C(Value::Bool(true));
        for (e, g) in members {
            if matches!(g, V::C(Value::Bool(false))) {
                continue;
            }
            let guards: Vec<Root> = [&acc, &g]
                .into_iter()
                .filter_map(|x| match x {
                    V::B(c) => Some(c.clone()),
                    _ => None,
                })
                .collect();
            let guards: Vec<&Root> = guards.iter().collect();
            let has = Self::under_all(cx, &guards, |cx| inside(self, cx, &e))?;
            let ng = self.not(cx, g)?;
            let ok = self.or(cx, ng, has)?;
            acc = self.and(cx, acc, ok)?;
            if matches!(acc, V::C(Value::Bool(false))) {
                break;
            }
        }
        Ok(acc)
    }

    /// `a = b` where either is a sparse set
    pub(super) fn sp_eq(&self, cx: &mut Cx, a: &V, b: &V) -> R<V> {
        match (a, b) {
            (V::Sparse(t, n, ks), V::Sparse(t2, m, ls)) if t == t2 => {
                let mut parts = vec![Root::from(&n).binary(BinOp::Eq, Root::from(&m))];
                for i in 0..ks.len().max(ls.len()) {
                    let k = ks.get(i).cloned().unwrap_or_else(|| Root::u64(0));
                    let l = ls.get(i).cloned().unwrap_or_else(|| Root::u64(0));
                    if k != l {
                        parts.push(Root::from(&k).binary(BinOp::Eq, Root::from(&l)));
                    }
                }
                Ok(V::B(self.t(
                    cx,
                    BindTy::Bool,
                    Root::combine(&parts, BinOp::BitAnd),
                )))
            }
            // members of kinds no type holds both of are never equal, so neither are the
            // sets unless both are empty; TLC compares sets of one size member by member in
            // order, so the first pair stops it with an error where their kinds clash
            (V::Sparse(ta, n, _), V::Sparse(tb, m, _)) if self.ty_join(ta, tb).is_none() => {
                let (ma, mb) = (self.sp_members(cx, a)?, self.sp_members(cx, b)?);
                if let (Some((x, _)), Some((y, _))) = (ma.first(), mb.first())
                    && clashes(&self.order, tb, x)
                {
                    let sized =
                        V::B(self.t(
                            cx,
                            BindTy::Bool,
                            Root::from(&n).binary(BinOp::Eq, Root::from(&m)).binary(
                                BinOp::And,
                                Root::from(&n).binary(BinOp::Gt, Root::from(0)),
                            ),
                        ));
                    let c = Self::under(cx, &bv(&sized)?, true, |cx| self.tlc_clash(cx, tb, x, y))?;
                    let err = self.and(cx, sized, c)?;
                    let ok = self.not(cx, err)?;
                    self.check(cx, bv(&ok)?, Kind::Error(crate::stage::Raise::Core));
                }
                self.both_empty(cx, a, b)
            }
            (V::Sparse(ta, n, _), V::Sparse(tb, m, _)) => {
                let t = self.sp_join(&[a, b])?;
                let x =
                    self.to_sparse(cx, a, &t, self.sp_room(a)?, sp_overflow(&self.round.sites))?;
                let y =
                    self.to_sparse(cx, b, &t, self.sp_room(b)?, sp_overflow(&self.round.sites))?;
                // a type that holds both sides' members may hold members TLC refuses to
                // compare, as records whose field is a set of integers on one side and of
                // Booleans on the other: TLC compares sets of one size pair by pair in
                // order, so the first unequal pair stops it, with an error where they clash
                if ta != tb {
                    let (ma, mb) = (self.sp_members(cx, a)?, self.sp_members(cx, b)?);
                    if ma.first().is_some_and(|(x, _)| clashes(&self.order, tb, x)) {
                        let (V::Sparse(_, _, kx), V::Sparse(_, _, ky)) = (&x, &y) else {
                            unreachable!()
                        };
                        let mut reach = V::B(self.t(
                            cx,
                            BindTy::Bool,
                            Root::from(&n).binary(BinOp::Eq, Root::from(&m)).binary(
                                BinOp::And,
                                Root::from(&n).binary(BinOp::Gt, Root::from(0)),
                            ),
                        ));
                        let mut err = V::C(Value::Bool(false));
                        for (i, ((ea, ga), (eb, _))) in ma.iter().zip(&mb).enumerate() {
                            let here = self.and(cx, reach.clone(), ga.clone())?;
                            let c = match &here {
                                V::C(Value::Bool(false)) => break,
                                V::B(g) => {
                                    Self::under(cx, g, true, |cx| self.tlc_clash(cx, tb, ea, eb))?
                                }
                                _ => self.tlc_clash(cx, tb, ea, eb)?,
                            };
                            let hit = self.and(cx, here, c)?;
                            err = self.or(cx, err, hit)?;
                            let same = V::B(self.t(
                                cx,
                                BindTy::Bool,
                                Root::from(&kx[i]).binary(BinOp::Eq, Root::from(&ky[i])),
                            ));
                            reach = self.and(cx, reach, same)?;
                        }
                        let ok = self.not(cx, err)?;
                        self.check(cx, bv(&ok)?, Kind::Error(crate::stage::Raise::Core));
                    }
                }
                self.sp_eq(cx, &x, &y)
            }
            (V::Sparse(t, n, ks), V::C(c)) | (V::C(c), V::Sparse(t, n, ks)) => {
                let xs = c.elems()?;
                if xs.len() > ks.len() {
                    return Ok(V::C(Value::Bool(false)));
                }
                let s = if matches!(a, V::Sparse(..)) { a } else { b };
                if xs.iter().any(|x| clashes(&self.order, t, &V::C(x.clone()))) {
                    return self.sp_eq_clash(cx, s, n, &xs);
                }
                let Some(keys) = xs
                    .iter()
                    .map(|x| self.key_const(t, x))
                    .collect::<Option<Vec<u64>>>()
                else {
                    return Ok(V::C(Value::Bool(false)));
                };
                let lits = self.sp_build(
                    cx,
                    t,
                    keys.into_iter()
                        .map(|k| (Root::u64(k), V::C(Value::Bool(true))))
                        .collect(),
                    ks.len(),
                    sp_overflow(&self.round.sites),
                )?;
                self.sp_eq(cx, s, &lits)
            }
            // TLC compares sets of different sizes as unequal without comparing a member, so
            // the members are tested only where the sizes match
            _ => {
                let (m, n) = (self.card(cx, a)?, self.card(cx, b)?);
                let sized = self.eq(cx, &m, &n)?;
                // sets of values of clashing classes are never equal, and TLC's first pair of
                // members stops it where the sizes match and the sets hold anything
                let (sp, other) = if matches!(a, V::Sparse(..)) {
                    (a, b)
                } else {
                    (b, a)
                };
                let V::Sparse(t, ..) = sp else { unreachable!() };
                if let (Some(k), Some(j)) = (set_kind(other), top_of_type(t))
                    && stops(k, j)
                {
                    let held = self.arith(cx, ">", m, V::C(Value::Int(0)))?;
                    let err = self.and(cx, sized, held)?;
                    let ok = self.not(cx, err)?;
                    self.check(cx, bv(&ok)?, Kind::Error(crate::stage::Raise::Core));
                    return self.both_empty(cx, a, b);
                }
                let both = |cx: &mut Cx| -> R<V> {
                    let one = self.sp_subseteq(cx, a, b)?;
                    let two = self.sp_subseteq(cx, b, a)?;
                    self.and(cx, one, two)
                };
                let same = match &sized {
                    V::C(Value::Bool(false)) => return Ok(sized),
                    V::B(c) => Self::under(cx, c, true, both)?,
                    _ => both(cx)?,
                };
                self.and(cx, sized, same)
            }
        }
    }

    /// Whether the sets `a` and `b` are both empty, the one way sets whose members are of
    /// classes TLC refuses to compare are equal
    fn both_empty(&self, cx: &mut Cx, a: &V, b: &V) -> R<V> {
        let zero = V::C(Value::Int(0));
        let (m, n) = (self.card(cx, a)?, self.card(cx, b)?);
        let none = self.eq(cx, &m, &zero)?;
        let none2 = self.eq(cx, &n, &zero)?;
        self.and(cx, none, none2)
    }

    /// `s = c` for a sparse set `s` of `n` members and the members `xs` of a constant set,
    /// one of which clashes with `s`'s type: FALSE, but TLC compares sets of one size member
    /// by member in order, stopping at the first unequal pair, and stops with an error when
    /// that pair is one it refuses to compare
    fn sp_eq_clash(&self, cx: &mut Cx, s: &V, n: &Root, xs: &[Value]) -> R<V> {
        let V::Sparse(t, ..) = s else { unreachable!() };
        let members = self.sp_members(cx, s)?;
        if members.len() < xs.len() {
            return Ok(V::C(Value::Bool(false)));
        }
        let mut reached = match lit(n) {
            Some(c) => V::C(Value::Bool(c == xs.len() as u64)),
            None => V::B(self.t(
                cx,
                BindTy::Bool,
                Root::from(&n).binary(BinOp::Eq, Root::from(&xs.len())),
            )),
        };
        let mut err = V::C(Value::Bool(false));
        for (x, (m, _)) in xs.iter().zip(&members) {
            let x = V::C(x.clone());
            if clashes(&self.order, t, &x) {
                let c = self.tlc_clash(cx, t, &x, m)?;
                let hit = self.and(cx, reached.clone(), c)?;
                err = self.or(cx, err, hit)?;
                // a member that equals none of the type's ends the comparison unequal
                if surely_clashes(&self.order, t, &x) {
                    reached = V::C(Value::Bool(false));
                    break;
                }
            }
            let same = self.same(cx, &x, m)?;
            reached = self.and(cx, reached, same)?;
            if matches!(reached, V::C(Value::Bool(false))) {
                break;
            }
        }
        let ok = self.not(cx, err)?;
        self.check(cx, bv(&ok)?, Kind::Error(crate::stage::Raise::Core));
        // equal where every pair was, as for a set whose members only may clash
        Ok(reached)
    }

    /// `IF c THEN a ELSE b` where an arm is a sparse set
    pub(super) fn sp_select(&self, cx: &mut Cx, cs: &Root, a: &V, b: &V) -> R<V> {
        let a = &Self::under(cx, cs, true, |cx| self.sp_operand(cx, a.clone()))?;
        let b = &Self::under(cx, cs, false, |cx| self.sp_operand(cx, b.clone()))?;
        let t = self.sp_join(&[a, b])?;
        let cap = self.sp_room(a)?.max(self.sp_room(b)?).min(MAX_ITEMS);
        let x = Self::under(cx, cs, true, |cx| {
            self.to_sparse(cx, a, &t, cap, sp_overflow(&self.round.sites))
        })?;
        let y = Self::under(cx, cs, false, |cx| {
            self.to_sparse(cx, b, &t, cap, sp_overflow(&self.round.sites))
        })?;
        let (V::Sparse(_, n, ks), V::Sparse(_, m, ls)) = (&x, &y) else {
            unreachable!()
        };
        let pick = |g: &Self, cx: &mut Cx, p: &Root, q: &Root| {
            if p == q {
                p.clone()
            } else {
                g.t(
                    cx,
                    BindTy::U64,
                    Root::from(&cs).select(Root::from(&p), Root::from(&q)),
                )
            }
        };
        let count = pick(self, cx, n, m);
        let slots = ks
            .iter()
            .zip(ls)
            .map(|(p, q)| pick(self, cx, p, q))
            .collect();
        Ok(V::Sparse(t, count, slots))
    }

    /// Cardinality of a sparse set
    pub(super) fn sp_card(&self, cx: &mut Cx, s: &V) -> V {
        let V::Sparse(_, n, ks) = s else {
            unreachable!()
        };
        match lit(n) {
            Some(c) => V::C(Value::Int(c as i64)),
            None => self.ti(
                cx,
                Root::from(&n).cast(Int::I64),
                Some((0, ks.len() as i64)),
            ),
        }
    }

    /// The set of runtime values `picked` gives, each with the condition that it is in the
    /// set, as a sparse set over their joined type
    pub(super) fn sp_from_values(&self, cx: &mut Cx, picked: Vec<(V, V)>) -> R<V> {
        let picked = picked
            .into_iter()
            .map(|(v, g)| {
                let v = match &g {
                    V::B(c) => Self::under(cx, c, true, |cx| self.sp_member(cx, v))?,
                    _ => self.sp_member(cx, v)?,
                };
                Ok((v, g))
            })
            .collect::<R<Vec<_>>>()?;
        let elems = V::Elems(picked.iter().map(|(v, _)| v.clone()).collect());
        let t = self.sp_join(&[&elems])?;
        let mut items = Vec::new();
        for (v, g) in picked {
            let k = match &g {
                V::B(c) => Self::under(cx, c, true, |cx| self.sp_key(cx, &t, &v))?,
                _ => self.sp_key(cx, &t, &v)?,
            };
            items.push((k, g));
        }
        let cap = items.len().min(MAX_ITEMS);
        self.sp_build(cx, &t, items, cap, sp_overflow(&self.round.sites))
    }

    /// Writes a value into a sparse set's layout
    pub(super) fn write_sparse(
        &self,
        cx: &mut Cx,
        lay: &Lay,
        v: &V,
        out: &mut Vec<(usize, u32, u32, Root)>,
    ) -> R<()> {
        let Lay::Sparse(t, n, ps) = lay else {
            unreachable!()
        };
        let Ty::Sparse { elem, .. } = &**t else {
            unreachable!()
        };
        let elem = Rc::new((**elem).clone());
        let s = self.to_sparse(cx, v, &elem, ps.len(), sp_overflow(&self.round.sites))?;
        let V::Sparse(_, count, ks) = &s else {
            unreachable!()
        };
        if !self.is_read(count, n.id) && n.width > 0 {
            out.push((n.w, n.off, n.width, count.clone()));
        }
        for (k, p) in ks.iter().zip(ps) {
            if !self.is_read(k, p.id) && p.width > 0 {
                out.push((p.w, p.off, p.width, k.clone()));
            }
        }
        Ok(())
    }

    /// Reads a sparse set's layout
    pub(super) fn read_sparse(
        &self,
        cx: &mut Cx,
        src: super::ReadSource,
        t: &Rc<Ty>,
        n: &Pos,
        ps: &[Pos],
    ) -> R<V> {
        let Ty::Sparse { elem, .. } = &**t else {
            unreachable!()
        };
        let mut read = |p: &Pos| {
            if p.width == 0 {
                return Root::u64(0);
            }
            let c = self.read_leaf(cx, src, p);
            self.reads.borrow_mut().insert(c.clone(), (src, p.id));
            c
        };
        let count = read(n);
        let ks = ps.iter().map(&mut read).collect();
        Ok(V::Sparse(Rc::new((**elem).clone()), count, ks))
    }

    /// Packs a constant into a sparse set's layout
    pub(super) fn pack_sparse(
        &self,
        t: &Ty,
        n: &Pos,
        ps: &[Pos],
        v: &Value,
        words: &mut [u64],
    ) -> R<()> {
        let Ty::Sparse { elem, .. } = t else {
            unreachable!()
        };
        let mut keys = Vec::new();
        for x in v.elems()? {
            keys.push(
                self.key_const(elem, &x)
                    .ok_or(format!("{x} does not fit the set's members' type"))?,
            );
        }
        keys.sort();
        if keys.len() > ps.len() {
            return Err(format!(
                "{v} has more than the {} members its set may hold",
                ps.len()
            )
            .into());
        }
        if n.width > 0 {
            words[n.w] |= (keys.len() as u64) << n.off;
        }
        for (k, p) in keys.into_iter().zip(ps) {
            if p.width > 0 {
                words[p.w] |= k << p.off;
            }
        }
        Ok(())
    }
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// Whether TLC stops comparing `x`, which `clashes` with type `t`, with `m`, a value of
    /// `t`: it compares a record's fields by name and a tuple's elements in order, stopping
    /// at the first that differ, so a clash counts only where every field before it is equal
    fn tlc_clash(&self, cx: &mut Cx, t: &Ty, x: &V, m: &V) -> R<V> {
        let tf = Self::class_clash(t, x);
        if tf || !clashes(&self.order, t, x) {
            return Ok(V::C(Value::Bool(tf)));
        }
        if set_clash(t, x) {
            let (a, b) = (self.card(cx, x)?, self.card(cx, m)?);
            let sized = self.eq(cx, &a, &b)?;
            let held = self.arith(cx, ">", a, V::C(Value::Int(0)))?;
            return self.and(cx, sized, held);
        }
        if nested_clash(t, x) {
            return self.set_walk_clash(cx, x, m);
        }
        // a value only the run picks clashes as the one it holds. Choices that clash alike,
        // as records that agree up to the clashing field do, share one test of the choice
        if let Some((sel, views)) = alternatives(&self.order, x) {
            let mut groups: Vec<(V, Vec<Value>)> = Vec::new();
            for (which, view) in views {
                if !clashes(&self.order, t, &view) {
                    continue;
                }
                let c = self.tlc_clash(cx, t, &view, m)?;
                if matches!(c, V::C(Value::Bool(false))) {
                    continue;
                }
                let key = format!("{c:?}");
                match groups.iter_mut().find(|(g, _)| format!("{g:?}") == key) {
                    Some((_, ws)) => ws.push(which),
                    None => groups.push((c, vec![which])),
                }
            }
            let mut err = V::C(Value::Bool(false));
            for (c, ws) in groups {
                let is = match &ws[..] {
                    [w] => self.eq(cx, &sel, &V::C(w.clone()))?,
                    _ => self.holds(cx, &sel, &V::C(self.order.tracker.stage_set(ws)))?,
                };
                let hit = self.and(cx, is, c)?;
                err = self.or(cx, err, hit)?;
            }
            return Ok(err);
        }
        let xf = cmp_fields(&self.order, t, x).expect("a clash inside a value with fields");
        // a variant record's member has the field set TLC compares values under only when
        // its shape is the probe's
        let (mut reached, mf) = match (t, rec_parts(&self.order, m)) {
            (Ty::Var { .. }, Some((shape, mf))) => {
                let names = self
                    .order
                    .tracker
                    .stage_set(xf.iter().map(|(k, ..)| k.clone()).collect());
                let same = self.eq(cx, &shape, &V::C(names))?;
                (
                    same,
                    mf.into_iter()
                        .map(|(n, v)| (self.order.string(n), v))
                        .collect(),
                )
            }
            _ => (
                V::C(Value::Bool(true)),
                graph(&self.order, m)
                    .ok_or_else(|| format!("a member of {t:?} without fields: {m:?}"))?,
            ),
        };
        let mut err = V::C(Value::Bool(false));
        for (k, xv, ft) in &xf {
            let Some((_, mv)) = mf.iter().find(|(j, _)| j == k) else {
                return Err(format!("field {k} missing from a member of {t:?}").into());
            };
            if clashes(&self.order, ft, xv) {
                let c = self.tlc_clash(cx, ft, xv, mv)?;
                let hit = self.and(cx, reached.clone(), c)?;
                err = self.or(cx, err, hit)?;
                // a field that surely clashes equals no member's, so TLC compares no further
                if surely_clashes(&self.order, ft, xv) {
                    return Ok(err);
                }
            }
            // a set that may clash equals the member's only where both are empty
            let same = if set_clash(ft, xv) {
                let (a, b) = (self.card(cx, xv)?, self.card(cx, mv)?);
                let none = self.eq(cx, &a, &V::C(Value::Int(0)))?;
                let none2 = self.eq(cx, &b, &V::C(Value::Int(0)))?;
                self.and(cx, none, none2)?
            } else {
                self.eq_lit(cx, xv, mv)?
            };
            reached = self.and(cx, reached, same)?;
            if matches!(reached, V::C(Value::Bool(false))) {
                break;
            }
        }
        Ok(err)
    }

    /// Whether TLC comparing the sets `x` and `m` stops with an error, where one is constant
    /// and the other's members range over a known list: TLC compares sets of one size pair
    /// by pair in order, stopping at the first unequal pair, so which pairs it reaches
    /// depends on the runtime members, which this follows
    fn set_walk_clash(&self, cx: &mut Cx, x: &V, m: &V) -> R<V> {
        let (xs, other) = match (x, m) {
            (V::C(c), _) => (c.elems()?, m),
            (_, V::C(c)) => (c.elems()?, x),
            // a runtime set literal clashes as the constant set it holds, of the few it may
            (V::Elems(_), _) if let Some(cs) = consts_of(x) => {
                let mut err = V::C(Value::Bool(false));
                for c in cs {
                    let is = self.lit_is(cx, x, &c)?;
                    if matches!(is, V::C(Value::Bool(false))) {
                        continue;
                    }
                    let hit = self.set_walk_clash(cx, &V::C(c), m)?;
                    let hit = self.and(cx, is, hit)?;
                    err = self.or(cx, err, hit)?;
                }
                return Ok(err);
            }
            _ => {
                return Err(format!(
                    "comparing the runtime sets {x:?} and {m:?}, whose members' parts TLC may refuse to compare"
                ).into());
            }
        };
        let (a, b) = (self.card(cx, x)?, self.card(cx, m)?);
        let sized = self.eq(cx, &a, &b)?;
        if matches!(sized, V::C(Value::Bool(false))) || xs.is_empty() {
            return Ok(V::C(Value::Bool(false)));
        }
        // at[i]: TLC has found the first i members of `other` equal to the first i of `xs`
        // and compares its next member with xs[i]
        let mut at = vec![V::C(Value::Bool(false)); xs.len() + 1];
        at[0] = V::C(Value::Bool(true));
        let mut err = V::C(Value::Bool(false));
        for (u, g) in self.domain_of(cx, other)? {
            let mut next = vec![V::C(Value::Bool(false)); xs.len() + 1];
            next[xs.len()] = at[xs.len()].clone();
            let ng = self.not(cx, g.clone())?;
            for (i, xi) in xs.iter().enumerate() {
                if matches!(at[i], V::C(Value::Bool(false))) {
                    continue;
                }
                let here = self.and(cx, at[i].clone(), g.clone())?;
                if cv_clash(xi, &u) {
                    err = self.or(cx, err, here.clone())?;
                }
                let stay = self.and(cx, at[i].clone(), ng.clone())?;
                next[i] = self.or(cx, next[i].clone(), stay)?;
                if *xi == u {
                    next[i + 1] = self.or(cx, next[i + 1].clone(), here)?;
                }
            }
            at = next;
        }
        self.and(cx, sized, err)
    }

    /// Whether `x` is the constant `c`, for a value `consts_of` lists: a set literal is `c`
    /// when each element is a member of `c` and each member of `c` is an element, which needs
    /// no universe its runtime elements range over
    fn lit_is(&self, cx: &mut Cx, x: &V, c: &Value) -> R<V> {
        let V::Elems(ys) = x else {
            return self.same(cx, x, &V::C(c.clone()));
        };
        let Ok(cs) = c.elems() else {
            return Ok(V::C(Value::Bool(false)));
        };
        let mut hits = vec![vec![V::C(Value::Bool(false)); cs.len()]; ys.len()];
        for (i, y) in ys.iter().enumerate() {
            for (j, e) in cs.iter().enumerate() {
                hits[i][j] = self.lit_is(cx, y, e)?;
            }
        }
        let mut all = V::C(Value::Bool(true));
        for row in &hits {
            let mut any = V::C(Value::Bool(false));
            for h in row {
                any = self.or(cx, any, h.clone())?;
            }
            all = self.and(cx, all, any)?;
        }
        for j in 0..cs.len() {
            let mut any = V::C(Value::Bool(false));
            for row in &hits {
                any = self.or(cx, any, row[j].clone())?;
            }
            all = self.and(cx, all, any)?;
        }
        Ok(all)
    }

    /// `x = y`, where `x` may be a set literal of runtime values with no universe to range
    /// over: then it equals `y` as the constant it holds, of the few it may
    fn eq_lit(&self, cx: &mut Cx, x: &V, y: &V) -> R<V> {
        let cs = match x {
            V::Elems(_) if !matches!(y, V::Elems(_)) => consts_of(x),
            _ => None,
        };
        let Some(cs) = cs else {
            return self.same(cx, x, y);
        };
        let mut out = V::C(Value::Bool(false));
        for c in cs {
            let is = self.lit_is(cx, x, &c)?;
            if matches!(is, V::C(Value::Bool(false))) {
                continue;
            }
            let same = self.same(cx, &V::C(c), y)?;
            let hit = self.and(cx, is, same)?;
            out = self.or(cx, out, hit)?;
        }
        Ok(out)
    }

    /// Whether `x` and a value of type `t` are of classes TLC refuses to compare
    fn class_clash(t: &Ty, x: &V) -> bool {
        matches!((top(x), top_of_type(t)), (Some(a), Some(b)) if stops(a, b))
    }
}

/// Whether comparing `x` with some value of type `t` stops TLC: a value of a kind ([`Top`])
/// refuses to compare with the type's, or such a value inside a record or tuple whose fields
/// are the type's, or a set of one class of scalar against sets of another
pub(super) fn clashes(order: &TlcOrder, t: &Ty, x: &V) -> bool {
    clash_in(order, t, x, false)
}

/// Whether comparing `x` with every value of type `t` stops TLC, whatever record a variant
/// record among its parts holds, so `x` equals none of them
pub(super) fn surely_clashes(order: &TlcOrder, t: &Ty, x: &V) -> bool {
    clash_in(order, t, x, true)
}

/// `clashes` when `all` is false, else `surely_clashes`: a value only the run picks clashes
/// in some or in every value it may hold
fn clash_in(order: &TlcOrder, t: &Ty, x: &V, all: bool) -> bool {
    let x = untagged(x);
    if let Some((_, views)) = alternatives(order, x) {
        let mut each = views.iter().map(|(_, v)| clash_in(order, t, v, all));
        return if all {
            each.all(|c| c)
        } else {
            each.any(|c| c)
        };
    }
    if set_clash(t, x) {
        // an empty set equals the type's empty one, so only a set surely holding a member
        // surely clashes
        return !all || matches!(x, V::C(_) | V::Elems(_));
    }
    // a set whose members' own parts may clash may yet equal a value of the type
    if nested_clash(t, x) {
        return !all;
    }
    <Gen>::class_clash(t, x)
        || cmp_fields(order, t, x)
            .is_some_and(|xf| xf.iter().any(|(_, v, ft)| clash_in(order, ft, v, all)))
}

/// Whether `x` is a set of values of one class and `t` a set of values of another: TLC
/// compares sets by size and then member by member in order, so two of one size that hold
/// anything stop it on their first members
fn set_clash(t: &Ty, x: &V) -> bool {
    let Ty::Set(u) = t else { return false };
    matches!((set_kind(x), top_of_all(u.list.iter())), (Some(a), Some(b)) if stops(a, b))
}

/// Whether `x` is a set some member of which TLC may refuse to compare with a member of a
/// set of type `t` though their classes agree, as {TRUE} with {1} in sets of sets
fn nested_clash(t: &Ty, x: &V) -> bool {
    let Ty::Set(u) = t else { return false };
    let xs = match untagged(x) {
        V::C(c @ Value::Set(_)) => match c.elems() {
            Ok(xs) => xs,
            Err(_) => return false,
        },
        V::Set(w, _) => w.list.clone(),
        V::Elems(_) => match consts_of(x) {
            Some(cs) => cs
                .iter()
                .flat_map(|c| c.elems().unwrap_or_default())
                .collect(),
            None => return false,
        },
        _ => return false,
    };
    xs.iter().any(|a| u.list.iter().any(|b| cv_clash(a, b)))
}

/// Most constant values a runtime set literal may be: more than that many are not listed
const MAX_LITERAL_VALUES: usize = 256;

/// The constant values `x` may be, when they are few enough to list: a constant, a Boolean,
/// an enum's values, and set literals of such values
fn consts_of(x: &V) -> Option<Vec<Value>> {
    Some(match untagged(x) {
        V::C(c) => vec![c.clone()],
        V::B(_) => vec![Value::Bool(false), Value::Bool(true)],
        V::E(u, _) => u.list.clone(),
        V::Elems(ys) => {
            let mut combos: Vec<Vec<Value>> = vec![Vec::new()];
            for y in ys {
                let cs = consts_of(y)?;
                if combos.len() * cs.len() > MAX_LITERAL_VALUES {
                    return None;
                }
                combos = combos
                    .into_iter()
                    .flat_map(|p| {
                        cs.iter().map(move |c| {
                            let mut q = p.clone();
                            q.push(c.clone());
                            q
                        })
                    })
                    .collect();
            }
            let Value::Set(all) =
                Value::stage_listed(combos.into_iter().map(Value::stage_listed).collect())
            else {
                unreachable!()
            };
            all.to_vec()
        }
        _ => return None,
    })
}

/// Whether TLC comparing the constants `a` and `b` for equality stops with an error: values
/// of classes it refuses to compare, or such values where it compares sets of one size, or
/// functions of one domain, part by part in order up to the first unequal part
fn cv_clash(a: &Value, b: &Value) -> bool {
    let parts = |ps: Vec<(Value, Value)>| {
        for (x, y) in ps {
            if cv_clash(&x, &y) {
                return true;
            }
            if x != y {
                return false;
            }
        }
        false
    };
    match (top_cv(a), top_cv(b)) {
        (x, y) if stops(x, y) => true,
        (Top::Set, _) => match (a.elems(), b.elems()) {
            (Ok(xs), Ok(ys)) if xs.len() == ys.len() => parts(xs.into_iter().zip(ys).collect()),
            _ => false,
        },
        // TLC compares functions of one size key by key and value by value, the keys as
        // values in their own right, so keys TLC refuses to compare stop it too
        (Top::Fcn, _) => match (a.stage_graph(), b.stage_graph()) {
            (Some(xs), Some(ys)) if xs.len() == ys.len() => parts(
                xs.into_iter()
                    .zip(ys)
                    .flat_map(|((j, x), (k, y))| [(j, k), (x, y)])
                    .collect(),
            ),
            _ => false,
        },
        _ => false,
    }
}

/// The one class every member of the set `x` may have, if they share one
fn set_kind(x: &V) -> Option<Top> {
    match untagged(x) {
        V::C(Value::Set(xs)) => top_of_all(xs.iter()),
        V::Set(u, _) => top_of_all(u.list.iter()),
        V::Elems(xs) => {
            let k = top(xs.first()?)?;
            xs.iter().all(|y| top(y) == Some(k)).then_some(k)
        }
        _ => None,
    }
}

/// A value of an enum of compound values, or a variant record, whose choice only the run
/// knows: the runtime value that picks the choice, and each choice as (the constant that
/// picks it, the value it then is). An enum's choices are its values; a variant record's are
/// its field sets, with the record of those fields, and the model values it may be instead
fn alternatives(order: &TlcOrder, x: &V) -> Option<(V, Vec<(Value, V)>)> {
    if let V::E(u, _) = x {
        // an enum of scalars clashes as one kind, which `top` reads off it
        if u.list
            .iter()
            .all(|y| matches!(top_cv(y), Top::Bool | Top::Int | Top::Str))
        {
            return None;
        }
        let views = u.list.iter().map(|y| (y.clone(), V::C(y.clone())));
        return Some((x.clone(), views.collect()));
    }
    let V::Var(u, c, fs) = x else { return None };
    let shape = V::E(u.clone(), c.clone());
    let mut out = Vec::new();
    for sh in &u.list {
        // a model value the record may be instead is itself
        if crate::ty::is_atom_shape(sh) {
            out.push((sh.clone(), V::C(sh.clone())));
            continue;
        }
        let names = sh.elems().ok()?;
        let view: Vec<(String, V)> = fs
            .iter()
            .filter(|(n, _)| names.iter().any(|k| matches!(k, Value::Str(s) if s == n)))
            .cloned()
            .collect();
        if view.len() != names.len() {
            return None;
        }
        out.push((sh.clone(), norm(order, V::Rec(view))));
    }
    Some((shape, out))
}

/// A field of a record or tuple compared with a member: its key, its value, and the type
/// the member's field has
type CmpField<'t> = (Value, V, &'t Ty);

/// The fields of `x` in the order TLC compares them, with the type `t` gives each, when `x`
/// is a record of one of `t`'s field sets or a tuple of `t`'s length
fn cmp_fields<'t>(order: &TlcOrder, t: &'t Ty, x: &V) -> Option<Vec<CmpField<'t>>> {
    let xf: Vec<(Value, V)> = match rec_parts(order, x) {
        Some((V::C(_), fs)) => fs.into_iter().map(|(n, v)| (order.string(n), v)).collect(),
        Some(_) => return None,
        None => graph(order, x)?,
    };
    let fts = match t {
        Ty::Rec(fs) => (fs.len() == xf.len()
            && fs
                .iter()
                .zip(&xf)
                .all(|((n, _), (k, _))| *k == order.string(n.clone())))
        .then(|| fs.iter().map(|(_, t)| t).collect())?,
        Ty::Fun(kv) => (kv.len() == xf.len() && kv.iter().zip(&xf).all(|((j, _), (k, _))| j == k))
            .then(|| kv.iter().map(|(_, t)| t).collect())?,
        Ty::Var { shapes, fields } => {
            let names = Value::stage_listed(xf.iter().map(|(k, _)| k.clone()).collect());
            if !shapes.list.contains(&names) {
                return None;
            }
            xf.iter()
                .map(|(k, _)| {
                    fields
                        .iter()
                        .find(|(n, _)| order.string(n.clone()) == *k)
                        .map(|(_, t)| t)
                })
                .collect::<Option<Vec<_>>>()?
        }
        _ => return None,
    };
    Some(
        xf.into_iter()
            .zip(fts)
            .map(|((k, v), ft): ((Value, V), &Ty)| (k, v, ft))
            .collect(),
    )
}

/// The kind every value of type `t` has, as `top` reads a value's
fn top_of_type(t: &Ty) -> Option<Top> {
    match t {
        Ty::Bool => Some(Top::Bool),
        Ty::Int { .. } => Some(Top::Int),
        Ty::Enum(u) => top_of_all(u.list.iter()),
        Ty::Rec(_) | Ty::Fun(_) | Ty::Seq { .. } | Ty::Var { .. } | Ty::Map { .. } => {
            Some(Top::Fcn)
        }
        Ty::Set(_) | Ty::Sparse { .. } => Some(Top::Set),
        Ty::Dyn => None,
    }
}

/// The one kind every value of `xs` has, if they share one
fn top_of_all<'c>(mut xs: impl Iterator<Item = &'c Value>) -> Option<Top> {
    let k = top_cv(xs.next()?);
    xs.all(|x| top_cv(x) == k).then_some(k)
}

/// The kind of a check that fails where a sparse set outgrows the member slots it is built
/// with, which no wider layout flag holds
fn sp_overflow(sites: &Sites) -> Kind {
    sites.overflow(Why::SetCap, "set", "members up to its capacity")
}
