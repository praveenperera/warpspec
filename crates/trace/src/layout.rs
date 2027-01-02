//! A self-describing state layout: where each variable's bits sit in a state's words and how
//! they decode into TLA+ values, so a backend can print a state without compiling decoder
//! code for its spec
//!
//! The same reader runs here and in standalone Rust models. Only this crate constructs
//! layouts from external data; models embed the checked positions and universes

use serde::{Deserialize, Serialize};

use crate::value::Val;

/// Dependency-free reader compiled into standalone Rust models
pub const READER_SOURCE: &str = include_str!("layout/reader.rs");

include!("layout/reader.rs");
layout_types!(String; Serialize, Deserialize; #[serde(default, skip_serializing_if = "Vec::is_empty")]);

/// How a model's states decode: its variables, in the order TLC's traces name them by, the
/// action each successor slot belongs to, and the constants enums and sets index into. Built
/// only through `Layout::new` (or deserialized through it), so every position and universe a
/// decoder reads is in range
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "Unchecked")]
pub struct Layout {
    words: usize,
    pub(crate) vars: Vec<Var>,
    slots: Vec<String>,
    pub(crate) univs: Vec<Vec<Val>>,
    #[serde(skip)]
    masks: std::collections::BTreeMap<usize, u64>,
}

impl Ty {
    fn uses_intern(&self) -> bool {
        match self {
            Self::Handle => true,
            Self::Seq { elem, .. } => elem.uses_intern(),
            Self::Var { fields, .. } => fields.iter().any(|f| f.ty.uses_intern()),
            Self::Dom(d) => d.val.ty.uses_intern(),
            Self::Map(m) => m.members().any(|f| f.ty.uses_intern()),
            Self::Int { .. }
            | Self::Bool
            | Self::Range { .. }
            | Self::Enum { .. }
            | Self::Set { .. } => false,
        }
    }
}

impl Lay {
    /// Bits occupied by the placed value, excluding unused space in its words.
    pub fn bit_width(&self) -> u64 {
        let mut bits = 0;
        let Ok(()) = self.positions(&mut |p| {
            bits += u64::from(p.width);
            Ok::<_, std::convert::Infallible>(())
        });
        bits
    }

    fn uses_intern(&self) -> bool {
        match self {
            Self::Leaf { ty, .. } | Self::Wide { ty, .. } | Self::Sparse { ty, .. } => {
                ty.uses_intern()
            }
            Self::Dom { dom, .. } => dom.val.uses_intern(),
            Self::Map(m) => m.members().any(Lay::uses_intern),
            Self::Sequence { elems, .. } | Self::Members { elems, .. } => {
                elems.iter().any(Lay::uses_intern)
            }
            Self::Set { .. } => false,
        }
    }
}

impl Pos {
    fn mask(&self) -> u64 {
        if self.width == 0 {
            0
        } else {
            (u64::MAX >> (64 - self.width)) << self.off
        }
    }
}

/// A layout as read, before `Layout::new` checks it
#[derive(Deserialize)]
struct Unchecked {
    words: usize,
    vars: Vec<Var>,
    slots: Vec<String>,
    univs: Vec<Vec<Val>>,
}

impl TryFrom<Unchecked> for Layout {
    type Error = DecodeError;

    fn try_from(u: Unchecked) -> Result<Self, DecodeError> {
        Layout::new(u.words, u.vars, u.slots, u.univs)
    }
}

/// The longest sequence a layout may hold. Elements of one value take no bits, so the
/// packed width does not bound their count; no generated model comes close
const MAX_SEQ_LEN: u64 = 1 << 16;

impl Layout {
    /// A layout of `words`-word states, refused when a position or universe falls outside it
    pub fn new(
        words: usize,
        vars: Vec<Var>,
        slots: Vec<String>,
        univs: Vec<Vec<Val>>,
    ) -> Result<Self, DecodeError> {
        Self::checked(words, vars, slots, univs).map_err(DecodeError::Layout)
    }

    fn checked(
        words: usize,
        vars: Vec<Var>,
        slots: Vec<String>,
        univs: Vec<Vec<Val>>,
    ) -> Result<Self, String> {
        let mut l = Self {
            masks: Default::default(),
            words,
            vars,
            slots,
            univs,
        };
        if words == 0 {
            return Err("a state needs at least one word".into());
        }
        for v in &l.vars {
            l.check_lay(&v.lay)
                .map_err(|e| format!("variable {}: {e}", v.name))?;
            v.lay.positions(&mut |p| {
                let used = l.masks.entry(p.word).or_default();
                let mask = p.mask();
                if *used & mask != 0 {
                    return Err(format!("overlapping bits in variable {}", v.name));
                }
                *used |= mask;
                Ok(())
            })?;
        }
        Ok(l)
    }

    fn check_pos(&self, p: &Pos) -> Result<(), String> {
        if p.word >= self.words || p.off.checked_add(p.width).is_none_or(|end| end > 64) {
            return Err(format!(
                "bits {}..{} of word {} lie outside a {}-word state",
                p.off,
                p.off.saturating_add(p.width),
                p.word,
                self.words
            ));
        }
        Ok(())
    }

    fn check_univ(&self, u: usize) -> Result<(), String> {
        if u >= self.univs.len() {
            return Err(format!(
                "universe {u} of {} does not exist",
                self.univs.len()
            ));
        }
        Ok(())
    }

    fn check_dom<T>(&self, d: &Dom<T>) -> Result<(), String> {
        self.check_univ(d.univ)?;
        let n = self.univs[d.univ].len();
        if d.names
            .iter()
            .zip(&self.univs[d.univ])
            .any(|(name, key)| *name && !matches!(key, Val::Str(_)))
        {
            return Err("a non-string domain key marked as a field name".into());
        }
        if d.names.len() != n {
            return Err(format!(
                "a map over {n} keys with {} name flags",
                d.names.len()
            ));
        }
        Ok(())
    }

    fn check_lay(&self, lay: &Lay) -> Result<(), String> {
        match lay {
            Lay::Leaf { at, ty } => {
                self.check_pos(at)?;
                self.check_ty(ty, at.width)
            }
            Lay::Wide { parts, ty } => {
                if parts.len() < 2 {
                    return Err("a wide value of fewer than two parts".into());
                }
                parts.iter().try_for_each(|p| self.check_pos(p))?;
                if parts[..parts.len() - 1].iter().any(|p| p.width != 64) {
                    return Err("a short interior word in a wide value".into());
                }
                if parts.len() == 2 {
                    return self.check_ty(ty, 64 + parts[1].width);
                }
                // past two words the decoder reads a sequence's fields word by word, each
                // inside the parts' bits
                let held = parts
                    .iter()
                    .try_fold(0u32, |n, p| n.checked_add(p.width))
                    .ok_or("wide sequence exceeds the offset width")?;
                match ty {
                    Ty::Seq {
                        elem,
                        cap,
                        len_bits,
                        elem_bits,
                    } if *elem_bits <= 64 && *len_bits <= 64 => {
                        let bits = cap
                            .checked_mul(u64::from(*elem_bits))
                            .and_then(|b| b.checked_add(u64::from(*len_bits)));
                        if bits.is_none_or(|b| b > u64::from(held)) || *cap > MAX_SEQ_LEN {
                            return Err(format!(
                                "a sequence of up to {cap} {elem_bits}-bit elements in {held} bits"
                            ));
                        }
                        self.check_ty(elem, *elem_bits)
                    }
                    _ => Err(format!(
                        "a value of {} words that is no sequence of elements of a word",
                        parts.len()
                    )),
                }
            }
            Lay::Set { univ, chunks } => {
                self.check_univ(*univ)?;
                chunks.iter().try_for_each(|p| self.check_pos(p))
            }
            Lay::Sparse {
                count,
                slots,
                key,
                ty,
            } => {
                self.check_pos(count)?;
                slots.iter().try_for_each(|p| self.check_pos(p))?;
                for k in key {
                    let fits = |at: u32| at.checked_add(k.width).is_some_and(|end| end <= 64);
                    if !fits(k.key_off) || !fits(k.off) {
                        return Err(format!(
                            "a sparse set's key part of {} bits at {} or {} lies outside a word",
                            k.width, k.key_off, k.off
                        ));
                    }
                }
                self.check_ty(ty, 64)
            }
            Lay::Sequence { len, elems } | Lay::Members { count: len, elems } => {
                self.check_pos(len)?;
                elems.iter().try_for_each(|x| self.check_lay(x))
            }
            Lay::Map(m) => m.members().try_for_each(|x| self.check_lay(x)),
            Lay::Dom { dom, chunks, vals } => {
                self.check_dom(dom)?;
                let n = self.univs[dom.univ].len();
                if vals.len() != n || chunks.len() != n.div_ceil(64) {
                    return Err(format!(
                        "a map over {n} keys with {} values in {} chunks",
                        vals.len(),
                        chunks.len()
                    ));
                }
                chunks.iter().try_for_each(|p| self.check_pos(p))?;
                vals.iter().try_for_each(|p| self.check_pos(p))?;
                self.check_ty(&dom.val, vals.iter().map(|p| p.width).min().unwrap_or(64))
            }
        }
    }

    /// Every value is packed into at most 128 bits, so a type whose parts need more, or a
    /// sequence that could decode more elements than its bits hold, is no layout the
    /// generator writes; refusing it bounds what decoding one value builds
    fn check_ty(&self, ty: &Ty, width: u32) -> Result<(), String> {
        let fits = |what: &str, bits: Option<u64>| match bits {
            Some(b) if b <= u64::from(width) => Ok(()),
            Some(b) if b <= 128 => Err(format!("{what} needs {b} bits in a {width}-bit field")),
            _ => Err(format!("{what} needs more than 128 bits")),
        };
        match ty {
            Ty::Int { .. } | Ty::Bool => Ok(()),
            Ty::Handle => fits("an arena handle", Some(32)),
            Ty::Range { lo, hi } => {
                if lo <= hi {
                    Ok(())
                } else {
                    Err("empty integer range".into())
                }
            }
            Ty::Enum { univ } => {
                self.check_univ(*univ)?;
                if self.univs[*univ].is_empty() {
                    return Err("empty enumeration".into());
                }
                Ok(())
            }
            Ty::Set { univ, len } => {
                fits("a set", Some(u64::from(*len)))?;
                self.check_univ(*univ)?;
                if *len as usize > self.univs[*univ].len() {
                    return Err("set exceeds its universe".into());
                }
                Ok(())
            }
            Ty::Seq {
                elem,
                cap,
                len_bits,
                elem_bits,
            } => {
                let body = cap.checked_mul(u64::from(*elem_bits));
                fits(
                    "a sequence",
                    body.and_then(|b| b.checked_add(u64::from(*len_bits))),
                )?;
                // zero-bit elements take no bits, so their count is bounded apart
                if *cap > MAX_SEQ_LEN {
                    return Err(format!(
                        "a sequence of up to {cap} elements, past the {MAX_SEQ_LEN} a state can hold"
                    ));
                }
                self.check_ty(elem, *elem_bits)
            }
            Ty::Var {
                tag_bits,
                fields,
                atoms,
            } => {
                let total = fields.iter().try_fold(u64::from(*tag_bits), |t, f| {
                    t.checked_add(u64::from(f.bits))
                });
                fits("a variant record", total)?;
                let mut tags = std::collections::BTreeSet::new();
                let fits_tag = |tag: u64| tag.checked_shr(*tag_bits).unwrap_or(0) == 0;
                if atoms
                    .iter()
                    .any(|(tag, _)| !fits_tag(*tag) || !tags.insert(*tag))
                    || fields
                        .iter()
                        .flat_map(|f| &f.shapes)
                        .any(|tag| !fits_tag(*tag) || tags.contains(tag))
                {
                    return Err("ambiguous or oversized variant tag".into());
                }
                fields.iter().try_for_each(|f| self.check_ty(&f.ty, f.bits))
            }
            Ty::Map(m) => {
                let total = m
                    .members()
                    .try_fold(0u64, |t, f| t.checked_add(u64::from(f.bits)));
                fits("a record or function", total)?;
                m.members().try_for_each(|f| self.check_ty(&f.ty, f.bits))
            }
            Ty::Dom(d) => {
                self.check_dom(d)?;
                let n = self.univs[d.univ].len() as u64;
                fits(
                    "a map",
                    n.checked_mul(u64::from(d.val.bits))
                        .and_then(|b| b.checked_add(n)),
                )?;
                self.check_ty(&d.val.ty, d.val.bits)
            }
        }
    }

    /// Whether any active branch of a variable can reference an arena value
    pub fn uses_intern(&self) -> bool {
        self.vars.iter().any(|v| v.lay.uses_intern())
    }

    /// Words per state
    pub fn words(&self) -> usize {
        self.words
    }

    /// The state variables' names, in the order states print them
    pub fn var_names(&self) -> impl Iterator<Item = &str> {
        self.vars.iter().map(|v| v.name.as_str())
    }

    /// The TLC action of every successor slot, by slot
    pub fn slot_names(&self) -> &[String] {
        &self.slots
    }

    /// Variables in trace order for standalone reader generation
    pub fn variables(&self) -> &[Var] {
        &self.vars
    }

    /// Member tables in the order their indices address them
    pub fn universes(&self) -> &[Vec<Val>] {
        &self.univs
    }

    /// Occupied bits by word, excluding words with no leaves
    pub fn masks(&self) -> &std::collections::BTreeMap<usize, u64> {
        &self.masks
    }

    /// Decode a variable for the optional-value callback
    pub fn decode_var(&self, state: &[u64], i: usize) -> Option<Val> {
        self.try_decode_var(state, i).ok()
    }

    /// Decode with the producing runner's arena, retaining the first error
    pub fn try_decode_var_with(
        &self,
        state: &[u64],
        i: usize,
        handle: &dyn Fn(u32) -> Option<Val>,
    ) -> Decoded<Val> {
        self.read_var(state, i, Some(handle))
    }

    /// Decode one variable, rejecting the entire value if any arena lookup fails
    pub fn decode_var_with(
        &self,
        state: &[u64],
        i: usize,
        handle: &dyn Fn(u32) -> Option<Val>,
    ) -> Option<Val> {
        self.try_decode_var_with(state, i, handle).ok()
    }

    /// Look up a slot from an untrusted trace without inventing an action
    pub fn try_slot_name(&self, k: u32) -> Option<&str> {
        self.slots.get(k as usize).map(String::as_str)
    }

    /// The TLC action successor slot `k` belongs to, the name a trace gives its step
    pub fn slot_name(&self, k: u32) -> &str {
        self.try_slot_name(k).unwrap_or("Next")
    }

    /// Decode a complete state or identify the invalid word or variable
    pub fn try_decode(&self, state: &[u64]) -> Result<Vec<(&str, Val)>, String> {
        self.try_decode_with(state, None)
    }

    /// Decode all variables with the producing arena, checking the complete state first
    pub fn try_decode_with(
        &self,
        state: &[u64],
        handle: Option<&dyn Fn(u32) -> Option<Val>>,
    ) -> Result<Vec<(&str, Val)>, String> {
        let mut vars = Vec::with_capacity(self.vars.len());
        self.try_read_with(state, handle, |name, value| {
            vars.push((name, value));
            Ok(())
        })?;
        Ok(vars)
    }

    /// Decode all variables as [`Self::try_decode_with`] does, handing each on as it is read
    pub fn try_read_with<'a>(
        &'a self,
        state: &[u64],
        handle: Option<&dyn Fn(u32) -> Option<Val>>,
        mut each: impl FnMut(&'a str, Val) -> Result<(), String>,
    ) -> Result<(), String> {
        self.check_state(state)
            .map_err(|e| format!("invalid packed state: {e:?}"))?;
        for v in &self.vars {
            match self.lay(state, &v.lay, handle) {
                Ok(value) => each(&v.name, value)?,
                Err(e) => return Err(format!("invalid packed value for {}: {e:?}", v.name)),
            }
        }
        Ok(())
    }

    /// Decode a trusted state for trace rendering
    ///
    /// # Panics
    /// If the state does not match the layout
    pub fn decode(&self, state: &[u64]) -> Vec<(&str, Val)> {
        self.try_decode(state).expect("invalid packed trace state")
    }

    /// `state` as TLC prints a state: one `/\ name = value` line per variable, or just
    /// `name = value` for a lone variable
    pub fn fmt_state(&self, state: &[u64]) -> String {
        crate::render::fmt_vars(&self.decode(state))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn packed(ty: Ty, width: u32) -> Result<Layout, DecodeError> {
        Layout::new(
            1,
            vec![Var {
                name: "x".into(),
                lay: Lay::Leaf {
                    at: pos(0, 0, width),
                    ty,
                },
            }],
            vec![],
            vec![vec![
                Val::Str("a".into()),
                Val::Str("b".into()),
                Val::Str("c".into()),
            ]],
        )
    }

    #[test]
    fn nullable_records_reject_unknown_tags_and_absent_payloads() {
        let null = Val::Model("NULL".into());
        let variant = Ty::Var {
            tag_bits: 2,
            fields: vec![
                VarField {
                    name: "a".into(),
                    shapes: vec![1],
                    bits: 2,
                    ty: Ty::Enum { univ: 0 },
                },
                VarField {
                    name: "b".into(),
                    shapes: vec![2],
                    bits: 3,
                    ty: Ty::Set { univ: 0, len: 3 },
                },
            ],
            atoms: vec![(0, null.clone())],
        };
        let layout = packed(
            Ty::Seq {
                elem: Box::new(variant),
                cap: 2,
                len_bits: 2,
                elem_bits: 8,
            },
            20,
        )
        .unwrap();
        let decode = |x| layout.try_decode_var(&[x], 0);
        assert_eq!(decode(0), Ok(Val::Seq(vec![])));
        assert_eq!(
            decode(2 | (9 << 10)),
            Ok(Val::Seq(vec![
                null,
                Val::Rec(vec![("a".into(), Val::Str("c".into()))])
            ]))
        );
        assert_eq!(
            decode(1 | ((2 | (5 << 4)) << 2)),
            Ok(Val::Seq(vec![Val::Rec(vec![(
                "b".into(),
                Val::Set(vec![Val::Str("a".into()), Val::Str("c".into())])
            )])]))
        );
        assert_eq!(
            decode(3),
            Err(DecodeError::Length {
                count: 3,
                capacity: 2
            })
        );
        assert_eq!(decode(1 | (3 << 2)), Err(DecodeError::Tag(3)));
        assert_eq!(
            decode(1 | (13 << 2)),
            Err(DecodeError::Member {
                universe: 0,
                index: 3
            })
        );
        // null payload, absent field, element padding, inactive element, outer padding
        for x in [
            1 | (4 << 2),
            1 | (17 << 2),
            1 | (129 << 2),
            1 << 10,
            1 << 19,
        ] {
            assert_eq!(decode(x), Err(DecodeError::NonzeroTail));
        }
    }

    #[test]
    fn packed_domains_and_records_reject_unused_bits() {
        let layout = packed(
            Ty::Map(Map::Rec(vec![(
                "m".into(),
                Field {
                    bits: 10,
                    ty: Ty::Dom(Dom {
                        univ: 0,
                        names: vec![true; 3],
                        val: Box::new(Field {
                            bits: 2,
                            ty: Ty::Enum { univ: 0 },
                        }),
                    }),
                },
            )])),
            12,
        )
        .unwrap();
        let decode = |x| layout.try_decode_var(&[x], 0);
        let one = 2 | (2 << 5);
        assert_eq!(
            decode(one),
            Ok(Val::Rec(vec![(
                "m".into(),
                Val::Rec(vec![("b".into(), Val::Str("c".into()))])
            )]))
        );
        for extra in [1 << 3, 1 << 7, 1 << 9, 1 << 11] {
            assert_eq!(decode(one | extra), Err(DecodeError::NonzeroTail));
        }
        let set = packed(Ty::Set { univ: 0, len: 2 }, 3).unwrap();
        assert_eq!(set.try_decode_var(&[4], 0), Err(DecodeError::NonzeroTail));
    }

    #[test]
    fn indices_and_widths_never_wrap_or_truncate() {
        let layout = packed(Ty::Int { lo: 1 }, 64).unwrap();
        assert_eq!(
            layout.try_decode_var(&[u64::MAX], 0),
            Err(DecodeError::Scalar(u64::MAX.into()))
        );
        assert_eq!(
            layout.try_decode_var(&[0], 1),
            Err(DecodeError::Variable(1))
        );
        assert_eq!(
            layout.try_decode_var(&[], 0),
            Err(DecodeError::WordCount {
                expected: 1,
                actual: 0
            })
        );
        for (cap, elem_bits) in [(u64::MAX, 2), (2, u32::MAX), (2, 32)] {
            assert!(
                packed(
                    Ty::Seq {
                        elem: Box::new(Ty::Bool),
                        cap,
                        len_bits: 2,
                        elem_bits
                    },
                    64
                )
                .is_err()
            );
        }
        for atoms in [
            vec![(0, Val::Bool(true)), (0, Val::Bool(false))],
            vec![(2, Val::Bool(true))],
        ] {
            assert!(
                packed(
                    Ty::Var {
                        tag_bits: 1,
                        fields: vec![],
                        atoms
                    },
                    1
                )
                .is_err()
            );
        }
    }

    #[test]
    fn nested_members_compare_size_then_values() {
        let seq = |off| Lay::Sequence {
            len: pos(0, off, 2),
            elems: vec![
                Lay::Leaf {
                    at: pos(0, off + 2, 2),
                    ty: Ty::Int { lo: 0 },
                },
                Lay::Leaf {
                    at: pos(0, off + 4, 2),
                    ty: Ty::Int { lo: 0 },
                },
            ],
        };
        let layout = Layout::new(
            1,
            vec![Var {
                name: "s".into(),
                lay: Lay::Members {
                    count: pos(0, 0, 2),
                    elems: vec![seq(2), seq(8)],
                },
            }],
            vec![],
            vec![],
        )
        .unwrap();
        let short = 1 | (2 << 2);
        let long = 2 | (1 << 2) | (3 << 4);
        let words = |a: u64, b: u64| [2 | (a << 2) | (b << 8)];
        assert_eq!(
            layout.try_decode(&words(short, long)).unwrap(),
            [(
                "s",
                Val::Set(vec![
                    Val::Seq(vec![Val::Int(2)]),
                    Val::Seq(vec![Val::Int(1), Val::Int(3)])
                ])
            )]
        );
        assert!(layout.try_decode(&words(long, short)).is_err());
        assert!(layout.try_decode(&words(short, 1 | (1 << 2))).is_err());
    }

    fn pos(word: usize, off: u32, width: u32) -> Pos {
        Pos { word, off, width }
    }

    #[test]
    fn placed_elements_reject_unused_storage_and_invalid_counts() {
        let elems = [0, 2].map(|off| Lay::Leaf {
            at: pos(1, off, 2),
            ty: Ty::Range { lo: 1, hi: 3 },
        });
        let count = pos(0, 61, 2);
        for (lay, expected) in [
            (
                Lay::Sequence {
                    len: count,
                    elems: elems.to_vec(),
                },
                Val::Seq(vec![Val::Int(2)]),
            ),
            (
                Lay::Members {
                    count,
                    elems: elems.to_vec(),
                },
                Val::Set(vec![Val::Int(2)]),
            ),
        ] {
            let layout = Layout::new(
                2,
                vec![Var {
                    name: "x".into(),
                    lay,
                }],
                vec![],
                vec![],
            )
            .unwrap();
            let one = 1 << 61;
            assert_eq!(layout.try_decode(&[one, 1]).unwrap(), [("x", expected)]);
            for state in [[one, 5], [one, 3], [3 << 61, 0], [one | (1 << 63), 1]] {
                assert_eq!(layout.decode_var(&state, 0), None);
            }
        }
    }

    #[test]
    fn decodes_every_kind_of_leaf() {
        let procs = vec![Val::Model("p1".into()), Val::Model("p2".into())];
        let vars = vec![
            Var {
                name: "x".into(),
                lay: Lay::Leaf {
                    at: pos(0, 0, 3),
                    ty: Ty::Int { lo: -2 },
                },
            },
            Var {
                name: "who".into(),
                lay: Lay::Leaf {
                    at: pos(0, 3, 1),
                    ty: Ty::Enum { univ: 0 },
                },
            },
            // <<p2, p1>>: a length of 2 bits, then two 1-bit elements
            Var {
                name: "q".into(),
                lay: Lay::Leaf {
                    at: pos(0, 4, 4),
                    ty: Ty::Seq {
                        elem: Box::new(Ty::Enum { univ: 0 }),
                        cap: 2,
                        len_bits: 2,
                        elem_bits: 1,
                    },
                },
            },
            Var {
                name: "r".into(),
                lay: Lay::Map(Map::Fun(vec![
                    (
                        Val::Model("p1".into()),
                        Lay::Leaf {
                            at: pos(1, 0, 1),
                            ty: Ty::Bool,
                        },
                    ),
                    (
                        Val::Model("p2".into()),
                        Lay::Set {
                            univ: 0,
                            chunks: vec![pos(1, 1, 2)],
                        },
                    ),
                ])),
            },
            // a message with a tag of 1 bit: shape 0 has `a`, shape 1 has `a` and `b`
            Var {
                name: "m".into(),
                lay: Lay::Leaf {
                    at: pos(1, 3, 4),
                    ty: Ty::Var {
                        tag_bits: 1,
                        fields: vec![
                            VarField {
                                name: "a".into(),
                                shapes: vec![0, 1],
                                bits: 2,
                                ty: Ty::Int { lo: 0 },
                            },
                            VarField {
                                name: "b".into(),
                                shapes: vec![1],
                                bits: 1,
                                ty: Ty::Bool,
                            },
                        ],
                        atoms: vec![],
                    },
                },
            },
        ];
        let l = Layout::new(2, vars, vec!["Step".into()], vec![procs]).unwrap();
        // x = 5 - 2, who = p2, q = len 2 then p2 (1), p1 (0)
        let w0 = 5 | (1 << 3) | ((2 | (1 << 2)) << 4);
        // r[p1] = TRUE, r[p2] = {p2}; m = tag 1, a = 3, b = TRUE
        let w1 = 1 | (0b10 << 1) | ((1 | (3 << 1) | (1 << 3)) << 3);
        assert_eq!(
            l.fmt_state(&[w0, w1]),
            "/\\ x = 3\n/\\ who = p2\n/\\ q = <<p2, p1>>\n/\\ r = (p1 :> TRUE @@ p2 :> {p2})\n/\\ m = [a |-> 3, b |-> TRUE]"
        );
        assert_eq!(l.slot_name(0), "Step");
        assert_eq!(l.slot_name(7), "Next");
    }

    #[test]
    fn maps_decode_as_their_domain_prints() {
        // keys 2, z, 1: a domain of 1..n prints as a sequence, any other as pairs
        let keys = vec![Val::Int(2), Val::Model("z".into()), Val::Int(1)];
        let names = vec![Val::Str("a".into()), Val::Str("b".into())];
        let vars = vec![
            Var {
                name: "m".into(),
                lay: Lay::Leaf {
                    at: pos(0, 0, 9),
                    ty: Ty::Dom(Dom {
                        univ: 0,
                        names: vec![false; 3],
                        val: Box::new(Field {
                            bits: 2,
                            ty: Ty::Int { lo: 0 },
                        }),
                    }),
                },
            },
            Var {
                name: "r".into(),
                lay: Lay::Dom {
                    dom: Dom {
                        univ: 1,
                        names: vec![true; 2],
                        val: Ty::Bool,
                    },
                    chunks: vec![pos(0, 9, 2)],
                    vals: vec![pos(0, 11, 1), pos(0, 12, 1)],
                },
            },
            Var {
                name: "x".into(),
                lay: Lay::Dom {
                    dom: Dom {
                        univ: 2,
                        names: vec![false, true],
                        val: Ty::Bool,
                    },
                    chunks: vec![pos(0, 13, 2)],
                    vals: vec![pos(0, 15, 1), pos(0, 16, 1)],
                },
            },
        ];
        // a record only where every key in the domain is a name
        let mixed = vec![Val::Int(0), Val::Str("a".into())];
        let l = Layout::new(1, vars, vec![], vec![keys, names, mixed]).unwrap();
        // m: domain {2, 1} (bits 0 and 2), m[2] = 3, m[1] = 1; r: domain {b}, r.b = TRUE;
        // x: domain {"a"}, x.a = TRUE
        let seq = 0b101 | (3 << 3) | (1 << 7) | (0b10 << 9) | (1 << 12) | (0b10 << 13) | (1 << 16);
        assert_eq!(
            l.fmt_state(&[seq]),
            "/\\ m = <<1, 3>>\n/\\ r = [b |-> TRUE]\n/\\ x = [a |-> TRUE]"
        );
        // m: domain {2, z}, m[2] = 2, m[z] = 0; r: empty, which prints as a sequence; x:
        // domain {0, "a"}, x[0] = TRUE
        let fun = 0b011 | (2 << 3) | (0b11 << 13) | (1 << 15);
        assert_eq!(
            l.fmt_state(&[fun]),
            "/\\ m = (2 :> 2 @@ z :> 0)\n/\\ r = <<>>\n/\\ x = (0 :> TRUE @@ \"a\" :> FALSE)"
        );
        // m: domain {2} alone is no 1..n
        assert_eq!(
            l.fmt_state(&[0b001 | (1 << 3)]),
            "/\\ m = (2 :> 1)\n/\\ r = <<>>\n/\\ x = <<>>"
        );
    }

    #[test]
    fn a_map_with_a_value_at_an_absent_key_is_malformed() {
        let vars = vec![Var {
            name: "m".into(),
            lay: Lay::Dom {
                dom: Dom {
                    univ: 0,
                    names: vec![false; 2],
                    val: Ty::Int { lo: 1 },
                },
                // one bit more than the keys need
                chunks: vec![pos(0, 0, 3)],
                vals: vec![pos(0, 3, 2), pos(0, 5, 2)],
            },
        }];
        let keys = vec![
            Val::Int(4),
            Val::Seq(vec![Val::Int(1), Val::Str("a".into())]),
        ];
        let l = Layout::new(1, vars, vec![], vec![keys.clone()]).unwrap();
        // domain {4}, m[4] = 3
        let good = 0b01 | (2 << 3);
        assert_eq!(
            l.try_decode_var(&[good], 0),
            Ok(Val::Fun(vec![(keys[0].clone(), Val::Int(3))]))
        );
        // the tuple is absent and still has a value, a state no packing gives
        assert_eq!(
            l.try_decode_var(&[good | (1 << 5)], 0),
            Err(DecodeError::NonzeroTail)
        );
        // a presence bit past the last key
        assert_eq!(
            l.try_decode_var(&[good | (1 << 2)], 0),
            Err(DecodeError::NonzeroTail)
        );
        assert_eq!(l.try_decode_var(&[0], 0), Ok(Val::Seq(vec![])));
    }

    #[test]
    fn wide_sequences_read_both_words() {
        let vars = vec![Var {
            name: "s".into(),
            lay: Lay::Wide {
                parts: vec![pos(0, 0, 64), pos(1, 0, 8)],
                ty: Ty::Seq {
                    elem: Box::new(Ty::Int { lo: 0 }),
                    cap: 8,
                    len_bits: 4,
                    elem_bits: 8,
                },
            },
        }];
        let l = Layout::new(2, vars, vec![], vec![]).unwrap();
        // 8 elements of 8 bits: the eighth (99) straddles the two words
        let mut raw: u128 = 8;
        for i in 0..8u128 {
            raw |= (10 + i) << (4 + 8 * i);
        }
        raw = (raw & !(0xffu128 << 60)) | (99u128 << 60);
        let st = [raw as u64, (raw >> 64) as u64];
        assert_eq!(l.fmt_state(&st), "s = <<10, 11, 12, 13, 14, 15, 16, 99>>");
        assert_eq!(
            l.try_decode_var(&[st[0], st[1] | 0x80], 0),
            Err(DecodeError::NonzeroTail)
        );
    }

    #[test]
    fn sequences_past_two_words_read_each_word() {
        let seq = |cap| Ty::Seq {
            elem: Box::new(Ty::Int { lo: 0 }),
            cap,
            len_bits: 5,
            elem_bits: 10,
        };
        let wide = |cap| {
            let vars = vec![Var {
                name: "s".into(),
                lay: Lay::Wide {
                    parts: vec![pos(0, 0, 64), pos(1, 0, 64), pos(2, 0, 64), pos(3, 0, 13)],
                    ty: seq(cap),
                },
            }];
            Layout::new(4, vars, vec![], vec![])
        };
        // 20 elements of 10 bits after a 5-bit length: element k sits at bit 5 + 10 * k,
        // so elements 5, 11 and 18 straddle a word boundary
        let mut st = [0u64; 4];
        let mut put = |at: u32, x: u64| {
            let (i, off) = ((at / 64) as usize, at % 64);
            st[i] |= x << off;
            if off > 54 {
                st[i + 1] |= x >> (64 - off);
            }
        };
        put(0, 20);
        for k in 0..20 {
            put(5 + 10 * k, 1000 - u64::from(k));
        }
        let l = wide(20).unwrap();
        let want: Vec<String> = (0..20).map(|k| (1000 - k).to_string()).collect();
        assert_eq!(l.fmt_state(&st), format!("s = <<{}>>", want.join(", ")));
        // 21 such elements need 215 bits, past the 205 the parts hold
        assert!(wide(21).is_err());
    }

    #[test]
    fn refuses_positions_outside_the_state() {
        let bad = |lay| {
            Layout::new(
                1,
                vec![Var {
                    name: "v".into(),
                    lay,
                }],
                vec![],
                vec![],
            )
        };
        assert!(
            bad(Lay::Leaf {
                at: pos(1, 0, 1),
                ty: Ty::Bool
            })
            .is_err()
        );
        assert!(
            bad(Lay::Leaf {
                at: pos(0, 60, 8),
                ty: Ty::Bool
            })
            .is_err()
        );
        assert!(
            bad(Lay::Leaf {
                at: pos(0, 0, 1),
                ty: Ty::Enum { univ: 0 }
            })
            .is_err()
        );
        // a sparse set's key part must lie inside its one-word key and member
        let sparse = |key_off, off| Lay::Sparse {
            count: pos(0, 0, 2),
            slots: vec![pos(0, 2, 8)],
            key: vec![KeyPart {
                key_off,
                off,
                width: 8,
                set: true,
            }],
            ty: Ty::Int { lo: 0 },
        };
        assert!(bad(sparse(0, 0)).is_ok());
        let e = bad(sparse(60, 0)).unwrap_err();
        assert!(
            matches!(e, DecodeError::Layout(ref why) if why.contains("key part")),
            "{e}"
        );
        assert!(bad(sparse(0, 57)).is_err());
        // a 32-bit length over one-bit elements would decode billions of them
        let e = bad(Lay::Leaf {
            at: pos(0, 0, 32),
            ty: Ty::Seq {
                elem: Box::new(Ty::Bool),
                cap: u64::from(u32::MAX),
                len_bits: 32,
                elem_bits: 1,
            },
        })
        .unwrap_err();
        assert!(
            matches!(e, DecodeError::Layout(ref why) if why.contains("a sequence needs more than 128 bits")),
            "{e}"
        );
        // elements of one value take no bits, so a long queue of them fits in its length
        let ticks = Lay::Leaf {
            at: pos(0, 0, 8),
            ty: Ty::Seq {
                elem: Box::new(Ty::Bool),
                cap: 128,
                len_bits: 8,
                elem_bits: 0,
            },
        };
        assert!(bad(ticks).is_ok());
        let json = r#"{"words":1,"vars":[{"name":"v","lay":{"Leaf":{"at":{"word":2,"off":0,"width":1},"ty":"Bool"}}}],"slots":[],"univs":[]}"#;
        let e = serde_json::from_str::<Layout>(json)
            .unwrap_err()
            .to_string();
        assert!(e.contains("outside a 1-word state"), "{e}");
    }

    #[test]
    fn wide_range_addition_overflow_returns_none() {
        let layout = Layout::new(
            2,
            vec![Var {
                name: "x".into(),
                lay: Lay::Wide {
                    parts: vec![pos(0, 0, 64), pos(1, 0, 64)],
                    ty: Ty::Range { lo: 1, hi: 10 },
                },
            }],
            vec![],
            vec![],
        )
        .unwrap();
        assert_eq!(layout.try_decode(&[u64::MAX, i64::MAX as u64]).ok(), None);
        assert_eq!(layout.try_decode(&[u64::MAX, u64::MAX]).ok(), None);
        assert_eq!(layout.try_decode(&[0, 0]).unwrap(), [("x", Val::Int(1))]);
    }

    #[test]
    fn sparse_keys_and_placed_elements_require_the_same_order_and_zero_tail() {
        let count = pos(0, 0, 2);
        let slots = vec![pos(1, 62, 2), pos(2, 0, 2)];
        let ty = Ty::Range { lo: 1, hi: 3 };
        let elems = slots
            .iter()
            .map(|&at| Lay::Leaf { at, ty: ty.clone() })
            .collect();
        let key = vec![KeyPart {
            key_off: 0,
            off: 0,
            width: 2,
            set: false,
        }];
        for lay in [
            Lay::Members { count, elems },
            Lay::Sparse {
                count,
                slots,
                key,
                ty,
            },
        ] {
            let layout = Layout::new(
                3,
                vec![Var {
                    name: "s".into(),
                    lay,
                }],
                vec![],
                vec![],
            )
            .unwrap();
            let decode = |n, x: u64, y| layout.try_decode_var(&[n, x << 62, y], 0);
            assert_eq!(
                decode(2, 0, 2),
                Ok(Val::Set(vec![Val::Int(1), Val::Int(3)]))
            );
            assert_eq!(decode(1, 0, 1), Err(DecodeError::NonzeroTail));
            assert_eq!(decode(2, 1, 1), Err(DecodeError::MemberOrder));
            assert_eq!(decode(2, 2, 1), Err(DecodeError::MemberOrder));
            assert_eq!(decode(2, 0, 3), Err(DecodeError::Scalar(3)));
            assert_eq!(
                decode(3, 0, 0),
                Err(DecodeError::Length {
                    count: 3,
                    capacity: 2
                })
            );
        }
    }

    #[test]
    fn members_rejects_duplicate_decoded_elements() {
        let layout = Layout::new(
            1,
            vec![Var {
                name: "s".into(),
                lay: Lay::Members {
                    count: pos(0, 0, 2),
                    elems: vec![
                        Lay::Leaf {
                            at: pos(0, 2, 2),
                            ty: Ty::Range { lo: 1, hi: 3 },
                        },
                        Lay::Leaf {
                            at: pos(0, 4, 2),
                            ty: Ty::Range { lo: 1, hi: 3 },
                        },
                    ],
                },
            }],
            vec![],
            vec![],
        )
        .unwrap();
        // count = 2, elem0 = 1 (value 2), elem1 = 1 (value 2) -> duplicate member rejected
        let dup = 2u64 | (1u64 << 2) | (1u64 << 4);
        assert!(layout.try_decode(&[dup]).is_err());
        // count = 2, elem0 = 2 (value 3), elem1 = 0 (value 1) -> out-of-order members rejected
        let reversed = 2u64 | (2u64 << 2);
        assert!(layout.try_decode(&[reversed]).is_err());
        // count = 2, elem0 = 0 (value 1), elem1 = 2 (value 3) -> strictly ascending accepted
        let distinct = 2u64 | (2u64 << 4);
        assert_eq!(
            layout.try_decode(&[distinct]).unwrap(),
            [("s", Val::Set(vec![Val::Int(1), Val::Int(3)]))]
        );

        let enum_layout = Layout::new(
            1,
            vec![Var {
                name: "s".into(),
                lay: Lay::Members {
                    count: pos(0, 0, 2),
                    elems: vec![
                        Lay::Leaf {
                            at: pos(0, 2, 2),
                            ty: Ty::Enum { univ: 0 },
                        },
                        Lay::Leaf {
                            at: pos(0, 4, 2),
                            ty: Ty::Enum { univ: 0 },
                        },
                    ],
                },
            }],
            vec![],
            vec![vec![Val::Model("a".into()), Val::Model("b".into())]],
        )
        .unwrap();
        let reversed_enum = 2u64 | (1u64 << 2);
        assert!(enum_layout.try_decode(&[reversed_enum]).is_err());
        let ordered_enum = 2u64 | (1u64 << 4);
        assert_eq!(
            enum_layout.try_decode(&[ordered_enum]).unwrap(),
            [(
                "s",
                Val::Set(vec![Val::Model("a".into()), Val::Model("b".into())])
            )]
        );
    }

    #[test]
    fn members_with_interned_handles_require_arena_and_strict_order() {
        let layout = Layout::new(
            2,
            vec![Var {
                name: "s".into(),
                lay: Lay::Members {
                    count: pos(0, 0, 2),
                    elems: vec![
                        Lay::Leaf {
                            at: pos(0, 2, 32),
                            ty: Ty::Handle,
                        },
                        Lay::Leaf {
                            at: pos(1, 0, 32),
                            ty: Ty::Handle,
                        },
                    ],
                },
            }],
            vec![],
            vec![vec![Val::Str("a".into()), Val::Str("b".into())]],
        )
        .unwrap();
        assert!(layout.uses_intern());
        let arena = |id: u32| match id {
            1 => Some(Val::Str("a".into())),
            2 => Some(Val::Str("b".into())),
            3 => Some(Val::Str("unknown".into())),
            _ => None,
        };
        let state = |n: u64, h0: u64, h1: u64| [n | (h0 << 2), h1];
        assert_eq!(
            layout.try_decode_var(&state(1, 1, 0), 0),
            Err(DecodeError::MissingArena)
        );
        assert_eq!(
            layout.try_decode_var_with(&state(1, 9, 0), 0, &arena),
            Err(DecodeError::InvalidHandle(9))
        );
        assert_eq!(
            layout.try_decode_var_with(&state(2, 1, 2), 0, &arena),
            Ok(Val::Set(vec![Val::Str("a".into()), Val::Str("b".into())]))
        );
        // reversed, duplicate, and strings outside any shared universe are rejected
        for bad in [state(2, 2, 1), state(2, 1, 1), state(2, 1, 3)] {
            assert_eq!(
                layout.try_decode_var_with(&bad, 0, &arena),
                Err(DecodeError::MemberOrder)
            );
        }
    }
}

#[cfg(kani)]
#[path = "../proofs/layout.rs"]
mod kani_layout;
