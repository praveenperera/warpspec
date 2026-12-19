//! The decoders a generated runner reads its kept states through for a counterexample trace,
//! written from the model's [`Layout`]: one function per variable that visits the value
//! [`Layout::decode_var_with`] decodes, call for call, so the runner and every engine that
//! decodes through the layout print a state alike
//!
//! The layout is read through its persisted form, the description the generator writes beside
//! a lowered model, which names every position and universe a decoder reads

use std::fmt::Write as _;

use serde::Deserialize;
use warpspec_trace::Layout;
use warpspec_trace::Val;
use warpspec_trace::layout::{Dom, Field, KeyPart, Lay, Map, Pos, Ty, Var, VarField};

use super::{R, rust_str_lit};

/// The parts of a layout its decoders are written from
#[derive(Deserialize)]
struct Parts {
    vars: Vec<Var>,
    univs: Vec<Vec<Val>>,
}

/// The decoders of `layout`'s variables: `ws_var` (variable `i` of a state, nothing past the
/// last) and the helpers it calls, written to sit in a module that defines `State`, `Kind` and
/// `Visit`. A `Ty::Handle` value is visited through `Visit::handle`, which `handles` says the
/// module's `Visit` has
pub(super) fn decoders(layout: &Layout, handles: bool) -> R<String> {
    let json = serde_json::to_value(layout).map_err(|e| format!("read the state layout: {e}"))?;
    let parts: Parts =
        serde_json::from_value(json).map_err(|e| format!("read the state layout: {e}"))?;
    let mut w = Writer {
        univs: &parts.univs,
        handles,
        out: String::new(),
        next: 0,
    };
    let mut arms = String::new();
    for (i, v) in parts.vars.iter().enumerate() {
        writeln!(
            w.out,
            "/// Decodes variable {}\nfn ws_var{i}<V: Visit>(s: &State, v: &mut V) {{",
            rust_str_lit(&v.name)
        )
        .unwrap();
        w.lay(&v.lay, 1)?;
        w.out.push_str("}\n\n");
        writeln!(arms, "        {i} => ws_var{i}(s, v),").unwrap();
    }
    for (k, u) in parts.univs.iter().enumerate() {
        writeln!(
            w.out,
            "/// Visits member `i` of universe {k}; a code past the universe is no value the encoding writes\nfn ws_univ{k}<V: Visit>(i: u128, v: &mut V) {{\n    match i {{"
        )
        .unwrap();
        for (i, c) in u.iter().enumerate() {
            let mut calls = String::new();
            visit_const(c, &mut calls);
            writeln!(w.out, "        {i} => {{{calls} }}").unwrap();
        }
        w.out
            .push_str("        _ => v.model_value(\"?\"),\n    }\n}\n\n");
    }
    let mut out = String::new();
    writeln!(
        out,
        "/// Decodes variable `i` (an index into `VAR_NAMES`) of `s`\npub fn ws_var<V: Visit>(s: &State, i: usize, v: &mut V) {{\n    match i {{\n{arms}        _ => {{}}\n    }}\n}}\n"
    )
    .unwrap();
    out.push_str(HELPERS);
    out.push_str(&w.out);
    Ok(out)
}

/// The bit readers every decoder calls, as `warpspec_trace::layout` reads bits
const HELPERS: &str = r#"/// Bits `off..off + width` of `x`, 0 for an empty field
fn ws_bits(x: u128, off: u32, width: u32) -> u128 {
    if width == 0 {
        return 0;
    }
    let mask = if width >= 128 {
        u128::MAX
    } else {
        (1u128 << width) - 1
    };
    x.checked_shr(off).unwrap_or(0) & mask
}

/// Bits `off..off + width` of state word `word`
fn ws_leaf(s: &State, word: usize, off: u32, width: u32) -> u128 {
    ws_bits(u128::from(s[word]), off, width)
}

/// Bits `off..off + width` of the words `ws`, low word first, for `width` at most 64; 0 past
/// them
fn ws_words_bits(ws: &[u64], off: u32, width: u32) -> u128 {
    let i = (off / 64) as usize;
    let Some(&lo) = ws.get(i) else { return 0 };
    let hi = ws.get(i + 1).copied().unwrap_or(0);
    ws_bits(u128::from(lo) | (u128::from(hi) << 64), off % 64, width.min(64))
}

/// The offset of element `i` of `elem_bits` bits each after a `len_bits` length, saturating
fn ws_at(len_bits: u32, elem_bits: u32, i: u32) -> u32 {
    elem_bits
        .checked_mul(i)
        .and_then(|o| o.checked_add(len_bits))
        .unwrap_or(u32::MAX)
}

/// A sparse set member's packed bits from its order key: each part `(key_off, off, width,
/// set)` moves `width` key bits to `off`, a bitset's reversed and complemented
fn ws_member_bits(key: &[(u32, u32, u32, bool)], k: u128) -> u128 {
    key.iter().fold(0, |c, &(key_off, off, width, set)| {
        let b = ws_bits(k, key_off, width);
        let b = if set {
            (!b & ws_bits(u128::MAX, 0, width))
                .reverse_bits()
                .checked_shr(128 - width)
                .unwrap_or(0)
        } else {
            b
        };
        c | b << off
    })
}

/// Which of a variable domain's present keys `has` the value keys as a sequence (`Kind::Seq`,
/// over the universe positions `pre` of keys 1, 2, ...), a record (`Kind::Rec`, when every
/// present key is a name) or `k :> v` pairs, as `warpspec_trace::layout` keys a function
fn ws_dom_kind(len: usize, pre: &[usize], names: &[bool], has: &dyn Fn(usize) -> bool) -> Kind {
    let n = (0..len).filter(|&i| has(i)).count();
    if n <= pre.len() && pre[..n].iter().all(|&i| has(i)) {
        Kind::Seq
    } else if (0..len).filter(|&i| has(i)).all(|i| names[i]) {
        Kind::Rec
    } else {
        Kind::Fun
    }
}

"#;

/// Visit calls that rebuild the constant `c`
fn visit_const(c: &Val, out: &mut String) {
    match c {
        Val::Int(i) => write!(out, " v.int({i}i64);").unwrap(),
        Val::Bool(b) => write!(out, " v.boolean({b});").unwrap(),
        Val::Str(s) => write!(out, " v.string({});", rust_str_lit(s)).unwrap(),
        Val::Model(s) => write!(out, " v.model_value({});", rust_str_lit(s)).unwrap(),
        Val::Set(xs) | Val::Seq(xs) => {
            let kind = if matches!(c, Val::Set(_)) {
                "Set"
            } else {
                "Seq"
            };
            write!(out, " v.open(Kind::{kind});").unwrap();
            for x in xs {
                visit_const(x, out);
            }
            out.push_str(" v.close();");
        }
        Val::Rec(fs) => {
            out.push_str(" v.open(Kind::Rec);");
            for (n, x) in fs {
                write!(out, " v.field({});", rust_str_lit(n)).unwrap();
                visit_const(x, out);
            }
            out.push_str(" v.close();");
        }
        Val::Fun(kv) => {
            out.push_str(" v.open(Kind::Fun);");
            for (k, x) in kv {
                visit_const(k, out);
                visit_const(x, out);
            }
            out.push_str(" v.close();");
        }
    }
}

/// A position as the arguments `ws_leaf` takes after the state
fn pos(p: &Pos) -> String {
    format!("{}, {}, {}", p.word, p.off, p.width)
}

/// Writes one variable's decoder body
struct Writer<'a> {
    univs: &'a [Vec<Val>],
    handles: bool,
    out: String,
    /// The next free suffix for a local the body binds
    next: usize,
}

impl Writer<'_> {
    fn fresh(&mut self, base: &str) -> String {
        self.next += 1;
        format!("{base}{}", self.next)
    }

    fn line(&mut self, depth: usize, s: &str) {
        for _ in 0..depth {
            self.out.push_str("    ");
        }
        self.out.push_str(s);
        self.out.push('\n');
    }

    fn univ_len(&self, u: usize) -> R<usize> {
        self.univs
            .get(u)
            .map(Vec::len)
            .ok_or_else(|| format!("the layout names universe {u}, which it does not have"))
    }

    /// The universe positions of keys 1, 2, ..., as far as universe `u` holds them
    fn pre(&self, u: usize) -> R<Vec<usize>> {
        let keys = self
            .univs
            .get(u)
            .ok_or_else(|| format!("the layout names universe {u}, which it does not have"))?;
        let mut pre = Vec::new();
        while let Some(i) = keys
            .iter()
            .position(|k| *k == Val::Int(pre.len() as i64 + 1))
        {
            pre.push(i);
        }
        Ok(pre)
    }

    fn lay(&mut self, lay: &Lay, d: usize) -> R<()> {
        match lay {
            Lay::Leaf { at, ty } => self.ty(ty, &format!("ws_leaf(s, {})", pos(at)), d),
            Lay::Wide { parts, ty } if parts.len() > 2 => {
                let ws = self.fresh("ws");
                let words: Vec<String> = parts
                    .iter()
                    .map(|p| format!("ws_leaf(s, {}) as u64", pos(p)))
                    .collect();
                self.line(
                    d,
                    &format!("let {ws}: [u64; {}] = [{}];", parts.len(), words.join(", ")),
                );
                self.seq(
                    ty,
                    &|off, width| format!("ws_words_bits(&{ws}, {off}, {width})"),
                    d,
                )
            }
            Lay::Wide { parts, ty } => match parts.as_slice() {
                [lo, hi] => self.ty(
                    ty,
                    &format!("ws_leaf(s, {}) | (ws_leaf(s, {}) << 64)", pos(lo), pos(hi)),
                    d,
                ),
                _ => Err("a wide value of fewer than two parts".into()),
            },
            Lay::Set { univ, chunks } => {
                self.univ_len(*univ)?;
                self.line(d, "v.open(Kind::Set);");
                for (c, p) in chunks.iter().enumerate() {
                    let b = self.fresh("b");
                    let i = self.fresh("i");
                    self.line(d, &format!("let {b} = ws_leaf(s, {});", pos(p)));
                    self.line(d, &format!("for {i} in 0..{}u32 {{", p.width));
                    self.line(
                        d + 1,
                        &format!(
                            "if ws_bits({b}, {i}, 1) != 0 {{ ws_univ{univ}({}u128 + u128::from({i}), v); }}",
                            64 * c as u128
                        ),
                    );
                    self.line(d, "}");
                }
                self.line(d, "v.close();");
                Ok(())
            }
            Lay::Sparse {
                count,
                slots,
                key,
                ty,
            } => {
                let (n, p, sl) = (self.fresh("n"), self.fresh("p"), self.fresh("sl"));
                let keys: Vec<String> = key.iter().map(key_part).collect();
                let slots: Vec<String> = slots.iter().map(|q| format!("({})", pos(q))).collect();
                self.line(
                    d,
                    &format!(
                        "let {n} = usize::try_from(ws_leaf(s, {})).unwrap_or(usize::MAX);",
                        pos(count)
                    ),
                );
                self.line(
                    d,
                    &format!(
                        "let {sl}: [(usize, u32, u32); {}] = [{}];",
                        slots.len(),
                        slots.join(", ")
                    ),
                );
                self.line(d, "v.open(Kind::Set);");
                self.line(
                    d,
                    &format!("for &({p}w, {p}o, {p}n) in {sl}.iter().take({n}) {{"),
                );
                let raw = format!(
                    "ws_member_bits(&[{}], ws_leaf(s, {p}w, {p}o, {p}n))",
                    keys.join(", ")
                );
                self.ty(ty, &raw, d + 1)?;
                self.line(d, "}");
                self.line(d, "v.close();");
                Ok(())
            }
            Lay::Sequence { len, elems } | Lay::Members { count: len, elems } => {
                let kind = if matches!(lay, Lay::Sequence { .. }) {
                    "Seq"
                } else {
                    "Set"
                };
                self.line(d, &format!("v.open(Kind::{kind});"));
                if !elems.is_empty() {
                    let n = self.fresh("n");
                    self.line(d, &format!("let {n} = ws_leaf(s, {});", pos(len)));
                    for (i, elem) in elems.iter().enumerate() {
                        self.line(d, &format!("if {n} > {i} {{"));
                        self.lay(elem, d + 1)?;
                        self.line(d, "}");
                    }
                }
                self.line(d, "v.close();");
                Ok(())
            }
            Lay::Map(m) => self.map(m, d, |w, x, d| w.lay(x, d)),
            Lay::Dom { dom, chunks, vals } => {
                let len = self.univ_len(dom.univ)?;
                if dom.names.len() != len || vals.len() < len || chunks.len() * 64 < len {
                    return Err(format!(
                        "a variable domain over {len} keys with {} names, {} values and {} chunks",
                        dom.names.len(),
                        vals.len(),
                        chunks.len()
                    ));
                }
                let ch: Vec<String> = chunks.iter().map(|q| format!("({})", pos(q))).collect();
                let vs: Vec<String> = vals.iter().map(|q| format!("({})", pos(q))).collect();
                let (chv, vsv) = (self.fresh("ch"), self.fresh("vs"));
                self.line(
                    d,
                    &format!(
                        "let {chv}: [(usize, u32, u32); {}] = [{}];",
                        ch.len(),
                        ch.join(", ")
                    ),
                );
                self.line(
                    d,
                    &format!(
                        "let {vsv}: [(usize, u32, u32); {}] = [{}];",
                        vs.len(),
                        vs.join(", ")
                    ),
                );
                let has = format!(
                    "|i: usize| {{ let (w, o, n) = {chv}[i / 64]; ws_bits(ws_leaf(s, w, o, n), (i % 64) as u32, 1) != 0 }}"
                );
                let i = self.fresh("i");
                let val = |w: &mut Self, d: usize| -> R<()> {
                    let q = w.fresh("q");
                    w.line(d, &format!("let {q} = {vsv}[{i}];"));
                    w.ty(&dom.val, &format!("ws_leaf(s, {q}.0, {q}.1, {q}.2)"), d)
                };
                self.dom(&dom.univ, &dom.names, &has, &i, val, d)
            }
        }
    }

    /// Visits the function over universe `univ` whose present keys `has` reads, each key's
    /// value written by `val` with the key's universe index bound to `i`
    fn dom(
        &mut self,
        univ: &usize,
        names: &[bool],
        has: &str,
        i: &str,
        mut val: impl FnMut(&mut Self, usize) -> R<()>,
        d: usize,
    ) -> R<()> {
        let len = self.univ_len(*univ)?;
        let pre: Vec<String> = self.pre(*univ)?.iter().map(usize::to_string).collect();
        let keys: Vec<String> = self.univs[*univ]
            .iter()
            .map(|k| {
                rust_str_lit(&match k {
                    Val::Str(n) => n.clone(),
                    other => other.to_string(),
                })
            })
            .collect();
        let names: Vec<String> = names.iter().map(bool::to_string).collect();
        let (has_v, pre_v, kind) = (self.fresh("has"), self.fresh("pre"), self.fresh("kind"));
        self.line(d, &format!("let {has_v} = {has};"));
        self.line(
            d,
            &format!(
                "let {pre_v}: [usize; {}] = [{}];",
                pre.len(),
                pre.join(", ")
            ),
        );
        self.line(
            d,
            &format!(
                "let {kind} = ws_dom_kind({len}, &{pre_v}, &[{}], &{has_v});",
                names.join(", ")
            ),
        );
        self.line(d, &format!("v.open({kind});"));
        self.line(d, &format!("if {kind} == Kind::Seq {{"));
        self.line(
            d + 1,
            &format!(
                "for &{i} in {pre_v}.iter().take((0..{len}).filter(|&i| {has_v}(i)).count()) {{"
            ),
        );
        val(self, d + 2)?;
        self.line(d + 1, "}");
        self.line(d, "} else {");
        let keys_v = self.fresh("keys");
        self.line(
            d + 1,
            &format!(
                "let {keys_v}: [&'static str; {len}] = [{}];",
                keys.join(", ")
            ),
        );
        self.line(
            d + 1,
            &format!("for {i} in (0..{len}).filter(|&i| {has_v}(i)) {{"),
        );
        self.line(d + 2, &format!("if {kind} == Kind::Rec {{"));
        self.line(d + 3, &format!("v.field({keys_v}[{i}]);"));
        self.line(d + 2, "} else {");
        self.line(d + 3, &format!("ws_univ{univ}({i} as u128, v);"));
        self.line(d + 2, "}");
        val(self, d + 2)?;
        self.line(d + 1, "}");
        self.line(d, "}");
        self.line(d, "v.close();");
        Ok(())
    }

    /// Visits a record, sequence or function with members placed in order, each written by
    /// `member`
    fn map<T>(
        &mut self,
        m: &Map<T>,
        d: usize,
        mut member: impl FnMut(&mut Self, &T, usize) -> R<()>,
    ) -> R<()> {
        match m {
            Map::Seq(xs) => {
                self.line(d, "v.open(Kind::Seq);");
                for x in xs {
                    member(self, x, d)?;
                }
            }
            Map::Rec(xs) => {
                self.line(d, "v.open(Kind::Rec);");
                for (n, x) in xs {
                    self.line(d, &format!("v.field({});", rust_str_lit(n)));
                    member(self, x, d)?;
                }
            }
            Map::Fun(xs) => {
                self.line(d, "v.open(Kind::Fun);");
                for (k, x) in xs {
                    let mut calls = String::new();
                    visit_const(k, &mut calls);
                    self.line(d, calls.trim_start());
                    member(self, x, d)?;
                }
            }
        }
        self.line(d, "v.close();");
        Ok(())
    }

    /// Visits the sequence of type `ty` whose fields `get(off, width)` reads
    fn seq(&mut self, ty: &Ty, get: &dyn Fn(&str, &str) -> String, d: usize) -> R<()> {
        let Ty::Seq {
            elem,
            cap,
            len_bits,
            elem_bits,
        } = ty
        else {
            return Err("a wide value that is not a sequence".into());
        };
        let (n, i) = (self.fresh("n"), self.fresh("i"));
        self.line(
            d,
            &format!(
                "let {n} = {}.min({cap}u128) as u32;",
                get("0", &len_bits.to_string())
            ),
        );
        self.line(d, "v.open(Kind::Seq);");
        self.line(d, &format!("for {i} in 0..{n} {{"));
        let raw = get(
            &format!("ws_at({len_bits}, {elem_bits}, {i})"),
            &elem_bits.to_string(),
        );
        self.ty(elem, &raw, d + 1)?;
        self.line(d, "}");
        self.line(d, "v.close();");
        Ok(())
    }

    /// Visits the value of type `ty` whose bits `raw` (a `u128` expression) holds
    fn ty(&mut self, ty: &Ty, raw: &str, d: usize) -> R<()> {
        let r = self.fresh("r");
        self.line(d, &format!("let {r}: u128 = {raw};"));
        match ty {
            Ty::Handle => {
                if !self.handles {
                    return Err(
                        "a state value held as an interned handle, in a model with no arena".into(),
                    );
                }
                self.line(d, &format!("v.handle({r} as u32);"));
            }
            // the layout adds in i64 with wrapping
            Ty::Int { lo } | Ty::Range { lo, .. } => self.line(
                d,
                &format!("v.int(({r} as u64 as i64).wrapping_add({lo}i64));"),
            ),
            Ty::Bool => self.line(d, &format!("v.boolean({r} != 0);")),
            Ty::Enum { univ } => {
                self.univ_len(*univ)?;
                self.line(d, &format!("ws_univ{univ}({r}, v);"));
            }
            Ty::Set { univ, len } => {
                self.univ_len(*univ)?;
                let i = self.fresh("i");
                self.line(d, "v.open(Kind::Set);");
                self.line(
                    d,
                    &format!(
                        "for {i} in 0..{len}u32 {{ if ws_bits({r}, {i}, 1) != 0 {{ ws_univ{univ}(u128::from({i}), v); }} }}"
                    ),
                );
                self.line(d, "v.close();");
            }
            Ty::Seq { .. } => {
                let r = r.clone();
                self.seq(
                    ty,
                    &move |off, width| format!("ws_bits({r}, {off}, {width})"),
                    d,
                )?;
            }
            Ty::Var {
                tag_bits,
                fields,
                atoms,
            } => self.variant(&r, *tag_bits, fields, atoms, d)?,
            Ty::Map(m) => {
                let mut off = 0u32;
                self.map(m, d, |w, f: &Field, d| {
                    let raw = format!("ws_bits({r}, {off}, {})", f.bits);
                    off = off.saturating_add(f.bits);
                    w.ty(&f.ty, &raw, d)
                })?;
            }
            Ty::Dom(dm) => self.ty_dom(&r, dm, d)?,
        }
        Ok(())
    }

    fn variant(
        &mut self,
        r: &str,
        tag_bits: u32,
        fields: &[VarField],
        atoms: &[(u64, Val)],
        d: usize,
    ) -> R<()> {
        let k = self.fresh("k");
        self.line(d, &format!("let {k} = ws_bits({r}, 0, {tag_bits});"));
        // the first atom of the tag wins, as the layout finds it
        let mut seen = std::collections::HashSet::new();
        for (i, c) in atoms {
            if !seen.insert(*i) {
                continue;
            }
            let mut calls = String::new();
            visit_const(c, &mut calls);
            self.line(d, &format!("if {k} == {i}u128 {{{calls} }} else"));
        }
        self.line(d, "{");
        let d = d + 1;
        self.line(d, "v.open(Kind::Rec);");
        let mut off = tag_bits;
        for f in fields {
            let shapes: Vec<String> = f.shapes.iter().map(|s| format!("{k} == {s}u128")).collect();
            if !shapes.is_empty() {
                self.line(d, &format!("if {} {{", shapes.join(" || ")));
                self.line(d + 1, &format!("v.field({});", rust_str_lit(&f.name)));
                let raw = format!("ws_bits({r}, {off}, {})", f.bits);
                self.ty(&f.ty, &raw, d + 1)?;
                self.line(d, "}");
            }
            off = off.saturating_add(f.bits);
        }
        self.line(d, "v.close();");
        self.line(d - 1, "}");
        Ok(())
    }

    fn ty_dom(&mut self, r: &str, dm: &Dom<Box<Field>>, d: usize) -> R<()> {
        let len = self.univ_len(dm.univ)?;
        if dm.names.len() != len {
            return Err(format!(
                "a map over {len} keys with {} name flags",
                dm.names.len()
            ));
        }
        let has = format!("|i: usize| ws_bits({r}, i as u32, 1) != 0");
        let i = self.fresh("i");
        let n = len as u32;
        let (bits, ty) = (dm.val.bits, &dm.val.ty);
        let val = |w: &mut Self, d: usize| -> R<()> {
            let raw = format!(
                "ws_bits({r}, {bits}u32.checked_mul({i} as u32).and_then(|o| o.checked_add({n})).unwrap_or(u32::MAX), {bits})"
            );
            w.ty(ty, &raw, d)
        };
        self.dom(&dm.univ, &dm.names, &has, &i, val, d)
    }
}

/// A sparse key part as `ws_member_bits` takes it
fn key_part(p: &KeyPart) -> String {
    format!("({}, {}, {}, {})", p.key_off, p.off, p.width, p.set)
}
