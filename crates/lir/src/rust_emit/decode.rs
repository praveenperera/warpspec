//! Standalone models embed the trace reader and a literal copy of its checked descriptors.
//! Only the visitor adapter is runner-specific; no bit arithmetic belongs here

use warpspec_trace::layout::{Field, Lay, Map, Pos, READER_SOURCE, Ty};
use warpspec_trace::{Layout, Val};

use super::{R, rust_str_lit};

/// Embed the checked layout without making a standalone model depend on serde or the host
pub(super) fn decoders(layout: &Layout, handles: bool) -> R<String> {
    let writer = Writer { handles };
    let vars = list(layout.variables(), |v| {
        Ok(format!(
            "Var {{ name: {}, lay: {} }}",
            rust_str_lit(&v.name),
            writer.lay(&v.lay)?
        ))
    })?;
    let univs = list(layout.universes(), |u| list(u, value))?;
    let masks = layout
        .masks()
        .iter()
        .map(|(i, mask)| format!("({i}, {mask})"))
        .collect::<Vec<_>>()
        .join(",");
    let (variant, visit, resolver) = if handles {
        (
            "Interned(Vec<super::Op>),",
            "Val::Interned(ops) => super::replay(ops, v),",
            "Some(&|id| super::resolve(id).ok().map(Val::Interned))",
        )
    } else {
        ("", "", "None")
    };
    let words = layout.words();
    Ok(format!(
        r#"pub use packed::DecodeError;

mod packed {{
    use super::{{Kind, State, Visit}};
    use std::collections::BTreeMap;
    use std::sync::OnceLock;

    {READER_SOURCE}
    layout_types!(&'static str;;);

    struct Layout {{
        words: usize,
        vars: Vec<Var>,
        univs: Vec<Vec<Val>>,
        masks: BTreeMap<usize, u64>,
    }}

    // every handle must resolve before even the first field reaches the visitor
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub enum Val {{
        Int(i64), Bool(bool), Str(&'static str), Model(&'static str), {variant}
        Seq(Vec<Val>), Set(Vec<Val>), Rec(Vec<(&'static str, Val)>), Fun(Vec<(Val, Val)>),
    }}

    impl Val {{
        fn visit(self, v: &mut impl Visit) {{
            match self {{
                Val::Int(x) => v.int(x),
                Val::Bool(x) => v.boolean(x),
                Val::Str(x) => v.string(x),
                Val::Model(x) => v.model_value(x),
                {visit}
                Val::Seq(xs) => {{
                    v.open(Kind::Seq);
                    for x in xs {{ x.visit(v); }}
                    v.close();
                }}
                Val::Set(xs) => {{
                    v.open(Kind::Set);
                    for x in xs {{ x.visit(v); }}
                    v.close();
                }}
                Val::Rec(xs) => {{
                    v.open(Kind::Rec);
                    for (k, x) in xs {{ v.field(k); x.visit(v); }}
                    v.close();
                }}
                Val::Fun(xs) => {{
                    v.open(Kind::Fun);
                    for (k, x) in xs {{ k.visit(v); x.visit(v); }}
                    v.close();
                }}
            }}
        }}
    }}

    pub(super) fn read(s: &State, i: usize, v: &mut impl Visit) -> Result<(), DecodeError> {{
        static LAYOUT: OnceLock<Layout> = OnceLock::new();
        let layout = LAYOUT.get_or_init(|| Layout {{
            words: {words},
            vars: {vars},
            univs: {univs},
            masks: BTreeMap::from([{masks}]),
        }});
        layout.read_var(s, i, {resolver})?.visit(v);
        Ok(())
    }}
}}
"#
    ))
}

fn list<T>(xs: &[T], f: impl Fn(&T) -> R<String>) -> R<String> {
    let items = xs.iter().map(f).collect::<R<Vec<_>>>()?.join(",");
    Ok(format!("vec![{items}]"))
}

fn value(x: &Val) -> R<String> {
    Ok(match x {
        Val::Int(n) => format!("Val::Int({n})"),
        Val::Bool(b) => format!("Val::Bool({b})"),
        Val::Str(s) => format!("Val::Str({})", rust_str_lit(s)),
        Val::Model(s) => format!("Val::Model({})", rust_str_lit(s)),
        Val::Seq(xs) => format!("Val::Seq({})", list(xs, value)?),
        Val::Set(xs) => format!("Val::Set({})", list(xs, value)?),
        Val::Rec(xs) => format!("Val::Rec({})", record(xs, value)?),
        Val::Fun(xs) => format!("Val::Fun({})", function(xs, value)?),
    })
}

fn record<T>(xs: &[(String, T)], f: impl Fn(&T) -> R<String>) -> R<String> {
    list(xs, |(n, x)| Ok(format!("({}, {})", rust_str_lit(n), f(x)?)))
}

fn function<T>(xs: &[(Val, T)], f: impl Fn(&T) -> R<String>) -> R<String> {
    list(xs, |(k, x)| Ok(format!("({}, {})", value(k)?, f(x)?)))
}

fn map<T>(m: &Map<T>, f: impl Fn(&T) -> R<String>) -> R<String> {
    Ok(match m {
        Map::Seq(xs) => format!("Map::Seq({})", list(xs, f)?),
        Map::Rec(xs) => format!("Map::Rec({})", record(xs, f)?),
        Map::Fun(xs) => format!("Map::Fun({})", function(xs, f)?),
    })
}

fn pos(p: &Pos) -> String {
    let Pos { word, off, width } = p;
    format!("Pos {{ word: {word}, off: {off}, width: {width} }}")
}

fn positions(ps: &[Pos]) -> String {
    format!("vec![{}]", ps.iter().map(pos).collect::<Vec<_>>().join(","))
}

struct Writer {
    handles: bool,
}

impl Writer {
    fn field(&self, f: &Field) -> R<String> {
        Ok(format!(
            "Field {{ bits: {}, ty: {} }}",
            f.bits,
            self.ty(&f.ty)?
        ))
    }

    fn ty(&self, ty: &Ty) -> R<String> {
        Ok(match ty {
            Ty::Handle if !self.handles => {
                return Err(
                    "a state value held as an interned handle, in a model with no arena".into(),
                );
            }
            Ty::Handle => "Ty::Handle".into(),
            Ty::Bool => "Ty::Bool".into(),
            Ty::Int { lo } => format!("Ty::Int {{ lo: {lo} }}"),
            Ty::Range { lo, hi } => format!("Ty::Range {{ lo: {lo}, hi: {hi} }}"),
            Ty::Enum { univ } => format!("Ty::Enum {{ univ: {univ} }}"),
            Ty::Set { univ, len } => format!("Ty::Set {{ univ: {univ}, len: {len} }}"),
            Ty::Seq {
                elem,
                cap,
                len_bits,
                elem_bits,
            } => format!(
                "Ty::Seq {{ elem: Box::new({}), cap: {cap}, len_bits: {len_bits}, elem_bits: {elem_bits} }}",
                self.ty(elem)?
            ),
            Ty::Map(m) => format!("Ty::Map({})", map(m, |x| self.field(x))?),
            Ty::Dom(d) => format!(
                "Ty::Dom(Dom {{ univ: {}, names: vec!{:?}, val: Box::new({}) }})",
                d.univ,
                d.names,
                self.field(&d.val)?
            ),
            Ty::Var {
                tag_bits,
                fields,
                atoms,
            } => {
                let fields = list(fields, |f| {
                    Ok(format!(
                        "VarField {{ name: {}, shapes: vec!{:?}, bits: {}, ty: {} }}",
                        rust_str_lit(&f.name),
                        f.shapes,
                        f.bits,
                        self.ty(&f.ty)?
                    ))
                })?;
                let atoms = list(atoms, |(tag, v)| Ok(format!("({tag}, {})", value(v)?)))?;
                format!("Ty::Var {{ tag_bits: {tag_bits}, fields: {fields}, atoms: {atoms} }}")
            }
        })
    }

    fn lay(&self, lay: &Lay) -> R<String> {
        Ok(match lay {
            Lay::Leaf { at, ty } => {
                format!("Lay::Leaf {{ at: {}, ty: {} }}", pos(at), self.ty(ty)?)
            }
            Lay::Wide { parts, ty } => format!(
                "Lay::Wide {{ parts: {}, ty: {} }}",
                positions(parts),
                self.ty(ty)?
            ),
            Lay::Set { univ, chunks } => {
                format!("Lay::Set {{ univ: {univ}, chunks: {} }}", positions(chunks))
            }
            Lay::Sparse {
                count,
                slots,
                key,
                ty,
            } => {
                let key = list(key, |p| {
                    Ok(format!(
                        "KeyPart {{ key_off: {}, off: {}, width: {}, set: {} }}",
                        p.key_off, p.off, p.width, p.set
                    ))
                })?;
                format!(
                    "Lay::Sparse {{ count: {}, slots: {}, key: {key}, ty: {} }}",
                    pos(count),
                    positions(slots),
                    self.ty(ty)?
                )
            }
            Lay::Map(m) => format!("Lay::Map({})", map(m, |x| self.lay(x))?),
            Lay::Sequence { len, elems } => format!(
                "Lay::Sequence {{ len: {}, elems: {} }}",
                pos(len),
                list(elems, |x| self.lay(x))?
            ),
            Lay::Members { count, elems } => format!(
                "Lay::Members {{ count: {}, elems: {} }}",
                pos(count),
                list(elems, |x| self.lay(x))?
            ),
            Lay::Dom { dom, chunks, vals } => format!(
                "Lay::Dom {{ dom: Dom {{ univ: {}, names: vec!{:?}, val: {} }}, chunks: {}, vals: {} }}",
                dom.univ,
                dom.names,
                self.ty(&dom.val)?,
                positions(chunks),
                positions(vals)
            ),
        })
    }
}
