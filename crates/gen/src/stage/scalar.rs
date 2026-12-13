//! Closed scalar vocabulary at the staging boundary, before model rendering
use super::temp::{self, Temp};
use std::{cell::RefCell, collections::HashMap};
use warpspec_lir::ir::{BinOp, Int, Intrinsic};

/// Operation on a packed sequence wider than two words
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Wide {
    And,
    Or,
    Not,
    Shl,
    Shr,
    Convert(u32),
}

/// A loop binding identified by its producer, not by nesting depth
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Binding {
    Family,
    Witness(usize),
    Scratch(usize),
}

thread_local! {
    // scalar fragments can share a binding across several expressions in one staging
    static SYMBOLS: RefCell<HashMap<String, Op>> = RefCell::default();
}

/// Scope shared scalar names to one staging pass, including nested or failed runs
pub(crate) struct Scope(HashMap<String, Op>);

pub(crate) fn scope() -> Scope {
    Scope(SYMBOLS.take())
}

impl Drop for Scope {
    fn drop(&mut self) {
        SYMBOLS.set(std::mem::take(&mut self.0));
    }
}

pub(super) fn register(name: String, op: Op) -> String {
    SYMBOLS.with_borrow_mut(|symbols| {
        if let Some(previous) = symbols.insert(name.clone(), op) {
            assert_eq!(previous, op);
        }
    });
    name
}

impl Binding {
    pub(super) fn name(self) -> String {
        match self {
            Self::Family => "it".into(),
            Self::Witness(id) => format!("lc{id}"),
            Self::Scratch(id) => format!("rl{id}"),
        }
    }
    pub(crate) fn symbol(self) -> String {
        register(self.name(), Op::Local(self))
    }
}

/// One postfix operation on staged scalar values
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    Temp(Temp),
    Local(Binding),
    Array(usize),
    Fill(u64),
    Wide(u32, Wide),
    Reached(usize),
    Number(i128, Option<Int>),
    Bool(bool),
    Cast(Int),
    Select,
    Neg,
    Not,
    Index,
    Field(u32),
    Binary(BinOp),
    Unary(Intrinsic),
    Method(Intrinsic),
}

type R<T> = Result<T, ()>;
pub(super) fn parse(s: &str) -> Option<Box<[Op]>> {
    let mut input = Operands {
        rest: s,
        ops: vec![],
    };
    input.expr(0, 0).ok()?;
    input
        .rest
        .trim()
        .is_empty()
        .then(|| input.ops.into_boxed_slice())
}
struct Operands<'a> {
    rest: &'a str,
    ops: Vec<Op>,
}
impl Operands<'_> {
    fn take(&mut self, token: &str) -> bool {
        if let Some(rest) = self.rest.trim_start().strip_prefix(token) {
            self.rest = rest;
            true
        } else {
            false
        }
    }
    fn expect(&mut self, token: &str) -> R<()> {
        if self.take(token) { Ok(()) } else { Err(()) }
    }
    fn int(&mut self) -> Option<Int> {
        let s = self.rest.trim_start();
        let end = s
            .find(|c: char| !c.is_ascii_alphanumeric())
            .unwrap_or(s.len());
        let i = Int::from_rust(&s[..end])?;
        self.rest = &s[end..];
        Some(i)
    }
    fn atom(&mut self, depth: usize) -> R<()> {
        self.rest = self.rest.trim_start();
        if self.take("[") {
            self.expr(0, depth)?;
            if self.take(";") {
                let n = self.rest.trim_start();
                let (len, rest) = n.split_once(']').ok_or(())?;
                self.rest = rest;
                return self.push(Op::Fill(len.parse().map_err(|_| ())?));
            }
            let mut n = 1;
            while self.take(",") {
                self.expr(0, depth)?;
                n += 1;
            }
            self.expect("]")?;
            return self.push(Op::Array(n));
        }
        // only symbols supplied by scalar producers have a meaning here
        let len = self
            .rest
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        if len != 0
            && self.rest.as_bytes()[0].is_ascii_alphabetic()
            && let Some(op) = SYMBOLS.with_borrow(|symbols| symbols.get(&self.rest[..len]).copied())
        {
            self.rest = &self.rest[len..];
            if let Op::Wide(_, wide) = op {
                self.expect("(")?;
                self.expr(0, depth)?;
                if !matches!(wide, Wide::Not | Wide::Convert(_)) {
                    self.expect(",")?;
                    self.expr(0, depth)?;
                }
                self.expect(")")?;
            }
            return self.push(op);
        }
        if self.take("(") {
            self.expr(0, depth)?;
            self.expect(")")?;
            return Ok(());
        }
        if self.take("if ") {
            self.expr(0, depth)?;
            self.expect("{")?;
            let arms = self.ops.len();
            self.expr(0, depth)?;
            self.expect("}")?;
            self.expect("else")?;
            if self.take("{") {
                self.expr(0, depth)?;
                self.expect("}")?;
            } else if self.rest.trim_start().starts_with("if ") {
                self.expr(0, depth)?;
            } else {
                return Err(());
            }
            // wide operations emit statements before the select can guard them
            if self.ops[arms..].iter().any(|op| matches!(op, Op::Wide(..))) {
                return Err(());
            }
            return self.push(Op::Select);
        }
        if self.take("true") {
            return self.push(Op::Bool(true));
        }
        if self.take("false") {
            return self.push(Op::Bool(false));
        }
        if self.take("!") {
            self.expr(12, depth)?;
            return self.push(Op::Not);
        }
        if self.take("-") {
            self.expr(12, depth)?;
            return self.push(Op::Neg);
        }
        if let Some((range, t)) = temp::refs(self.rest).next().filter(|(r, _)| r.start == 0) {
            self.rest = &self.rest[range.end..];
            return self.push(Op::Temp(t));
        }
        for (name, ty, n) in [
            ("u128::MAX", Int::U128, -1),
            ("u64::MAX", Int::U64, i128::from(u64::MAX)),
            ("u32::MAX", Int::U32, i128::from(u32::MAX)),
            ("i64::MAX", Int::I64, i128::from(i64::MAX)),
            ("i64::MIN", Int::I64, i128::from(i64::MIN)),
        ] {
            if self.take(name) {
                return self.push(Op::Number(n, Some(ty)));
            }
        }
        let radix = if self.take("0x") { 16 } else { 10 };
        let end = self
            .rest
            .find(|c: char| !c.is_digit(radix) && c != '_')
            .unwrap_or(self.rest.len());
        let n = u128::from_str_radix(&self.rest[..end].replace('_', ""), radix).map_err(|_| ())?;
        self.rest = &self.rest[end..];
        let ty = self
            .int()
            .or_else(|| (n > i128::MAX as u128).then_some(Int::U128));
        let n = if ty == Some(Int::U128) {
            n as i128
        } else {
            i128::try_from(n).map_err(|_| ())?
        };
        self.push(Op::Number(n, ty))
    }
    fn push(&mut self, op: Op) -> R<()> {
        self.ops.push(op);
        Ok(())
    }
    fn expr(&mut self, min: u8, depth: usize) -> R<()> {
        use BinOp::*;

        if depth > 512 {
            return Err(());
        }
        self.atom(depth + 1)?;
        loop {
            self.rest = self.rest.trim_start();
            if min <= 11 && self.take("as ") {
                let ty = self.int().ok_or(())?;
                self.push(Op::Cast(ty))?;
                continue;
            }
            if self.take("[") {
                self.expr(0, depth + 1)?;
                self.expect("]")?;
                self.push(Op::Index)?;
                continue;
            }
            if self.take(".") {
                if self.rest.starts_with(|c: char| c.is_ascii_digit()) {
                    let end = self
                        .rest
                        .find(|c: char| !c.is_ascii_digit())
                        .unwrap_or(self.rest.len());
                    let k = self.rest[..end].parse().map_err(|_| ())?;
                    self.rest = &self.rest[end..];
                    self.push(Op::Field(k))?;
                    continue;
                }
                if let Some((token, op)) = [
                    ("wrapping_add(", Add),
                    ("wrapping_sub(", Sub),
                    ("wrapping_mul(", Mul),
                ]
                .into_iter()
                .find(|(t, _)| self.rest.starts_with(t))
                {
                    self.expect(token)?;
                    self.expr(0, depth + 1)?;
                    self.expect(")")?;
                    self.push(Op::Binary(op))?;
                    continue;
                }
                let op = if self.take("count_ones()") {
                    Intrinsic::CountOnes
                } else if self.take("trailing_zeros()") {
                    Intrinsic::TrailingZeros
                } else if self.take("leading_zeros()") {
                    Intrinsic::LeadingZeros
                } else if self.take("reverse_bits()") {
                    Intrinsic::ReverseBits
                } else {
                    let (name, op) = [
                        ("rem_euclid(", Intrinsic::RemEuclid),
                        ("div_euclid(", Intrinsic::DivEuclid),
                        ("wrapping_shl(", Intrinsic::WrappingShl),
                        ("wrapping_shr(", Intrinsic::WrappingShr),
                        ("min(", Intrinsic::Min),
                        ("max(", Intrinsic::Max),
                    ]
                    .into_iter()
                    .find(|(name, _)| self.rest.starts_with(name))
                    .ok_or(())?;
                    self.expect(name)?;
                    self.expr(0, depth + 1)?;
                    self.expect(")")?;
                    self.push(Op::Method(op))?;
                    continue;
                };
                self.push(Op::Unary(op))?;
                continue;
            }
            let Some((token, prec, op)) = [
                ("||", 1, Or),
                ("&&", 2, And),
                ("==", 3, Eq),
                ("!=", 3, Ne),
                ("<=", 3, Le),
                (">=", 3, Ge),
                ("<<", 7, Shl),
                (">>", 7, Shr),
                ("<", 3, Lt),
                (">", 3, Gt),
                ("|", 4, BitOr),
                ("^", 5, BitXor),
                ("&", 6, BitAnd),
                ("+", 8, Add),
                ("-", 8, Sub),
                ("*", 9, Mul),
                ("/", 9, Div),
                ("%", 9, Rem),
            ]
            .into_iter()
            .find(|(s, _, _)| self.rest.starts_with(s)) else {
                break;
            };
            if prec < min {
                break;
            }
            self.rest = &self.rest[token.len()..];
            self.expr(prec + 1, depth + 1)?;
            self.push(Op::Binary(op))?;
        }
        Ok(())
    }
}

/// A scalar root shared by the Rust emitter and the typed backend
///
/// A spelling outside the scalar vocabulary
/// remains available to the Rust emitter but has no executable instruction stream
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Root(std::rc::Rc<RootData>);

#[derive(Debug, PartialEq, Eq, Hash)]
struct RootData {
    code: String,
    ops: Option<Box<[Op]>>,
}

impl From<String> for Root {
    fn from(code: String) -> Self {
        let ops = parse(&code);
        Self(std::rc::Rc::new(RootData { code, ops }))
    }
}
impl From<&str> for Root {
    fn from(code: &str) -> Self {
        code.to_owned().into()
    }
}
impl Root {
    /// Original spelling for byte-stable Rust emission
    pub fn as_str(&self) -> &str {
        &self.0.code
    }
    pub(crate) fn ops(&self) -> Option<&[Op]> {
        self.0.ops.as_deref()
    }
}
impl std::ops::Deref for Root {
    type Target = str;
    fn deref(&self) -> &str {
        self.as_str()
    }
}
impl std::fmt::Display for Root {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}
impl Ord for Root {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.as_str().cmp(other.as_str())
    }
}
impl PartialOrd for Root {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl AsRef<str> for Root {
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wide_statements_cannot_escape_select_arms() {
        let _scope = scope();
        register("invert".into(), Op::Wide(3, Wide::Not));
        assert_eq!(
            parse("invert([0u64; 3])").unwrap().last(),
            Some(&Op::Wide(3, Wide::Not))
        );
        for expr in [
            "if false { invert([0u64; 3]) } else { [0u64; 3] }",
            "if true { [0u64; 3] } else if false { [0u64; 3] } else { invert([0u64; 3]) }",
        ] {
            assert_eq!(parse(expr), None);
        }
    }

    #[test]
    fn nested_loop_operands_retain_their_owners() {
        let scope = scope();
        let owners = [
            Binding::Family,
            Binding::Witness(3),
            Binding::Witness(5),
            Binding::Scratch(7),
            Binding::Scratch(8),
        ];
        let expr = owners.map(|id| format!("{}[0]", id.symbol())).join(" + ");
        let ops = parse(&expr).unwrap();
        drop(scope);
        assert!(parse(&expr).is_none());
        let ids = ops
            .iter()
            .filter_map(|op| match op {
                Op::Local(id) => Some(*id),
                _ => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(ids, owners);
    }
}
