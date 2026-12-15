//! Closed scalar vocabulary at the staging boundary, before model rendering
use super::temp::Temp;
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
    TraceWord(usize),
    TraceIndex(usize),
    TraceKey(usize),
    Witness(usize),
    Scratch(usize),
}

impl Binding {
    pub(super) fn name(self) -> String {
        match self {
            Self::Family => "it".into(),
            Self::TraceWord(i) => format!("r{i}"),
            Self::TraceIndex(i) => format!("i{i}"),
            Self::TraceKey(i) => format!("k{i}"),
            Self::Witness(id) => format!("lc{id}"),
            Self::Scratch(id) => format!("rl{id}"),
        }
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
    Not,
    Index,
    Field(u32),
    Binary(BinOp),
    Unary(Intrinsic),
    Method(Intrinsic),
}

use std::{fmt, rc::Rc};

/// A scalar tree shared by roots, statements and runtime arguments
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct Root {
    tree: Rc<Node>,
    code: Rc<str>,
}

// retain only the complete spelling, never a copy of each subtree in its ancestors
#[derive(PartialEq, Eq, Hash)]
struct Node {
    op: Op,
    args: Box<[Rc<Node>]>,
    // safe to evaluate even when a short-circuiting parent would skip this subtree
    total: bool,
}
impl Node {
    fn walk(&self, f: &mut dyn FnMut(Op)) {
        for x in &self.args {
            x.walk(f)
        }
        f(self.op)
    }
    fn renamed(self: &Rc<Self>, f: &dyn Fn(Temp) -> Option<Temp>) -> Rc<Self> {
        if let Op::Temp(t) = self.op
            && let Some(to) = f(t)
        {
            return Rc::new(Node {
                op: Op::Temp(to),
                args: Box::new([]),
                total: self.total,
            });
        }
        if self.args.is_empty() {
            return self.clone();
        }
        Rc::new(Node {
            op: self.op,
            args: self.args.iter().map(|a| a.renamed(f)).collect(),
            total: self.total,
        })
    }
}
impl Root {
    fn new(op: Op, args: impl IntoIterator<Item = Self>, code: String) -> Self {
        use BinOp::*;
        let args: Box<[_]> = args.into_iter().map(|a| a.tree).collect();
        let total = match op {
            Op::Temp(_) | Op::Local(_) | Op::Reached(_) | Op::Number(..) | Op::Bool(_) => true,
            Op::Cast(_)
            | Op::Not
            | Op::Field(_)
            | Op::Select
            | Op::Binary(Eq | Ne | Lt | Le | Gt | Ge | BitAnd | BitOr | BitXor | And | Or) => {
                args.iter().all(|a| a.total)
            }
            Op::Array(_)
            | Op::Fill(_)
            | Op::Wide(..)
            | Op::Index
            | Op::Unary(_)
            | Op::Method(_)
            | Op::Binary(Add | Sub | Mul | Div | Rem | Shl | Shr) => false,
        };
        Self {
            tree: Rc::new(Node { op, args, total }),
            code: code.into(),
        }
    }
    fn is_total(&self) -> bool {
        self.tree.total
    }
    pub(crate) fn op(&self) -> Op {
        self.tree.op
    }
    pub(crate) fn walk(&self, f: &mut dyn FnMut(Op)) {
        self.tree.walk(f)
    }
    pub(crate) fn renamed(&self, f: &dyn Fn(Temp) -> Option<Temp>) -> Self {
        Self {
            tree: self.tree.renamed(f),
            code: super::temp::rename(self, f).into(),
        }
    }
    /// Rust spelling with symbolic temporary names
    pub fn as_str(&self) -> &str {
        &self.code
    }
    pub(crate) fn local(b: Binding) -> Self {
        Self::new(Op::Local(b), [], b.name())
    }
    pub(crate) fn reached(k: usize) -> Self {
        Self::new(Op::Reached(k), [], format!("fok{k}"))
    }
    pub(crate) fn literal(n: i128, ty: Option<Int>) -> Self {
        let suffix = ty.map_or("", Int::rust_name);
        let code = if ty == Some(Int::U128) {
            format!("{}{suffix}", n as u128)
        } else if n < 0 {
            format!("({n}{suffix})")
        } else {
            format!("{n}{suffix}")
        };
        Self::new(Op::Number(n, ty), [], code)
    }
    pub(crate) fn array(xs: Vec<Self>) -> Self {
        let code = format!(
            "[{}]",
            xs.iter().map(Self::as_str).collect::<Vec<_>>().join(", ")
        );
        Self::new(Op::Array(xs.len()), xs, code)
    }
    pub(crate) fn fill(&self, n: u32) -> Self {
        Self::new(Op::Fill(n.into()), [self.clone()], format!("[{self}; {n}]"))
    }
    pub(crate) fn wide(
        &self,
        helpers: &super::WordHelpers,
        n: u32,
        op: Wide,
        rhs: Option<&Self>,
    ) -> Self {
        let name = super::words::Word::helper(helpers, n, op);
        let args = std::iter::once(self)
            .chain(rhs)
            .cloned()
            .collect::<Vec<_>>();
        let code = format!(
            "{name}({})",
            args.iter().map(Self::as_str).collect::<Vec<_>>().join(", ")
        );
        Self::new(Op::Wide(n, op), args, code)
    }
    pub(crate) fn select(&self, y: impl Into<Self>, n: impl Into<Self>) -> Self {
        let (y, n) = (y.into(), n.into());
        let code = format!("(if {self} {{ {y} }} else {{ {n} }})");
        Self::new(Op::Select, [self.clone(), y, n], code)
    }
    pub(crate) fn cast(&self, i: Int) -> Self {
        Self::new(
            Op::Cast(i),
            [self.clone()],
            format!("({self} as {})", i.rust_name()),
        )
    }
    pub(crate) fn field(&self, k: u32) -> Self {
        Self::new(Op::Field(k), [self.clone()], format!("{self}.{k}"))
    }
    pub(crate) fn index(&self, k: impl Into<Self>) -> Self {
        let k = k.into();
        let code = format!("{self}[{k} as usize]");
        Self::new(Op::Index, [self.clone(), k], code)
    }
    pub(crate) fn not(&self) -> Self {
        Self::new(Op::Not, [self.clone()], format!("(!{self})"))
    }
    pub(crate) fn binary(&self, op: BinOp, rhs: impl Into<Self>) -> Self {
        use BinOp::*;
        let rhs = rhs.into();
        let symbol = match op {
            Add => "+",
            Sub => "-",
            Mul => "*",
            Div => "/",
            Rem => "%",
            BitAnd => "&",
            BitOr => "|",
            BitXor => "^",
            Shl => "<<",
            Shr => ">>",
            Eq => "==",
            Ne => "!=",
            Lt => "<",
            Le => "<=",
            Gt => ">",
            Ge => ">=",
            // avoid a branch per guard in large Rust folds without changing the staged operation
            And if rhs.is_total() => "&",
            Or if rhs.is_total() => "|",
            And => "&&",
            Or => "||",
        };
        let code = format!("({self} {symbol} {rhs})");
        Self::new(Op::Binary(op), [self.clone(), rhs], code)
    }
    pub(crate) fn combine(xs: &[Self], op: BinOp) -> Self {
        // keep long associative chains shallow and preserve left-to-right evaluation
        match xs {
            [] => unreachable!("empty expression chain"),
            [x] => x.clone(),
            _ => {
                let (left, right) = xs.split_at(xs.len() / 2);
                Self::combine(left, op).binary(op, Self::combine(right, op))
            }
        }
    }
}
impl From<Temp> for Root {
    fn from(t: Temp) -> Self {
        Self::new(Op::Temp(t), [], t.to_string())
    }
}
impl From<bool> for Root {
    fn from(b: bool) -> Self {
        Self::new(Op::Bool(b), [], b.to_string())
    }
}
impl From<&Root> for Root {
    fn from(r: &Root) -> Self {
        r.clone()
    }
}
impl fmt::Display for Root {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self)
    }
}
impl fmt::Debug for Root {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.as_str().fmt(f)
    }
}
impl std::ops::Deref for Root {
    type Target = str;
    fn deref(&self) -> &str {
        self.as_str()
    }
}
impl AsRef<str> for Root {
    fn as_ref(&self) -> &str {
        self
    }
}
impl Ord for Root {
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
        self.as_str().cmp(o)
    }
}
impl PartialOrd for Root {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}
impl PartialEq<str> for Root {
    fn eq(&self, o: &str) -> bool {
        self.as_str() == o
    }
}
impl PartialEq<&str> for Root {
    fn eq(&self, o: &&str) -> bool {
        self.as_str() == *o
    }
}
/// Integer inputs for scalar literals
pub(crate) trait Integer: Copy {
    fn bits(self) -> i128;
}
impl<T: Integer> Integer for &T {
    fn bits(self) -> i128 {
        (*self).bits()
    }
}
macro_rules! numbers {
    ($($t:ty),*) => {$(
        impl Integer for $t {
            fn bits(self) -> i128 { self as i128 }
        }
        impl From<$t> for Root {
            fn from(n: $t) -> Self { Self::literal(n.bits(), None) }
        }
        impl From<&$t> for Root {
            fn from(n: &$t) -> Self { Self::from(*n) }
        }
        impl From<&&$t> for Root {
            fn from(n: &&$t) -> Self { Self::from(**n) }
        }
    )*}
}
numbers!(i32, i64, u32, u64, usize, i128);
impl Integer for u128 {
    fn bits(self) -> i128 {
        self as i128
    }
}

macro_rules! methods {
    ($($name:ident, $method:ident => $op:expr);* $(;)?) => {
        impl Root {$(
            pub(crate) fn $name(&self, rhs: impl Into<Self>) -> Self {
                let rhs = rhs.into();
                let code = format!("{self}.{}({rhs})", stringify!($method));
                Self::new($op, [self.clone(), rhs], code)
            }
        )*}
    }
}
methods! {
    minimum, min => Op::Method(Intrinsic::Min);
    maximum, max => Op::Method(Intrinsic::Max);
    wrapping_add, wrapping_add => Op::Binary(BinOp::Add);
    wrapping_sub, wrapping_sub => Op::Binary(BinOp::Sub);
    wrapping_mul, wrapping_mul => Op::Binary(BinOp::Mul);
    wrapping_shl, wrapping_shl => Op::Method(Intrinsic::WrappingShl);
    wrapping_shr, wrapping_shr => Op::Method(Intrinsic::WrappingShr);
    div_euclid, div_euclid => Op::Method(Intrinsic::DivEuclid);
    rem_euclid, rem_euclid => Op::Method(Intrinsic::RemEuclid);
}
macro_rules! unary {
    ($($name:ident => $op:ident),*) => {
        impl Root {$(
            pub(crate) fn $name(&self) -> Self {
                Self::new(Op::Unary(Intrinsic::$op), [self.clone()], format!("{self}.{}()", stringify!($name)))
            }
        )*}
    }
}
unary!(count_ones => CountOnes, trailing_zeros => TrailingZeros, reverse_bits => ReverseBits);
impl From<&&Root> for Root {
    fn from(r: &&Root) -> Self {
        (*r).clone()
    }
}
impl Root {
    pub(crate) fn u64(n: impl Integer) -> Self {
        Self::literal(n.bits(), Some(Int::U64))
    }
    pub(crate) fn u32(n: impl Integer) -> Self {
        Self::literal(n.bits(), Some(Int::U32))
    }
    pub(crate) fn i64(n: impl Integer) -> Self {
        Self::literal(n.bits(), Some(Int::I64))
    }
    pub(crate) fn u128(n: u128) -> Self {
        Self::literal(n as i128, Some(Int::U128))
    }
}
impl From<&Temp> for Root {
    fn from(t: &Temp) -> Self {
        Self::from(*t)
    }
}
impl Root {
    pub(crate) fn boolean(&self) -> Option<bool> {
        match self.op() {
            Op::Bool(b) => Some(b),
            _ => None,
        }
    }
    pub(crate) fn is_true(&self) -> bool {
        self.boolean() == Some(true)
    }
    pub(crate) fn constant_word(&self) -> Option<u64> {
        match self.op() {
            Op::Number(n, Some(Int::U64)) => u64::try_from(n).ok(),
            _ => None,
        }
    }
    pub(super) fn opposite(&self, other: &Self) -> bool {
        let negates = |a: &Self, b: &Self| a.op() == Op::Not && a.tree.args[0] == b.tree;
        negates(self, other) || negates(other, self)
    }
    pub(super) fn disjoint(&self, other: &Self) -> bool {
        if self.opposite(other) {
            return true;
        }
        let eq = Op::Binary(BinOp::Eq);
        if self.op() != eq || other.op() != eq {
            return false;
        }
        let (a, b) = (&self.tree.args, &other.tree.args);
        a[0] == b[0] && matches!((a[1].op,b[1].op),(Op::Number(x,_),Op::Number(y,_)) if x!=y)
    }
}

/// Type of a temporary in both renderers, including the arena slice ABI
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum BindTy {
    Bool,
    Int(Int),
    Words(usize),
    Handles,
    Tuple(Rc<[Self]>),
}

impl BindTy {
    pub(crate) const U64: Self = Self::Int(Int::U64);
    pub(crate) const U32: Self = Self::Int(Int::U32);
    pub(crate) const I64: Self = Self::Int(Int::I64);

    pub(crate) fn checked(self) -> Self {
        Self::Tuple([self, Self::Bool].into())
    }

    pub(crate) fn lir(&self) -> warpspec_lir::ir::Ty {
        use warpspec_lir::ir::Ty;
        match self {
            Self::Bool => Ty::Bool,
            Self::Int(i) => Ty::Int(*i),
            Self::Words(n) => Ty::Array(Box::new(Ty::Int(Int::U64)), *n as u64),
            Self::Handles => Ty::Tuple(vec![Ty::Int(Int::U32), Ty::Int(Int::U64)]),
            Self::Tuple(fields) => Ty::Tuple(fields.iter().map(Self::lir).collect()),
        }
    }
}

impl fmt::Display for BindTy {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Bool => f.write_str("bool"),
            Self::Int(i) => f.write_str(i.rust_name()),
            Self::Words(n) => write!(f, "[u64; {n}]"),
            Self::Handles => f.write_str("&[u32]"),
            Self::Tuple(fields) => {
                f.write_str("(")?;
                for (i, field) in fields.iter().enumerate() {
                    if i != 0 {
                        f.write_str(", ")?;
                    }
                    write!(f, "{field}")?;
                }
                f.write_str(")")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{BinOp, Op, Root};

    #[test]
    fn boolean_guards_skip_only_potentially_trapping_operands() {
        let one = Root::from(1);
        let comparison = one.binary(BinOp::Lt, 2);
        let division = one.binary(BinOp::Div, 0).binary(BinOp::Eq, 0);
        let index = Root::array(vec![Root::from(true)]).index(1);
        for (op, left, eager, lazy) in
            [(BinOp::And, false, "&", "&&"), (BinOp::Or, true, "|", "||")]
        {
            let lhs = Root::from(left);
            let guard = lhs.binary(op, comparison.not());
            assert_eq!(guard.op(), Op::Binary(op));
            assert_eq!(guard.as_str(), format!("({left} {eager} (!(1 < 2)))"));
            for rhs in [&division, &index] {
                assert_eq!(
                    lhs.binary(op, rhs).as_str(),
                    format!("({left} {lazy} {rhs})")
                );
            }
        }
    }
}
