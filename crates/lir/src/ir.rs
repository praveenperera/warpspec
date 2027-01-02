//! The IR itself: a typed, structured model of one generated model's device code
//!
//! Every expression carries its type, every integer operation has Rust's release semantics
//! (wrapping arithmetic, shifts that mask their amount), and control flow stays structured:
//! `if`, `while`, `loop`, `switch` on an integer, and labeled blocks left by [`Stmt::Exit`].
//! A block may stand where a value is wanted ([`ExprKind::Block`]); a backend without
//! expression blocks hoists it into statements first

use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};

use crate::coverage::CheckCoverage;
use crate::walk::{Node, Walk};

/// An integer type
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum Int {
    I8,
    I16,
    I32,
    I64,
    I128,
    U8,
    U16,
    U32,
    U64,
    U128,
}

impl Int {
    /// The type a Rust integer type names; `isize` and `usize` are 64-bit, as on every target
    /// the generated models run on
    pub fn from_rust(s: &str) -> Option<Self> {
        Some(match s {
            "i8" => Self::I8,
            "i16" => Self::I16,
            "i32" => Self::I32,
            "i64" | "isize" => Self::I64,
            "i128" => Self::I128,
            "u8" => Self::U8,
            "u16" => Self::U16,
            "u32" => Self::U32,
            "u64" | "usize" => Self::U64,
            "u128" => Self::U128,
            _ => return None,
        })
    }

    /// The Rust primitive type name for this integer width and signedness
    pub fn rust_name(self) -> &'static str {
        match self {
            Self::I8 => "i8",
            Self::I16 => "i16",
            Self::I32 => "i32",
            Self::I64 => "i64",
            Self::I128 => "i128",
            Self::U8 => "u8",
            Self::U16 => "u16",
            Self::U32 => "u32",
            Self::U64 => "u64",
            Self::U128 => "u128",
        }
    }

    pub fn signed(self) -> bool {
        matches!(
            self,
            Self::I8 | Self::I16 | Self::I32 | Self::I64 | Self::I128
        )
    }

    pub fn bits(self) -> u32 {
        match self {
            Self::I8 | Self::U8 => 8,
            Self::I16 | Self::U16 => 16,
            Self::I32 | Self::U32 => 32,
            Self::I64 | Self::U64 => 64,
            Self::I128 | Self::U128 => 128,
        }
    }

    pub fn min(self) -> i128 {
        if self.signed() {
            if self.bits() == 128 {
                i128::MIN
            } else {
                -(1i128 << (self.bits() - 1))
            }
        } else {
            0
        }
    }

    /// The largest value, or `None` for u128, whose maximum `i128` cannot hold
    pub fn max(self) -> Option<i128> {
        match (self.signed(), self.bits()) {
            (true, 128) => Some(i128::MAX),
            (true, b) => Some((1i128 << (b - 1)) - 1),
            (false, 128) => None,
            (false, b) => Some((1i128 << b) - 1),
        }
    }

    /// `v`, two's-complement bits, wrapped to this type as `as` leaves it; u128 values above
    /// i128::MAX are held as their negative two's-complement twin
    pub fn wrap(self, v: i128) -> i128 {
        if self.bits() == 128 {
            return v;
        }
        let m = (1i128 << self.bits()) - 1;
        let u = v & m;
        if self.signed() && u > self.max().unwrap_or(i128::MAX) {
            u - (1i128 << self.bits())
        } else {
            u
        }
    }

    /// Whether `v` is a value of this type (u128 values above i128::MAX excepted, see `wrap`)
    pub fn holds(self, v: i128) -> bool {
        match (self.signed(), self.bits()) {
            (false, 128) => v >= 0,
            _ => v >= self.min() && v <= self.max().unwrap_or(i128::MAX),
        }
    }
}

/// A value's type
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Ty {
    Bool,
    Int(Int),
    Array(Box<Ty>, u64),
    Tuple(Vec<Ty>),
    Unit,
}

impl Ty {
    fn widest_int(&self) -> u32 {
        match self {
            Ty::Int(i) => i.bits(),
            Ty::Array(e, _) => e.widest_int(),
            Ty::Tuple(ts) => ts.iter().map(Ty::widest_int).max().unwrap_or(0),
            Ty::Bool | Ty::Unit => 0,
        }
    }

    pub fn int(&self) -> Option<Int> {
        match self {
            Ty::Int(i) => Some(*i),
            _ => None,
        }
    }

    /// The element type and length of an array
    pub fn array(&self) -> Option<(&Ty, u64)> {
        match self {
            Ty::Array(e, n) => Some((e, *n)),
            _ => None,
        }
    }

    /// The field types of a tuple
    pub fn tuple(&self) -> Option<&[Ty]> {
        match self {
            Ty::Tuple(ts) => Some(ts),
            _ => None,
        }
    }

    /// Whether this is the unit type (`Unit` or an empty tuple)
    pub fn is_unit(&self) -> bool {
        matches!(self, Ty::Unit) || matches!(self, Ty::Tuple(ts) if ts.is_empty())
    }

    /// Whether this is a scalar type (`bool` or an integer)
    pub fn is_scalar(&self) -> bool {
        matches!(self, Ty::Bool | Ty::Int(_))
    }
}

/// A local variable, an index into its function's [`Func::locals`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Local(pub u32);

/// A labeled block, an index into its function's [`Func::labels`]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Label(pub u32);

/// A local's declaration: the name it had in the model (unique within its function) and its
/// type; a reference binding has the type it refers to
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct LocalDecl {
    pub name: String,
    pub ty: Ty,
}

/// How a parameter is passed
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum Pass {
    Value,
    /// A shared reference, read only
    Ref,
    /// A mutable reference
    RefMut,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Param {
    pub local: Local,
    pub pass: Pass,
}

/// One function of the model
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Func {
    pub name: String,
    pub params: Vec<Param>,
    /// Whether it takes the sink, `successors` and what it calls with it; the sink comes after
    /// the other parameters
    pub sink: bool,
    pub ret: Ty,
    pub locals: Vec<LocalDecl>,
    pub labels: u32,
    pub body: Block,
}

#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct Block {
    pub stmts: Vec<Stmt>,
}

/// A place a value can be stored to
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Place {
    Local(Local),
    /// An element, whose index follows the rule of [`ExprKind::Index`]
    Index(Box<Place>, Box<Expr>),
    Field(Box<Place>, u32),
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Stmt {
    /// A new local holding `init`
    Let {
        local: Local,
        init: Expr,
    },
    /// A new local naming `place`, which it reads and, when `mutable`, writes
    LetRef {
        local: Local,
        place: Place,
        mutable: bool,
    },
    Assign {
        place: Place,
        value: Expr,
    },
    /// An expression evaluated for its effect: a call or a sink call, or a value discarded
    Expr(Expr),
    If {
        cond: Expr,
        then: Block,
        els: Option<Block>,
    },
    While {
        cond: Expr,
        body: Block,
    },
    Loop {
        body: Block,
    },
    /// Leaves the innermost loop
    Break,
    Continue,
    /// Returns from the function
    Return(Option<Expr>),
    /// A labeled block of statements, left at its end or by an [`Stmt::Exit`] to `label`
    Labeled {
        label: Label,
        body: Block,
    },
    /// Leaves the labeled block `label`: a statement block, or an expression block, whose value
    /// `value` then is; it may leave loops inside that block, never a function or another
    /// expression block
    Exit {
        label: Label,
        value: Option<Expr>,
    },
    Block(Block),
    /// A switch on an integer whose arms each end by returning, exiting or diverging, so none
    /// falls through
    Switch {
        scrutinee: Expr,
        arms: Vec<Arm>,
    },
}

/// A switch arm: the values it takes, `default` for the rest
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Arm {
    pub cases: Vec<i128>,
    pub default: bool,
    pub body: Block,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum UnOp {
    /// Logical not of a bool
    Not,
    /// Bitwise not of an integer
    BitNot,
    /// Wrapping negation of a signed integer
    Neg,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum BinOp {
    /// Wrapping arithmetic
    Add,
    Sub,
    Mul,
    /// Truncating division and remainder. Both trap on a zero divisor and on `MIN / -1`, as
    /// [`Intrinsic::DivEuclid`] and [`Intrinsic::RemEuclid`] do
    Div,
    Rem,
    /// Bitwise on integers, non-short-circuit on bools
    BitAnd,
    BitOr,
    BitXor,
    /// Shifts by an amount masked to the width; the right operand has any integer type
    Shl,
    Shr,
    /// Comparisons; on arrays lexicographic
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    /// Short-circuit
    And,
    Or,
}

impl BinOp {
    pub fn is_cmp(self) -> bool {
        matches!(
            self,
            Self::Eq | Self::Ne | Self::Lt | Self::Le | Self::Gt | Self::Ge
        )
    }
}

/// The integer methods the models call
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Intrinsic {
    /// `wrapping_shl`/`wrapping_shr`: as Shl/Shr, the amount a u32
    WrappingShl,
    WrappingShr,
    DivEuclid,
    RemEuclid,
    Min,
    Max,
    /// Wrapping absolute value
    Abs,
    /// Results are u32
    CountOnes,
    TrailingZeros,
    LeadingZeros,
    /// The bits in reverse order, of the argument's type (64 or 32 bits)
    ReverseBits,
}

impl Intrinsic {
    /// The operands it takes, its receiver counted
    pub fn arity(self) -> usize {
        match self {
            Self::Abs
            | Self::CountOnes
            | Self::TrailingZeros
            | Self::LeadingZeros
            | Self::ReverseBits => 1,
            Self::WrappingShl
            | Self::WrappingShr
            | Self::DivEuclid
            | Self::RemEuclid
            | Self::Min
            | Self::Max => 2,
        }
    }
}

/// A call of the checker's runtime, which a model running TLC's `TLCGet`, `TLCSet`, `Print`
/// or `PrintT` makes as the search runs (`rt::name(..)` in the generated model,
/// host/src/rt.rs); only the CPU backends provide it
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum HostFn {
    /// `level() -> i64`: the TLC level of the state being expanded
    Level,
    /// `reg_has(fx: u64, at: u64, i: i64) -> bool`: whether register `i` is set, read once per
    /// expansion for a nonzero `fx` and its place `at` in the loops around it
    RegHas,
    /// `reg_get(fx: u64, at: u64, i: i64) -> i64`
    RegGet,
    /// `reg_set(on: bool, fx: u64, at: u64, i: i64, v: i64) -> u64`
    RegSet,
    /// `pr_begin(on: bool, fx: u64, at: u64) -> u64`: starts a print, returning its token
    PrBegin,
    /// `pr_text(tok: u64, on: bool, word: u64, n: u32) -> u64`: the first `n` bytes of `word`,
    /// little-endian
    PrText,
    /// `pr_int(tok: u64, on: bool, v: i64) -> u64`
    PrInt,
    /// `pr_next(tok: u64, on: bool) -> u64`: between `Print`'s two values
    PrNext,
    /// `pr_end(tok: u64, on: bool) -> u64`: prints the line
    PrEnd,
    /// `expand_begin() -> u64`: `successors` starts expanding a state
    ExpandBegin,
    /// `draw(fx: u64, bound: u32) -> u32`: saved zero-based element index, or
    /// `u32::MAX` when no draw is available, which the caller must check before indexing
    Draw,
    /// `visit_int(v: i64)`: a trace decoder's integer ([`PrunedTrace`]); not the runtime's, so
    /// not in [`HostFn::ALL`], and only the interpreter answers it
    VisitInt,
    /// `visit_bool(v: bool)`
    VisitBool,
    /// `visit_string(s: u32)`: the string at index `s` of [`PrunedTrace::strings`]
    VisitString,
    /// `visit_model_value(s: u32)`: the model value named at index `s` of the strings
    VisitModelValue,
    /// `visit_open(k: u32)`: starts a compound value, of kind set, sequence, record or
    /// function (0 to 3)
    VisitOpen,
    /// `visit_field(s: u32)`: names the record field, at index `s` of the strings, whose
    /// value follows
    VisitField,
    /// `visit_close()`: ends the innermost compound value
    VisitClose,
    /// `visit_handle(h: u32)`: a value held as a handle into the model's interned arena,
    /// which the visitor decodes from that arena
    VisitHandle,
}

impl HostFn {
    /// Its name in the generated model, after `rt::`
    pub const fn name(self) -> &'static str {
        match self {
            HostFn::Level => "level",
            HostFn::RegHas => "reg_has",
            HostFn::RegGet => "reg_get",
            HostFn::RegSet => "reg_set",
            HostFn::PrBegin => "pr_begin",
            HostFn::PrText => "pr_text",
            HostFn::PrInt => "pr_int",
            HostFn::PrNext => "pr_next",
            HostFn::PrEnd => "pr_end",
            HostFn::ExpandBegin => "expand_begin",
            HostFn::Draw => "draw",
            HostFn::VisitInt => "visit_int",
            HostFn::VisitBool => "visit_bool",
            HostFn::VisitString => "visit_string",
            HostFn::VisitModelValue => "visit_model_value",
            HostFn::VisitOpen => "visit_open",
            HostFn::VisitField => "visit_field",
            HostFn::VisitClose => "visit_close",
            HostFn::VisitHandle => "visit_handle",
        }
    }

    /// Whether it is a trace decoder's visitor call rather than the checker's runtime
    pub fn is_visit(self) -> bool {
        !HostFn::ALL.contains(&self)
    }

    pub fn from_name(n: &str) -> Option<HostFn> {
        HostFn::ALL.into_iter().find(|f| f.name() == n)
    }

    /// Its parameter types and result type
    pub fn sig(self) -> (Vec<Ty>, Ty) {
        match self {
            HostFn::VisitInt => (vec![Ty::Int(Int::I64)], Ty::Unit),
            HostFn::VisitBool => (vec![Ty::Bool], Ty::Unit),
            HostFn::VisitString
            | HostFn::VisitModelValue
            | HostFn::VisitOpen
            | HostFn::VisitField
            | HostFn::VisitHandle => (vec![Ty::Int(Int::U32)], Ty::Unit),
            HostFn::VisitClose => (vec![], Ty::Unit),
            runtime => runtime
                .runtime_sig()
                .expect("each runtime import has a signature"),
        }
    }
}

/// A call into the model's interned-value arena (`warpspec_intern::gm`), which a model whose
/// values have no packed shape makes (`gm::name(arena(), ..)` in the generated model); only
/// the CPU JIT provides it. Every operation is total: one that can fail gives its value with
/// whether it succeeded, on failure `gm::FAILED` (no value's handle), 0 or false, and the
/// model raises TLC's error where its evaluation reaches the failure. An operation given
/// `gm::FAILED` fails in turn. A handle is a `u32`
///
/// Compiled code calls each through one native signature,
/// `extern "C" fn(ctx: *const c_void, a: u64, b: u64, c: u64) -> u64`, its arguments in
/// order, each extended to 64 bits (a bool is 0 or 1, a signed integer sign-extended) and the
/// unused ones 0. A function that can fail packs its value's low 32 bits (a handle, a count,
/// a bool as 0 or 1, a 32-bit integer's two's complement, which the caller sign-extends) with
/// the success flag at bit 32 ([`ArenaFn::OK_BIT`]); any other returns its value as is
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ArenaFn {
    /// `boolean(b: bool) -> u32`
    Boolean,
    /// `int(i: i64) -> (u32, bool)`: fails outside TLC's 32-bit integers
    Int,
    /// `interval(lo: i64, hi: i64) -> (u32, bool)`
    Interval,
    /// `get_int(x: u32) -> (i64, bool)`
    GetInt,
    /// `get_bool(x: u32) -> (bool, bool)`
    GetBool,
    /// `eq(x: u32, y: u32) -> (bool, bool)`
    Eq,
    /// `mem(x: u32, s: u32) -> (bool, bool)`
    Mem,
    Union,
    Inter,
    Diff,
    /// `subseteq(x: u32, y: u32) -> (bool, bool)`
    Subseteq,
    /// `card(s: u32) -> (i64, bool)`
    Card,
    BigUnion,
    Powerset,
    /// `len(s: u32) -> (i64, bool)`
    Len,
    Head,
    Tail,
    Append,
    Concat,
    /// `subseq(s: u32, m: i64, n: i64) -> (u32, bool)`
    Subseq,
    /// `is_tuple(x: u32, n: u64) -> bool`
    IsTuple,
    Apply,
    /// `field(r: u32, name: u32) -> (u32, bool)`, the name a seeded string id
    Field,
    /// `except(f: u32, x: u32, v: u32) -> (u32, bool)`
    Except,
    Range,
    Domain,
    FuncMerge,
    Single,
    /// `mem_lazy(x: u32, k: u32) -> (bool, bool)`: membership in lazily tested set `k` of
    /// [`Intern::lazies`]
    MemLazy,
    /// `subseteq_lazy(s: u32, k: u32) -> (bool, bool)`
    SubseteqLazy,
    /// `permute(x: u32, k: u32) -> u32`: `x` under permutation `k` of [`Intern::perms`]
    Permute,
    /// Whether all images of a handle under the model's group compare
    OrbitOk,
    /// Structural order on two images of a checked handle
    SymLess,
    /// `members(s: u32) -> ((u32, u64), bool)`: a set's members as the slice `(s, len)`,
    /// which [`ArenaFn::At`] reads
    Members,
    /// `elems(s: u32) -> ((u32, u64), bool)`: a sequence's elements as a slice
    Elems,
    /// `at(s: u32, i: u64) -> u32`: element `i` of a set's members or a sequence's elements
    /// in a slice `Members` or `Elems` gave, `gm::FAILED` past its end
    At,
    /// `vec_new() -> u64`: a new buffer of handles, named by a token the calling thread
    /// owns until one of the `*_of_vec` calls consumes it
    VecNew,
    /// `vec_push(v: u64, x: u32)`
    VecPush,
    /// `vec_push2(v: u64, x: u32, y: u32)`: a pair, for a record's or function's buffer
    VecPush2,
    /// `set_of_vec(v: u64) -> (u32, bool)`: the set of the buffer's handles, consuming it
    SetOfVec,
    SeqOfVec,
    /// `rec_of_vec(v: u64) -> (u32, bool)`: the record of the buffer's (field id, value) pairs
    RecOfVec,
    /// `fun_of_vec(v: u64) -> (u32, bool)`: the function of the buffer's (key, value) pairs
    FunOfVec,
    /// `is_a_bag(x: u32) -> (bool, bool)`
    IsABag,
    /// `text(x: u32) -> (u32, bool)`: the string TLC writes `x` as
    Text,
    /// `text_len(x: u32) -> (i64, bool)`: the bytes in what TLC writes `x` as
    TextLen,
    /// `text_word(x: u32, i: u64) -> u64`: bytes `8 * i` up to `8 * i + 8` of what TLC writes
    /// `x` as, the first the lowest, zero past its end
    TextWord,
}

impl ArenaFn {
    /// Where a packed result holds its success flag
    pub const OK_BIT: u32 = 32;

    pub const ALL: [ArenaFn; 47] = [
        ArenaFn::Boolean,
        ArenaFn::Int,
        ArenaFn::Interval,
        ArenaFn::GetInt,
        ArenaFn::GetBool,
        ArenaFn::Eq,
        ArenaFn::Mem,
        ArenaFn::Union,
        ArenaFn::Inter,
        ArenaFn::Diff,
        ArenaFn::Subseteq,
        ArenaFn::Card,
        ArenaFn::BigUnion,
        ArenaFn::Powerset,
        ArenaFn::Len,
        ArenaFn::Head,
        ArenaFn::Tail,
        ArenaFn::Append,
        ArenaFn::Concat,
        ArenaFn::Subseq,
        ArenaFn::IsTuple,
        ArenaFn::Apply,
        ArenaFn::Field,
        ArenaFn::Except,
        ArenaFn::Range,
        ArenaFn::Domain,
        ArenaFn::FuncMerge,
        ArenaFn::Single,
        ArenaFn::MemLazy,
        ArenaFn::SubseteqLazy,
        ArenaFn::Permute,
        ArenaFn::OrbitOk,
        ArenaFn::SymLess,
        ArenaFn::Members,
        ArenaFn::Elems,
        ArenaFn::At,
        ArenaFn::VecNew,
        ArenaFn::VecPush,
        ArenaFn::VecPush2,
        ArenaFn::SetOfVec,
        ArenaFn::SeqOfVec,
        ArenaFn::RecOfVec,
        ArenaFn::FunOfVec,
        ArenaFn::IsABag,
        ArenaFn::Text,
        ArenaFn::TextLen,
        ArenaFn::TextWord,
    ];

    /// Its name after `gm::`: the generated model's own for the operations it calls by name,
    /// and the frontend's for the buffer and slice calls it rewrites the model's Rust into
    pub const fn name(self) -> &'static str {
        match self {
            ArenaFn::Boolean => "boolean",
            ArenaFn::Int => "int",
            ArenaFn::Interval => "interval",
            ArenaFn::GetInt => "get_int",
            ArenaFn::GetBool => "get_bool",
            ArenaFn::Eq => "eq",
            ArenaFn::Mem => "mem",
            ArenaFn::Union => "union",
            ArenaFn::Inter => "inter",
            ArenaFn::Diff => "diff",
            ArenaFn::Subseteq => "subseteq",
            ArenaFn::Card => "card",
            ArenaFn::BigUnion => "big_union",
            ArenaFn::Powerset => "powerset",
            ArenaFn::Len => "len",
            ArenaFn::Head => "head",
            ArenaFn::Tail => "tail",
            ArenaFn::Append => "append",
            ArenaFn::Concat => "concat",
            ArenaFn::Subseq => "subseq",
            ArenaFn::IsTuple => "is_tuple",
            ArenaFn::Apply => "apply",
            ArenaFn::Field => "field",
            ArenaFn::Except => "except",
            ArenaFn::Range => "range",
            ArenaFn::Domain => "domain",
            ArenaFn::FuncMerge => "func_merge",
            ArenaFn::Single => "single",
            ArenaFn::MemLazy => "mem_lazy",
            ArenaFn::SubseteqLazy => "subseteq_lazy",
            ArenaFn::Permute => "permute",
            ArenaFn::OrbitOk => "orbit_ok",
            ArenaFn::SymLess => "sym_less",
            ArenaFn::Members => "members",
            ArenaFn::Elems => "elems",
            ArenaFn::At => "at",
            ArenaFn::VecNew => "vec_new",
            ArenaFn::VecPush => "vec_push",
            ArenaFn::VecPush2 => "vec_push2",
            ArenaFn::SetOfVec => "set_of_vec",
            ArenaFn::SeqOfVec => "seq_of_vec",
            ArenaFn::RecOfVec => "rec_of_vec",
            ArenaFn::FunOfVec => "fun_of_vec",
            ArenaFn::IsABag => "is_a_bag",
            ArenaFn::Text => "text",
            ArenaFn::TextLen => "text_len",
            ArenaFn::TextWord => "text_word",
        }
    }

    /// Its parameter types and result type
    pub fn sig(self) -> (Vec<Ty>, Ty) {
        let (b, i, h, u) = (
            Ty::Bool,
            Ty::Int(Int::I64),
            Ty::Int(Int::U32),
            Ty::Int(Int::U64),
        );
        let ok = |t: Ty| Ty::Tuple(vec![t, Ty::Bool]);
        let slice = ok(Ty::Tuple(vec![h.clone(), u.clone()]));
        match self {
            ArenaFn::Boolean => (vec![b], h),
            ArenaFn::Int => (vec![i], ok(h)),
            ArenaFn::Interval => (vec![i.clone(), i], ok(h)),
            ArenaFn::GetInt | ArenaFn::Card | ArenaFn::Len | ArenaFn::TextLen => (vec![h], ok(i)),
            ArenaFn::GetBool | ArenaFn::IsABag => (vec![h], ok(b)),
            ArenaFn::Eq | ArenaFn::Mem | ArenaFn::Subseteq => (vec![h.clone(), h], ok(b)),
            ArenaFn::MemLazy | ArenaFn::SubseteqLazy => (vec![h.clone(), h], ok(b)),
            ArenaFn::Union
            | ArenaFn::Inter
            | ArenaFn::Diff
            | ArenaFn::Append
            | ArenaFn::Concat
            | ArenaFn::Apply
            | ArenaFn::Field
            | ArenaFn::FuncMerge
            | ArenaFn::Single => (vec![h.clone(), h.clone()], ok(h)),
            ArenaFn::BigUnion
            | ArenaFn::Powerset
            | ArenaFn::Head
            | ArenaFn::Tail
            | ArenaFn::Range
            | ArenaFn::Domain
            | ArenaFn::Text => (vec![h.clone()], ok(h)),
            ArenaFn::Subseq => (vec![h.clone(), i.clone(), i], ok(h)),
            ArenaFn::Except => (vec![h.clone(), h.clone(), h.clone()], ok(h)),
            ArenaFn::IsTuple => (vec![h, u], b),
            ArenaFn::Permute => (vec![h.clone(), h.clone()], h),
            ArenaFn::OrbitOk => (vec![h], ok(b)),
            ArenaFn::SymLess => (vec![h.clone(), h], b),
            ArenaFn::Members | ArenaFn::Elems => (vec![h], slice),
            ArenaFn::At => (vec![h, u], Ty::Int(Int::U32)),
            ArenaFn::TextWord => (vec![h, u.clone()], u),
            ArenaFn::VecNew => (vec![], u),
            ArenaFn::VecPush => (vec![u, h], Ty::Unit),
            ArenaFn::VecPush2 => (vec![u, h.clone(), h], Ty::Unit),
            ArenaFn::SetOfVec | ArenaFn::SeqOfVec | ArenaFn::RecOfVec | ArenaFn::FunOfVec => {
                (vec![u], ok(h))
            }
        }
    }

    /// Whether its result packs a success flag
    pub fn fallible(self) -> bool {
        matches!(self.sig().1, Ty::Tuple(_))
    }

    /// The operation `gm::name` names in the frontend's desugared model, where the buffer
    /// and slice calls stand for the Rust the generator writes around its `gm` calls
    pub fn from_name(n: &str) -> Option<ArenaFn> {
        ArenaFn::ALL.into_iter().find(|f| f.name() == n)
    }
}

/// A call of the sink
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum SinkCall {
    /// One successor produced by Next, before the state constraint
    Generated,
    /// A value left the range its encoding holds
    Overflow,
    /// A successor that satisfies the CONSTRAINT
    Emit(Box<Expr>),
    /// A successor the CONSTRAINT or ACTION_CONSTRAINT pruned failed a check TLC still makes
    /// on it, with this `u32` code; once per generated copy
    Pruned(Box<Expr>),
    /// A bool: whether the sink checks the successors the CONSTRAINT or ACTION_CONSTRAINT
    /// prunes, which guards the whole check so a sink that skips them neither runs it nor lets
    /// it hide a wide fork. Every backend's sink checks them but a Rust one with
    /// `Sink::PRUNED` false
    ChecksPruned,
    /// A bool: an initial state, before any check on it, true when the sink stops the walk of
    /// Init. Only `initial_states` and what it passes its sink to make it
    Initial(Box<Expr>),
    /// An event of a trace walk ([`crate::traced`]), whose sink is the trace's rather than the
    /// search's: a bool, true when the sink stops the walk
    Trace(TraceEvent),
}

impl SinkCall {
    /// The expressions it passes the sink, in evaluation order
    pub fn operands(&self) -> Vec<&Expr> {
        match self {
            SinkCall::Generated | SinkCall::Overflow | SinkCall::ChecksPruned => Vec::new(),
            SinkCall::Emit(x) | SinkCall::Pruned(x) | SinkCall::Initial(x) => vec![x],
            SinkCall::Trace(e) => e.operands(),
        }
    }

    /// [`Self::operands`], mutably
    pub fn operands_mut(&mut self) -> Vec<&mut Expr> {
        match self {
            SinkCall::Generated | SinkCall::Overflow | SinkCall::ChecksPruned => Vec::new(),
            SinkCall::Emit(x) | SinkCall::Pruned(x) | SinkCall::Initial(x) => vec![x],
            SinkCall::Trace(e) => e.operands_mut(),
        }
    }

    /// The sink protocol it belongs to
    pub fn protocol(&self) -> SinkProtocol {
        match self {
            SinkCall::Generated
            | SinkCall::Overflow
            | SinkCall::Emit(_)
            | SinkCall::Pruned(_)
            | SinkCall::ChecksPruned => SinkProtocol::Search,
            SinkCall::Initial(_) => SinkProtocol::Initial,
            SinkCall::Trace(_) => SinkProtocol::Trace,
        }
    }
}

/// Which sink a function takes: the search's, which `successors` reports to, the one
/// `initial_states` gives each initial state, or a trace walk's ([`crate::traced`]). A function
/// calls only one
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum SinkProtocol {
    Search,
    Initial,
    Trace,
}

/// What a trace walk reports of one build of a state's successors, in the order `successors`
/// makes the builds ([`crate::traced`]). Each operand is evaluated in field order
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum TraceEvent {
    /// `trace_kept(slot: u32, copies: u32, state: &State)`: a successor slot `slot` built and
    /// the CONSTRAINT keeps, with the copies of it TLC counts, each of which `successors` emits
    Kept {
        slot: Box<Expr>,
        copies: Box<Expr>,
        state: Box<Expr>,
    },
    /// `trace_overflow(slot: u32, site: u64, check: bool, cursor: &[u64; FAMW])`: a build of
    /// slot `slot` that stops the search, from the cursor `cursor`: a failed check (`check`),
    /// whose overflow site the successor's first word holds, or a count past `MULT_MAX`, whose
    /// site is `FORK_SITE`
    Overflow {
        slot: Box<Expr>,
        site: Box<Expr>,
        check: Box<Expr>,
        cursor: Box<Expr>,
    },
    /// `trace_pruned(slot: u32, code: u32, cursor: &[u64; FAMW])`: a build of slot `slot`, from
    /// the cursor `cursor`, of a successor the CONSTRAINT or ACTION_CONSTRAINT pruned that
    /// fails a check TLC still makes on it, with the nonzero code `pruned` gives
    Pruned {
        slot: Box<Expr>,
        code: Box<Expr>,
        cursor: Box<Expr>,
    },
    /// `trace_build(slot: u32, copies: u32, outcome: u32, code: u32, site: u64, cursor: &[u64;
    /// FAMW], state: &State)`: every enabled build of slot `slot` from the cursor `cursor`, as
    /// the ordered walk reports it, with the copies TLC counts and the
    /// [`warpspec_abi::TracedBuild`] `outcome` it decided: a pruned successor's check `code`
    /// (0 when it passes), or a failed check's `FAULT_*` code and its overflow `site`. `state`
    /// is the successor `build` wrote, complete for a kept or pruned one
    Build {
        slot: Box<Expr>,
        copies: Box<Expr>,
        outcome: Box<Expr>,
        code: Box<Expr>,
        site: Box<Expr>,
        cursor: Box<Expr>,
        state: Box<Expr>,
    },
}

impl TraceEvent {
    /// Its name as a sink method
    pub const fn name(&self) -> &'static str {
        match self {
            TraceEvent::Kept { .. } => "trace_kept",
            TraceEvent::Overflow { .. } => "trace_overflow",
            TraceEvent::Pruned { .. } => "trace_pruned",
            TraceEvent::Build { .. } => "trace_build",
        }
    }

    /// The expressions it passes, in evaluation order
    pub fn operands(&self) -> Vec<&Expr> {
        match self {
            TraceEvent::Kept {
                slot,
                copies,
                state,
            } => vec![slot, copies, state],
            TraceEvent::Overflow {
                slot,
                site,
                check,
                cursor,
            } => vec![slot, site, check, cursor],
            TraceEvent::Pruned { slot, code, cursor } => vec![slot, code, cursor],
            TraceEvent::Build {
                slot,
                copies,
                outcome,
                code,
                site,
                cursor,
                state,
            } => vec![slot, copies, outcome, code, site, cursor, state],
        }
    }

    /// [`Self::operands`], mutably
    pub fn operands_mut(&mut self) -> Vec<&mut Expr> {
        match self {
            TraceEvent::Kept {
                slot,
                copies,
                state,
            } => vec![slot, copies, state],
            TraceEvent::Overflow {
                slot,
                site,
                check,
                cursor,
            } => vec![slot, site, check, cursor],
            TraceEvent::Pruned { slot, code, cursor } => vec![slot, code, cursor],
            TraceEvent::Build {
                slot,
                copies,
                outcome,
                code,
                site,
                cursor,
                state,
            } => vec![slot, copies, outcome, code, site, cursor, state],
        }
    }

    /// The types its operands must have, in a model of `words` state words whose cursors have
    /// `famw` words
    pub fn operand_types(&self, words: u64, famw: u64) -> Vec<Ty> {
        let (u32_, u64_) = (Ty::Int(Int::U32), Ty::Int(Int::U64));
        let state = Ty::Array(Box::new(u64_.clone()), words);
        let cursor = Ty::Array(Box::new(u64_.clone()), famw);
        match self {
            TraceEvent::Kept { .. } => vec![u32_.clone(), u32_, state],
            TraceEvent::Overflow { .. } => vec![u32_, u64_, Ty::Bool, cursor],
            TraceEvent::Pruned { .. } => vec![u32_.clone(), u32_, cursor],
            TraceEvent::Build { .. } => vec![
                u32_.clone(),
                u32_.clone(),
                u32_.clone(),
                u32_,
                u64_,
                cursor,
                state,
            ],
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Expr {
    pub kind: ExprKind,
    pub ty: Ty,
}

/// An argument of a call: by reference only where the parameter is
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum Arg {
    Value(Expr),
    Place(Place),
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum ExprKind {
    /// An integer of the expression's type (u128 above i128::MAX as its two's-complement twin)
    Int(i128),
    Bool(bool),
    Local(Local),
    /// A module constant
    Const(String),
    Unary(UnOp, Box<Expr>),
    Binary(BinOp, Box<Expr>, Box<Expr>),
    Intrinsic(Intrinsic, Vec<Expr>),
    /// A conversion to the expression's type, as `as` converts: integers truncate or extend,
    /// a bool becomes 0 or 1
    Cast(Box<Expr>),
    /// Element `i` of an array of `n`, where `i` has any integer type. The index is compared at
    /// its full width: every backend traps unless `0 <= i < n`, so a negative index and one past
    /// 64 bits trap rather than wrap onto an element
    Index(Box<Expr>, Box<Expr>),
    Field(Box<Expr>, u32),
    Call {
        func: String,
        args: Vec<Arg>,
        sink: bool,
    },
    Sink(SinkCall),
    /// A call of the checker's runtime, its arguments by value
    Host(HostFn, Vec<Expr>),
    /// A call into the model's interned-value arena, its arguments by value
    Arena(ArenaFn, Vec<Expr>),
    /// `cond ? a : b`
    Select(Box<Expr>, Box<Expr>, Box<Expr>),
    Array(Vec<Expr>),
    /// `[v; n]`, n from the type
    Fill(Box<Expr>),
    Tuple(Vec<Expr>),
    /// A block whose value is the expression's: it ends with an [`Stmt::Exit`] to `label`
    /// on every path that does not diverge
    Block {
        label: Label,
        body: Block,
    },
}

impl Expr {
    /// Whether evaluating it may do more than read: it calls a function or the sink, or runs
    /// a block, whose statements may assign
    pub fn has_call(&self) -> bool {
        self.any(&Self::acts)
    }

    /// Whether the node itself calls or runs a block, whatever its operands do. A runtime call
    /// prints, or reads and sets the registers
    pub(crate) fn acts(&self) -> bool {
        matches!(
            self.kind,
            ExprKind::Call { .. }
                | ExprKind::Sink(_)
                | ExprKind::Host(..)
                | ExprKind::Arena(..)
                | ExprKind::Block { .. }
        )
    }

    /// Whether `f` holds for it or any expression inside it, a block's statements aside
    pub(crate) fn any(&self, f: &impl Fn(&Expr) -> bool) -> bool {
        Node::Expr(self).any(Walk::Operands, |node| matches!(node, Node::Expr(e) if f(e)))
    }
}

impl Func {
    /// The type of the value at `p`, a place in this function
    pub(crate) fn place_ty(&self, p: &Place) -> Option<&Ty> {
        match p {
            Place::Local(l) => self.locals.get(l.0 as usize).map(|d| &d.ty),
            Place::Index(b, _) => self.place_ty(b)?.array().map(|(t, _)| t),
            Place::Field(b, j) => self.place_ty(b)?.tuple()?.get(*j as usize),
        }
    }
}

impl Place {
    /// Whether `f` holds for any of its index expressions
    pub(crate) fn any(&self, f: &impl Fn(&Expr) -> bool) -> bool {
        self.indices(&mut |i| if i.any(f) { Err(()) } else { Ok(()) })
            .is_err()
    }

    /// The local it lies in
    pub fn root(&self) -> Local {
        match self {
            Place::Local(l) => *l,
            Place::Index(b, _) | Place::Field(b, _) => b.root(),
        }
    }
}

/// A module constant's value
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum ConstVal {
    Int(i128),
    Bool(bool),
    Array(Vec<ConstVal>),
    Tuple(Vec<ConstVal>),
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct Const {
    pub name: String,
    pub ty: Ty,
    pub value: ConstVal,
}

/// The part of the runtime that TLC evaluates while recovering traces
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RecoveryEffects {
    /// Number of startup register seeds before Init's own recorded operations
    pub seeds: usize,
    /// Init reads a register, so its recorded values need the original register state
    pub init_reads: bool,
    /// Last visible effect number through each slot's TLC action, empty for a pure Next
    pub through: Vec<u32>,
    /// Which checks of a state print, or read or write a register
    pub checks: CheckUses,
    /// What decides the states TLC expands again during the search, none where doing so shows
    /// nothing
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub revisits: Option<Revisits>,
}

/// Which checks of a state print, or read or write a register. A walk runs the constraints of a
/// successor, then the invariants of one they prune, which TLC does in another order where it
/// walks at random and only in part where it expands a state again
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct CheckUses {
    /// A CONSTRAINT or an ACTION_CONSTRAINT
    pub constraints: bool,
    pub invariants: bool,
}

/// What decides which expanded states TLC's temporal checks expand again
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Revisits {
    /// Registers used only as counters, whose bumps give one value in every order
    pub counters: Vec<i64>,
    /// One for each of TLC's liveness solutions that has a tableau, in evaluation order
    pub tableaux: Vec<Tableau>,
}

/// The particles of one of TLC's tableau graphs, the first `init` of them initial
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Tableau {
    pub init: usize,
    /// Whether reaching an accepting particle violates a check
    pub safety: bool,
    pub particles: Vec<Particle>,
}

/// One particle of a [`Tableau`]
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Particle {
    /// The state literals it tests in order, `atom << 1 | positive`
    pub literals: Vec<u32>,
    /// Whether a constant FALSE follows the literals
    pub blocked: bool,
    /// The particles it may step to
    pub next: Vec<u32>,
    pub accepting: bool,
}

/// A stop message that cannot be mistaken for the host's empty no-error sentinel
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "String")]
pub struct InitMessage(String);

impl TryFrom<String> for InitMessage {
    type Error = &'static str;

    fn try_from(message: String) -> Result<Self, Self::Error> {
        if message.is_empty() {
            return Err("empty initial stop message");
        }
        Ok(Self(message))
    }
}

impl std::ops::Deref for InitMessage {
    type Target = str;

    fn deref(&self) -> &str {
        &self.0
    }
}

impl std::fmt::Display for InitMessage {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self)
    }
}

/// Where TLC stops computing the initial states, after the last of `Meta::init`
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum InitStop {
    /// Evaluating the cfg's VIEW of the next initial state fails
    View,
    /// The next branch of Init raises TLC's error, worded as the run reports it
    Eval(InitMessage),
    /// Evaluating a CONSTRAINT on the next initial state raises TLC's error, worded as the run
    /// reports it; unlike an Init branch error, TLC's `-dfid` and `-simulate` check earlier
    /// initial states before stopping on it
    Constraint(InitMessage),
    /// Init raised before emitting its next state, with a fault the CPU can replay
    Generation {
        fault: warpspec_abi::wire::claim::Fault,
        message: InitMessage,
    },
}

impl InitStop {
    /// A failed Init branch, rejecting the empty no-error sentinel
    pub fn eval(message: impl Into<String>) -> Result<Self, &'static str> {
        InitMessage::try_from(message.into()).map(Self::Eval)
    }

    /// A failed initial constraint, rejecting the empty no-error sentinel
    pub fn constraint(message: impl Into<String>) -> Result<Self, &'static str> {
        InitMessage::try_from(message.into()).map(Self::Constraint)
    }
}

/// A check that can stop a run: Core's own in source order, kept even when optimization removes
/// one, then the lowering's, each of a value that may not fit
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct FaultSite {
    /// Original index in the program's site table
    pub id: u32,
    /// TLC failure and the stage where it occurred
    #[serde(with = "fault_code")]
    pub fault: warpspec_abi::FaultKind,
    /// Description attached to the check
    pub label: String,
    /// Source expression identity, when the check has one
    #[serde(deserialize_with = "Option::deserialize")]
    pub expr: Option<std::num::NonZeroU64>,
    /// The value that may not fit, which an encoding limit has and no other check does
    #[serde(deserialize_with = "Option::deserialize")]
    pub misfit: Option<Misfit>,
}

/// Where the model stops a run with one trap's fault code
///
/// The code gives the trap's reason and stage but not its place, so the lowering works the place
/// out from every trap it emitted ([`TrapPlaces::of`])
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TrapPlaces {
    #[serde(with = "fault_code")]
    fault: warpspec_abi::FaultKind,
    place: TrapPlace,
}

/// What a model can say of the place a trap stopped a run at
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum TrapPlace {
    /// Every trap with the code is this check
    Known(String),
    /// The trap is one of these checks, or one the model emitted without a site. Empty where
    /// it emitted no other
    Possible(Vec<String>),
}

impl TrapPlaces {
    /// The places of every trap of a model that records `sites` and emitted the traps in
    /// `unsited` with no site of their own. Statements that share one function keep each of
    /// their sites, so a trap there is known only where one check stands for all of them
    pub fn of(sites: &[FaultSite], unsited: &[warpspec_abi::FaultKind]) -> Vec<Self> {
        let mut traps: Vec<(warpspec_abi::FaultKind, Vec<String>)> = Vec::new();
        for (fault, label) in (sites.iter().map(|s| (s.fault, Some(&s.label))))
            .chain(unsited.iter().map(|fault| (*fault, None)))
            .filter(|(fault, _)| fault.trap_reason().is_some())
        {
            let at = traps
                .iter()
                .position(|(f, _)| *f == fault)
                .unwrap_or_else(|| {
                    traps.push((fault, Vec::new()));
                    traps.len() - 1
                });
            let labels = &mut traps[at].1;
            if let Some(label) = label
                && !labels.contains(label)
            {
                labels.push(label.clone());
            }
        }
        traps
            .into_iter()
            .map(|(fault, mut labels)| {
                let place = match labels.pop() {
                    Some(only) if labels.is_empty() && !unsited.contains(&fault) => {
                        TrapPlace::Known(only)
                    }
                    last => {
                        labels.extend(last);
                        TrapPlace::Possible(labels)
                    }
                };
                Self { fault, place }
            })
            .collect()
    }

    /// The reason and stage of the trap
    pub fn fault(&self) -> warpspec_abi::FaultKind {
        self.fault
    }

    pub fn place(&self) -> &TrapPlace {
        &self.place
    }
}

/// The number of a [`FaultSite`], its place in [`Meta::sites`] from 1, which a failed build
/// leaves in the successor's first word and a claim carries as `SiteRef::Table`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SiteNumber(std::num::NonZeroU32);

impl SiteNumber {
    /// The number of the site at `index`, none past what an id holds
    pub fn at(index: usize) -> Option<Self> {
        let number = u32::try_from(index).ok()?.checked_add(1)?;
        std::num::NonZeroU32::new(number).map(Self)
    }

    /// The number `site` gives, none where it is no number of a table
    pub fn of(site: warpspec_abi::SiteRef) -> Option<Self> {
        let warpspec_abi::SiteRef::Table(number) = site else {
            return None;
        };
        let number = u32::try_from(number).ok()?;
        std::num::NonZeroU32::new(number).map(Self)
    }

    /// The site's place in the table
    pub fn index(self) -> usize {
        self.0.get() as usize - 1
    }

    pub fn site(self) -> warpspec_abi::SiteRef {
        warpspec_abi::SiteRef::Table(self.0.get().into())
    }
}

impl Meta {
    /// The value the build that left `site` could not fit, none where it names no such value
    pub fn misfit(&self, site: warpspec_abi::SiteRef) -> Option<&Misfit> {
        self.sites
            .get(SiteNumber::of(site)?.index())?
            .misfit
            .as_ref()
    }
}

/// A value a step of Next makes that its place in the state or a register cannot hold
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct Misfit {
    pub kind: MisfitKind,
    /// The state variable the value was for, or the operator that made it
    pub at: String,
    /// What fits there, such as `at most 92 elements`
    pub detail: String,
    /// The index of the state variable whose storage was too small, none for a value that outgrew
    /// a register before any variable was given it
    #[serde(deserialize_with = "Option::deserialize")]
    pub stored: Option<u32>,
}

/// What about a value did not fit
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MisfitKind {
    /// An integer outside the range
    Int,
    /// A sequence longer than there is room for
    SeqLen,
    /// A set with more members than there is room for
    SetCap,
    /// A value the form has no code for
    Value,
}

impl std::fmt::Display for MisfitKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Int => "an integer",
            Self::SeqLen => "a sequence",
            Self::SetCap => "a set",
            Self::Value => "a value",
        })
    }
}

impl std::fmt::Display for Misfit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} in {} ({})", self.kind, self.at, self.detail)
    }
}

mod fault_code {
    use serde::{Deserialize, Deserializer, Serializer, de::Error};
    use warpspec_abi::FaultKind;

    pub fn serialize<S: Serializer>(fault: &FaultKind, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_u32(fault.to_code())
    }

    pub fn deserialize<'de, D: Deserializer<'de>>(decoder: D) -> Result<FaultKind, D::Error> {
        let code = u32::deserialize(decoder)?;
        FaultKind::from_code(code).ok_or_else(|| D::Error::custom("invalid fault code"))
    }
}

/// What verifying a witness needs when it runs the initial predicate again
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum InitReplay {
    /// The initial walk is independent of TLC registers
    Independent,
    /// The verifier cannot defer register reads, or independence is unproven
    LiveRegisters,
}

/// What the host needs besides the code
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Meta {
    /// u64 words per state
    pub words: u64,
    /// Init's states that satisfy the CONSTRAINT, `words` words each
    pub init: Vec<u64>,
    /// Init's states as TLC counts them generated
    pub init_generated: u64,
    pub check_deadlock: bool,
    /// The cfg's invariants, numbered from 1 by `invariants_hold`
    pub invariant_names: Vec<String>,
    pub inv_eval_error: u32,
    pub inv_overflow: u32,
    /// Whether the cfg has a SYMMETRY
    pub symmetry: bool,
    /// Whether the cfg's VIEW fingerprints the states (`fingerprint` hashes the view), so one
    /// fingerprint can stand for several states
    pub view: bool,
    /// Initial occurrences the search must replay without consulting the fingerprint table
    pub unkeyed_init: Vec<warpspec_abi::wire::claim::UnkeyedInit>,
    /// The first error after the initial states already generated
    #[serde(deserialize_with = "Option::deserialize")]
    pub init_stop: Option<InitStop>,
    /// A compiled pass needs no replay, but a witness must repeat Init
    pub init_replay: InitReplay,
    /// Whether `invariants_hold` fails with one code only (the generated model's
    /// `INV_ONE_CODE`), so the lowest code a level reports is the first TLC meets
    pub inv_one_code: bool,
    /// Used bits of the one packed word that is each state's own key (the generated model's
    /// `DENSE_KEY_BITS`): its fingerprint mixes the word as it is, so a dense bitmap over the
    /// word holds what a fingerprint table would. 0 for every other model
    pub dense_key_bits: u32,
    /// Which of the checks TLC makes the code holds
    pub checks: CheckCoverage,
    /// The place in Init's order of each of `init`'s states, then of each failing pruned
    /// state ([`PrunedCodes::init`](crate::coverage::PrunedCodes::init)): how many initial
    /// states Init generated before its state. Empty when the places are the entries' own
    /// indices
    pub init_at: Vec<u32>,
    /// Fault sites in Core order, including checks optimized away
    pub sites: Vec<FaultSite>,
    /// Where each trap the code emits can have stopped a run
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub trap_places: Vec<TrapPlaces>,
    /// Ordered TLC action index per executable slot
    pub tlc_action_ids: Vec<u32>,
    /// Whether the model calls the checker's runtime ([`HostFn`]), with `rt_start` replaying
    /// what Init printed and set
    pub runtime: bool,
    /// Whether the search runs on one worker, as the model writes TLC's registers or draws as
    /// it searches; Init's writes, and the search's reads and prints, leave it false
    pub one_worker: bool,
    /// Whether the search prints with Print or PrintT, so one worker checks in TLC's order;
    /// Init's prints alone, which `rt_start` replays, leave it false
    pub prints: bool,
    /// Effects evaluated again when TLC recovers a behavior
    #[serde(deserialize_with = "Option::deserialize")]
    pub recovery: Option<RecoveryEffects>,
    /// Whether the functions and liveness atoms are [`crate::opt::optimize`]d already
    /// ([`crate::opt::optimize_lowered`]), so a backend compiles them as they are
    pub optimized: bool,
    /// The state layout a counterexample trace decodes this module's states by, for a verdict
    /// module lowered with one: the Rust runner pairs the module with that layout only
    #[serde(deserialize_with = "Option::deserialize")]
    pub layout: Option<LayoutId>,
}

/// The identity of a state layout: a SHA-256 of the layout as `warpspec_trace` serializes it,
/// so two layouts of the same width, from another spec or another run of the same spec, never
/// pass for each other
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct LayoutId([u8; 32]);

#[cfg(feature = "runner")]
impl LayoutId {
    /// The identity of `layout`
    pub fn of(layout: &warpspec_trace::Layout) -> Self {
        Self::for_model(layout, None)
    }

    /// Identity of the state layout and the arena that gives its handles meaning
    pub fn for_model(layout: &warpspec_trace::Layout, arena: Option<&Intern>) -> Self {
        use sha2::{Digest, Sha256};
        let bytes = match arena {
            Some(spec) => serde_json::to_vec(&(layout, spec)),
            None => serde_json::to_vec(layout),
        }
        .expect("a state layout serializes");
        Self(Sha256::digest(bytes).into())
    }
}

impl Meta {
    /// The metadata of a module with no states, properties or reductions, holding `checks`.
    /// Everything but `checks` says the module has nothing of the kind, so a lowering sets each
    /// one it has
    pub fn empty(checks: CheckCoverage) -> Self {
        Self {
            words: 0,
            init: Vec::new(),
            init_generated: 0,
            check_deadlock: false,
            invariant_names: Vec::new(),
            inv_eval_error: warpspec_abi::INV_EVAL_ERROR,
            inv_overflow: warpspec_abi::INV_OVERFLOW,
            symmetry: false,
            view: false,
            unkeyed_init: Vec::new(),
            init_stop: None,
            init_replay: InitReplay::LiveRegisters,
            inv_one_code: false,
            dense_key_bits: 0,
            checks,
            init_at: Vec::new(),
            sites: Vec::new(),
            trap_places: Vec::new(),
            tlc_action_ids: Vec::new(),
            runtime: false,
            one_worker: false,
            prints: false,
            recovery: None,
            optimized: false,
            layout: None,
        }
    }

    /// Whether the initial VIEW stops the search
    pub fn view_init_error(&self) -> bool {
        self.init_stop == Some(InitStop::View)
    }

    /// Init's states as TLC counts them generated, and those `init` lists
    pub fn init_counts(&self) -> (u64, u64) {
        let kept = self.init.len() as u64 / self.words.max(1);
        (self.init_generated, kept)
    }

    /// Whether a compiled random walk can start from Init: its complete vector, every pruned
    /// state's words recorded, with a state to start from or a pruned one that fails a check, and
    /// no VIEW to compare them by
    pub fn walkable_init(&self) -> bool {
        use warpspec_abi::wire::claim::UnkeyedInit;
        let pruned = self
            .unkeyed_init
            .iter()
            .filter(|row| matches!(row, UnkeyedInit::Pruned { .. }))
            .count() as u64;
        !self.view
            && self.init_stop.is_none()
            && !(self.init.is_empty()
                && (self.checks.pruned_codes()).is_none_or(|codes| codes.init.is_empty()))
            && self
                .init_generated
                .checked_sub(pruned)
                .and_then(|kept| kept.checked_mul(self.words))
                == Some(self.init.len() as u64)
    }
}

/// The liveness pass a model's PROPERTIES need, as the generator's `live` module gives it
#[derive(Clone, Debug, Default, PartialEq)]
pub enum Liveness {
    /// The PROPERTIES need no liveness pass
    #[default]
    Off,
    /// The atoms lowered, as the functions `live_state` and `live_step`
    Lowered(Live),
    /// The atoms are outside the subset a backend translates, for the reason given; the
    /// safety search still lowers
    Unsupported(String),
}

/// The `live` module of a model whose atoms lowered; it serializes as the metadata the
/// liveness kernels' host reads ([`crate::meta::LiveMeta`]), its tables flattened in
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct Live {
    /// Atoms over one state, then atoms over a step
    pub state_atoms: u64,
    pub step_atoms: u64,
    /// `live_state(s, init, out)` and `live_step(s, t, real, out)`, which set atom bits in
    /// `out` and return 0, or the 1-based atom whose evaluation failed
    #[serde(skip)]
    pub funcs: Vec<Func>,
    /// The module's tables (atom names, fairness, property conjuncts and tableaux), by the
    /// snake_case form of each constant's name
    #[serde(flatten)]
    pub tables: BTreeMap<String, Table>,
}

impl Live {
    /// The tables as the liveness pass's hosts read them, every index in range
    pub fn meta(&self) -> Result<crate::meta::LiveMeta, String> {
        let m = serde_json::to_value(self)
            .and_then(serde_json::from_value::<crate::meta::LiveMeta>)
            .map_err(|e| format!("the liveness tables do not parse: {e}"))?;
        if (u64::from(m.state_atoms), u64::from(m.step_atoms))
            != (self.state_atoms, self.step_atoms)
        {
            return Err("the liveness tables' atom counts are not the module's".into());
        }
        m.check()
            .map_err(|e| format!("the liveness tables are inconsistent: {e}"))?;
        Ok(m)
    }

    /// u64 words of state atom bits, one at least so every buffer has a word
    pub fn state_words(&self) -> u64 {
        self.state_atoms.div_ceil(64).max(1)
    }

    /// u64 words of step atom bits, one at least
    pub fn step_words(&self) -> u64 {
        self.step_atoms.div_ceil(64).max(1)
    }
}

/// A constant table of the `live` module: nested slices and tuples of strings, integers and
/// bools, serialized as JSON arrays
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Table {
    Int(u64),
    Bool(bool),
    Str(String),
    List(Vec<Table>),
}

/// A lowered model: its constants and functions, with `successors`, `invariants_hold` and
/// `fingerprint` among them
#[derive(Clone, Debug, PartialEq)]
pub struct Module {
    pub consts: Vec<Const>,
    pub funcs: Vec<Func>,
    pub meta: Meta,
    /// The liveness pass's atoms, apart from `funcs` so a backend that cannot write them
    /// still writes the safety search
    pub live: Liveness,
    /// How a counterexample trace prints a state CONSTRAINT or ACTION_CONSTRAINT prunes, for a
    /// module lowered with those checks: the decoders, or why they
    /// are outside the subset, which leaves the search's checks intact
    pub pruned_trace: Option<Result<PrunedTrace, String>>,
    /// The interned-value arena the code's [`ExprKind::Arena`] calls reach, for a model whose
    /// values have no packed shape
    pub intern: Option<Intern>,
}

/// What a model's interned-value arena starts from, as the generated model seeds its own
/// (`warpspec_intern::gm::Model`): every handle the code names as a constant is one the seed
/// gives, so a backend's arena must replay it in the same order of names
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct Intern {
    /// The names TLC interns, in its order, which orders strings and model values
    pub order: Vec<String>,
    /// The seed's steps (`gm::encode_seed`)
    pub seed: Vec<u32>,
    /// The strings the seed's steps name by index
    pub seed_strs: Vec<String>,
    /// The sets [`ArenaFn::MemLazy`] and [`ArenaFn::SubseteqLazy`] test, by index
    pub lazies: Vec<LazySet>,
    /// The SYMMETRY group's elements [`ArenaFn::Permute`] applies, by index, each as the
    /// model values it maps to others
    pub perms: Vec<Vec<(String, String)>>,
}

/// A set tested for membership without listing it (`warpspec_intern::gm::Lazy`)
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum LazySet {
    /// A finite set, by its seeded handle
    Fin(u32),
    Int,
    Nat,
    Str,
    Subset(Box<LazySet>),
    Seq(Box<LazySet>),
    FuncSet(Box<LazySet>, Box<LazySet>),
    /// Fields by seeded string id
    RecSet(Vec<(u32, LazySet)>),
    Product(Vec<LazySet>),
    Cup(Box<LazySet>, Box<LazySet>),
    /// Every value, including model values
    Any,
}

/// One call a trace decoder makes on its value visitor
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum VisitOp {
    Int(i64),
    Bool(bool),
    String(String),
    ModelValue(String),
    /// Starts a compound value of kind set, sequence, record or function (0 to 3)
    Open(u32),
    Field(String),
    Close,
}

/// The generated `trace` module's decoders of the states CONSTRAINT or ACTION_CONSTRAINT
/// prunes, which only the interpreter runs: a counterexample prints one such state at most
#[derive(Clone, Debug, Default, PartialEq, Serialize, Deserialize)]
pub struct PrunedTrace {
    /// `pruned_var(s: &State, k: u32, it: &[u64; FAM], i: usize)` and the universe decoders it
    /// calls, whose visitor calls are the `Visit*` [`HostFn`]s
    pub funcs: Vec<Func>,
    /// The strings the visitor calls name, by index
    pub strings: Vec<String>,
    /// `init_pruned_var`: the visitor calls that decode variable `i` of the initial state at
    /// index `j` of [`PrunedCodes::init`](crate::coverage::PrunedCodes::init), by `(j, i)`
    pub init: Vec<((usize, usize), Vec<VisitOp>)>,
}

impl Module {
    /// Require one ordered TLC action index per slot, including repeated indices for splits
    pub fn check_action_slots(&self) -> Result<(), String> {
        let ids = &self.meta.tlc_action_ids;
        let slots = match self.consts.iter().find(|c| c.name == "SLOTS") {
            Some(c) => match c.value {
                ConstVal::Int(n) => u32::try_from(n).map_err(|_| "SLOTS out of range")?,
                _ => return Err("expected an integer SLOTS".into()),
            },
            None => 0,
        };
        if ids.len() != slots as usize
            || !ids.is_sorted()
            || (slots == 0 && self.funcs.iter().any(|f| f.name.starts_with("next_slot_")))
        {
            return Err("expected one ordered TLC action index per slot".into());
        }
        Ok(())
    }

    pub fn func(&self, name: &str) -> Option<&Func> {
        self.all_funcs().find(|f| f.name == name)
    }

    /// The functions, then the liveness atoms' when they lowered
    pub fn all_funcs(&self) -> impl Iterator<Item = &Func> {
        let live = match &self.live {
            Liveness::Lowered(l) => l.funcs.as_slice(),
            _ => &[],
        };
        self.funcs.iter().chain(live)
    }

    /// Widest integer in a constant, function signature or reachable expression, in bits
    pub fn widest_int(&self) -> u32 {
        self.consts
            .iter()
            .map(|c| c.ty.widest_int())
            .chain(self.all_funcs().map(Func::widest_int))
            .max()
            .unwrap_or(0)
    }
}

impl Func {
    /// Widest integer needed to emit this function, in bits
    pub(crate) fn widest_int(&self) -> u32 {
        let mut bits = self.ret.widest_int();
        // non-parameter locals get their types from initializers or places, but the
        // locals table also retains bindings from statements the optimizer removed
        for param in &self.params {
            if let Some(local) = self.locals.get(param.local.0 as usize) {
                bits = bits.max(local.ty.widest_int());
            }
        }
        Walk::Reachable.expressions(&self.body, |e| bits = bits.max(e.ty.widest_int()));
        bits
    }
}
