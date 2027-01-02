//! The subset of PTX the emitter writes, as data: virtual registers, the instructions over
//! them, function bodies and the module, and the printer that writes them as PTX text
//!
//! Every instruction is a value here rather than a line of text so the same code that prints
//! a module can be run by the crate's tests on the host (`test_support`), with no GPU. The
//! printer is a one-to-one spelling of each variant
//!
//! Registers are virtual and unlimited, as PTX's are; ptxas allocates the machine's. A
//! register is a predicate, 32 bits or 64 bits. Integers of 8 and 16 bits live in 32-bit
//! registers, normalized: zero-extended when unsigned, sign-extended when signed, so a
//! comparison or a division reads them as it reads a 32-bit value. A 128-bit integer is a
//! pair of 64-bit registers, its arithmetic built from the carry and high-half instructions

use std::collections::HashMap;
use std::fmt::Write as _;

/// A register class
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Class {
    Pred,
    B32,
    B64,
}

/// A virtual register of a function
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) struct Reg {
    pub class: Class,
    pub n: u32,
}

/// An operand: a register or an immediate, given as the bits of the operation's width
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Src {
    Reg(Reg),
    Imm(u64),
}

impl From<Reg> for Src {
    fn from(r: Reg) -> Self {
        Src::Reg(r)
    }
}

impl From<u64> for Src {
    fn from(v: u64) -> Self {
        Src::Imm(v)
    }
}

/// The integer type of an operation: its width and how it reads the bits
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum It {
    U32,
    S32,
    U64,
    S64,
}

impl It {
    pub fn of(bits64: bool, signed: bool) -> Self {
        match (bits64, signed) {
            (false, false) => It::U32,
            (false, true) => It::S32,
            (true, false) => It::U64,
            (true, true) => It::S64,
        }
    }

    pub fn wide(self) -> bool {
        matches!(self, It::U64 | It::S64)
    }

    pub fn signed(self) -> bool {
        matches!(self, It::S32 | It::S64)
    }

    pub fn class(self) -> Class {
        if self.wide() { Class::B64 } else { Class::B32 }
    }

    fn name(self) -> &'static str {
        match self {
            It::U32 => "u32",
            It::S32 => "s32",
            It::U64 => "u64",
            It::S64 => "s64",
        }
    }

    fn bits(self) -> &'static str {
        if self.wide() { "b64" } else { "b32" }
    }
}

/// One-operand integer operations
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Op1 {
    /// Bitwise not
    Not,
    /// Two's-complement negation, wrapping
    Neg,
    /// Population count, a 32-bit result
    Popc,
    /// Leading zeros, a 32-bit result
    Clz,
    /// Bit reversal
    Brev,
}

/// Two-operand integer operations; the shifts take a 32-bit amount, which the emitter masks
/// to the width first, since PTX clamps an amount past the width
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Op2 {
    Add,
    Sub,
    /// The low half of the product, wrapping
    Mul,
    /// The high half of the full product
    MulHi,
    /// Truncating division and remainder; the emitter first branches away on what Rust panics on
    Div,
    Rem,
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Min,
    Max,
}

/// An addition or subtraction of u64s through the carry flag, which only these instructions
/// read or write
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Carry {
    pub sub: bool,
    /// Adds the carry in (subtracts the borrow): `addc`, `subc`
    pub cin: bool,
    /// Sets the carry (the borrow) out: `.cc`
    pub cout: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Cmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// Logic on predicates
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PLogic {
    And,
    Or,
    Xor,
}

/// A memory access's type: the bytes moved, and for a load into a 32-bit register how the
/// narrow value extends
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Mt {
    U8,
    S8,
    U16,
    S16,
    U32,
    U64,
}

impl Mt {
    /// Bytes one value takes in memory
    pub fn bytes(self) -> u64 {
        match self {
            Mt::U8 | Mt::S8 => 1,
            Mt::U16 | Mt::S16 => 2,
            Mt::U32 => 4,
            Mt::U64 => 8,
        }
    }

    fn name(self) -> &'static str {
        match self {
            Mt::U8 => "u8",
            Mt::S8 => "s8",
            Mt::U16 => "u16",
            Mt::S16 => "s16",
            Mt::U32 => "u32",
            Mt::U64 => "u64",
        }
    }
}

/// A state space an address points into
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Space {
    /// A function's own memory
    Local,
    Global,
    /// Global memory nothing writes while the kernel runs, read through the read-only cache
    GlobalNc,
}

impl Space {
    fn name(self) -> &'static str {
        match self {
            Space::Local => "local",
            Space::Global => "global",
            Space::GlobalNc => "global.nc",
        }
    }
}

/// A symbol an address can be taken of
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum Sym {
    /// A local buffer of the function, by index into [`Body::locals`]
    Local(u32),
    /// Module data, by index into [`Module::data`]
    Data(u32),
}

/// A special register
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Sreg {
    TidX,
    NtidX,
    CtaidX,
    /// Blocks in the grid, which a grid-stride loop steps by
    NctaidX,
}

/// An atomic read-modify-write on a global word, a u64 or, for a 32-bit destination, a u32
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Atom {
    Add,
    Or,
    Max,
    Min,
    /// Compare and swap: the operand is the expected value, the second the new one
    Cas,
}

/// One instruction
#[derive(Clone, Debug, PartialEq)]
pub(crate) enum Inst {
    /// A copy of a register or an immediate of `d`'s class (a predicate takes 0 or 1)
    Mov {
        d: Reg,
        a: Src,
    },
    Op1 {
        op: Op1,
        t: It,
        d: Reg,
        a: Reg,
    },
    Op2 {
        op: Op2,
        t: It,
        d: Reg,
        a: Src,
        b: Src,
    },
    /// A u64 addition or subtraction through the carry flag
    Carry {
        op: Carry,
        d: Reg,
        a: Src,
        b: Src,
    },
    /// `d = a * b + c`, the low 64 bits
    MadLo {
        d: Reg,
        a: Src,
        b: Src,
        c: Src,
    },
    /// Bits `pos..pos + len` of `a`, extended by `t`'s signedness
    Bfe {
        t: It,
        d: Reg,
        a: Reg,
        pos: u32,
        len: u32,
    },
    /// An integer conversion: a 32-bit value extended by `at`'s signedness, or a 64-bit one
    /// truncated
    Cvt {
        dt: It,
        d: Reg,
        at: It,
        a: Reg,
    },
    Setp {
        c: Cmp,
        t: It,
        d: Reg,
        a: Src,
        b: Src,
    },
    /// `d = p ? a : b`
    Selp {
        t: It,
        d: Reg,
        a: Src,
        b: Src,
        p: Reg,
    },
    PLogic {
        op: PLogic,
        d: Reg,
        a: Reg,
        b: Reg,
    },
    PNot {
        d: Reg,
        a: Reg,
    },
    /// The address of a symbol in its own state space
    Addr {
        d: Reg,
        sym: Sym,
    },
    Ld {
        sp: Space,
        mt: Mt,
        d: Reg,
        a: Reg,
        off: i64,
    },
    St {
        sp: Space,
        mt: Mt,
        a: Reg,
        off: i64,
        v: Src,
    },
    Label(u32),
    /// A branch, when `p` (or its negation) holds when given
    Bra {
        l: u32,
        p: Option<(Reg, bool)>,
    },
    /// A jump to `ls[i]`, `i` in range; `table` labels the target list
    BrxIdx {
        i: Reg,
        ls: Vec<u32>,
        table: u32,
    },
    /// Returns, with the values of the function's return registers
    Ret,
    Call {
        rets: Vec<Reg>,
        f: String,
        args: Vec<Reg>,
    },
    Sreg {
        d: Reg,
        s: Sreg,
    },
    LdParam {
        d: Reg,
        name: String,
    },
    /// A generic address as a global one
    CvtaGlobal {
        d: Reg,
        a: Reg,
    },
    /// `d = a * b`, two u32 to a u64
    MulWide {
        d: Reg,
        a: Reg,
        b: Reg,
    },
    Atom {
        op: Atom,
        d: Reg,
        a: Reg,
        off: i64,
        b: Src,
        c: Option<Src>,
    },
    /// A relaxed atomic read of a word other threads change with atomics, as wide as `d`
    LdRelaxed {
        d: Reg,
        a: Reg,
        off: i64,
    },
    /// A relaxed atomic write of a u32 or u64 other threads read while it runs
    StRelaxed {
        mt: Mt,
        a: Reg,
        off: i64,
        v: Src,
    },
    /// The 32-bit value of the lane whose id is this one's xor `lane`
    Shfl {
        d: Reg,
        a: Reg,
        lane: u32,
    },
    Split {
        lo: Reg,
        hi: Reg,
        a: Reg,
    },
    Join {
        d: Reg,
        lo: Reg,
        hi: Reg,
    },
}

/// A local buffer: bytes and alignment
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LocalBuf {
    pub size: u64,
    pub align: u64,
}

/// A function body being built: its instructions, register and label counters, and local
/// buffers. After an unconditional branch or a return, instructions up to the next
/// label are unreachable and dropped
#[derive(Clone, Debug, Default)]
pub(crate) struct Body {
    pub insts: Vec<Inst>,
    counts: [u32; 3],
    labels: u32,
    pub locals: Vec<LocalBuf>,
    dead: bool,
}

impl Body {
    pub fn reg(&mut self, class: Class) -> Reg {
        let k = class as usize;
        let n = self.counts[k];
        self.counts[k] += 1;
        Reg { class, n }
    }

    pub fn count(&self, class: Class) -> u32 {
        self.counts[class as usize]
    }

    pub fn live(&self) -> bool {
        !self.dead
    }

    pub fn push(&mut self, i: Inst) {
        if let Inst::Label(_) = i {
            self.dead = false;
        } else if self.dead {
            return;
        }
        let ends = matches!(
            i,
            Inst::Bra { p: None, .. } | Inst::BrxIdx { .. } | Inst::Ret
        );
        self.insts.push(i);
        if ends {
            self.dead = true;
        }
    }

    pub fn label(&mut self) -> u32 {
        self.labels += 1;
        self.labels
    }

    pub fn place(&mut self, l: u32) {
        self.push(Inst::Label(l));
    }

    pub fn goto(&mut self, l: u32) {
        self.push(Inst::Bra { l, p: None });
    }

    /// Branches to `l` when `p` is `when`
    pub fn branch(&mut self, p: Reg, when: bool, l: u32) {
        self.push(Inst::Bra {
            l,
            p: Some((p, !when)),
        });
    }

    pub fn local(&mut self, size: u64, align: u64) -> Sym {
        self.locals.push(LocalBuf {
            size: size.max(1),
            align: align.max(1),
        });
        Sym::Local(self.locals.len() as u32 - 1)
    }

    pub fn imm(&mut self, class: Class, v: u64) -> Reg {
        let d = self.reg(class);
        self.push(Inst::Mov { d, a: Src::Imm(v) });
        d
    }

    pub fn copy(&mut self, a: Reg) -> Reg {
        let d = self.reg(a.class);
        self.push(Inst::Mov { d, a: Src::Reg(a) });
        d
    }

    /// Ends the code whose traps went to the label `trap`: a copy of each register of `regs`,
    /// which on the path from a trap holds the value beside it instead, after `handle` ran there.
    /// Code that cannot trap costs nothing
    pub fn on_trap(
        &mut self,
        trap: u32,
        regs: &[(Reg, u64)],
        handle: impl FnOnce(&mut Self),
    ) -> Vec<Reg> {
        let reached = self.insts.iter().any(|i| match i {
            Inst::Bra { l, .. } => *l == trap,
            Inst::BrxIdx { ls, .. } => ls.contains(&trap),
            _ => false,
        });
        if !reached {
            return regs.iter().map(|&(r, _)| r).collect();
        }
        let out: Vec<Reg> = regs.iter().map(|&(r, _)| self.copy(r)).collect();
        let done = self.label();
        self.goto(done);
        self.place(trap);
        handle(self);
        for (&d, &(_, v)) in out.iter().zip(regs) {
            self.push(Inst::Mov { d, a: Src::Imm(v) });
        }
        self.place(done);
        out
    }

    pub fn op1(&mut self, op: Op1, t: It, a: Reg) -> Reg {
        let class = match op {
            Op1::Popc | Op1::Clz => Class::B32,
            _ => t.class(),
        };
        let d = self.reg(class);
        self.push(Inst::Op1 { op, t, d, a });
        d
    }

    pub fn op2(&mut self, op: Op2, t: It, a: impl Into<Src>, b: impl Into<Src>) -> Reg {
        let d = self.reg(t.class());
        self.push(Inst::Op2 {
            op,
            t,
            d,
            a: a.into(),
            b: b.into(),
        });
        d
    }

    pub fn setp(&mut self, c: Cmp, t: It, a: impl Into<Src>, b: impl Into<Src>) -> Reg {
        let d = self.reg(Class::Pred);
        self.push(Inst::Setp {
            c,
            t,
            d,
            a: a.into(),
            b: b.into(),
        });
        d
    }

    pub fn selp(&mut self, t: It, a: impl Into<Src>, b: impl Into<Src>, p: Reg) -> Reg {
        let d = self.reg(t.class());
        self.push(Inst::Selp {
            t,
            d,
            a: a.into(),
            b: b.into(),
            p,
        });
        d
    }

    pub fn plogic(&mut self, op: PLogic, a: Reg, b: Reg) -> Reg {
        let d = self.reg(Class::Pred);
        self.push(Inst::PLogic { op, d, a, b });
        d
    }

    pub fn pnot(&mut self, a: Reg) -> Reg {
        let d = self.reg(Class::Pred);
        self.push(Inst::PNot { d, a });
        d
    }

    pub fn cvt(&mut self, dt: It, at: It, a: Reg) -> Reg {
        let d = self.reg(dt.class());
        self.push(Inst::Cvt { dt, d, at, a });
        d
    }

    pub fn ld(&mut self, sp: Space, mt: Mt, a: Reg, off: i64) -> Reg {
        let d = self.reg(if mt == Mt::U64 {
            Class::B64
        } else {
            Class::B32
        });
        self.push(Inst::Ld { sp, mt, d, a, off });
        d
    }

    pub fn addr(&mut self, sym: Sym) -> Reg {
        let d = self.reg(Class::B64);
        self.push(Inst::Addr { d, sym });
        d
    }

    pub fn call(&mut self, f: &str, ret: Option<Class>, args: Vec<Reg>) -> Option<Reg> {
        let rets: Vec<Class> = ret.into_iter().collect();
        self.call_n(f, &rets, args).pop()
    }

    /// A call of a function returning registers of `rets`
    pub fn call_n(&mut self, f: &str, rets: &[Class], args: Vec<Reg>) -> Vec<Reg> {
        let rets: Vec<Reg> = rets.iter().map(|&c| self.reg(c)).collect();
        self.push(Inst::Call {
            rets: rets.clone(),
            f: f.to_string(),
            args,
        });
        rets
    }

    /// A u64 addition or subtraction through the carry flag
    pub fn carry(&mut self, op: Carry, a: impl Into<Src>, b: impl Into<Src>) -> Reg {
        let d = self.reg(Class::B64);
        self.push(Inst::Carry {
            op,
            d,
            a: a.into(),
            b: b.into(),
        });
        d
    }

    /// `a * b + c` of u64s, the low 64 bits
    pub fn mad_lo(&mut self, a: impl Into<Src>, b: impl Into<Src>, c: impl Into<Src>) -> Reg {
        let d = self.reg(Class::B64);
        self.push(Inst::MadLo {
            d,
            a: a.into(),
            b: b.into(),
            c: c.into(),
        });
        d
    }
}

/// How a function is entered
#[derive(Clone, Debug)]
pub(crate) enum Kind {
    /// A kernel, its parameters u64s loaded with [`Inst::LdParam`] by name
    Entry { params: Vec<String> },
    /// A device function, its parameters and return values in registers. Several return
    /// values, which must be 64-bit, are printed as a `.param` aggregate the function stores
    /// them in before it returns and the caller loads them from, since ptxas keeps the ABI only
    /// for functions that return at most one register
    Func { params: Vec<Reg>, rets: Vec<Reg> },
}

#[derive(Clone, Debug)]
pub(crate) struct Function {
    pub name: String,
    pub kind: Kind,
    pub body: Body,
}

/// Initialized read-only data in global memory
#[derive(Clone, Debug)]
pub(crate) struct Data {
    pub name: String,
    pub align: u64,
    pub bytes: Vec<u8>,
}

/// A whole PTX module
#[derive(Clone, Debug)]
pub(crate) struct Module {
    /// `.version`, as (major, minor)
    pub version: (u32, u32),
    /// `.target sm_XX`
    pub sm: u32,
    pub data: Vec<Data>,
    /// Device functions and kernels, with forward declarations for call cycles
    pub funcs: Vec<Function>,
}

impl Module {
    /// The module as PTX text
    pub fn print(&self) -> String {
        let mut out = format!(
            "// written by warpspec-ptx, the direct PTX emitter\n.version {}.{}\n.target sm_{}\n.address_size 64\n\n",
            self.version.0, self.version.1, self.sm
        );
        for d in &self.data {
            let bytes: Vec<String> = d.bytes.iter().map(u8::to_string).collect();
            writeln!(
                out,
                ".global .align {} .b8 {}[{}] = {{{}}};",
                d.align,
                d.name,
                d.bytes.len().max(1),
                if bytes.is_empty() {
                    "0".to_string()
                } else {
                    bytes.join(", ")
                }
            )
            .unwrap();
        }
        out.push('\n');
        // a recursive component has no definition order that puts every callee first
        for f in &self.funcs {
            if matches!(f.kind, Kind::Func { .. }) {
                Printer::new(self, f).signature(&mut out);
                out.push_str(";\n");
            }
        }
        for f in &self.funcs {
            Printer::new(self, f).run(&mut out);
            out.push('\n');
        }
        out
    }
}

struct Printer<'a> {
    m: &'a Module,
    f: &'a Function,
    /// Registers spelled by their role: parameters and the return value
    names: HashMap<Reg, String>,
}

impl<'a> Printer<'a> {
    fn new(m: &'a Module, f: &'a Function) -> Self {
        let mut names = HashMap::new();
        if let Kind::Func { params, rets } = &f.kind {
            for (k, p) in params.iter().enumerate() {
                names.insert(*p, format!("%a{k}"));
            }
            if let [r] = rets.as_slice() {
                names.insert(*r, "%ret".to_string());
            }
        }
        Printer { m, f, names }
    }

    fn reg(&self, r: Reg) -> String {
        if let Some(n) = self.names.get(&r) {
            return n.clone();
        }
        match r.class {
            Class::Pred => format!("%p{}", r.n),
            Class::B32 => format!("%r{}", r.n),
            Class::B64 => format!("%rd{}", r.n),
        }
    }

    /// An operand of an operation `wide` bits wide; an immediate is written as the value it
    /// has in the operation's type, so ptxas never has to narrow or reinterpret a literal
    fn src(&self, s: Src, wide: bool) -> String {
        self.src_as(s, wide, false)
    }

    fn src_as(&self, s: Src, wide: bool, signed: bool) -> String {
        match s {
            Src::Reg(r) => self.reg(r),
            Src::Imm(v) => match (wide, signed) {
                (true, true) => format!("{}", v as i64),
                (true, false) => format!("{v}"),
                (false, true) => format!("{}", v as u32 as i32),
                (false, false) => format!("{}", v as u32),
            },
        }
    }

    fn class_name(c: Class) -> &'static str {
        match c {
            Class::Pred => "pred",
            Class::B32 => "b32",
            Class::B64 => "b64",
        }
    }

    fn sym(&self, s: &Sym) -> String {
        match s {
            Sym::Local(k) => format!("ws_l{k}"),
            Sym::Data(k) => self.m.data[*k as usize].name.clone(),
        }
    }

    fn addr(&self, a: Reg, off: i64) -> String {
        if off == 0 {
            format!("[{}]", self.reg(a))
        } else {
            format!("[{}+{off}]", self.reg(a))
        }
    }

    fn signature(&self, out: &mut String) {
        let f = self.f;
        match &f.kind {
            Kind::Entry { params } => {
                let ps: Vec<String> = params.iter().map(|p| format!(".param .u64 {p}")).collect();
                write!(out, ".visible .entry {}({})", f.name, ps.join(", ")).unwrap();
            }
            Kind::Func { params, rets } => {
                let ret = match rets.as_slice() {
                    [] => String::new(),
                    [r] => format!("(.reg .{} %ret) ", Self::class_name(r.class)),
                    rs => format!("(.param .align 8 .b8 {RETS}[{}]) ", 8 * rs.len()),
                };
                let ps: Vec<String> = params
                    .iter()
                    .enumerate()
                    .map(|(k, p)| format!(".reg .{} %a{k}", Self::class_name(p.class)))
                    .collect();
                write!(out, ".func {ret}{}({})", f.name, ps.join(", ")).unwrap();
            }
        }
    }

    fn run(&self, out: &mut String) {
        self.signature(out);
        out.push_str("\n{\n");
        let b = &self.f.body;
        for (c, pre) in [(Class::Pred, "p"), (Class::B32, "r"), (Class::B64, "rd")] {
            writeln!(
                out,
                "    .reg .{} %{pre}<{}>;",
                Self::class_name(c),
                b.count(c).max(1)
            )
            .unwrap();
        }
        for (k, l) in b.locals.iter().enumerate() {
            writeln!(
                out,
                "    .local .align {} .b8 ws_l{k}[{}];",
                l.align, l.size
            )
            .unwrap();
        }
        for i in &b.insts {
            self.inst(i, out);
        }
        out.push_str("}\n");
    }

    fn inst(&self, i: &Inst, out: &mut String) {
        let line = match i {
            Inst::Mov { d, a } => match d.class {
                // PTX moves no immediate into a predicate
                Class::Pred => match a {
                    Src::Imm(v) => format!("setp.ne.u32 {}, {}, 0;", self.reg(*d), v & 1),
                    Src::Reg(r) => format!("mov.pred {}, {};", self.reg(*d), self.reg(*r)),
                },
                c => format!(
                    "mov.{} {}, {};",
                    Self::class_name(c),
                    self.reg(*d),
                    self.src(*a, c == Class::B64)
                ),
            },
            Inst::Op1 { op, t, d, a } => {
                let (name, ty) = match op {
                    Op1::Not => ("not", t.bits()),
                    Op1::Neg => ("neg", if t.wide() { "s64" } else { "s32" }),
                    Op1::Popc => ("popc", t.bits()),
                    Op1::Clz => ("clz", t.bits()),
                    Op1::Brev => ("brev", t.bits()),
                };
                format!("{name}.{ty} {}, {};", self.reg(*d), self.reg(*a))
            }
            Inst::Op2 { op, t, d, a, b } => {
                let w = t.wide();
                let (name, ty) = match op {
                    Op2::Add => ("add", t.name()),
                    Op2::Sub => ("sub", t.name()),
                    Op2::Mul => ("mul.lo", t.name()),
                    Op2::MulHi => ("mul.hi", t.name()),
                    Op2::Div => ("div", t.name()),
                    Op2::Rem => ("rem", t.name()),
                    Op2::And => ("and", t.bits()),
                    Op2::Or => ("or", t.bits()),
                    Op2::Xor => ("xor", t.bits()),
                    Op2::Shl => ("shl", t.bits()),
                    Op2::Shr => ("shr", t.name()),
                    Op2::Min => ("min", t.name()),
                    Op2::Max => ("max", t.name()),
                };
                // a shift amount is always 32 bits
                let bw = w && !matches!(op, Op2::Shl | Op2::Shr);
                let sg = t.signed();
                format!(
                    "{name}.{ty} {}, {}, {};",
                    self.reg(*d),
                    self.src_as(*a, w, sg),
                    self.src_as(*b, bw, sg && bw == w)
                )
            }
            Inst::Carry { op, d, a, b } => format!(
                "{}{}{}.u64 {}, {}, {};",
                if op.sub { "sub" } else { "add" },
                if op.cin { "c" } else { "" },
                if op.cout { ".cc" } else { "" },
                self.reg(*d),
                self.src(*a, true),
                self.src(*b, true)
            ),
            Inst::MadLo { d, a, b, c } => format!(
                "mad.lo.u64 {}, {}, {}, {};",
                self.reg(*d),
                self.src(*a, true),
                self.src(*b, true),
                self.src(*c, true)
            ),
            Inst::Bfe { t, d, a, pos, len } => {
                format!(
                    "bfe.{} {}, {}, {pos}, {len};",
                    t.name(),
                    self.reg(*d),
                    self.reg(*a)
                )
            }
            Inst::Cvt { dt, d, at, a } => {
                format!(
                    "cvt.{}.{} {}, {};",
                    dt.name(),
                    at.name(),
                    self.reg(*d),
                    self.reg(*a)
                )
            }
            Inst::Setp { c, t, d, a, b } => {
                let c = match c {
                    Cmp::Eq => "eq",
                    Cmp::Ne => "ne",
                    Cmp::Lt => "lt",
                    Cmp::Le => "le",
                    Cmp::Gt => "gt",
                    Cmp::Ge => "ge",
                };
                format!(
                    "setp.{c}.{} {}, {}, {};",
                    t.name(),
                    self.reg(*d),
                    self.src_as(*a, t.wide(), t.signed()),
                    self.src_as(*b, t.wide(), t.signed())
                )
            }
            Inst::Selp { t, d, a, b, p } => format!(
                "selp.{} {}, {}, {}, {};",
                t.bits(),
                self.reg(*d),
                self.src(*a, t.wide()),
                self.src(*b, t.wide()),
                self.reg(*p)
            ),
            Inst::PLogic { op, d, a, b } => {
                let op = match op {
                    PLogic::And => "and",
                    PLogic::Or => "or",
                    PLogic::Xor => "xor",
                };
                format!(
                    "{op}.pred {}, {}, {};",
                    self.reg(*d),
                    self.reg(*a),
                    self.reg(*b)
                )
            }
            Inst::PNot { d, a } => format!("not.pred {}, {};", self.reg(*d), self.reg(*a)),
            Inst::Addr { d, sym } => format!("mov.u64 {}, {};", self.reg(*d), self.sym(sym)),
            Inst::Ld { sp, mt, d, a, off } => format!(
                "ld.{}.{} {}, {};",
                sp.name(),
                mt.name(),
                self.reg(*d),
                self.addr(*a, *off)
            ),
            Inst::St { sp, mt, a, off, v } => format!(
                "st.{}.{} {}, {};",
                sp.name(),
                mt.name(),
                self.addr(*a, *off),
                self.src(*v, *mt == Mt::U64)
            ),
            Inst::Label(l) => {
                writeln!(out, "$L{l}:").unwrap();
                return;
            }
            Inst::Bra { l, p } => match p {
                None => format!("bra.uni $L{l};"),
                Some((p, false)) => format!("@{} bra $L{l};", self.reg(*p)),
                Some((p, true)) => format!("@!{} bra $L{l};", self.reg(*p)),
            },
            Inst::BrxIdx { i, ls, table } => {
                let ls: Vec<String> = ls.iter().map(|l| format!("$L{l}")).collect();
                // a target list is declared before the branch that reads it
                writeln!(out, "$Lt{table}: .branchtargets {};", ls.join(", ")).unwrap();
                format!("brx.idx {}, $Lt{table};", self.reg(*i))
            }
            Inst::Ret => match &self.f.kind {
                Kind::Func { rets, .. } if rets.len() > 1 => {
                    let mut s = String::new();
                    for (k, r) in rets.iter().enumerate() {
                        assert_eq!(r.class, Class::B64, "a return value of several is a u64");
                        write!(
                            s,
                            "st.param.b64 [{RETS}+{}], {};\n    ",
                            8 * k,
                            self.reg(*r)
                        )
                        .unwrap();
                    }
                    s.push_str("ret;");
                    s
                }
                _ => "ret;".to_string(),
            },
            Inst::Call { rets, f, args } => {
                let args: Vec<String> = args.iter().map(|a| self.reg(*a)).collect();
                let operands = if args.is_empty() {
                    String::new()
                } else {
                    format!(", ({})", args.join(", "))
                };
                match rets.as_slice() {
                    [] => format!("call.uni {f}{operands};"),
                    [r] => format!("call.uni ({}), {f}{operands};", self.reg(*r)),
                    rs => {
                        // the aggregate lives in a block of its own, as each call's must
                        let mut s = format!(
                            "{{\n    .param .align 8 .b8 {GOT}[{}];\n    call.uni ({GOT}), {f}{operands};",
                            8 * rs.len()
                        );
                        for (k, r) in rs.iter().enumerate() {
                            assert_eq!(r.class, Class::B64, "a return value of several is a u64");
                            write!(s, "\n    ld.param.b64 {}, [{GOT}+{}];", self.reg(*r), 8 * k)
                                .unwrap();
                        }
                        s.push_str("\n    }");
                        s
                    }
                }
            }
            Inst::Sreg { d, s } => {
                let s = match s {
                    Sreg::TidX => "%tid.x",
                    Sreg::NtidX => "%ntid.x",
                    Sreg::CtaidX => "%ctaid.x",
                    Sreg::NctaidX => "%nctaid.x",
                };
                format!("mov.u32 {}, {s};", self.reg(*d))
            }
            Inst::LdParam { d, name } => format!("ld.param.u64 {}, [{name}];", self.reg(*d)),
            Inst::CvtaGlobal { d, a } => {
                format!("cvta.to.global.u64 {}, {};", self.reg(*d), self.reg(*a))
            }
            Inst::MulWide { d, a, b } => format!(
                "mul.wide.u32 {}, {}, {};",
                self.reg(*d),
                self.reg(*a),
                self.reg(*b)
            ),
            Inst::Atom {
                op,
                d,
                a,
                off,
                b,
                c,
            } => {
                let w = d.class == Class::B64;
                let op = match (op, w) {
                    (Atom::Add, true) => "add.u64",
                    (Atom::Or, true) => "or.b64",
                    (Atom::Max, true) => "max.u64",
                    (Atom::Min, true) => "min.u64",
                    (Atom::Cas, true) => "cas.b64",
                    (Atom::Add, false) => "add.u32",
                    (Atom::Or, false) => "or.b32",
                    (Atom::Max, false) => "max.u32",
                    (Atom::Min, false) => "min.u32",
                    (Atom::Cas, false) => "cas.b32",
                };
                let mut s = format!(
                    "atom.global.{op} {}, {}, {}",
                    self.reg(*d),
                    self.addr(*a, *off),
                    self.src(*b, w)
                );
                if let Some(c) = c {
                    write!(s, ", {}", self.src(*c, w)).unwrap();
                }
                s.push(';');
                s
            }
            Inst::LdRelaxed { d, a, off } => format!(
                "ld.relaxed.gpu.global.{} {}, {};",
                if d.class == Class::B64 { "u64" } else { "u32" },
                self.reg(*d),
                self.addr(*a, *off)
            ),
            Inst::StRelaxed { mt, a, off, v } => format!(
                "st.relaxed.gpu.global.{} {}, {};",
                mt.name(),
                self.addr(*a, *off),
                self.src(*v, *mt == Mt::U64)
            ),
            Inst::Shfl { d, a, lane } => format!(
                "shfl.sync.bfly.b32 {}, {}, {lane}, 31, -1;",
                self.reg(*d),
                self.reg(*a)
            ),
            Inst::Split { lo, hi, a } => format!(
                "mov.b64 {{{}, {}}}, {};",
                self.reg(*lo),
                self.reg(*hi),
                self.reg(*a)
            ),
            Inst::Join { d, lo, hi } => format!(
                "mov.b64 {}, {{{}, {}}};",
                self.reg(*d),
                self.reg(*lo),
                self.reg(*hi)
            ),
        };
        out.push_str("    ");
        out.push_str(&line);
        out.push('\n');
    }
}

/// The `.param` aggregate a function returns several values in
const RETS: &str = "ws_rets";

/// The `.param` aggregate a call of such a function receives them in; another name, as a
/// function returning several values may itself call one
const GOT: &str = "ws_got";
