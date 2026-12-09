//! A host simulator of the emitted instruction list, so the tests run the PTX's semantics
//! against `warpspec_lir::interp` with no GPU
//!
//! It runs one thread at a time, each its own block of one thread: lane 0 of a warp of one,
//! whose shuffles read 0 from the absent lanes, so the warp reductions pass each thread's
//! counters through. Memory is one arena whose regions know their state space and every
//! access must be aligned and in bounds of a region of its space, as on the device; what PTX
//! leaves undefined (a zero divisor, `MIN / -1`, a jump-table index out of range, a carry
//! read before an instruction of the same straight-line run sets it) is an error here rather
//! than some value

use std::collections::HashMap;
use std::rc::Rc;

use crate::isa::{
    Atom, Class, Cmp, Function, Inst, It, Kind, Module, Mt, Op1, Op2, PLogic, Reg, Space, Src,
    Sreg, Sym,
};

/// Why a run stopped short: a trap, or something PTX leaves undefined
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stop {
    Trap,
    Undefined(String),
    OutOfFuel,
}

type R<T> = Result<T, Stop>;

fn undefined<T>(why: impl Into<String>) -> R<T> {
    Err(Stop::Undefined(why.into()))
}

/// A device function the test replaces with host code, given the call's arguments
pub(crate) type Hook<'h> = Box<dyn FnMut(&mut Memory, &[u64]) -> u64 + 'h>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Region {
    Global,
    Local,
}

/// The device's memory: one arena of regions, each global or one function call's local
pub(crate) struct Memory {
    bytes: Vec<u8>,
    /// (start, end, kind), in address order
    regions: Vec<(u64, u64, Region)>,
}

/// Where the arena starts, so no region is at address 0
const BASE: u64 = 0x1000;

impl Memory {
    fn new() -> Self {
        Memory {
            bytes: Vec::new(),
            regions: Vec::new(),
        }
    }

    fn top(&self) -> u64 {
        BASE + self.bytes.len() as u64
    }

    fn alloc(&mut self, size: u64, align: u64, kind: Region) -> u64 {
        let start = self.top().next_multiple_of(align.max(8));
        let end = start + size.max(1);
        self.bytes.resize((end - BASE) as usize, 0);
        self.regions.push((start, end, kind));
        start
    }

    /// A zeroed global buffer of `words` u64s
    pub fn buffer(&mut self, words: u64) -> u64 {
        self.alloc(words * 8, 8, Region::Global)
    }

    /// Drops every region from `mark` on, the locals of the calls that returned
    fn release(&mut self, mark: (usize, usize)) {
        self.bytes.truncate(mark.0);
        self.regions.truncate(mark.1);
    }

    fn mark(&self) -> (usize, usize) {
        (self.bytes.len(), self.regions.len())
    }

    fn check(&self, a: u64, n: u64, sp: Space) -> R<usize> {
        let want = match sp {
            Space::Local => Region::Local,
            Space::Global | Space::GlobalNc => Region::Global,
        };
        if !a.is_multiple_of(n) {
            return undefined(format!("a {n}-byte access at {a:#x}, misaligned"));
        }
        let i = self.regions.partition_point(|r| r.0 <= a);
        match i.checked_sub(1).map(|i| self.regions[i]) {
            Some((s, e, k)) if a >= s && a + n <= e && k == want => Ok((a - BASE) as usize),
            other => undefined(format!(
                "a {n}-byte {sp:?} access at {a:#x}, outside every region of its space ({other:?})"
            )),
        }
    }

    pub fn load(&self, a: u64, n: u64, sp: Space) -> R<u64> {
        let at = self.check(a, n, sp)?;
        let mut b = [0u8; 8];
        b[..n as usize].copy_from_slice(&self.bytes[at..at + n as usize]);
        Ok(u64::from_le_bytes(b))
    }

    pub fn store(&mut self, a: u64, n: u64, sp: Space, v: u64) -> R<()> {
        let at = self.check(a, n, sp)?;
        self.bytes[at..at + n as usize].copy_from_slice(&v.to_le_bytes()[..n as usize]);
        Ok(())
    }

    /// The `n` words at `a`, a global buffer
    pub fn words(&self, a: u64, n: u64) -> Vec<u64> {
        (0..n)
            .map(|i| self.load(a + 8 * i, 8, Space::Global).expect("a buffer"))
            .collect()
    }

    pub fn write_words(&mut self, a: u64, ws: &[u64]) {
        for (i, &w) in ws.iter().enumerate() {
            self.store(a + 8 * i as u64, 8, Space::Global, w)
                .expect("a buffer");
        }
    }

    pub fn zero(&mut self, a: u64, n: u64) {
        self.write_words(a, &vec![0; n as usize]);
    }
}

/// One function, its labels resolved
struct Code<'m> {
    f: &'m Function,
    labels: Rc<HashMap<u32, usize>>,
}

/// The simulator over one module
pub(crate) struct Machine<'m, 'h> {
    code: HashMap<&'m str, Code<'m>>,
    data: Vec<u64>,
    pub mem: Memory,
    hooks: HashMap<String, Hook<'h>>,
    /// Instructions left before the run stops
    pub fuel: u64,
    /// The thread's block index while a kernel runs
    ctaid: u32,
    /// Blocks of the launch running, each of one thread
    nctaid: u32,
    /// Atomic instructions run so far, over every launch
    pub atomics: u64,
}

fn width(t: It) -> u32 {
    if t.wide() { 64 } else { 32 }
}

fn mask(bits: u32) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1 << bits) - 1
    }
}

fn sext(v: u64, bits: u32) -> i64 {
    let sh = 64 - bits;
    ((v << sh) as i64) >> sh
}

fn class_bits(c: Class) -> u32 {
    match c {
        Class::Pred => 1,
        Class::B32 => 32,
        Class::B64 => 64,
    }
}

impl<'m, 'h> Machine<'m, 'h> {
    pub fn new(m: &'m Module) -> Self {
        let mut mem = Memory::new();
        let data = m
            .data
            .iter()
            .map(|d| {
                let a = mem.alloc(d.bytes.len() as u64, d.align, Region::Global);
                let at = (a - BASE) as usize;
                mem.bytes[at..at + d.bytes.len()].copy_from_slice(&d.bytes);
                a
            })
            .collect();
        let code = m
            .funcs
            .iter()
            .map(|f| {
                let labels = f
                    .body
                    .insts
                    .iter()
                    .enumerate()
                    .filter_map(|(i, x)| match x {
                        Inst::Label(l) => Some((*l, i)),
                        _ => None,
                    })
                    .collect();
                (
                    f.name.as_str(),
                    Code {
                        f,
                        labels: Rc::new(labels),
                    },
                )
            })
            .collect();
        Machine {
            code,
            data,
            mem,
            hooks: HashMap::new(),
            fuel: 1 << 34,
            ctaid: 0,
            nctaid: 1,
            atomics: 0,
        }
    }

    /// Runs `hook` in place of every call to the device function `name`
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "the crate's own tests hook functions; sim users do not"
        )
    )]
    pub fn hook(&mut self, name: &str, hook: Hook<'h>) {
        self.hooks.insert(name.to_string(), hook);
    }

    /// Calls device function `name` with `args`, giving its return value
    pub fn call(&mut self, name: &str, args: &[u64]) -> R<Option<u64>> {
        let vs = self.call_n(name, args)?;
        if vs.len() > 1 {
            return undefined(format!("{name} returns {} values", vs.len()));
        }
        Ok(vs.first().copied())
    }

    /// Calls device function `name` with `args`, giving its return values
    pub fn call_n(&mut self, name: &str, args: &[u64]) -> R<Vec<u64>> {
        if let Some(h) = self.hooks.get_mut(name) {
            return Ok(vec![h(&mut self.mem, args)]);
        }
        let code = self
            .code
            .get(name)
            .ok_or_else(|| Stop::Undefined(format!("no function {name}")))?;
        let f = code.f;
        let Kind::Func { params, rets } = &f.kind else {
            return undefined(format!("{name} is a kernel"));
        };
        if params.len() != args.len() {
            return undefined(format!("{name}: {} arguments", args.len()));
        }
        let mut regs = Regs::new(f);
        for (p, &a) in params.iter().zip(args) {
            regs.set(*p, a);
        }
        self.run(f, &mut regs, &[])?;
        Ok(rets.iter().map(|&r| regs.get(r)).collect())
    }

    /// Launches kernel `name` on `threads` threads, one after another, with `params` in the
    /// order the kernel declares them
    pub fn launch(&mut self, name: &str, params: &[u64], threads: u64) -> R<()> {
        let f = self
            .code
            .get(name)
            .ok_or_else(|| Stop::Undefined(format!("no kernel {name}")))?
            .f;
        let Kind::Entry { params: names } = &f.kind else {
            return undefined(format!("{name} is not a kernel"));
        };
        assert_eq!(names.len(), params.len(), "{name}: parameters");
        let named: Vec<(&str, u64)> = names
            .iter()
            .map(String::as_str)
            .zip(params.iter().copied())
            .collect();
        self.nctaid = threads as u32;
        for t in 0..threads {
            self.ctaid = t as u32;
            let mut regs = Regs::new(f);
            self.run(f, &mut regs, &named)?;
        }
        Ok(())
    }

    fn src(regs: &Regs, s: Src, bits: u32) -> u64 {
        match s {
            Src::Reg(r) => regs.get(r) & mask(bits),
            Src::Imm(v) => v & mask(bits),
        }
    }

    fn run(&mut self, f: &'m Function, regs: &mut Regs, params: &[(&str, u64)]) -> R<()> {
        let mark = self.mem.mark();
        let locals: Vec<u64> = f
            .body
            .locals
            .iter()
            .map(|l| self.mem.alloc(l.size, l.align, Region::Local))
            .collect();
        let r = self.exec(f, regs, params, &locals);
        self.mem.release(mark);
        r
    }

    fn exec(
        &mut self,
        f: &'m Function,
        regs: &mut Regs,
        params: &[(&str, u64)],
        locals: &[u64],
    ) -> R<()> {
        let labels = Rc::clone(&self.code[f.name.as_str()].labels);
        let insts = &f.body.insts;
        let mut pc = 0;
        // the carry flag, unset at a label or a call: the emitter reads it only right after
        // the instruction that sets it
        let mut cc: Option<bool> = None;
        while pc < insts.len() {
            if self.fuel == 0 {
                return Err(Stop::OutOfFuel);
            }
            self.fuel -= 1;
            let mut next = pc + 1;
            match &insts[pc] {
                Inst::Mov { d, a } => {
                    let v = match (d.class, a) {
                        (Class::Pred, Src::Imm(v)) => v & 1,
                        _ => Self::src(regs, *a, class_bits(d.class)),
                    };
                    regs.set(*d, v);
                }
                Inst::Op1 { op, t, d, a } => {
                    let w = width(*t);
                    let x = regs.get(*a) & mask(w);
                    let v = match op {
                        Op1::Not => !x,
                        Op1::Neg => x.wrapping_neg(),
                        Op1::Popc => u64::from(x.count_ones()),
                        Op1::Clz => u64::from(x.leading_zeros() - (64 - w)),
                        Op1::Brev => x.reverse_bits() >> (64 - w),
                    };
                    regs.set(*d, v);
                }
                Inst::Op2 { op, t, d, a, b } => {
                    let v = op2(*op, *t, Self::src(regs, *a, 64), Self::src(regs, *b, 64))?;
                    regs.set(*d, v);
                }
                Inst::Carry { op, d, a, b } => {
                    let (x, y) = (Self::src(regs, *a, 64), Self::src(regs, *b, 64));
                    let cin = if op.cin {
                        match cc {
                            Some(c) => u64::from(c),
                            None => return undefined("a carry read before it is set"),
                        }
                    } else {
                        0
                    };
                    let (v, out) = if op.sub {
                        let (v1, o1) = x.overflowing_sub(y);
                        let (v2, o2) = v1.overflowing_sub(cin);
                        (v2, o1 || o2)
                    } else {
                        let (v1, o1) = x.overflowing_add(y);
                        let (v2, o2) = v1.overflowing_add(cin);
                        (v2, o1 || o2)
                    };
                    if op.cout {
                        cc = Some(out);
                    }
                    regs.set(*d, v);
                }
                Inst::MadLo { d, a, b, c } => {
                    let v = Self::src(regs, *a, 64)
                        .wrapping_mul(Self::src(regs, *b, 64))
                        .wrapping_add(Self::src(regs, *c, 64));
                    regs.set(*d, v);
                }
                Inst::Bfe { t, d, a, pos, len } => {
                    let w = width(*t);
                    if pos + len > w || *len == 0 {
                        return undefined(format!("bfe {pos} {len} of {w} bits"));
                    }
                    let x = (regs.get(*a) & mask(w)) >> pos;
                    let v = if t.signed() {
                        sext(x & mask(*len), *len) as u64
                    } else {
                        x & mask(*len)
                    };
                    regs.set(*d, v);
                }
                Inst::Cvt { dt, d, at, a } => {
                    let x = regs.get(*a);
                    let v = if at.signed() {
                        sext(x & mask(width(*at)), width(*at)) as u64
                    } else {
                        x & mask(width(*at))
                    };
                    regs.set(*d, v & mask(width(*dt)));
                }
                Inst::Setp { c, t, d, a, b } => {
                    let w = width(*t);
                    let (x, y) = (Self::src(regs, *a, w), Self::src(regs, *b, w));
                    let ord = if t.signed() {
                        sext(x, w).cmp(&sext(y, w))
                    } else {
                        x.cmp(&y)
                    };
                    let v = match c {
                        Cmp::Eq => ord.is_eq(),
                        Cmp::Ne => ord.is_ne(),
                        Cmp::Lt => ord.is_lt(),
                        Cmp::Le => ord.is_le(),
                        Cmp::Gt => ord.is_gt(),
                        Cmp::Ge => ord.is_ge(),
                    };
                    regs.set(*d, u64::from(v));
                }
                Inst::Selp { t, d, a, b, p } => {
                    let s = if regs.get(*p) != 0 { a } else { b };
                    let v = Self::src(regs, *s, width(*t));
                    regs.set(*d, v);
                }
                Inst::PLogic { op, d, a, b } => {
                    let (x, y) = (regs.get(*a), regs.get(*b));
                    let v = match op {
                        PLogic::And => x & y,
                        PLogic::Or => x | y,
                        PLogic::Xor => x ^ y,
                    };
                    regs.set(*d, v);
                }
                Inst::PNot { d, a } => regs.set(*d, regs.get(*a) ^ 1),
                Inst::Addr { d, sym } => {
                    let a = match sym {
                        Sym::Local(k) => locals[*k as usize],
                        Sym::Data(k) => self.data[*k as usize],
                    };
                    regs.set(*d, a);
                }
                Inst::Ld { sp, mt, d, a, off } => {
                    let at = regs.get(*a).wrapping_add(*off as u64);
                    let x = self.mem.load(at, bytes(*mt), *sp)?;
                    let v = match mt {
                        Mt::S8 => sext(x, 8) as u64,
                        Mt::S16 => sext(x, 16) as u64,
                        _ => x,
                    };
                    regs.set(*d, v);
                }
                Inst::St { sp, mt, a, off, v } => {
                    let at = regs.get(*a).wrapping_add(*off as u64);
                    let x = Self::src(regs, *v, 64);
                    self.mem.store(at, bytes(*mt), *sp, x)?;
                }
                Inst::Label(_) => cc = None,
                Inst::Bra { l, p } => {
                    let go = match p {
                        None => true,
                        Some((p, negate)) => (regs.get(*p) != 0) != *negate,
                    };
                    if go {
                        next = labels[l];
                    }
                }
                Inst::BrxIdx { i, ls, .. } => {
                    let k = regs.get(*i) as usize;
                    let Some(l) = ls.get(k) else {
                        return undefined(format!("brx.idx {k} of {}", ls.len()));
                    };
                    next = labels[l];
                }
                Inst::Trap => return Err(Stop::Trap),
                Inst::TrapIf { p } => {
                    if regs.get(*p) != 0 {
                        return Err(Stop::Trap);
                    }
                }
                Inst::Ret => return Ok(()),
                Inst::Call { rets, f, args } => {
                    cc = None;
                    let vals: Vec<u64> = args.iter().map(|a| regs.get(*a)).collect();
                    let vs = self.call_n(f, &vals)?;
                    if vs.len() != rets.len() {
                        return undefined(format!("{f}: {} values for {}", vs.len(), rets.len()));
                    }
                    for (r, v) in rets.iter().zip(vs) {
                        regs.set(*r, v);
                    }
                }
                Inst::Sreg { d, s } => {
                    let v = match s {
                        Sreg::TidX => 0,
                        Sreg::NtidX => 1,
                        Sreg::CtaidX => self.ctaid,
                        Sreg::NctaidX => self.nctaid,
                    };
                    regs.set(*d, u64::from(v));
                }
                Inst::LdParam { d, name } => {
                    let v = params
                        .iter()
                        .find(|(n, _)| n == name)
                        .ok_or_else(|| Stop::Undefined(format!("no parameter {name}")))?
                        .1;
                    regs.set(*d, v);
                }
                Inst::CvtaGlobal { d, a } => regs.set(*d, regs.get(*a)),
                Inst::MulWide { d, a, b } => {
                    regs.set(*d, (regs.get(*a) & mask(32)) * (regs.get(*b) & mask(32)))
                }
                Inst::Atom {
                    op,
                    d,
                    a,
                    off,
                    b,
                    c,
                } => {
                    self.atomics += 1;
                    let at = regs.get(*a).wrapping_add(*off as u64);
                    let (n, bits) = if d.class == Class::B64 {
                        (8, 64)
                    } else {
                        (4, 32)
                    };
                    let old = self.mem.load(at, n, Space::Global)?;
                    let x = Self::src(regs, *b, bits);
                    let new = match op {
                        Atom::Add => old.wrapping_add(x) & mask(bits),
                        Atom::Or => old | x,
                        Atom::Max => old.max(x),
                        Atom::Min => old.min(x),
                        Atom::Cas => {
                            let c = c.ok_or_else(|| Stop::Undefined("cas: no value".into()))?;
                            if old == x {
                                Self::src(regs, c, bits)
                            } else {
                                old
                            }
                        }
                    };
                    self.mem.store(at, n, Space::Global, new)?;
                    regs.set(*d, old);
                }
                Inst::LdRelaxed { d, a, off } => {
                    let at = regs.get(*a).wrapping_add(*off as u64);
                    let n = if d.class == Class::B64 { 8 } else { 4 };
                    let v = self.mem.load(at, n, Space::Global)?;
                    regs.set(*d, v);
                }
                Inst::StRelaxed { mt, a, off, v } => {
                    let at = regs.get(*a).wrapping_add(*off as u64);
                    let x = Self::src(regs, *v, 64);
                    self.mem.store(at, bytes(*mt), Space::Global, x)?;
                }
                // every other lane of the warp is absent
                Inst::Shfl { d, .. } => regs.set(*d, 0),
                Inst::Split { lo, hi, a } => {
                    let x = regs.get(*a);
                    regs.set(*lo, x & mask(32));
                    regs.set(*hi, x >> 32);
                }
                Inst::Join { d, lo, hi } => {
                    regs.set(*d, (regs.get(*lo) & mask(32)) | (regs.get(*hi) << 32))
                }
            }
            pc = next;
        }
        undefined(format!("{}: ran off its end", f.name))
    }
}

fn bytes(mt: Mt) -> u64 {
    match mt {
        Mt::U8 | Mt::S8 => 1,
        Mt::U16 | Mt::S16 => 2,
        Mt::U32 => 4,
        Mt::U64 => 8,
    }
}

/// A binary operation of type `t` on operands as their bits
fn op2(op: Op2, t: It, a: u64, b: u64) -> R<u64> {
    let w = width(t);
    let (a, bm) = (a & mask(w), b & mask(w));
    let (sa, sb) = (sext(a, w), sext(bm, w));
    let min = if w == 64 {
        i64::MIN
    } else {
        i64::from(i32::MIN)
    };
    let v = match op {
        Op2::Add => a.wrapping_add(bm),
        Op2::Sub => a.wrapping_sub(bm),
        Op2::Mul => a.wrapping_mul(bm),
        Op2::MulHi if t.signed() => ((i128::from(sa) * i128::from(sb)) >> w) as u64,
        Op2::MulHi => ((u128::from(a) * u128::from(bm)) >> w) as u64,
        Op2::Div | Op2::Rem if bm == 0 => return undefined("a zero divisor"),
        Op2::Div | Op2::Rem if t.signed() && sa == min && sb == -1 => {
            return undefined("MIN / -1");
        }
        Op2::Div if t.signed() => (sa / sb) as u64,
        Op2::Rem if t.signed() => (sa % sb) as u64,
        Op2::Div => a / bm,
        Op2::Rem => a % bm,
        Op2::And => a & bm,
        Op2::Or => a | bm,
        Op2::Xor => a ^ bm,
        // a shift amount is a u32, clamped to the width
        Op2::Shl => {
            let n = b & mask(32);
            if n >= u64::from(w) { 0 } else { a << n }
        }
        Op2::Shr => {
            let n = (b & mask(32)).min(u64::from(w));
            if t.signed() {
                (sa >> n.min(u64::from(w) - 1)) as u64
            } else if n >= u64::from(w) {
                0
            } else {
                a >> n
            }
        }
        Op2::Min if t.signed() => sa.min(sb) as u64,
        Op2::Max if t.signed() => sa.max(sb) as u64,
        Op2::Min => a.min(bm),
        Op2::Max => a.max(bm),
    };
    Ok(v & mask(w))
}

/// One call's registers, a predicate as 0 or 1
struct Regs {
    r: [Vec<u64>; 3],
    /// Which registers have been written, so a read of one that was not is caught
    set: [Vec<bool>; 3],
}

impl Regs {
    fn new(f: &Function) -> Self {
        let n = |c| f.body.count(c) as usize;
        Regs {
            r: [
                vec![0; n(Class::Pred)],
                vec![0; n(Class::B32)],
                vec![0; n(Class::B64)],
            ],
            set: [
                vec![false; n(Class::Pred)],
                vec![false; n(Class::B32)],
                vec![false; n(Class::B64)],
            ],
        }
    }

    fn get(&self, r: Reg) -> u64 {
        let k = r.class as usize;
        assert!(self.set[k][r.n as usize], "{r:?} read before it is written");
        self.r[k][r.n as usize]
    }

    fn set(&mut self, r: Reg, v: u64) {
        let k = r.class as usize;
        self.r[k][r.n as usize] = v & mask(class_bits(r.class));
        self.set[k][r.n as usize] = true;
    }
}
