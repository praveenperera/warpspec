//! Branches on a masked 64-bit word equal to one of several constants, which is what a test of
//! a packed field becomes, compiled and run on the Metal GPU. Apple's compiler aborts on such a
//! branch written as a 64-bit equality or `switch` when the mask ends above bit 32 and does not
//! start at bit 0, so every such mask here must build its pipeline and select the rows that the
//! same test selects in Rust
#![cfg(target_os = "macos")]

use std::ops::Range;

use warpspec_lir::build::{BlockBuilder, BuildResult as R, StagedVal as V};
use warpspec_lir::ir::{Int, Pass, Ty};
use warpspec_lir::{Dialect, GpuModule, emit, program_head, verify_probe};
use warpspec_metal::PRELUDE;
use warpspec_metal::runtime::{Arg, Gpu};

#[path = "support/nested.rs"]
mod nested;

/// The field values each test accepts, all within the narrowest field
const ACCEPTED: [u64; 3] = [0, 3, 6];

/// How a test compares the masked word with the accepted values
#[derive(Clone, Copy, Debug)]
enum Form {
    /// `x == a || x == b || x == c`
    Word,
    /// The same of an i64
    Signed,
    /// `!(x != a && x != b && x != c)` of the xor of both words
    Xor,
    /// A `switch` with an arm for each value
    Switch,
    /// The same with an exit from inside a loop in each arm
    SwitchInLoop,
    /// One-element arrays
    Array,
    /// Tuples, compared field by field
    Tuple,
    /// The low half of a u128
    Wide,
}

const FORMS: [Form; 8] = [
    Form::Word,
    Form::Signed,
    Form::Xor,
    Form::Switch,
    Form::SwitchInLoop,
    Form::Array,
    Form::Tuple,
    Form::Wide,
];

struct Case {
    name: String,
    form: Form,
    bits: Range<u32>,
}

impl Case {
    fn mask(&self) -> u64 {
        (u64::MAX >> (64 - self.bits.len())) << self.bits.start
    }

    fn accepted(&self) -> [u64; 3] {
        ACCEPTED.map(|v| v << self.bits.start)
    }

    fn accepts(&self, a: u64, b: u64) -> bool {
        let word = if matches!(self.form, Form::Xor) {
            a ^ b
        } else {
            a
        };
        self.accepted().contains(&(word & self.mask()))
    }

    fn build(&self, block: &mut BlockBuilder<'_, '_>, a: V, b: V) -> R<()> {
        let word = Ty::Int(Int::U64);
        let any = |tests: [R<V>; 3]| {
            let [x, y, z] = tests;
            x?.bit_or(y?)?.bit_or(z?)
        };
        let masked = a.clone().bit_and(V::u64(self.mask()))?;
        let accepted = self.accepted();
        let hit = match self.form {
            Form::Word => {
                let x = block.let_val("x", masked)?;
                any(accepted.map(|v| x.get().eq(V::u64(v))))?
            }
            Form::Signed => {
                let x = block.let_val("x", masked.cast(Int::I64)?)?;
                any(accepted.map(|v| x.get().eq(V::int_wrapping(Int::I64, i128::from(v)))))?
            }
            Form::Xor => {
                let x = block.let_val("x", a.bit_xor(b)?.bit_and(V::u64(self.mask()))?)?;
                let [p, q, r] = accepted.map(|v| x.get().ne(V::u64(v)));
                p?.bit_and(q?)?.bit_and(r?)?.logical_not()?
            }
            Form::Switch => block.switch_val(Ty::Bool, masked, |s| {
                for v in accepted {
                    s.arm(&[i128::from(v)], |_| Ok(V::bool(true)))?;
                }
                s.default(|_| Ok(V::bool(false)))
            })?,
            Form::SwitchInLoop => {
                let x = block.let_val("x", masked)?;
                block.expr_block(Ty::Bool, |body, label| {
                    let i = body.let_val("i", V::u64(0))?;
                    body.while_loop(i.get().lt(V::u64(2))?, |step| {
                        step.if_then(i.get().eq(V::u64(1))?, |last| {
                            last.switch(x.get(), |s| {
                                for v in accepted {
                                    s.arm(&[i128::from(v)], |arm| {
                                        arm.exit_val(label, V::bool(true))
                                    })?;
                                }
                                s.default(|arm| arm.exit_val(label, V::bool(false)))
                            })
                        })?;
                        step.assign_local(&i, i.get().wrapping_add(V::u64(1))?)
                    })?;
                    body.exit_val(label, V::bool(false))
                })?
            }
            Form::Array => {
                let x = block.let_val("x", V::array(word.clone(), vec![masked])?)?;
                any(accepted.map(|v| x.get().eq(V::array(word.clone(), vec![V::u64(v)])?)))?
            }
            Form::Tuple => {
                let x = block.let_val("x", V::tuple(vec![masked, V::u32(1)]))?;
                any(accepted.map(|v| x.get().eq(V::tuple(vec![V::u64(v), V::u32(1)]))))?
            }
            Form::Wide => {
                let mask = V::int_wrapping(Int::U128, i128::from(self.mask()));
                let both = a
                    .cast(Int::U128)?
                    .bit_or(b.cast(Int::U128)?.shift_left(V::u32(64))?)?;
                let x = block.let_val("x", both.bit_and(mask)?)?;
                any(accepted.map(|v| x.get().eq(V::int_wrapping(Int::U128, i128::from(v)))))?
            }
        };
        block.ret(hit)
    }
}

/// Every form of test, over masks that end on each side of the word's middle and top
fn cases() -> Vec<Case> {
    let masks = [
        0..17,
        3..20,
        20..32,
        20..33,
        20..37,
        28..37,
        37..54,
        41..58,
        50..63,
        50..64,
        0..54,
    ];
    FORMS
        .iter()
        .flat_map(|&form| {
            masks.iter().map(move |bits| Case {
                name: format!("{form:?}_{}_{}", bits.start, bits.end).to_lowercase(),
                form,
                bits: bits.clone(),
            })
        })
        .collect()
}

/// For each case, a kernel that branches on its test and adds each selected row's weight
fn kernels(cases: &[Case]) -> String {
    cases
        .iter()
        .enumerate()
        .map(|(c, case)| {
            format!(
                "kernel void k_{name}(device const ulong* rows [[buffer(0)]], device atomic_uint* out [[buffer(1)]], constant uint& n [[buffer(2)]], uint tid [[thread_position_in_grid]]) {{
    if (tid >= n) {{ return; }}
    uint ws_trap = 0u;
    if (m_{name}(rows[2 * tid], rows[2 * tid + 1], ws_trap)) {{
        atomic_fetch_add_explicit(out + {c}, tid + 1u, memory_order_relaxed);
    }}
    if (ws_trap != 0u) {{
        atomic_fetch_or_explicit(out + {c}, 0x80000000u, memory_order_relaxed);
    }}
}}
",
                name = case.name
            )
        })
        .collect()
}

/// Rows whose fields at each case's bits hold every value up to 7, amid noise in the other bits
fn rows(cases: &[Case]) -> Vec<[u64; 2]> {
    let mut noise = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = || {
        noise ^= noise << 13;
        noise ^= noise >> 7;
        noise ^= noise << 17;
        noise
    };
    let mut rows = Vec::new();
    for case in cases {
        for field in 0..8 {
            let b = next();
            let a = (next() & !case.mask()) | (field << case.bits.start);
            rows.push([a, b]);
            rows.push([a ^ (b & case.mask()), b]);
        }
    }
    rows
}

#[test]
fn a_branch_on_a_masked_word_compiles_and_selects_the_right_rows() {
    let cases = cases();
    let mut builder = nested::nested_blocks(6);
    for case in &cases {
        builder
            .func(&case.name, Ty::Bool, false, |f| {
                let a = f.param("a", Ty::Int(Int::U64), Pass::Value)?.get();
                let b = f.param("b", Ty::Int(Int::U64), Pass::Value)?.get();
                case.build(&mut f.body(), a, b)
            })
            .unwrap_or_else(|e| panic!("{}: {e}", case.name));
    }
    let verified = verify_probe(builder.finish().unwrap()).expect("a verified module");
    let module = GpuModule::try_from(verified).expect("a GPU module");
    let code = emit(&module, Dialect::Msl).unwrap_or_else(|b| panic!("{b}"));
    let program = format!(
        "{}{PRELUDE}\n{code}\n{}",
        program_head(1, Dialect::Msl),
        kernels(&cases)
    );

    let gpu = Gpu::new().expect("a Metal device");
    let lib = gpu
        .compile(&program)
        .unwrap_or_else(|e| panic!("{e:#}\n{program}"));
    let rows = rows(&cases);
    let input = gpu.buffer(rows.len() * 16, "rows").unwrap();
    let out = gpu.buffer(cases.len() * 4, "weights").unwrap();
    // SAFETY: nothing is queued on either buffer yet, and each is sized for what is written
    unsafe {
        input
            .slice_mut::<[u64; 2]>(rows.len())
            .copy_from_slice(&rows);
        out.slice_mut::<u32>(cases.len()).fill(0);
    }
    let count = (rows.len() as u32).to_ne_bytes();
    let mut failed = Vec::new();
    let mut batch = gpu.batch().unwrap();
    for case in &cases {
        match gpu.kernel(&lib, &format!("k_{}", case.name)) {
            Ok(k) => batch.dispatch(
                &k,
                &[Arg::Buf(&input), Arg::Buf(&out), Arg::Bytes(&count)],
                rows.len() as u64,
                k.max_threads().min(warpspec_metal::DEFAULT_GROUP),
            ),
            Err(e) => failed.push(format!("{}: {e:#}", case.name)),
        }
    }
    batch.finish().expect("the kernels run");
    assert!(
        failed.is_empty(),
        "{} of {} pipelines failed:\n{}",
        failed.len(),
        cases.len(),
        failed.join("\n")
    );
    // SAFETY: the batch finished, and the buffer holds a weight a case
    let got = unsafe { out.slice::<u32>(cases.len()) };
    for (case, &got) in cases.iter().zip(got) {
        let want: u32 = (1..)
            .zip(&rows)
            .filter(|(_, [a, b])| case.accepts(*a, *b))
            .map(|(weight, _)| weight)
            .sum();
        assert!(want > 0, "{}: no row is selected", case.name);
        assert_eq!(got, want, "{}", case.name);
    }
}
