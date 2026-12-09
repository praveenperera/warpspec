//! warpspec-lir's differential cases (lir/tests/diff_fuzz: the curated matrix and the seeded
//! random programs) compiled with Cranelift, every argument row bit for bit against the
//! reference interpreter, which lir's own diff_fuzz holds to rustc's release semantics
//!
//! Each case gets a wrapper, `x_<case>(r: &[u64; 2n], out: &mut [u64; 2])`, that rebuilds its
//! arguments from 64-bit halves and writes its result's bits (a signed value sign-extended)
//! as two halves, so every case compiles to the same native signature whatever its types.
//! `WARPSPEC_LIR_FUZZ_SEED` and `WARPSPEC_LIR_FUZZ_CASES` pick the random programs, as in lir
//!
//! A case Cranelift refuses fails the test, so every generated construct, a `match` on a 128-bit
//! integer included, is compared

// the case sources are shared with lir's diff_fuzz, which uses parts this test does not
#[allow(dead_code)]
#[path = "../../lir/tests/diff_fuzz/case.rs"]
mod case;
#[allow(dead_code)]
#[path = "../../lir/tests/diff_fuzz/curated.rs"]
mod curated;
#[allow(dead_code)]
#[path = "../../lir/tests/diff_fuzz/random.rs"]
mod random;

use case::{Case, PRELUDE, Ret, rust_name};
use warpspec_cranelift::compile_functions;
use warpspec_lir::interp::{Interp, Value};

/// lir's diff_fuzz defaults, so both runs see the same programs
const DEFAULT_SEED: u64 = 0x5eed_1a5e_d1ff_f022;
const DEFAULT_CASES: usize = 300;
/// Cases per JIT module
const BATCH: usize = 1000;

fn env_num(name: &str) -> Option<u64> {
    let v = std::env::var(name).ok()?;
    let v = v.trim();
    let parsed = match v.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16),
        None => v.parse(),
    };
    Some(parsed.unwrap_or_else(|_| panic!("{name}={v} is not a number")))
}

/// Words a case's argument row takes, two per argument and at least one
fn row_words(c: &Case) -> usize {
    (2 * c.params.len()).max(1)
}

/// The wrapper of case `c`, over its arguments' halves
fn wrapper(c: &Case) -> String {
    let args: Vec<String> = c
        .params
        .iter()
        .enumerate()
        .map(|(j, p)| {
            format!(
                "(((r[{}] as u128) << 64 | r[{}] as u128) as {})",
                2 * j,
                2 * j + 1,
                rust_name(*p)
            )
        })
        .collect();
    let bits = match c.ret {
        Ret::Int(i) if i.signed() => "v as i128 as u128",
        _ => "v as u128",
    };
    format!(
        "fn x_{name}(r: &[u64; {k}], out: &mut [u64; 2]) {{\n    let v = {name}({args});\n    let b = {bits};\n    out[0] = (b >> 64) as u64;\n    out[1] = b as u64;\n}}\n",
        name = c.name,
        k = row_words(c),
        args = args.join(", "),
    )
}

/// A row's arguments as their 64-bit halves
fn halves(c: &Case, row: &[i128]) -> Vec<u64> {
    let mut words: Vec<u64> = row
        .iter()
        .flat_map(|&v| {
            let u = v as u128;
            [(u >> 64) as u64, u as u64]
        })
        .collect();
    words.resize(row_words(c), 0);
    words
}

/// Compiles one batch with Cranelift and gives every disagreement with the interpreter
fn differ(cases: &[Case]) -> Vec<String> {
    let mut src = String::from(PRELUDE);
    for c in cases {
        src.push('\n');
        src.push_str(&c.src);
        src.push('\n');
        src.push_str(&wrapper(c));
    }
    let m = warpspec_lir::lower(&src).unwrap_or_else(|e| panic!("the cases do not lower: {e}"));
    let it = Interp::new(&m).expect("the module's constants evaluate");
    let mut bad = Vec::new();
    let names = exports(cases);
    let jit = match compile_functions(&m, &refs(&names)) {
        Ok(jit) => jit,
        Err(e) => return vec![format!("Cranelift refused the batch: {e}")],
    };
    for (c, x) in cases.iter().zip(&names) {
        let ptr = jit.ptr(x).expect("compiled");
        // SAFETY: every wrapper takes two references, which Cranelift passes as pointers, to
        // `row_words` and 2 u64s, and returns nothing; `jit` outlives the calls
        let f =
            unsafe { std::mem::transmute::<*const u8, extern "C" fn(*const u64, *mut u64)>(ptr) };
        for row in &c.rows {
            let want = it
                .call(
                    &c.name,
                    &mut row
                        .iter()
                        .zip(&c.params)
                        .map(|(&v, &p)| Value::int(p, v))
                        .collect::<Vec<_>>(),
                    None,
                )
                .map_err(|e| e.to_string())
                .and_then(|v| v.bits().ok_or_else(|| format!("an aggregate result {v:?}")));
            let words = halves(c, row);
            let mut res = [0u64; 2];
            f(words.as_ptr(), res.as_mut_ptr());
            let got = (u128::from(res[0]) << 64) | u128::from(res[1]);
            if want != Ok(got) {
                bad.push(format!(
                    "{}: cranelift gives {got:#x} where the interpreter gives {want:x?} for args {row:?}\n{}",
                    c.name, c.src
                ));
                break;
            }
        }
    }
    bad
}

/// The wrappers' names of `cases`
fn exports(cases: &[Case]) -> Vec<String> {
    cases.iter().map(|c| format!("x_{}", c.name)).collect()
}

fn refs(names: &[String]) -> Vec<&str> {
    names.iter().map(String::as_str).collect()
}

fn check(cases: &[Case], what: &str) {
    let bad: Vec<String> = cases.chunks(BATCH).flat_map(differ).collect();
    eprintln!("{what}: {} cases compared", cases.len());
    assert!(
        bad.is_empty(),
        "{what}: {} disagreement(s) with the interpreter (first 20):\n\n{}",
        bad.len(),
        bad.iter()
            .take(20)
            .cloned()
            .collect::<Vec<_>>()
            .join("\n\n")
    );
}

#[test]
fn curated_matrix_agrees_with_the_interpreter() {
    let cases = curated::all();
    assert!(cases.len() > 500, "{}", cases.len());
    check(&cases, "curated");
}

#[test]
fn random_programs_agree_with_the_interpreter() {
    let seed = env_num("WARPSPEC_LIR_FUZZ_SEED").unwrap_or(DEFAULT_SEED);
    let count = env_num("WARPSPEC_LIR_FUZZ_CASES").map_or(DEFAULT_CASES, |n| n as usize);
    let cases = random::cases(seed, count, "r", 24);
    check(&cases, &format!("random, seed {seed:#x}"));
}
