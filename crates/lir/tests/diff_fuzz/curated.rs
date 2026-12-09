//! The curated matrix: every integer operation at every width over its edge values, the
//! narrow-type promotion traps C++ sets, and the IR's structured forms (labeled and value
//! blocks, switches, references, nested arrays and tuples, constants)

use warpspec_lir::ir::Int;

use super::case::{Case, INTS, Ret, boundary, cross, rust_lit, rust_name, shift_amounts};

/// How many rows a curated case runs at most
const CAP: usize = 160;

fn case(name: String, params: &[Int], ret: Ret, body: &str, rows: Vec<Vec<i128>>) -> Case {
    let names = ["a", "b", "c", "d"];
    let ps: Vec<String> = params
        .iter()
        .zip(names)
        .map(|(p, n)| format!("{n}: {}", rust_name(*p)))
        .collect();
    Case {
        src: format!(
            "fn {name}({}) -> {} {{\n    {body}\n}}",
            ps.join(", "),
            ret.rust()
        ),
        name,
        params: params.to_vec(),
        ret,
        rows,
    }
}

/// The edge values of `i` and a few patterned ones
fn values(i: Int) -> Vec<i128> {
    let mut v = boundary(i);
    for x in [3, 5, 100, 0x55, 0x5555_5555, 0x0123_4567_89ab_cdef] {
        let w = i.wrap(x);
        if !v.contains(&w) {
            v.push(w);
        }
    }
    v.push(i.wrap(-0x0123_4567_89ab_cdef));
    v.dedup();
    v
}

fn small() -> Vec<i128> {
    (0..10).chain([63, 64, 255, 256, 1 << 40]).collect()
}

/// Every operation at every width
fn operations(out: &mut Vec<Case>) {
    for &t in &INTS {
        let n = rust_name(t);
        let two = cross(&[values(t), values(t)], CAP);
        let one: Vec<Vec<i128>> = values(t).into_iter().map(|v| vec![v]).collect();
        let r = Ret::Int(t);
        let bin = |op: &str, body: &str, out: &mut Vec<Case>| {
            out.push(case(format!("{op}_{n}"), &[t, t], r, body, two.clone()));
        };
        bin("add", "a + b", out);
        bin("sub", "a - b", out);
        bin("mul", "a * b", out);
        bin("and", "a & b", out);
        bin("or", "a | b", out);
        bin("xor", "a ^ b", out);
        bin("wadd", "a.wrapping_add(b)", out);
        bin("wsub", "a.wrapping_sub(b)", out);
        bin("wmul", "a.wrapping_mul(b)", out);
        bin("min", "a.min(b)", out);
        bin("max", "a.max(b)", out);
        // Rust panics on a zero divisor and on MIN / -1, so those divide something else
        let guard = if t.signed() {
            format!("b == 0 || (a == {n}::MIN && b == -1)")
        } else {
            "b == 0".into()
        };
        bin("div", &format!("if {guard} {{ a }} else {{ a / b }}"), out);
        bin("rem", &format!("if {guard} {{ a }} else {{ a % b }}"), out);
        bin(
            "dive",
            &format!("if {guard} {{ a }} else {{ a.div_euclid(b) }}"),
            out,
        );
        bin(
            "reme",
            &format!("if {guard} {{ a }} else {{ a.rem_euclid(b) }}"),
            out,
        );
        out.push(case(
            format!("cmp_{n}"),
            &[t, t],
            Ret::Int(Int::U32),
            "((a == b) as u32) | ((a != b) as u32) << 1 | ((a < b) as u32) << 2 | ((a <= b) as u32) << 3 | ((a > b) as u32) << 4 | ((a >= b) as u32) << 5",
            two.clone(),
        ));
        let un = |op: &str, ret: Ret, body: &str, out: &mut Vec<Case>| {
            out.push(case(format!("{op}_{n}"), &[t], ret, body, one.clone()));
        };
        un("not", r, "!a", out);
        un("wneg", r, "a.wrapping_neg()", out);
        if t.signed() {
            un("neg", r, "-a", out);
            un("abs", r, "a.abs()", out);
        }
        let u32_ = Ret::Int(Int::U32);
        un("ones", u32_, "a.count_ones()", out);
        un("lz", u32_, "a.leading_zeros()", out);
        un("tz", u32_, "a.trailing_zeros()", out);
        un("rev", r, "a.reverse_bits()", out);
        // a constant amount in range shifts directly in C, the rest through a masking helper
        let top = t.bits() - 1;
        un(
            "shk",
            r,
            &format!(
                "(a << 1) ^ (a << {top}) ^ (a >> 1) ^ (a >> {top}) ^ (a << 3u8) ^ (a >> 5i64) ^ a.wrapping_shl(2) ^ a.wrapping_shr({top})"
            ),
            out,
        );
        for &s in &INTS {
            let sn = rust_name(s);
            let rows = cross(&[values(t), shift_amounts(s)], CAP);
            out.push(case(
                format!("shl_{n}_{sn}"),
                &[t, s],
                r,
                "a << b",
                rows.clone(),
            ));
            out.push(case(format!("shr_{n}_{sn}"), &[t, s], r, "a >> b", rows));
        }
        let rows = cross(&[values(t), shift_amounts(Int::U32)], CAP);
        out.push(case(
            format!("wshl_{n}"),
            &[t, Int::U32],
            r,
            "a.wrapping_shl(b)",
            rows.clone(),
        ));
        out.push(case(
            format!("wshr_{n}"),
            &[t, Int::U32],
            r,
            "a.wrapping_shr(b)",
            rows,
        ));
        for &u in &INTS {
            let un_ = rust_name(u);
            out.push(case(
                format!("cast_{n}_{un_}"),
                &[t],
                Ret::Int(u),
                &format!("a as {un_}"),
                one.clone(),
            ));
        }
        out.push(case(
            format!("bool_{n}"),
            &[t, t],
            r,
            &format!("(a < b) as {n} | ((a == b) as {n}) << 1"),
            two.clone(),
        ));
        // compound assignments of every operator, the amount of a shift any type
        out.push(case(
            format!("compound_{n}"),
            &[t, t, Int::I64],
            r,
            &format!(
                "let mut x = a;\n    x += b;\n    x ^= a;\n    x -= b;\n    x *= b;\n    x |= {one};\n    x &= !b;\n    x <<= c;\n    x >>= b;\n    x",
                one = rust_lit(t, 1)
            ),
            cross(&[values(t), values(t), shift_amounts(Int::I64)], CAP),
        ));
    }
}

/// C++ promotes 8- and 16-bit operands to int, where Rust keeps their type: a result must be
/// cast back, a product must not overflow the int, a comparison must see the wrapped value
fn promotion_traps(out: &mut Vec<Case>) {
    for t in [Int::I8, Int::I16, Int::U8, Int::U16] {
        let n = rust_name(t);
        let two = cross(&[values(t), values(t)], CAP);
        let r64 = Ret::Int(Int::U64);
        let b = Ret::Bool;
        let mut trap = |name: &str, ret: Ret, body: &str| {
            out.push(case(
                format!("trap_{name}_{n}"),
                &[t, t],
                ret,
                body,
                two.clone(),
            ));
        };
        trap("mul64", r64, "(a * b) as u64");
        trap("not64", r64, "(!a) as u64");
        trap("shl64", r64, "(a << 4) as u64");
        trap("avg", r64, "((a + b) >> 1) as u64");
        trap("sub64", r64, "(a - b) as u64");
        trap("noteq", b, "!a == b");
        trap("wsublt", b, "a.wrapping_sub(b) < a");
        trap("xor64", Ret::Int(Int::I64), "(a ^ b) as i64");
        trap("wneg64", r64, "a.wrapping_neg() as u64");
        trap("wnegeq", b, "a.wrapping_neg() == a");
        trap("wnegmin", Ret::Int(t), "a.min(a.wrapping_neg())");
        trap(
            "bits",
            Ret::Int(Int::U32),
            "a.count_ones() + a.leading_zeros() * 100 + a.trailing_zeros() * 10000",
        );
        trap("mulcmp", b, "a * b > a");
        trap("addcmp", b, "a + b < b");
        trap(
            "shrsel",
            Ret::Int(t),
            "if a < b { a >> 1 } else { (a * b) >> 2 }",
        );
        trap(
            "divmix",
            Ret::Int(t),
            &format!("(a | {}) / (b | {}) ", rust_lit(t, 1), rust_lit(t, 1)),
        );
        if t.signed() {
            trap("negeq", b, "-a == a");
            trap("negmin", Ret::Int(t), "a.min(-a)");
            trap("neg64", Ret::Int(Int::I64), "(-a) as i64");
            trap("abs64", Ret::Int(Int::I64), "a.abs() as i64");
            trap("abseq", b, "a.abs() == a");
            trap("negsel", Ret::Int(t), "if a < b { -a } else { -b }");
            trap(
                "negref",
                Ret::Int(Int::I64),
                &format!(
                    "let mut x = a; let y = -x; x = y; (x as i64) + ((-y) as i64) + ({n}::MIN - a) as i64"
                ),
            );
        }
    }
}

/// Constants, including ones Rust types or evaluates in ways C does not
fn constants(out: &mut Vec<Case>) {
    let k = |out: &mut Vec<Case>, name: &str, items: &str, ret: Int, body: &str| {
        let mut c = case(
            name.into(),
            &[Int::U64],
            Ret::Int(ret),
            body,
            small().into_iter().map(|v| vec![v]).collect(),
        );
        c.src = format!("{items}\n{}", c.src);
        out.push(c);
    };
    k(
        out,
        "k_cast_lit",
        "const K_CAST_LIT: u64 = 3000000000 as u64;\nconst K_CAST_NEG: i64 = -3000000000 as i64;\nconst K_CAST_PAREN: u64 = (4000000000) as u64;",
        Int::U64,
        "K_CAST_LIT ^ (K_CAST_NEG as u64) ^ K_CAST_PAREN",
    );
    k(
        out,
        "k_cast_expr",
        "const K_SHL8: u8 = (1 << 8) as u8;\nconst K_SUM8: u8 = (200 + 100) as u8;\nconst K_NEG16: i8 = (-128i16 >> 1) as i8;\nconst K_WIDE: u32 = (1u64 << 40) as u32;",
        Int::U64,
        "(K_SHL8 as u64) | (K_SUM8 as u64) << 8 | (K_NEG16 as u64) << 16 | (K_WIDE as u64) << 32 ^ a",
    );
    k(
        out,
        "k_eval",
        "const K_NOT: u8 = !0 >> 1;\nconst K_ASR: i16 = -1 >> 3;\nconst K_DIV: u64 = u64::MAX / 7 * 3;\nconst K_MIN: i32 = i32::MIN / 2 + 7;\nconst K_SHIFT: i64 = -(1 << 40);\nconst K_MOD: u8 = 200u8 / 3 % 7;\nconst K_REM: i32 = -7 % 3;\nconst K_XOR: u16 = 0xff00 ^ 0x0ff0;",
        Int::U64,
        "(K_NOT as u64) ^ (K_ASR as u64) ^ K_DIV ^ (K_MIN as u64) ^ (K_SHIFT as u64) ^ (K_MOD as u64) ^ ((K_REM as u64) << 7) ^ ((K_XOR as u64) << 20) ^ a",
    );
    k(
        out,
        "k_wide",
        "const K_U128: u128 = u128::MAX / 3;\nconst K_I128: i128 = i128::MIN / 5 - 1;\nconst K_HI: u128 = u128::MAX >> 100;\nconst K_BIG: u128 = 340282366920938463463374607431768211455;",
        Int::U128,
        "K_U128 ^ (K_I128 as u128) ^ K_HI ^ K_BIG.wrapping_sub(a as u128)",
    );
    k(
        out,
        "k_shared",
        "",
        Int::U64,
        "let t = TABLE[(a % 8) as usize] as u64;\n    let g = GRID[(a % 2) as usize][(a % 3) as usize];\n    t ^ STEP ^ (NEG as u64) ^ (FLAG as u64) ^ (g as u64)",
    );
    // a reference to a constant reads it
    k(
        out,
        "k_ref",
        "",
        Int::U32,
        "let r = &TABLE;\n    let s = &u32::MAX;\n    let g = &GRID;\n    r[(a % 8) as usize] ^ *s ^ (g[1][(a % 3) as usize] as u32)",
    );
    // a constant array copied, compared and passed whole
    k(
        out,
        "k_copy",
        "",
        Int::U32,
        "let mut t = TABLE;\n    t[(a % 8) as usize] = 7;\n    let same = t == TABLE;\n    let g = GRID;\n    (same as u32) ^ t[(a % 8) as usize] ^ (g[0][0] as u32) ^ ((TABLE < t) as u32) << 4",
    );
}

/// The IR's structured forms
fn structure(out: &mut Vec<Case>) {
    let u = |out: &mut Vec<Case>, name: &str, params: &[Int], ret: Ret, body: &str| {
        let lists: Vec<Vec<i128>> = params
            .iter()
            .map(|&p| {
                let mut v = values(p);
                v.extend((0..8).map(|x| p.wrap(x)));
                v.dedup();
                v
            })
            .collect();
        out.push(case(name.into(), params, ret, body, cross(&lists, CAP)));
    };
    let (u8_, u16_, u32_, u64_) = (Int::U8, Int::U16, Int::U32, Int::U64);
    let (i8_, i16_, i32_, i64_) = (Int::I8, Int::I16, Int::I32, Int::I64);
    u(
        out,
        "s_label_value",
        &[u32_],
        Ret::Int(u32_),
        "let v: u32 = 'a: {\n        if a > 3 {\n            break 'a 1;\n        }\n        let y = a * 2;\n        if y > 4 {\n            break 'a y;\n        }\n        0\n    };\n    v",
    );
    u(
        out,
        "s_label_loop",
        &[u32_],
        Ret::Int(u32_),
        "let v: u32 = 'a: {\n        let mut i = 0u32;\n        loop {\n            if i.wrapping_mul(i) > a % 1000 {\n                break 'a i;\n            }\n            i += 1;\n        };\n    };\n    v",
    );
    u(
        out,
        "s_label_stmt",
        &[u32_, u32_],
        Ret::Int(u32_),
        "let mut v = a;\n    'b: {\n        if b % 3 == 0 {\n            break 'b;\n        }\n        v = v.wrapping_add(b);\n        let mut i = 0u32;\n        while i < 4 {\n            if v % 5 == 1 {\n                break 'b;\n            }\n            v ^= i << 3;\n            i += 1;\n        }\n        v = v.wrapping_mul(3);\n    }\n    v",
    );
    u(
        out,
        "s_tail_label",
        &[i32_],
        Ret::Int(i32_),
        "'t: {\n        if a < 0 {\n            break 't a.wrapping_neg();\n        }\n        a / 2\n    }",
    );
    u(
        out,
        "s_match",
        &[u64_, i16_],
        Ret::Int(u8_),
        "let x: u8 = match a % 5 {\n        0 => 10,\n        1 | 2 => {\n            let t = (a as u8).wrapping_mul(2);\n            t ^ 1\n        }\n        _ => 255,\n    };\n    let y: u8 = match b {\n        0 => 1,\n        1 | 3 | 5 => 2,\n        _ => 3,\n    };\n    x.wrapping_add(y)",
    );
    u(
        out,
        "s_match_tail",
        &[i8_],
        Ret::Int(i64_),
        "match a {\n        0 => 0,\n        1 | 2 => 12,\n        127 => -1,\n        _ => a as i64 * 2,\n    }",
    );
    u(
        out,
        "s_match_wide",
        &[Int::U128],
        Ret::Int(Int::U128),
        "match a {\n        0 => 1,\n        340282366920938463463374607431768211455 => 2,\n        170141183460469231731687303715884105728 => 3,\n        _ => a >> 64,\n    }",
    );
    u(
        out,
        "s_matches",
        &[i16_, u8_],
        Ret::Int(u32_),
        "(matches!(a, 1 | 3..=5) as u32) | (matches!(b, 0 | 200..=255) as u32) << 1 | (matches!(a, -5..=-1) as u32) << 2 | (matches!(b, 0..=7) as u32) << 3",
    );
    u(
        out,
        "s_if_value",
        &[i64_, i64_],
        Ret::Int(i64_),
        "let v: i64 = if a < b {\n        let d = b.wrapping_sub(a);\n        d >> 1\n    } else if a == b {\n        0\n    } else {\n        a.wrapping_mul(-3)\n    };\n    v ^ a",
    );
    u(
        out,
        "s_block_value",
        &[u16_, u16_],
        Ret::Int(u16_),
        "let v: u16 = {\n        let t = a.wrapping_mul(b);\n        let s = t >> 3;\n        s ^ (t << 5)\n    };\n    v",
    );
    u(
        out,
        "s_arrays",
        &[u64_, u64_],
        Ret::Int(u64_),
        "let mut g: [[u8; 3]; 2] = [[0; 3]; 2];\n    g[(a % 2) as usize][(b % 3) as usize] = (a ^ b) as u8;\n    g[1][2] = g[1][2].wrapping_add(200);\n    let mut s = [a, b, a ^ b, 7];\n    s[(b % 4) as usize] = s[(a % 4) as usize].wrapping_mul(3);\n    let h = [[1u16, 2], [3, 4]];\n    let lt = s < [a, b, 0, 0];\n    let eq = g[0] == [0, 0, 0];\n    (g[0][0] as u64) ^ (g[1][2] as u64) << 8 ^ s[2] ^ (h[1][0] as u64) << 40 ^ (lt as u64) << 50 ^ (eq as u64) << 51",
    );
    u(
        out,
        "s_tuples",
        &[i32_, u8_],
        Ret::Int(i64_),
        "let (p, q) = (a.wrapping_add(1), b ^ 0x5a);\n    let t: (i32, u8) = (p, q);\n    let (x, f) = h_pair(t.0);\n    let (_, y) = t;\n    (x as i64) ^ (f as i64) << 40 ^ (y as i64) << 33 ^ (t.1 as i64)",
    );
    u(
        out,
        "s_refs",
        &[u32_, u64_],
        Ret::Int(u64_),
        "let mut v = a;\n    h_bump(&mut v, 7);\n    let mut s = [b, 1, 2, 3];\n    h_put(&mut s, b, v as u64);\n    h_bump(&mut v, (s[0] >> 3) as u32);\n    let r = &mut s[(a % 4) as usize];\n    *r = (*r).wrapping_add(11);\n    *r ^= 3;\n    let mut t: (u32, u64) = (v, b);\n    h_bump(&mut t.0, 1);\n    h_sum(&s) ^ (v as u64) ^ (t.0 as u64) << 1 ^ h_mix(b, v as u64)",
    );
    u(
        out,
        "s_ref_neg",
        &[i8_],
        Ret::Int(i8_),
        "let mut x = a;\n    h_neg8(&mut x);\n    let mut arr = [a, x];\n    h_neg8(&mut arr[1]);\n    x ^ arr[1]",
    );
    u(
        out,
        "s_loops",
        &[u32_, u32_],
        Ret::Int(u32_),
        "let mut acc = 0u32;\n    let mut i = 0u32;\n    while i < 10 {\n        i += 1;\n        if i % 3 == 0 {\n            continue;\n        }\n        if (acc ^ a) % 7 == 3 {\n            break;\n        }\n        acc = acc.wrapping_mul(31).wrapping_add(i ^ b);\n    }\n    let mut j = 0u32;\n    loop {\n        if j >= b % 5 {\n            break;\n        }\n        acc ^= j << 4;\n        j += 1;\n    }\n    acc",
    );
    u(
        out,
        "s_infer",
        &[u16_, u8_],
        Ret::Int(u64_),
        "let k = 5;\n    let y: u16 = a.wrapping_add(k);\n    let j = 200;\n    let z = j as u8;\n    let m = 3;\n    let n = m;\n    let w: u64 = n;\n    let i = 2;\n    let arr = [b, 1, 2];\n    let e = arr[i];\n    let p = 7;\n    let q = b ^ p;\n    (y as u64) ^ (z as u64) << 16 ^ w << 24 ^ (e as u64) << 32 ^ (q as u64) << 40 ^ (5 + a as u64) << 48",
    );
    u(
        out,
        "s_lit_sides",
        &[i8_, u64_],
        Ret::Int(i64_),
        "let x = (3 + a) ^ (a - 7) ^ (100 - a);\n    let y = (b + 1) * 3 - (2 << (b % 8));\n    let c = (3 < a) as i64 + (a == -1) as i64 + (b >= 5) as i64;\n    (x as i64) ^ (y as i64) ^ c << 8 ^ ((1 << 8) as u8) as i64 ^ ((200 + 100) as u8) as i64",
    );
    u(
        out,
        "s_names",
        &[u32_, u32_],
        Ret::Int(u32_),
        "let int = a;\n    let new = b;\n    let max = int.max(new);\n    let ws_x = max ^ 1;\n    let m_y = ws_x.wrapping_add(int);\n    let char = m_y;\n    let int = char ^ new;\n    int",
    );
    u(
        out,
        "s_shadow",
        &[u8_],
        Ret::Int(u64_),
        "let x = a;\n    let x = x as u64 + 1;\n    let x = x << 60;\n    {\n        let x = 3u8;\n        let _ = x;\n    }\n    x ^ a as u64",
    );
    u(
        out,
        "s_bools",
        &[u8_, u8_],
        Ret::Int(u8_),
        "let p = a > b;\n    let q = a % 3 == 0;\n    let mut f = p & q;\n    f |= !p;\n    f ^= q && p;\n    let g = (p ^ q) | (p || q);\n    let h = p < q;\n    (f as u8) | (g as u8) << 1 | (h as u8) << 2 | ((p == q) as u8) << 3",
    );
    u(
        out,
        "s_fill",
        &[u64_, u64_],
        Ret::Int(u64_),
        "let mut g = [[a as u16; 2]; 3];\n    g[(b % 3) as usize][(a % 2) as usize] = 9;\n    let z = [false; 4];\n    let mut s = 0u64;\n    let mut i = 0usize;\n    while i < 3 {\n        s = s.wrapping_mul(65537) ^ g[i][0] as u64 ^ (g[i][1] as u64) << 20;\n        i += 1;\n    }\n    s ^ (z[(a % 4) as usize] as u64)",
    );
    u(
        out,
        "s_wide_mix",
        &[Int::I128, Int::U128],
        Ret::Int(Int::U128),
        "let x = a.wrapping_mul(-3) ^ (b as i128);\n    let y = b >> (a as u32 % 128);\n    let z = (a >> 100) as u128 | (b << 7);\n    let d: i128 = if a == 0 || (b == 0) { 1 } else { a.div_euclid(-7) };\n    (x as u128) ^ y ^ z ^ (d as u128) ^ (a.count_ones() as u128) << 64 ^ (b.leading_zeros() as u128) ^ (b.trailing_zeros() as u128) << 8",
    );
}

/// The curated cases, each named for what it checks
pub fn all() -> Vec<Case> {
    let mut out = Vec::new();
    operations(&mut out);
    promotion_traps(&mut out);
    constants(&mut out);
    structure(&mut out);
    debug_assert!(out.iter().all(|c| !c.rows.is_empty()));
    out
}
