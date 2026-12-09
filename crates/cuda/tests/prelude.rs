//! cu/prelude.cuh's integer helpers, built for the host (`WS_HOST`) with the undefined
//! behavior sanitizer and checked against Rust's results for the values where C++ and Rust
//! part ways: products that overflow, and the bit counts of 128-bit values
#![cfg(unix)]

use std::path::PathBuf;
use std::process::Command;

/// Pairs of a C++ expression over the prelude and the value Rust gives for it
fn cases() -> Vec<(&'static str, String)> {
    let one = 1u128;
    vec![
        (
            "ws_wmul((ws_i16)-1, (ws_i16)-1)",
            (-1i16).wrapping_mul(-1).to_string(),
        ),
        (
            "ws_wmul((ws_u16)0xffff, (ws_u16)0xffff)",
            0xffffu16.wrapping_mul(0xffff).to_string(),
        ),
        (
            "ws_wmul((ws_i16)-32768, (ws_i16)-1)",
            i16::MIN.wrapping_mul(-1).to_string(),
        ),
        (
            "ws_wmul((ws_i16)181, (ws_i16)182)",
            181i16.wrapping_mul(182).to_string(),
        ),
        (
            "ws_wmul((ws_i8)-128, (ws_i8)-1)",
            i8::MIN.wrapping_mul(-1).to_string(),
        ),
        (
            "ws_wmul((ws_u8)0xff, (ws_u8)0xff)",
            0xffu8.wrapping_mul(0xff).to_string(),
        ),
        (
            "ws_wmul((ws_i32)-2147483647 - 1, (ws_i32)-1)",
            i32::MIN.wrapping_mul(-1).to_string(),
        ),
        (
            "ws_wmul((ws_i64)(-9223372036854775807ll - 1), (ws_i64)-1)",
            i64::MIN.wrapping_mul(-1).to_string(),
        ),
        (
            "ws_count_ones(~(ws_u128)0)",
            u128::MAX.count_ones().to_string(),
        ),
        (
            "ws_count_ones((ws_i128)-1)",
            (-1i128).count_ones().to_string(),
        ),
        (
            "ws_count_ones(((ws_u128)5 << 64) | 3)",
            ((5u128 << 64) | 3).count_ones().to_string(),
        ),
        (
            "ws_trailing_zeros((ws_u128)1 << 100)",
            (one << 100).trailing_zeros().to_string(),
        ),
        (
            "ws_trailing_zeros((ws_u128)1 << 3)",
            (one << 3).trailing_zeros().to_string(),
        ),
        (
            "ws_trailing_zeros((ws_u128)0)",
            0u128.trailing_zeros().to_string(),
        ),
        (
            "ws_leading_zeros((ws_u128)1 << 100)",
            (one << 100).leading_zeros().to_string(),
        ),
        (
            "ws_leading_zeros((ws_u128)1)",
            one.leading_zeros().to_string(),
        ),
        (
            "ws_leading_zeros((ws_u128)0)",
            0u128.leading_zeros().to_string(),
        ),
        (
            "ws_leading_zeros((ws_i128)-1)",
            (-1i128).leading_zeros().to_string(),
        ),
        (
            "ws_trailing_zeros((ws_i128)1 << 127)",
            (1i128 << 127).trailing_zeros().to_string(),
        ),
        (
            "ws_reverse_bits((ws_u8)0x3)",
            0x3u8.reverse_bits().to_string(),
        ),
        (
            "ws_reverse_bits((ws_i16)1)",
            1i16.reverse_bits().to_string(),
        ),
        (
            "ws_reverse_bits((ws_u32)0x80000003u)",
            0x8000_0003u32.reverse_bits().to_string(),
        ),
        (
            "ws_reverse_bits((ws_u64)0x0123456789abcdefull)",
            (0x0123_4567_89ab_cdefu64.reverse_bits() as i64).to_string(),
        ),
        (
            "ws_reverse_bits((ws_u128)1) >> 64",
            ((one.reverse_bits() >> 64) as i64).to_string(),
        ),
        (
            "ws_reverse_bits(((ws_u128)0x5 << 64) | 0x3)",
            (((5u128 << 64) | 3).reverse_bits() as i64).to_string(),
        ),
        (
            "ws_reverse_bits((ws_i128)-2) >> 64",
            (((-2i128).reverse_bits() >> 64) as i64).to_string(),
        ),
    ]
}

#[test]
fn integer_helpers_match_rust_without_undefined_behavior() {
    let cases = cases();
    let prints: String = cases
        .iter()
        .map(|(expr, _)| format!("    std::printf(\"%lld\\n\", (long long)({expr}));\n"))
        .collect();
    let src = format!(
        "#include <cstdio>\n#define WS_HOST\n#define WS_W 1\n{}\nint main() {{\n{prints}    return 0;\n}}\n",
        warpspec_cuda::PRELUDE
    );
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("prelude");
    std::fs::create_dir_all(&dir).expect("a build directory");
    let (cpp, exe) = (dir.join("prelude.cpp"), dir.join("prelude"));
    std::fs::write(&cpp, src).expect("write the program");
    let cxx = std::env::var("CXX").unwrap_or_else(|_| "c++".into());
    let built = Command::new(&cxx)
        .args([
            "-std=c++17",
            "-O1",
            "-fsanitize=undefined",
            "-fno-sanitize-recover=all",
            "-o",
        ])
        .arg(&exe)
        .arg(&cpp)
        .output()
        .unwrap_or_else(|e| panic!("run {cxx} (set CXX to a C++17 compiler): {e}"));
    assert!(
        built.status.success(),
        "{cxx} failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let ran = Command::new(&exe).output().expect("run the program");
    assert!(
        ran.status.success(),
        "the sanitizer stopped the program:\n{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    let got = String::from_utf8_lossy(&ran.stdout);
    let got: Vec<&str> = got.lines().collect();
    assert_eq!(got.len(), cases.len(), "{got:?}");
    for ((expr, want), got) in cases.iter().zip(got) {
        assert_eq!(got, want, "{expr}");
    }
}
