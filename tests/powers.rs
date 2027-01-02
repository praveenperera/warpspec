//! `x ^ y` where an operand is known only at run time, with the counts and errors of TLC

#[path = "support/harness.rs"]
mod harness;

use harness::{counts, json, run};

/// Checks `inv` on the states where `x` is any of `-4..4` and `y` counts from `from` to `to`
fn answers(
    name: &str,
    (from, to): (i32, i32),
    inv: &str,
    flags: &[&str],
) -> [serde_json::Value; 2] {
    let tmp = tempfile::tempdir().unwrap();
    let spec = tmp.path().join(format!("{name}.tla"));
    let body = format!(
        "---- MODULE {name} ----\nEXTENDS Integers\nVARIABLES x, y\n\
         Init == x \\in -4..4 /\\ y = {from}\nNext == y < {to} /\\ y' = y + 1 /\\ x' = x\n\
         RECURSIVE Product(_, _)\n\
         Product(a, b) == IF b = 0 THEN 1 ELSE a * Product(a, b - 1)\n\
         Inv == {inv}\n====\n"
    );
    std::fs::write(&spec, body).unwrap();
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    std::fs::write(spec.with_extension("cfg"), cfg).unwrap();
    let spec = spec.to_str().unwrap();
    ["jit", "interp"].map(|backend| {
        let args = ["check", spec, "--cpu", "--json", "--threads", "1"];
        json(&run(
            &[&args[..], &["--cpu-backend", backend], flags].concat()
        ))
    })
}

#[test]
fn a_run_time_power_is_the_repeated_product() {
    let inv =
        "/\\ x ^ y = Product(x, y) /\\ 2 ^ y = Product(2, y) /\\ <<{y ^ 3}>> = <<{y * y * y}>>";
    for v in answers("Products", (1, 9), inv, &[]) {
        assert_eq!(v["exit_code"], 0, "{v}");
        assert_eq!(counts(&v), (81, 81, 9), "{v}");
    }
}

/// The powers of -1, 0 and 1 stay small whatever the exponent is
#[test]
fn a_repeating_power_has_no_largest_exponent() {
    let inv = "x \\in -1..1 => x ^ y = IF x = -1 /\\ y % 2 = 0 THEN 1 ELSE x";
    for v in answers("Repeats", (1, 40), inv, &[]) {
        assert_eq!(v["exit_code"], 0, "{v}");
        assert_eq!(counts(&v), (360, 360, 40), "{v}");
    }
    let inv = "(x + 5) * 0 + (x % 2) ^ (y + 2147483000) \\in 0..1";
    for v in answers("Huge", (1, 9), inv, &[]) {
        assert_eq!(v["exit_code"], 0, "{v}");
        assert_eq!(counts(&v), (81, 81, 9), "{v}");
    }
}

#[test]
fn zero_to_the_zeroth_and_a_negative_exponent_are_errors() {
    for (name, from, distinct) in [("ZeroZero", 0, 5), ("Negative", -1, 1)] {
        for v in answers(name, (from, 6), "x ^ y # 7", &[]) {
            assert_eq!(v["exit_code"], 75, "{name}: {v}");
            assert_eq!(counts(&v).0, distinct, "{name}: {v}");
        }
    }
}

#[test]
fn a_power_outside_32_bits_is_an_error_under_tlc_ints() {
    let inv = "x = -2 => x ^ y # 7";
    for v in answers("Overflows", (30, 33), inv, &["--tlc-ints"]) {
        assert_eq!(v["exit_code"], 76, "{v}");
        assert_eq!(counts(&v), (21, 21, 3), "{v}");
    }
}
