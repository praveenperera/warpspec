//! Emits Rust, MSL, CUDA C++, PTX, and WGSL constant definitions directly from `warpspec-abi`
//! without `std` or `alloc`, keeping every backend's constants generated from one source of
//! truth.

use core::fmt::{self, Write};

use crate::fault::{
    FAULT_ACTION_CONSTRAINT, FAULT_ASSERT, FAULT_CONSTRAINT, FAULT_EVAL, FAULT_KIND_MASK,
    FAULT_MODULE, FAULT_OVERFLOW, FAULT_TRAP_MASK, FAULT_TRAP_SHIFT, FAULT_UNDEFINED,
    FAULT_UNKNOWN,
};
use crate::packed::{
    BUILT, COMPOSED_SITE, CONSTRAINED, COUNT_SHIFT, DISABLED, ERR_DEADLOCK, ERR_ENCODING,
    ERR_FRONTIER_FULL, ERR_INVARIANT, ERR_SET_FULL, ERR_TABLE_FULL, FORK_SITE, GENERATED_SITE,
    INCOMPLETE_SITE, INV_EVAL_ERROR, INV_OVERFLOW, INV_TRAP_MASK, INV_TRAP_SHIFT, MULT_MAX,
    NEED_DISABLED, NO_SITE, NO_SLOT, OUTCOME_MASK, OVERFLOW, PRUNED_PROPERTY, PRUNED_TRUNCATED,
    TRUNCATED_SITE,
};

fn rust_site_expr(site: u64) -> (&'static str, u64) {
    match u64::MAX - site {
        0 => ("u64::MAX", 0),
        delta => ("u64::MAX - ", delta),
    }
}

/// Emits the slot-outcome, overflow-site sentinel, and `FAULT_*` constants for a generated
/// Rust model (`crates/lir/src/rust_emit.rs`)
pub fn emit_rust_model_consts(out: &mut impl Write) -> fmt::Result {
    writeln!(out, "const BUILT: u32 = {BUILT};")?;
    writeln!(out, "const CONSTRAINED: u32 = {CONSTRAINED};")?;
    writeln!(out, "const DISABLED: u32 = {DISABLED};")?;
    writeln!(out, "const OVERFLOW: u32 = {OVERFLOW};")?;
    writeln!(
        out,
        "/// No failed check: a slot that stops the run leaves its check's overflow site in `t[0]`,"
    )?;
    writeln!(out, "/// 0 for an error TLC raises")?;
    writeln!(out, "#[allow(dead_code)]")?;
    match rust_site_expr(NO_SITE) {
        (prefix, 0) => writeln!(out, "const NO_SITE: u64 = {prefix};")?,
        (prefix, delta) => writeln!(out, "const NO_SITE: u64 = {prefix}{delta};")?,
    }
    writeln!(
        out,
        "/// The site `trace::overflows` names for a pruned successor whose sequence its slot cut"
    )?;
    writeln!(
        out,
        "/// short, which no entry of the generator's `site:` table names; the host's TRUNCATED_SITE"
    )?;
    writeln!(out, "#[allow(dead_code)]")?;
    match rust_site_expr(TRUNCATED_SITE) {
        (prefix, 0) => writeln!(out, "const TRUNCATED_SITE: u64 = {prefix};")?,
        (prefix, delta) => writeln!(out, "const TRUNCATED_SITE: u64 = {prefix}{delta};")?,
    }
    writeln!(
        out,
        "/// The site `trace::overflows` names for a build whose branch count passed MULT_MAX, which"
    )?;
    writeln!(
        out,
        "/// no check failed for, so `t[0]` holds no site; the host's FORK_SITE"
    )?;
    writeln!(out, "#[allow(dead_code)]")?;
    match rust_site_expr(FORK_SITE) {
        (prefix, 0) => writeln!(out, "const FORK_SITE: u64 = {prefix};")?,
        (prefix, delta) => writeln!(out, "const FORK_SITE: u64 = {prefix}{delta};")?,
    }
    writeln!(out)?;
    writeln!(
        out,
        "/// `fault`'s codes: a value outside the state encoding, an error TLC raises, a false Assert"
    )?;
    writeln!(out, "pub const FAULT_OVERFLOW: u32 = {FAULT_OVERFLOW};")?;
    writeln!(out, "pub const FAULT_EVAL: u32 = {FAULT_EVAL};")?;
    writeln!(out, "pub const FAULT_ASSERT: u32 = {FAULT_ASSERT};")?;
    writeln!(
        out,
        "/// Set in a `fault` code whose check is the state CONSTRAINT's, on the successor Next built,"
    )?;
    writeln!(
        out,
        "/// so TLC counts that successor as generated and its trace ends there"
    )?;
    writeln!(out, "pub const FAULT_CONSTRAINT: u32 = {FAULT_CONSTRAINT};")?;
    writeln!(
        out,
        "/// Set in a `fault` code whose check is the ACTION_CONSTRAINT's, on `(source, successor)` Next"
    )?;
    writeln!(
        out,
        "/// built, so TLC counts that successor as generated and its trace ends there"
    )?;
    writeln!(
        out,
        "pub const FAULT_ACTION_CONSTRAINT: u32 = {FAULT_ACTION_CONSTRAINT};"
    )?;
    writeln!(
        out,
        "/// Mask for either pruning check (`FAULT_CONSTRAINT | FAULT_ACTION_CONSTRAINT`)"
    )?;
    writeln!(
        out,
        "pub const FAULT_PRUNING: u32 = FAULT_CONSTRAINT | FAULT_ACTION_CONSTRAINT;"
    )?;
    writeln!(
        out,
        "/// Set beside FAULT_EVAL where a standard module's operator raised the error, which TLC's"
    )?;
    writeln!(
        out,
        "/// breadth-first search exits on with its generic code. One line, as the host's checkpoint"
    )?;
    writeln!(
        out,
        "/// identity leaves exactly this line out, so a model that never sets it keeps its identity"
    )?;
    writeln!(
        out,
        "#[allow(dead_code)] pub const FAULT_MODULE: u32 = {FAULT_MODULE};"
    )?;
    writeln!(
        out,
        "#[allow(dead_code)] pub const FAULT_UNDEFINED: u32 = {FAULT_UNDEFINED};"
    )?;
    writeln!(
        out,
        "#[allow(dead_code)] pub const FAULT_UNKNOWN: u32 = {FAULT_UNKNOWN};"
    )?;
    writeln!(
        out,
        "#[allow(dead_code)] pub const FAULT_TRAP_SHIFT: u32 = {FAULT_TRAP_SHIFT};"
    )?;
    writeln!(
        out,
        "#[allow(dead_code)] pub const FAULT_TRAP_MASK: u32 = 0xf << {FAULT_TRAP_SHIFT};"
    )?;
    writeln!(out)
}

/// Emits the invariant and pruned-state failure code flag constants for a generated Rust model.
pub fn emit_rust_inv_consts(out: &mut impl Write) -> fmt::Result {
    writeln!(
        out,
        "/// Set in an `invariants_hold` code when evaluating the invariant raised an error TLC"
    )?;
    writeln!(
        out,
        "/// reports too, such as a failed Assert or a function applied outside its domain"
    )?;
    writeln!(
        out,
        "pub const INV_EVAL_ERROR: u32 = 1 << {};",
        INV_EVAL_ERROR.trailing_zeros()
    )?;
    writeln!(
        out,
        "/// Set in an `invariants_hold` code when evaluating the invariant gave a value outside the"
    )?;
    writeln!(out, "/// state encoding")?;
    writeln!(
        out,
        "pub const INV_OVERFLOW: u32 = 1 << {};",
        INV_OVERFLOW.trailing_zeros()
    )?;
    writeln!(
        out,
        "/// Set in the code of a failed check on a pruned state (`Sink::pruned`, `INIT_PRUNED`) when it"
    )?;
    writeln!(
        out,
        "/// names a PROPERTY conjunct rather than an invariant; then `INV_EVAL_ERROR` marks an error"
    )?;
    writeln!(
        out,
        "/// evaluating it that TLC raises, a false Assert with `INV_OVERFLOW` too, and `INV_OVERFLOW`"
    )?;
    writeln!(out, "/// alone a value outside the encoding")?;
    writeln!(
        out,
        "pub const PRUNED_PROPERTY: u32 = 1 << {};",
        PRUNED_PROPERTY.trailing_zeros()
    )?;
    writeln!(
        out,
        "/// The code `Sink::pruned` takes for a pruned successor whose sequence the slot cut short at"
    )?;
    writeln!(
        out,
        "/// its capacity, so no check can run on it: an encoding overflow"
    )?;
    writeln!(
        out,
        "pub const PRUNED_TRUNCATED: u32 = 1 << {};",
        PRUNED_TRUNCATED.trailing_zeros()
    )?;
    writeln!(
        out,
        "#[allow(dead_code)] pub const INV_TRAP_SHIFT: u32 = {INV_TRAP_SHIFT};"
    )?;
    writeln!(
        out,
        "#[allow(dead_code)] pub const INV_TRAP_MASK: u32 = 0xf << {INV_TRAP_SHIFT};"
    )?;
    writeln!(out)
}

/// Emits Metal Shading Language (MSL) ABI constant definitions.
pub fn emit_msl_consts(out: &mut impl Write) -> fmt::Result {
    writeln!(out, "// Generated from warpspec-abi; do not edit by hand.")?;
    writeln!(out, "constant uint ERR_INVARIANT = {ERR_INVARIANT}u;")?;
    writeln!(
        out,
        "constant uint ERR_FRONTIER_FULL = {ERR_FRONTIER_FULL}u;"
    )?;
    writeln!(out, "constant uint ERR_ENCODING = {ERR_ENCODING}u;")?;
    writeln!(out, "constant uint ERR_TABLE_FULL = {ERR_TABLE_FULL}u;")?;
    writeln!(out, "constant uint ERR_DEADLOCK = {ERR_DEADLOCK}u;")?;
    writeln!(out, "constant uint ERR_SET_FULL = {ERR_SET_FULL}u;")?;
    writeln!(out, "constant uint SIM_ERR_INVARIANT = {ERR_INVARIANT}u;")?;
    writeln!(out, "constant uint SIM_ERR_ENCODING = {ERR_ENCODING}u;")?;
    writeln!(out, "constant uint SIM_ERR_DEADLOCK = {ERR_DEADLOCK}u;")?;
    writeln!(out, "constant uint NEED_DISABLED = {NEED_DISABLED}u;")?;
    writeln!(out, "constant uint WS_OUTCOME_MASK = {OUTCOME_MASK}u;")?;
    writeln!(out, "constant uint WS_COUNT_SHIFT = {COUNT_SHIFT}u;")?;
    writeln!(out, "constant uint WS_BUILT = {BUILT}u;")?;
    writeln!(out, "constant uint WS_CONSTRAINED = {CONSTRAINED}u;")?;
    writeln!(out, "constant uint WS_DISABLED = {DISABLED}u;")?;
    writeln!(out, "constant uint WS_OVERFLOW = {OVERFLOW}u;")?;
    writeln!(out, "constant uint WS_MULT_MAX = {MULT_MAX:#x}u;")?;
    writeln!(out, "constant uint WS_NO_SLOT = {NO_SLOT:#x}u;")?;
    writeln!(out, "constant ulong WS_NO_SITE = {NO_SITE:#x}ul;")?;
    writeln!(
        out,
        "constant ulong WS_TRUNCATED_SITE = {TRUNCATED_SITE:#x}ul;"
    )?;
    writeln!(out, "constant ulong WS_FORK_SITE = {FORK_SITE:#x}ul;")?;
    writeln!(
        out,
        "constant ulong WS_INCOMPLETE_SITE = {INCOMPLETE_SITE:#x}ul;"
    )?;
    writeln!(
        out,
        "constant ulong WS_COMPOSED_SITE = {COMPOSED_SITE:#x}ul;"
    )?;
    writeln!(
        out,
        "constant ulong WS_GENERATED_SITE = {GENERATED_SITE:#x}ul;"
    )?;
    writeln!(
        out,
        "constant uint WS_FAULT_KIND_MASK = {FAULT_KIND_MASK}u;"
    )?;
    writeln!(out, "constant uint WS_FAULT_OVERFLOW = {FAULT_OVERFLOW}u;")?;
    writeln!(out, "constant uint WS_FAULT_EVAL = {FAULT_EVAL}u;")?;
    writeln!(out, "constant uint WS_FAULT_ASSERT = {FAULT_ASSERT}u;")?;
    writeln!(
        out,
        "constant uint WS_FAULT_CONSTRAINT = {FAULT_CONSTRAINT}u;"
    )?;
    writeln!(
        out,
        "constant uint WS_FAULT_ACTION_CONSTRAINT = {FAULT_ACTION_CONSTRAINT}u;"
    )?;
    writeln!(out, "constant uint WS_FAULT_MODULE = {FAULT_MODULE}u;")?;
    writeln!(
        out,
        "constant uint WS_FAULT_TRAP_SHIFT = {FAULT_TRAP_SHIFT}u;"
    )?;
    writeln!(
        out,
        "constant uint WS_FAULT_TRAP_MASK = {FAULT_TRAP_MASK:#x}u;"
    )?;
    writeln!(
        out,
        "constant uint WS_INV_EVAL_ERROR = {INV_EVAL_ERROR:#x}u;"
    )?;
    writeln!(out, "constant uint WS_INV_OVERFLOW = {INV_OVERFLOW:#x}u;")?;
    writeln!(
        out,
        "constant uint WS_PRUNED_PROPERTY = {PRUNED_PROPERTY:#x}u;"
    )?;
    writeln!(
        out,
        "constant uint WS_PRUNED_TRUNCATED = {PRUNED_TRUNCATED:#x}u;"
    )?;
    writeln!(out, "constant uint WS_INV_TRAP_SHIFT = {INV_TRAP_SHIFT}u;")?;
    writeln!(out, "constant uint WS_INV_TRAP_MASK = {INV_TRAP_MASK:#x}u;")
}

/// Emits CUDA C++ (`#define`) ABI constant definitions.
pub fn emit_cuda_consts(out: &mut impl Write) -> fmt::Result {
    writeln!(out, "// Generated from warpspec-abi; do not edit by hand.")?;
    writeln!(out, "#define WS_ERR_INVARIANT {ERR_INVARIANT}ull")?;
    writeln!(out, "#define WS_ERR_FRONTIER_FULL {ERR_FRONTIER_FULL}ull")?;
    writeln!(out, "#define WS_ERR_ENCODING {ERR_ENCODING}ull")?;
    writeln!(out, "#define WS_ERR_TABLE_FULL {ERR_TABLE_FULL}ull")?;
    writeln!(out, "#define WS_ERR_DEADLOCK {ERR_DEADLOCK}ull")?;
    writeln!(out, "#define WS_ERR_SET_FULL {ERR_SET_FULL}ull")?;
    writeln!(out, "#define WS_SIM_ERR_INVARIANT {ERR_INVARIANT}u")?;
    writeln!(out, "#define WS_SIM_ERR_ENCODING {ERR_ENCODING}u")?;
    writeln!(out, "#define WS_SIM_ERR_DEADLOCK {ERR_DEADLOCK}u")?;
    writeln!(out, "#define WS_NEED_DISABLED {NEED_DISABLED}u")?;
    writeln!(out, "#define WS_OUTCOME_MASK {OUTCOME_MASK}u")?;
    writeln!(out, "#define WS_COUNT_SHIFT {COUNT_SHIFT}u")?;
    writeln!(out, "#define WS_BUILT {BUILT}u")?;
    writeln!(out, "#define WS_CONSTRAINED {CONSTRAINED}u")?;
    writeln!(out, "#define WS_DISABLED {DISABLED}u")?;
    writeln!(out, "#define WS_OVERFLOW {OVERFLOW}u")?;
    writeln!(out, "#define WS_MULT_MAX {MULT_MAX:#x}u")?;
    writeln!(out, "#define WS_NO_SLOT {NO_SLOT:#x}u")?;
    writeln!(out, "#define WS_NO_SITE {NO_SITE:#x}ull")?;
    writeln!(out, "#define WS_TRUNCATED_SITE {TRUNCATED_SITE:#x}ull")?;
    writeln!(out, "#define WS_FORK_SITE {FORK_SITE:#x}ull")?;
    writeln!(out, "#define WS_INCOMPLETE_SITE {INCOMPLETE_SITE:#x}ull")?;
    writeln!(out, "#define WS_COMPOSED_SITE {COMPOSED_SITE:#x}ull")?;
    writeln!(out, "#define WS_GENERATED_SITE {GENERATED_SITE:#x}ull")?;
    writeln!(out, "#define WS_FAULT_KIND_MASK {FAULT_KIND_MASK}u")?;
    writeln!(out, "#define WS_FAULT_OVERFLOW {FAULT_OVERFLOW}u")?;
    writeln!(out, "#define WS_FAULT_EVAL {FAULT_EVAL}u")?;
    writeln!(out, "#define WS_FAULT_ASSERT {FAULT_ASSERT}u")?;
    writeln!(out, "#define WS_FAULT_CONSTRAINT {FAULT_CONSTRAINT}u")?;
    writeln!(
        out,
        "#define WS_FAULT_ACTION_CONSTRAINT {FAULT_ACTION_CONSTRAINT}u"
    )?;
    writeln!(out, "#define WS_FAULT_MODULE {FAULT_MODULE}u")?;
    writeln!(out, "#define WS_FAULT_TRAP_SHIFT {FAULT_TRAP_SHIFT}u")?;
    writeln!(out, "#define WS_FAULT_TRAP_MASK {FAULT_TRAP_MASK:#x}u")?;
    writeln!(out, "#define WS_INV_EVAL_ERROR {INV_EVAL_ERROR:#x}u")?;
    writeln!(out, "#define WS_INV_OVERFLOW {INV_OVERFLOW:#x}u")?;
    writeln!(out, "#define WS_PRUNED_PROPERTY {PRUNED_PROPERTY:#x}u")?;
    writeln!(out, "#define WS_PRUNED_TRUNCATED {PRUNED_TRUNCATED:#x}u")?;
    writeln!(out, "#define WS_INV_TRAP_SHIFT {INV_TRAP_SHIFT}u")?;
    writeln!(out, "#define WS_INV_TRAP_MASK {INV_TRAP_MASK:#x}u")
}

/// Emits WGSL ABI constants for a model with `words` packed state words.
pub fn emit_wgsl_consts(out: &mut impl Write, words: u64) -> fmt::Result {
    let words = u32::try_from(words).map_err(|_| fmt::Error)?;
    writeln!(out, "const WS_W: u32 = {words}u;")?;
    macro_rules! constants {
        ($($name:ident),* $(,)?) => {$(
            writeln!(out, "const WS_{}: u32 = {}u;", stringify!($name), $name)?;
        )*};
    }
    use crate::fault::{FAULT_PRUNING, FAULT_VALID_MASK};
    use crate::packed::{INV_CODE_MASK, PRUNED_PROPERTY_INDEX_MASK, SATURATED};
    constants!(
        ERR_INVARIANT,
        ERR_FRONTIER_FULL,
        ERR_ENCODING,
        ERR_TABLE_FULL,
        ERR_DEADLOCK,
        ERR_SET_FULL,
        NEED_DISABLED,
        OUTCOME_MASK,
        COUNT_SHIFT,
        BUILT,
        CONSTRAINED,
        DISABLED,
        OVERFLOW,
        MULT_MAX,
        NO_SLOT,
        SATURATED,
        FAULT_KIND_MASK,
        FAULT_PRUNING,
        FAULT_VALID_MASK,
        FAULT_OVERFLOW,
        FAULT_EVAL,
        FAULT_ASSERT,
        FAULT_CONSTRAINT,
        FAULT_ACTION_CONSTRAINT,
        FAULT_MODULE,
        FAULT_UNDEFINED,
        FAULT_UNKNOWN,
        FAULT_TRAP_SHIFT,
        FAULT_TRAP_MASK,
        INV_CODE_MASK,
        INV_EVAL_ERROR,
        INV_OVERFLOW,
        PRUNED_PROPERTY,
        PRUNED_TRUNCATED,
        PRUNED_PROPERTY_INDEX_MASK,
        INV_TRAP_SHIFT,
        INV_TRAP_MASK,
    );
    for (name, site) in [
        ("NO_SITE", NO_SITE),
        ("TRUNCATED_SITE", TRUNCATED_SITE),
        ("FORK_SITE", FORK_SITE),
        ("INCOMPLETE_SITE", INCOMPLETE_SITE),
        ("COMPOSED_SITE", COMPOSED_SITE),
        ("GENERATED_SITE", GENERATED_SITE),
    ] {
        writeln!(
            out,
            "const WS_{name}: vec2<u32> = vec2<u32>({}u, {}u);",
            site as u32,
            (site >> 32) as u32
        )?;
    }
    for (name, code) in [
        ("SIM_ERR_INVARIANT", ERR_INVARIANT),
        ("SIM_ERR_ENCODING", ERR_ENCODING),
        ("SIM_ERR_DEADLOCK", ERR_DEADLOCK),
    ] {
        writeln!(out, "const WS_{name}: u32 = {code}u;")?;
    }
    Ok(())
}

/// Emits PTX symbolic constant metadata comment block for generated PTX modules.
pub fn emit_ptx_consts(out: &mut impl Write) -> fmt::Result {
    writeln!(out, "// warpspec-abi constants:")?;
    writeln!(
        out,
        "//   outcomes: BUILT={BUILT} CONSTRAINED={CONSTRAINED} DISABLED={DISABLED} OVERFLOW={OVERFLOW} MASK={OUTCOME_MASK} SHIFT={COUNT_SHIFT}"
    )?;
    writeln!(
        out,
        "//   sites: NO_SITE={NO_SITE:#x} TRUNCATED_SITE={TRUNCATED_SITE:#x} FORK_SITE={FORK_SITE:#x} NO_SLOT={NO_SLOT:#x}"
    )?;
    writeln!(
        out,
        "//   errs: INVARIANT={ERR_INVARIANT} FRONTIER_FULL={ERR_FRONTIER_FULL} ENCODING={ERR_ENCODING} TABLE_FULL={ERR_TABLE_FULL} DEADLOCK={ERR_DEADLOCK} SET_FULL={ERR_SET_FULL}"
    )?;
    writeln!(
        out,
        "//   faults: OVERFLOW={FAULT_OVERFLOW} EVAL={FAULT_EVAL} ASSERT={FAULT_ASSERT} CONSTRAINT={FAULT_CONSTRAINT} ACTION_CONSTRAINT={FAULT_ACTION_CONSTRAINT} MODULE={FAULT_MODULE} TRAP_SHIFT={FAULT_TRAP_SHIFT} TRAP_MASK={FAULT_TRAP_MASK:#x}"
    )?;
    writeln!(
        out,
        "//   inv_flags: EVAL_ERROR={INV_EVAL_ERROR:#x} OVERFLOW={INV_OVERFLOW:#x} PRUNED_PROPERTY={PRUNED_PROPERTY:#x} PRUNED_TRUNCATED={PRUNED_TRUNCATED:#x} TRAP_SHIFT={INV_TRAP_SHIFT} TRAP_MASK={INV_TRAP_MASK:#x}"
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    use std::string::String;

    #[test]
    fn wgsl_matches_cuda_abi_values() {
        fn number(s: &str) -> u64 {
            let s = s.trim_end_matches(['u', 'l']);
            if let Some(hex) = s.strip_prefix("0x") {
                u64::from_str_radix(hex, 16).unwrap()
            } else {
                s.parse().unwrap()
            }
        }

        let mut cuda = String::new();
        emit_cuda_consts(&mut cuda).unwrap();
        let mut wgsl = String::new();
        emit_wgsl_consts(&mut wgsl, crate::MAX_WORDS as u64).unwrap();
        let mut codes = BTreeMap::new();
        for decl in wgsl.lines() {
            let (head, value) = decl
                .strip_prefix("const ")
                .unwrap()
                .split_once(" = ")
                .unwrap();
            let (name, ty) = head.split_once(": ").unwrap();
            let value = value.strip_suffix(';').unwrap();
            let packed = match ty {
                "u32" => number(value),
                "vec2<u32>" => {
                    let (lo, hi) = value
                        .strip_prefix("vec2<u32>(")
                        .unwrap()
                        .strip_suffix(')')
                        .unwrap()
                        .split_once(", ")
                        .unwrap();
                    number(lo) | (number(hi) << 32)
                }
                _ => panic!("{decl}"),
            };
            assert!(codes.insert(name, packed).is_none());
        }
        for decl in cuda.lines().filter_map(|l| l.strip_prefix("#define ")) {
            let (name, value) = decl.split_once(' ').unwrap();
            assert_eq!(codes.remove(name), Some(number(value)), "{name}");
        }
        let extras = BTreeMap::from([
            ("WS_W", crate::MAX_WORDS as u64),
            ("WS_FAULT_UNDEFINED", u64::from(FAULT_UNDEFINED)),
            ("WS_FAULT_PRUNING", u64::from(crate::fault::FAULT_PRUNING)),
            (
                "WS_FAULT_VALID_MASK",
                u64::from(crate::fault::FAULT_VALID_MASK),
            ),
            ("WS_INV_CODE_MASK", u64::from(crate::packed::INV_CODE_MASK)),
            ("WS_FAULT_UNKNOWN", u64::from(FAULT_UNKNOWN)),
            (
                "WS_PRUNED_PROPERTY_INDEX_MASK",
                u64::from(crate::packed::PRUNED_PROPERTY_INDEX_MASK),
            ),
            ("WS_SATURATED", u64::from(crate::packed::SATURATED)),
        ]);
        assert_eq!(codes, extras);
        assert!(emit_wgsl_consts(&mut wgsl, u64::MAX).is_err());
    }
}
