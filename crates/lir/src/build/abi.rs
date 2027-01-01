//! Typed IR helpers for `warpspec_abi`'s packed `build` return values and counters.
//!
//! Helpers that inspect an operand more than once take `&mut BlockBuilder` and bind each
//! operand once in left-to-right order so effectful calls are never evaluated twice.

use super::{BlockBuilder, BuildResult, TypedVal};

/// Packs `(count << COUNT_SHIFT) | (outcome & OUTCOME_MASK)`, evaluating `outcome` then
/// `count` exactly once.
///
/// Counts `0` or above `MULT_MAX` pack with raw count `0` (fork overflow sentinel) unless
/// `outcome == DISABLED`, matching `warpspec_abi::pack_build`.
pub fn pack_build(
    b: &mut BlockBuilder<'_, '_>,
    outcome: TypedVal<u32>,
    count: TypedVal<u32>,
) -> BuildResult<TypedVal<u32>> {
    let tag = b.let_typed("abi_out", outcome)?;
    let cnt = b.let_typed("abi_cnt", count)?;
    let is_disabled = tag.get().eq(TypedVal::lit(warpspec_abi::DISABLED));
    let intermediate = tag.get().eq(TypedVal::lit(
        warpspec_abi::BuildOutcome::Intermediate.to_bits(),
    ));
    let in_range = cnt
        .get()
        .gt(TypedVal::lit(0u32))
        .and(cnt.get().le(TypedVal::lit(warpspec_abi::MULT_MAX)));
    let raw_count = in_range.clone().select(cnt.get(), TypedVal::lit(0u32));
    let packed = raw_count
        .wrapping_shl(TypedVal::lit(warpspec_abi::COUNT_SHIFT))
        .bit_or(tag.get().bit_and(TypedVal::lit(warpspec_abi::OUTCOME_MASK)));
    let packed = intermediate
        .and(in_range.logical_not())
        .select(TypedVal::lit(warpspec_abi::BUILT), packed);
    Ok(is_disabled.select(TypedVal::lit(warpspec_abi::DISABLED), packed))
}

/// Extracts the 2-bit outcome code (`raw & OUTCOME_MASK`).
pub fn build_outcome(raw: TypedVal<u32>) -> TypedVal<u32> {
    raw.bit_and(TypedVal::lit(warpspec_abi::OUTCOME_MASK))
}

/// Extracts the packed raw count (`raw >> COUNT_SHIFT`).
pub fn build_raw_count(raw: TypedVal<u32>) -> TypedVal<u32> {
    raw.wrapping_shr(TypedVal::lit(warpspec_abi::COUNT_SHIFT))
}

/// Whether a packed `build` return encodes fork overflow (`outcome != DISABLED && count == 0`),
/// evaluating `raw` exactly once.
pub fn is_fork_overflow(
    b: &mut BlockBuilder<'_, '_>,
    raw: TypedVal<u32>,
) -> BuildResult<TypedVal<bool>> {
    let r = b.let_typed("abi_raw", raw)?;
    Ok(build_outcome(r.get())
        .ne(TypedVal::lit(warpspec_abi::DISABLED))
        .and(build_raw_count(r.get()).eq(TypedVal::lit(0u32))))
}

/// Saturating `u32` addition so generated-successor counters never silently wrap to 0,
/// evaluating `a` then `rhs` exactly once.
pub fn saturating_add_u32(
    b: &mut BlockBuilder<'_, '_>,
    a: TypedVal<u32>,
    rhs: TypedVal<u32>,
) -> BuildResult<TypedVal<u32>> {
    let lv = b.let_typed("abi_a", a)?;
    let rv = b.let_typed("abi_b", rhs)?;
    let room = TypedVal::lit(u32::MAX).wrapping_sub(lv.get());
    Ok(rv
        .get()
        .gt(room)
        .select(TypedVal::lit(u32::MAX), lv.get().wrapping_add(rv.get())))
}
