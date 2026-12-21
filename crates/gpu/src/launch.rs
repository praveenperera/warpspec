//! Launch grid dimensions and checked word-buffer sizing shared by GPU backends

/// Default threads per block for CUDA search launches
pub const BLOCK: u32 = 256;

/// Returns the block count covering `n` threads in `BLOCK`-thread blocks, clamped to `1..=u32::MAX`
pub fn grid(n: u64) -> u32 {
    n.div_ceil(u64::from(BLOCK)).clamp(1, u64::from(u32::MAX)) as u32
}

/// Computes `n * words` 64-bit words if the word count and byte length (`* 8`) both fit in `usize`
pub fn buffer_words(n: u64, words: usize) -> Option<usize> {
    usize::try_from(n)
        .ok()
        .and_then(|n| n.checked_mul(words))
        .filter(|len| len.checked_mul(8).is_some())
}
