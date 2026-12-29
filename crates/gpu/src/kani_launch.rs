use crate::launch::{BLOCK, buffer_words, grid};

#[kani::proof]
fn launch_grid() {
    let n: u64 = kani::any();
    let blocks = grid(n);
    let threads = u128::from(blocks) * u128::from(BLOCK);
    assert!(blocks > 0);
    assert!(threads >= u128::from(n) || blocks == u32::MAX);
    assert!(blocks == 1 || threads - u128::from(BLOCK) < u128::from(n));
    kani::cover!(n == 0 && blocks == 1);
    kani::cover!(n == 257 && blocks == 2);
    kani::cover!(n == u64::MAX && blocks == u32::MAX);
}

#[kani::proof]
fn buffer_extent() {
    let n: u64 = kani::any();
    let width = usize::from(kani::any::<u16>());
    kani::assume(width as u64 <= warpspec_lir::gpu::MAX_STATE_WORDS);
    let words = u128::from(n) * width as u128;
    let size = buffer_words(n, width);
    assert!(size.map(|len| len as u128) == (words * 8 <= usize::MAX as u128).then_some(words));
    kani::cover!(words > usize::MAX as u128);
    kani::cover!(words <= usize::MAX as u128 && size.is_none());
    kani::cover!(size == Some(usize::MAX / 8));
}
