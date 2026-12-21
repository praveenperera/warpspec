use warpspec_store::spill::{as_bytes, as_bytes_mut};

#[test]
fn byte_views_preserve_word_boundaries() {
    let mut words = [0, 0x0123_4567_89ab_cdef_u64, u64::MAX];
    assert_eq!(as_bytes(&words[1..2]), &words[1].to_ne_bytes());
    as_bytes_mut(&mut words[1..2]).copy_from_slice(&42_u64.to_ne_bytes());
    assert_eq!(words, [0, 42, u64::MAX]);
    assert!(as_bytes(&words[..0]).is_empty());
    assert!(as_bytes_mut(&mut words[3..]).is_empty());
}
