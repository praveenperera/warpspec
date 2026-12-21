//! The C helpers, called as a C or Cranelift model would call them

use std::ffi::c_void;

use warpspec_intern::RtStatus;
use warpspec_intern::ffi::*;

const OK: i32 = RtStatus::Ok as i32;

unsafe extern "C" fn is_odd(ctx: *mut c_void, h: u32, out: *mut u32) -> i32 {
    // SAFETY: the test passes its arena as the context
    let a = unsafe { &*(ctx as *const warpspec_intern::InternArena) };
    match a.rt_int(warpspec_intern::Handle::from_raw(h)) {
        Ok(i) => {
            // SAFETY: the helper passes a valid out pointer
            unsafe { out.write(u32::from(i % 2 != 0)) };
            0
        }
        Err(_) => 99,
    }
}

unsafe extern "C" fn fail(_: *mut c_void, _: u32, _: *mut u32) -> i32 {
    42
}

fn fmt(a: *const warpspec_intern::InternArena, h: u32) -> String {
    let mut len = 0usize;
    // SAFETY: a live arena; a null buffer of capacity 0 asks for the length
    let st = unsafe { warpspec_rt_fmt_tlc(a, h, std::ptr::null_mut(), 0, &mut len) };
    assert!(st == OK || st == RtStatus::BufferTooSmall as i32);
    let mut buf = vec![0u8; len];
    // SAFETY: the buffer holds `len` bytes
    let st = unsafe { warpspec_rt_fmt_tlc(a, h, buf.as_mut_ptr(), buf.len(), &mut len) };
    assert_eq!(st, OK);
    String::from_utf8(buf).unwrap()
}

#[test]
fn c_helpers_build_and_operate_on_values() {
    let a = warpspec_arena_new();
    // SAFETY: every pointer below is live and sized as passed
    unsafe {
        let mut ints = [0u32; 4];
        for (i, h) in ints.iter_mut().enumerate() {
            assert_eq!(warpspec_intern_int(a, i as i64 + 1, h), OK);
        }
        let mut s = 0;
        assert_eq!(warpspec_intern_seq(a, ints.as_ptr(), 4, &mut s), OK);
        assert_eq!(fmt(a, s), "<<1, 2, 3, 4>>");
        let mut len = 0i64;
        assert_eq!(warpspec_rt_len(a, s, &mut len), OK);
        assert_eq!(len, 4);
        let mut sub = 0;
        assert_eq!(warpspec_rt_subseq(a, s, 2, 3, &mut sub), OK);
        assert_eq!(fmt(a, sub), "<<2, 3>>");
        assert_eq!(
            warpspec_rt_subseq(a, s, 2, 9, &mut sub),
            RtStatus::IndexOutOfBounds as i32
        );
        let mut odd = 0;
        assert_eq!(
            warpspec_rt_select_seq(a, s, is_odd, a as *mut c_void, &mut odd),
            OK
        );
        assert_eq!(fmt(a, odd), "<<1, 3>>");
        assert_eq!(
            warpspec_rt_select_seq(a, s, fail, std::ptr::null_mut(), &mut odd),
            RtStatus::Callback as i32
        );

        let mut empty = 0;
        assert_eq!(warpspec_intern_seq(a, std::ptr::null(), 0, &mut empty), OK);
        let mut out = 0;
        assert_eq!(
            warpspec_rt_head(a, empty, &mut out),
            RtStatus::EmptySeq as i32
        );

        // a set built out of order, unioned and chosen from
        let rev = [ints[3], ints[1], ints[3]];
        let mut set = 0;
        assert_eq!(
            warpspec_intern_set(a, rev.as_ptr(), rev.len(), &mut set),
            OK
        );
        assert_eq!(fmt(a, set), "{2, 4}");
        let mut min = 0;
        assert_eq!(warpspec_rt_choose_min(a, set, &mut min), OK);
        assert_eq!(min, ints[1]);
        let mut member = false;
        assert_eq!(warpspec_rt_mem(a, ints[3], set, &mut member), OK);
        assert!(member);
        let mut card = 0i64;
        let mut sub = 0;
        assert_eq!(warpspec_rt_subset(a, set, &mut sub), OK);
        assert_eq!(warpspec_rt_cardinality(a, sub, &mut card), OK);
        assert_eq!(card, 4);

        // a record from names, applied and compared; its fields follow the order the names
        // were first interned in, as TLC's do
        let (mut na, mut nb) = (0, 0);
        assert_eq!(warpspec_str_id(a, b"b".as_ptr(), 1, &mut nb), OK);
        assert_eq!(warpspec_str_id(a, b"a".as_ptr(), 1, &mut na), OK);
        let mut r = 0;
        assert_eq!(
            warpspec_intern_record(a, [nb, na].as_ptr(), [ints[1], ints[0]].as_ptr(), 2, &mut r),
            OK
        );
        assert_eq!(fmt(a, r), "[b |-> 2, a |-> 1]");
        let mut key = 0;
        assert_eq!(warpspec_intern_str(a, b"b".as_ptr(), 1, &mut key), OK);
        let mut v = 0;
        assert_eq!(warpspec_rt_apply(a, r, key, &mut v), OK);
        assert_eq!(v, ints[1]);
        let mut f = 0;
        assert_eq!(
            warpspec_intern_func(a, [key].as_ptr(), [ints[1]].as_ptr(), 1, &mut f),
            OK
        );
        let mut r2 = 0;
        assert_eq!(warpspec_rt_except(a, r, key, ints[2], &mut r2), OK);
        assert_eq!(fmt(a, r2), "[b |-> 3, a |-> 1]");
        let mut eq = true;
        assert_eq!(warpspec_rt_eq(a, f, r, &mut eq), OK);
        assert!(!eq);
        let mut ord = 0i32;
        assert_eq!(warpspec_rt_cmp(a, ints[0], ints[1], &mut ord), OK);
        assert_eq!(ord, -1);
        // an integer and a string are TLC's error whichever is the receiver
        assert_eq!(
            warpspec_rt_cmp(a, ints[0], key, &mut ord),
            RtStatus::TypeMismatch as i32
        );

        // overflow and a symmetry swap
        assert_eq!(
            warpspec_intern_int(a, 1 << 40, &mut out),
            RtStatus::IntOverflow as i32
        );
        let (mut m1, mut m2) = (0, 0);
        assert_eq!(warpspec_intern_model(a, b"p1".as_ptr(), 2, &mut m1), OK);
        assert_eq!(warpspec_intern_model(a, b"p2".as_ptr(), 2, &mut m2), OK);
        let mut pair = 0;
        assert_eq!(warpspec_intern_seq(a, [m1, m2].as_ptr(), 2, &mut pair), OK);
        let mut img = 0;
        assert_eq!(
            warpspec_rt_permute_handle(a, pair, [0, 1].as_ptr(), [1, 0].as_ptr(), 2, &mut img),
            OK
        );
        assert_eq!(fmt(a, img), "<<p2, p1>>");

        // null pointers are refused rather than read
        assert_eq!(
            warpspec_intern_int(std::ptr::null(), 1, &mut out),
            RtStatus::InvalidArgument as i32
        );
        assert_eq!(
            warpspec_intern_seq(a, std::ptr::null(), 3, &mut out),
            RtStatus::InvalidArgument as i32
        );
        assert_eq!(
            warpspec_intern_str(a, [0xffu8].as_ptr(), 1, &mut out),
            RtStatus::InvalidArgument as i32
        );

        // CHOOSE with a predicate, checked arithmetic and dot access
        let mut chosen = 0;
        assert_eq!(
            warpspec_rt_choose(a, set, is_odd, a as *mut c_void, &mut chosen),
            RtStatus::ChooseEmpty as i32
        );
        let odds = [ints[2], ints[0], ints[1]];
        let mut odd_set = 0;
        assert_eq!(warpspec_intern_set(a, odds.as_ptr(), 3, &mut odd_set), OK);
        assert_eq!(
            warpspec_rt_choose(a, odd_set, is_odd, a as *mut c_void, &mut chosen),
            OK
        );
        assert_eq!(chosen, ints[0]);
        let mut sum = 0;
        assert_eq!(warpspec_rt_add(a, ints[1], ints[2], &mut sum), OK);
        assert_eq!(fmt(a, sum), "5");
        assert_eq!(warpspec_rt_sub(a, ints[0], ints[3], &mut sum), OK);
        assert_eq!(fmt(a, sum), "-3");
        assert_eq!(warpspec_rt_mul(a, ints[2], ints[3], &mut sum), OK);
        assert_eq!(fmt(a, sum), "12");
        let (mut max, mut big) = (0, 0);
        assert_eq!(warpspec_intern_int(a, i64::from(i32::MAX), &mut max), OK);
        assert_eq!(
            warpspec_rt_add(a, max, ints[0], &mut big),
            RtStatus::IntOverflow as i32
        );
        assert_eq!(
            warpspec_rt_mul(a, max, max, &mut big),
            RtStatus::IntOverflow as i32
        );
        let mut field = 0;
        assert_eq!(warpspec_rt_field(a, r, na, &mut field), OK);
        assert_eq!(field, ints[0]);
        warpspec_arena_free(a);
    }
}

#[test]
fn borrowed_handle_slices_survive_index_replacement() {
    use warpspec_intern::{ArenaConfig, InternArena, gm};

    let arena = InternArena::with_config(ArenaConfig {
        shard_bits: 0,
        ..ArenaConfig::default()
    });
    let one = arena.intern_int(1).unwrap().raw();
    let two = arena.intern_int(2).unwrap().raw();
    let (seq, true) = gm::seq_of(&arena, &[two, one, two]) else {
        panic!("sequence construction failed")
    };
    let (set, true) = gm::set_of(&arena, &[two, one, two]) else {
        panic!("set construction failed")
    };
    let (elements, true) = gm::elems(&arena, seq) else {
        panic!("sequence lookup failed")
    };
    let (members, true) = gm::members(&arena, set) else {
        panic!("set lookup failed")
    };
    // one shard forces multiple index replacements while both slices stay live
    std::thread::scope(|scope| {
        scope.spawn(|| {
            for i in 3..=128 {
                arena.intern_int(i).unwrap();
            }
        });
        assert_eq!(members, &[one, two]);
    });
    assert_eq!(elements, &[two, one, two]);
    assert_eq!(gm::seq_of(&arena, elements), (seq, true));
    assert_eq!(gm::set_of(&arena, members), (set, true));
}
