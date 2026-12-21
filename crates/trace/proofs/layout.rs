use super::{Layout, Pos, Ty, Val, words_bits};
use std::mem::ManuallyDrop;

fn width() -> u32 {
    u32::from(kani::any::<u8>() % 64) + 1
}

fn position() -> Pos {
    let width = width();
    let off = u32::from(kani::any::<u8>() % 64);
    kani::assume(off + width <= 64);
    Pos {
        word: usize::from(kani::any::<bool>()),
        off,
        width,
    }
}

// the trace crate reads states, so model a masked write with the layout's own occupancy mask
fn write(state: &mut [u64; 2], pos: Pos, value: u64) {
    let word = &mut state[pos.word];
    *word = (*word & !pos.mask()) | ((value << pos.off) & pos.mask());
}

#[kani::proof]
fn disjoint_leaves() {
    let a = position();
    let b = position();
    kani::assume(a.word != b.word || a.off + a.width <= b.off || b.off + b.width <= a.off);
    let mut state: [u64; 2] = kani::any();
    let x: u64 = kani::any();
    let y: u64 = kani::any();
    let before = Layout::leaf(&state, &b);
    write(&mut state, a, x);
    assert!(Layout::leaf(&state, &b) == before);
    write(&mut state, b, y);
    assert!(Layout::leaf(&state, &a) == u128::from(x) & ((1_u128 << a.width) - 1));
    assert!(Layout::leaf(&state, &b) == u128::from(y) & ((1_u128 << b.width) - 1));
    kani::cover!(a.word == b.word && a.width == 1 && b.width == 63);
    kani::cover!(a.width == 64 && b.width == 64);
}

fn scalar(ty: Ty, raw: u128) -> ManuallyDrop<Val> {
    // the scalar case owns no allocations, so skip recursive collection destructors
    let layout = ManuallyDrop::new(Layout {
        words: 2,
        vars: Vec::new(),
        slots: Vec::new(),
        univs: Vec::new(),
        masks: Default::default(),
    });
    let ty = ManuallyDrop::new(ty);
    ManuallyDrop::new(layout.ty(&ty, raw, None).unwrap())
}

#[kani::proof]
#[kani::unwind(3)]
fn signed_offset() {
    let p = position();
    let lo: i64 = kani::any();
    let value: i64 = kani::any();
    let encoded = i128::from(value) - i128::from(lo);
    kani::assume((0..(1_i128 << p.width)).contains(&encoded));
    let mut state: [u64; 2] = kani::any();
    write(&mut state, p, encoded as u64);
    let decoded = scalar(Ty::Int { lo }, Layout::leaf(&state, &p));
    assert!(matches!(*decoded, Val::Int(n) if n == value));
    kani::cover!(p.width == 1 && value < 0);
    kani::cover!(value == i64::MAX && lo == i64::MIN);
}

#[kani::proof]
#[kani::unwind(3)]
fn adjacent_fields() {
    let low = u32::from(kani::any::<u8>() % 4) + 1;
    let high = u32::from(kani::any::<u8>() % 5);
    let off = 64 - low;
    let left = Pos {
        word: 0,
        off: off - 1,
        width: 1,
    };
    let right = Pos {
        word: 1,
        off: high,
        width: 8,
    };
    let flag: bool = kani::any();
    let byte: u8 = kani::any();
    let lo: i64 = kani::any();
    let value: i64 = kani::any();
    let delta = i128::from(value) - i128::from(lo);
    kani::assume((0..1_i128 << (low + high)).contains(&delta));

    let mut state: [u64; 2] = kani::any();
    let before = state;
    write(
        &mut state,
        Pos {
            word: 0,
            off,
            width: low,
        },
        delta as u64,
    );
    write(
        &mut state,
        Pos {
            word: 1,
            off: 0,
            width: high,
        },
        (delta as u64) >> low,
    );
    assert!(Layout::leaf(&state, &left) == Layout::leaf(&before, &left));
    assert!(Layout::leaf(&state, &right) == Layout::leaf(&before, &right));
    assert!(words_bits(&state, off, low + high) == delta as u128);

    write(&mut state, left, u64::from(flag));
    assert!(Layout::leaf(&state, &right) == Layout::leaf(&before, &right));
    assert!(words_bits(&state, off, low + high) == delta as u128);
    assert!(Layout::leaf(&state, &left) == u128::from(flag));
    write(&mut state, right, u64::from(byte));
    let a = scalar(Ty::Bool, Layout::leaf(&state, &left));
    let b = scalar(Ty::Int { lo }, words_bits(&state, off, low + high));
    let c = scalar(Ty::Int { lo: 0 }, Layout::leaf(&state, &right));
    assert!(matches!(*a, Val::Bool(x) if x == flag));
    assert!(matches!(*b, Val::Int(x) if x == value));
    assert!(matches!(*c, Val::Int(x) if x == i64::from(byte)));
    kani::cover!(high == 0 && flag && value < 0);
    kani::cover!(low == 4 && high == 4 && delta == 255 && byte == 255 && flag);
}

#[kani::proof]
fn crossing_words() {
    let width = width();
    let off = u32::from(kani::any::<u8>() % 64);
    let mut state: [u64; 3] = kani::any();
    let word = usize::from(kani::any::<bool>());
    let input: u64 = kani::any();
    let mask = (1_u128 << width) - 1;
    let payload = u128::from(input) & mask;
    let previous = u128::from(state[word]) | (u128::from(state[word + 1]) << 64);
    let packed = (previous & !(mask << off)) | (payload << off);
    state[word] = packed as u64;
    state[word + 1] = (packed >> 64) as u64;
    let start = 64 * word as u32 + off;
    assert!(words_bits(&state, start, width) == payload);
    assert!(words_bits(&state, start - off, off) == previous & ((1_u128 << off) - 1));
    let end = start + width;
    if off + width > 64 {
        assert!(words_bits(&state, end, 128 - off - width) == previous >> (off + width));
    }
    kani::cover!(word == 1 && off == 63 && width == 64 && input == u64::MAX);
    kani::cover!(word == 0 && off == 63 && width == 2);
}
