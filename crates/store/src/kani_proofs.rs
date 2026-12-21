use crate::cset::{COUNT_SHIFT, Geo, MAX_D, MIN_NB, WORDS, count};

fn geometry() -> Geo {
    let nb = kani::any();
    kani::assume((MIN_NB..=1 << 32).contains(&nb));
    Geo::new(nb)
}

#[kani::proof]
fn home_bound() {
    let g = geometry();
    let fp = kani::any();
    let h = g.home(fp);
    assert!(h < g.nb);
    assert!(h == ((fp >> 32) * g.nb) >> 32);
    kani::cover!(h == g.nb - 1);
}

#[kani::proof]
fn split() {
    let k: u32 = kani::any();
    kani::assume((4..=32).contains(&k));
    let g = Geo::new(1 << k);
    let fp = kani::any();
    let h = g.home(fp);
    assert!((h << (64 - k)) | g.rem(fp) == fp);
    kani::cover!(k == 32 && fp == u64::MAX);
    kani::cover!(k == 4);
}

#[kani::proof]
fn probe() {
    let g = geometry();
    let h: u64 = kani::any();
    let d: u64 = kani::any();
    kani::assume(h < g.nb && d < g.nb);
    let j = g.step(h, d);
    assert!(j < g.nb && j + (if j < h { g.nb } else { 0 }) == h + d);
    assert!(j * WORDS as u64 + 7 < g.bytes() / 8);
    kani::cover!(j == 0 && h != 0);
}

#[kani::proof]
#[kani::unwind(9)]
fn slot() {
    let g = geometry();
    let fp = kani::any();
    let c: u64 = kani::any();
    let d: u64 = kani::any();
    let i: u32 = kani::any();
    kani::assume(c < 2 && d <= MAX_D && i < g.per);
    let r = g.rem(fp);
    assert!(r == fp << (64 - g.rbits) >> (64 - g.rbits));
    let e = Geo::entry(r, c, d);
    assert!(e >> 4 == r && (e >> 3) & 1 == c && e & MAX_D == d);
    let ((a, x), (b, y)) = g.put(e, i);
    let mut w = [0; WORDS];
    w[7] = u64::from(i + 1) << COUNT_SHIFT;
    w[a] |= x;
    if y != 0 {
        w[b] |= y;
    }
    let bit: u32 = kani::any();
    kani::assume(bit < 7 * 64 + COUNT_SHIFT);
    let start = i * g.wbits;
    let expected = if (start..start + g.wbits).contains(&bit) {
        (e >> (bit - start)) & 1
    } else {
        0
    };
    assert!((w[(bit / 64) as usize] >> (bit % 64)) & 1 == expected);
    assert!(count(w[7]) == i + 1);
    assert!(g.find(&w, i + 1, e));
    kani::cover!(y != 0 && b == 7);
    kani::cover!(g.wbits == 64 && i == g.per - 1);
}

// CompactGeo.separated bounds the distance within a bucket for every nb
#[kani::proof]
fn same_bucket() {
    let g = geometry();
    let x = kani::any();
    let y = kani::any();
    assert!(
        g.rbits
            == if g.nb >= 1 << 28 {
                36
            } else {
                64 - g.nb.ilog2()
            }
    );
    let period = 1u64 << g.rbits;
    assert!(u128::from(period) * u128::from(g.nb) >= 1u128 << 64);
    kani::assume(g.home(x) == g.home(y));
    kani::assume(x.abs_diff(y) < period);
    assert!((g.rem(x) == g.rem(y)) == (x == y));
    kani::cover!(g.nb == 17 && x != y);
}

#[kani::proof]
fn placement() {
    let g = Geo::new(if kani::any() { MIN_NB } else { 1 << 32 });
    let fp = kani::any();
    let r = g.rem(fp);
    let h = g.home(fp);
    let d: u64 = kani::any();
    kani::assume(d <= MAX_D);
    let j = g.step(h, d);
    assert!(j < g.nb);
    assert!(g.key(j, Geo::entry(r, 0, d)) == fp);
    kani::cover!(j < h && d == MAX_D);
}
