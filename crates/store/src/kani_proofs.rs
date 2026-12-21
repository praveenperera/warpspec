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

#[kani::proof]
fn fingerprint_words() {
    use crate::fp::{Fp128, FpKey};

    let lo = kani::any();
    let hi = kani::any();
    kani::assume(lo != 0 && hi != 0);
    let mut words = [0; 2];
    u64::put(lo, &mut words);
    assert!(words[0] != u64::EMPTY && u64::get(&words) == lo);
    let wide = Fp128 { lo, hi };
    let mut words = [0; 2];
    wide.put(&mut words);
    assert!(words == [lo, hi] && Fp128::get(&words) == wide);
    assert!(Fp128::get(&words) != Fp128::EMPTY);
    kani::cover!(lo == u64::MAX && hi == 1);
}

// recovering both inputs from the physical bucket and entry proves injectivity
#[kani::proof]
fn relative_entry() {
    let g = geometry();
    let home = kani::any();
    let rem = g.rem(kani::any());
    let choice = u64::from(kani::any::<bool>());
    let distance = u64::from(kani::any::<u8>() & 7);
    kani::assume(home < g.nb);
    // equal entries have equal remainders, hence the same alternate displacement
    let shift: u64 = kani::any();
    kani::assume(0 < shift && shift < g.nb);
    let alt = g.step(home, shift);
    assert!(alt < g.nb && alt != home);
    let bucket = g.step(if choice == 0 { home } else { alt }, distance);
    let entry = Geo::entry(rem, choice, distance);
    assert!(bucket < g.nb && bucket * 64 + 63 < g.bytes());
    assert!(entry >> 4 == rem);
    let back = |j, d| if j >= d { j - d } else { j + g.nb - d };
    let base = back(bucket, entry & MAX_D);
    let first = if entry & 8 == 0 {
        base
    } else {
        back(base, shift)
    };
    assert!(first == home);
    kani::cover!(choice == 1 && bucket < alt && distance == MAX_D);
    kani::cover!(entry == 0 && bucket != 0);
}

#[kani::proof]
#[kani::unwind(9)]
fn packed_lookup() {
    let g = Geo::new(match kani::any::<u8>() % 4 {
        0 => MIN_NB,
        1 => 17,
        2 => 1 << 27,
        _ => 1 << 28,
    });
    let fp: u64 = kani::any();
    let other: u64 = kani::any();
    kani::assume(fp != 0 && other != 0 && fp != other && g.home(fp) == g.home(other));
    let entry = Geo::entry(g.rem(fp), 0, 0);
    let want = Geo::entry(g.rem(other), 0, 0);
    let mut words = [0; WORDS];
    assert!(!g.find(&words, count(words[7]), entry));
    let ((i, lo), (_, hi)) = g.put(entry, 0);
    assert!(hi == 0);
    words[i] |= lo;
    words[7] |= 1 << COUNT_SHIFT;
    let n = count(words[7]);
    assert!(n == 1 && g.find(&words, n, entry));
    assert!(!g.find(&words, n, want));
    let query = kani::any();
    assert!(g.find(&words, n, query) == (query == entry));
    assert!(g.key(g.home(fp), entry) == fp);

    let ((a, x), (b, y)) = g.put(want, 1);
    words[a] |= x;
    words[b] |= y;
    words[7] += 1 << COUNT_SHIFT;
    let n = count(words[7]);
    assert!(n == 2 && g.find(&words, n, entry) && g.find(&words, n, want));
    assert!(g.find(&words, n, query) == (query == entry || query == want));
    kani::cover!(entry == 0 && g.nb == 17);
    kani::cover!(g.wide() && fp == u64::MAX);
    kani::cover!(g.wide() && y != 0);
}

#[kani::proof]
fn alternate_placement() {
    let g = Geo::new(1 << 28);
    let home = u64::from(kani::any::<u32>() >> 4);
    let rem = if kani::any() { 0 } else { (1 << 36) - 1 };
    let fp = (home << 36) | rem;
    let distance = u64::from(kani::any::<u8>() & 7);
    let alt = g.alt(home, rem);
    assert!(alt != home && alt < g.nb);
    let bucket = g.step(alt, distance);
    assert!(bucket < g.nb);
    assert!(g.key(bucket, Geo::entry(rem, 1, distance)) == fp);
    kani::cover!(rem == 0 && alt == 0);
    kani::cover!(rem != 0 && bucket < alt);
}
