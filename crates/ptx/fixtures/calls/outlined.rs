fn descend(x: u64, n: u32) -> u64 {
    if n == 0 {
        return x;
    }
    descend(x.wrapping_mul(3), n - 1).wrapping_add(n as u64)
}

fn seed() -> u64 {
    let mut x = 1u64;
    x = x.wrapping_add(x << 3) ^ (x >> 2);
    x = x.wrapping_add(x << 5) ^ (x >> 4);
    x = x.wrapping_add(x << 7) ^ (x >> 6);
    x = x.wrapping_add(x << 9) ^ (x >> 8);
    x
}

fn outlined(x: u64) -> u64 {
    descend(x ^ seed(), 3) ^ seed()
}
