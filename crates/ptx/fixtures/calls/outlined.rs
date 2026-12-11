fn descend(x: u64, n: u32) -> u64 {
    if n == 0 {
        return x;
    }
    descend(x.wrapping_mul(3), n - 1).wrapping_add(n as u64)
}

fn outlined(x: u64) -> u64 {
    descend(x, 3)
}
