fn spill(x: u64) -> u64 {
    let mut a = [x as u8; 65537];
    a[65536] = (x >> 8) as u8;
    (a[0] as u64) | ((a[65536] as u64) << 8)
}
