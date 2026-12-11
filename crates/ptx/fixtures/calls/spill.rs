fn spill(x: u64) -> u64 {
    let mut a = [[x as u8; 65537]; 2];
    a[0] = [(x >> 8) as u8; 65537];
    (a[1][0] as u64) | ((a[0][65536] as u64) << 8)
}
