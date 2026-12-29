alias WsWord = vec2<u32>;
alias State = array<WsWord, WS_W>;

const WS_LANES: u32 = 64u;
const WS_GRID_MAX: u32 = 65535u;

fn ws_sat_add(a: u32, b: u32) -> u32 {
    return a + min(b, WS_SATURATED - a);
}

fn ws_grid(n: u32) -> vec3<u32> {
    let groups = n / WS_LANES + u32(n % WS_LANES != 0u);
    let y = groups / WS_GRID_MAX + u32(groups % WS_GRID_MAX != 0u);
    return vec3<u32>(min(groups, WS_GRID_MAX), max(1u, y), 1u);
}

fn ws_index(group: vec3<u32>, grid: vec3<u32>, lane: u32) -> u32 {
    let g = group.y * grid.x + group.x;
    if (g > WS_SATURATED / WS_LANES) {
        return WS_SATURATED;
    }
    return g * WS_LANES + lane;
}

fn ws_idiv32_euclid(a: i32, b: i32) -> i32 {
    let q = a / b;
    let r = a % b;
    return q + select(0i, select(1i, -1i, b > 0i), r < 0i);
}

fn ws_irem32_euclid(a: i32, b: i32) -> i32 {
    let r = a % b;
    return select(r, select(r - b, r + b, b > 0i), r < 0i);
}

struct WsDivRem {
    q: WsWord,
    r: WsWord,
}

// ---
fn ws_add(a: WsWord, b: WsWord) -> WsWord {
    let lo = a.x + b.x;
    return WsWord(lo, a.y + b.y + u32(lo < a.x));
}

// ---
fn ws_sub(a: WsWord, b: WsWord) -> WsWord {
    return WsWord(a.x - b.x, a.y - b.y - u32(a.x < b.x));
}

// ---
fn ws_mul(a: WsWord, b: WsWord) -> WsWord {
    let a0 = a.x & 65535u;
    let a1 = a.x >> 16u;
    let b0 = b.x & 65535u;
    let b1 = b.x >> 16u;
    let p = a0 * b0;
    let m = a1 * b0 + (p >> 16u);
    let n = a0 * b1 + (m & 65535u);
    let hi = a1 * b1 + (m >> 16u) + (n >> 16u) + a.x * b.y + a.y * b.x;
    return WsWord(a.x * b.x, hi);
}

// ---
fn ws_shl(a: WsWord, amount: u32) -> WsWord {
    let n = amount & 63u;
    if (n == 0u) { return a; }
    if (n >= 32u) { return WsWord(0u, a.x << (n - 32u)); }
    return WsWord(a.x << n, (a.y << n) | (a.x >> (32u - n)));
}

// ---
fn ws_shr(a: WsWord, amount: u32) -> WsWord {
    let n = amount & 63u;
    if (n == 0u) { return a; }
    if (n >= 32u) { return WsWord(a.y >> (n - 32u), 0u); }
    return WsWord((a.x >> n) | (a.y << (32u - n)), a.y >> n);
}

// ---
fn ws_sar(a: WsWord, amount: u32) -> WsWord {
    let n = amount & 63u;
    let hi = bitcast<i32>(a.y);
    if (n == 0u) { return a; }
    if (n >= 32u) { return WsWord(bitcast<u32>(hi >> (n - 32u)), bitcast<u32>(hi >> 31u)); }
    return WsWord((a.x >> n) | (a.y << (32u - n)), bitcast<u32>(hi >> n));
}

// ---
fn ws_ucmp(a: WsWord, b: WsWord) -> i32 {
    if (a.y != b.y) { return select(1i, -1i, a.y < b.y); }
    return i32(a.x > b.x) - i32(a.x < b.x);
}

// ---
fn ws_icmp(a: WsWord, b: WsWord) -> i32 {
    return ws_ucmp(a ^ WsWord(0u, 0x80000000u), b ^ WsWord(0u, 0x80000000u));
}


// ---
fn ws_udivrem(a: WsWord, b: WsWord) -> WsDivRem {
    var q = WsWord(0u);
    var r = WsWord(0u);
    for (var i = 64u; i > 0u; i -= 1u) {
        r = ws_shl(r, 1u);
        r.x |= ws_shr(a, i - 1u).x & 1u;
        q = ws_shl(q, 1u);
        if (ws_ucmp(r, b) >= 0i) {
            r = ws_sub(r, b);
            q.x |= 1u;
        }
    }
    return WsDivRem(q, r);
}

// ---
fn ws_idivrem(a: WsWord, b: WsWord) -> WsDivRem {
    let an = bitcast<i32>(a.y) < 0i;
    let bn = bitcast<i32>(b.y) < 0i;
    let ap = select(a, ws_sub(WsWord(0u), a), an);
    let bp = select(b, ws_sub(WsWord(0u), b), bn);
    let qr = ws_udivrem(ap, bp);
    return WsDivRem(select(qr.q, ws_sub(WsWord(0u), qr.q), an != bn),
                    select(qr.r, ws_sub(WsWord(0u), qr.r), an));
}

// ---
fn ws_idivrem_euclid(a: WsWord, b: WsWord) -> WsDivRem {
    let qr = ws_idivrem(a, b);
    if (bitcast<i32>(qr.r.y) >= 0i) { return qr; }
    let one = WsWord(1u, 0u);
    if (bitcast<i32>(b.y) < 0i) {
        return WsDivRem(ws_add(qr.q, one), ws_sub(qr.r, b));
    }
    return WsDivRem(ws_sub(qr.q, one), ws_add(qr.r, b));
}

// ---
fn ws_ctz(a: WsWord) -> u32 {
    return select(32u + countTrailingZeros(a.y), countTrailingZeros(a.x), a.x != 0u);
}

// ---
fn ws_clz(a: WsWord) -> u32 {
    return select(32u + countLeadingZeros(a.x), countLeadingZeros(a.y), a.y != 0u);
}

// ---
fn ws_popcount(a: WsWord) -> u32 {
    return countOneBits(a.x) + countOneBits(a.y);
}

// ---
fn ws_reverse(a: WsWord) -> WsWord {
    return WsWord(reverseBits(a.y), reverseBits(a.x));
}

// ---
fn ws_from_u32(a: u32) -> WsWord {
    return WsWord(a, 0u);
}

// ---
fn ws_from_i32(a: i32) -> WsWord {
    return WsWord(bitcast<u32>(a), bitcast<u32>(a >> 31u));
}

// ---
fn ws_to_u32(a: WsWord) -> u32 {
    return a.x;
}

// ---
fn ws_to_i32(a: WsWord) -> i32 {
    return bitcast<i32>(a.x);
}
