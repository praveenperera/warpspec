// Storage bindings are shared across entry points. State buffers hold low, high
// word pairs. Symmetry candidates append fingerprint lo/hi, parent and ordinal.
@group(0) @binding(0) var<storage, read_write> ws_input: array<u32>;
@group(0) @binding(1) var<storage, read_write> ws_output: array<u32>;
@group(0) @binding(2) var<storage, read_write> ws_table: array<atomic<u32>>;
@group(0) @binding(3) var<storage, read_write> ws_stats: array<atomic<u32>>;
@group(0) @binding(4) var<storage, read_write> ws_ctl: array<atomic<u32>>;
@group(0) @binding(5) var<storage, read_write> ws_aux: array<u32>;
@group(0) @binding(6) var<storage, read_write> ws_io: array<u32>;

struct WsArgs {
    n: u32,
    base: u32,
    cap: u32,
    k: u32,
    dense: u32,
    deadlock: u32,
    grow_lo: u32,
    grow_hi: u32,
    front_at: u32,
    old_k: u32,
}
@group(0) @binding(7) var<uniform> ws_args: WsArgs;

const WS_STATE_WORDS: u32 = 2u * WS_W;
const WS_CAND_WORDS: u32 = WS_STATE_WORDS + 4u;
const WS_MAX_PROBE: u32 = 1u << 16u;

const WS_ST_GEN_ALL: u32 = 0u;
const WS_ST_GEN_IN: u32 = 2u;
const WS_ST_ADDED: u32 = 4u;
const WS_ST_ERR: u32 = 6u;
const WS_ST_INV: u32 = 7u;

const WS_CTL_N: u32 = 0u;
const WS_CTL_STOPPED: u32 = 1u;
const WS_CTL_DEPTH: u32 = 2u;
const WS_CTL_WIDEST: u32 = 3u;
const WS_CTL_SNAP: u32 = 4u;
const WS_CTL_NEXT: u32 = 8u;

var<private> ws_gen_all: WsWord;
var<private> ws_gen_in: WsWord;
var<private> ws_added: WsWord;
var<private> ws_err: u32;
var<private> ws_inv: u32;
var<private> ws_sym: bool;
var<private> ws_parent: u32;
var<private> ws_ord: u32;

fn ws_load(at: u32) -> State {
    var s: State;
    for (var i = 0u; i < WS_W; i += 1u) {
        s[i] = WsWord(ws_input[at + 2u * i], ws_input[at + 2u * i + 1u]);
    }
    return s;
}

fn ws_store(at: u32, s: State) {
    for (var i = 0u; i < WS_W; i += 1u) {
        ws_output[at + 2u * i] = s[i].x;
        ws_output[at + 2u * i + 1u] = s[i].y;
    }
}

struct WsProbe {
    slot: u32,
    mask: u32,
    enc: u32,
    step: u32,
    high_bit: u32,
    low_word: u32,
}

fn ws_valid_k(k: u32, words: u32) -> bool {
    return k >= 18u && k <= 30u && (2u << k) <= words;
}

fn ws_probe(k: u32, fp: WsWord) -> WsProbe {
    let shift = 32u - k;
    let step = 1u << shift;
    return WsProbe(fp.y >> shift, (1u << k) - 1u,
        ((WS_MAX_PROBE - 1u) << shift) + (fp.y & (step - 1u)) + 1u,
        step, (fp.x & 1u) << 31u, (fp.x >> 1u) | 0x80000000u);
}

// Claims a nonzero word in the visited table. Zero means this invocation claimed it.
fn ws_claim(at: u32, value: u32) -> u32 {
    var old = atomicLoad(&ws_table[at]);
    while (old == 0u) {
        let cas = atomicCompareExchangeWeak(&ws_table[at], 0u, value);
        if (cas.exchanged) { return 0u; }
        old = cas.old_value;
    }
    return old;
}

// 0 = seen, 1 = inserted, 2 = full. at receives the slot on success.
fn ws_insert_at(k: u32, fp: WsWord, at: ptr<function, u32>) -> u32 {
    if (!ws_valid_k(k, arrayLength(&ws_table))) { return 2u; }
    var p = ws_probe(k, fp);
    for (var d = 0u; d < WS_MAX_PROBE; d += 1u) {
        if ((d & 255u) == 255u && (atomicLoad(&ws_stats[WS_ST_ERR]) & WS_ERR_TABLE_FULL) != 0u) {
            return 2u;
        }
        let high = p.enc | p.high_bit;
        let index = 2u * p.slot;
        let old = ws_claim(index, high);
        if (old == 0u || old == high) {
            let low = ws_claim(index + 1u, p.low_word);
            if (low == 0u || low == p.low_word) {
                *at = p.slot;
                return u32(low == 0u);
            }
        }
        p.slot = (p.slot + 1u) & p.mask;
        if (d + 1u < WS_MAX_PROBE) { p.enc -= p.step; }
    }
    return 2u;
}

// The table stays unchanged during symmetry expansion.
fn ws_contains(k: u32, fp: WsWord) -> bool {
    if (!ws_valid_k(k, arrayLength(&ws_table))) { return false; }
    var p = ws_probe(k, fp);
    for (var d = 0u; d < WS_MAX_PROBE; d += 1u) {
        let index = 2u * p.slot;
        let old = atomicLoad(&ws_table[index]);
        if (old == 0u) { return false; }
        if (old == (p.enc | p.high_bit) && atomicLoad(&ws_table[index + 1u]) == p.low_word) {
            return true;
        }
        p.slot = (p.slot + 1u) & p.mask;
        if (d + 1u < WS_MAX_PROBE) { p.enc -= p.step; }
    }
    return false;
}

fn ws_dense_insert(k: u32, key: WsWord) -> u32 {
    let word = ws_shr(key, 5u);
    if (k > 30u || word.y != 0u || word.x >= min(2u << k, arrayLength(&ws_table))) {
        return 2u;
    }
    let bit = 1u << (key.x & 31u);
    return u32((atomicOr(&ws_table[word.x], bit) & bit) == 0u);
}

fn ws_add64(index: u32, value: WsWord) {
    if (all(value == WsWord(0u))) { return; }
    let old = atomicAdd(&ws_stats[index], value.x);
    let carry = u32(old + value.x < old);
    let hi = value.y + carry;
    if (hi == 0u && carry == 0u) { return; }
    var high = atomicLoad(&ws_stats[index + 1u]);
    loop {
        let cas = atomicCompareExchangeWeak(&ws_stats[index + 1u], high, ws_sat_add(high, hi));
        if (cas.exchanged) { break; }
        high = cas.old_value;
    }
    if (hi < value.y || hi > WS_SATURATED - high) {
        atomicOr(&ws_stats[WS_ST_ERR], WS_ERR_FRONTIER_FULL);
    }
}

fn ws_count_add(a: WsWord, b: WsWord) -> WsWord {
    let total = ws_add(a, b);
    if (ws_ucmp(total, a) < 0i) {
        atomicOr(&ws_stats[WS_ST_ERR], WS_ERR_FRONTIER_FULL);
        return WsWord(WS_SATURATED);
    }
    return total;
}

fn ws_allocation(cap: u32) -> u32 {
    var n = atomicLoad(&ws_ctl[WS_CTL_NEXT]);
    while (n < cap) {
        let cas = atomicCompareExchangeWeak(&ws_ctl[WS_CTL_NEXT], n, n + 1u);
        if (cas.exchanged) { return n; }
        n = cas.old_value;
    }
    ws_err |= WS_ERR_FRONTIER_FULL;
    return WS_SATURATED;
}

fn ws_check(c: u32) {
    if (c != 0u) {
        ws_err |= WS_ERR_INVARIANT;
        ws_inv = max(ws_inv, WS_SATURATED - c);
    }
}

fn ws_sink_generated() {
    ws_gen_all = ws_count_add(ws_gen_all, WsWord(1u, 0u));
}

fn ws_sink_overflow() {
    ws_err |= WS_ERR_ENCODING;
}

fn ws_sink_pruned(code: u32) {
    if (WS_TRUNCATION != 0u && code == WS_TRUNCATION) {
        ws_sink_overflow();
    } else if ((code & WS_PRUNED_CHECK) == 0u) {
        ws_check(code);
    }
}

fn ws_insert_state(fp: WsWord, dense: bool) -> bool {
    var r: u32;
    if (dense) {
        r = ws_dense_insert(ws_args.k, fp);
    } else {
        var at: u32;
        r = ws_insert_at(ws_args.k, fp, &at);
    }
    if (r == 2u) {
        ws_err |= WS_ERR_TABLE_FULL;
        atomicOr(&ws_stats[WS_ST_ERR], WS_ERR_TABLE_FULL);
    }
    return r == 1u;
}

fn ws_sink_emit(state: State) {
    var s = state;
    ws_gen_in = ws_count_add(ws_gen_in, WsWord(1u, 0u));
    if (ws_sym) {
        let fp = fingerprint(&s);
        if (ws_contains(ws_args.k, fp)) { return; }
        let ordinal = ws_ord;
        ws_ord = ws_sat_add(ws_ord, 1u);
        let at = ws_allocation(min(ws_args.cap, arrayLength(&ws_output) / WS_CAND_WORDS));
        if (at != WS_SATURATED) {
            let start = at * WS_CAND_WORDS;
            ws_store(start, s);
            ws_output[start + WS_STATE_WORDS] = fp.x;
            ws_output[start + WS_STATE_WORDS + 1u] = fp.y;
            ws_output[start + WS_STATE_WORDS + 2u] = ws_parent;
            ws_output[start + WS_STATE_WORDS + 3u] = ordinal;
        }
        return;
    }
    if ((ws_err & WS_ERR_TABLE_FULL) != 0u) { return; }
    let dense = ws_args.dense != 0u && WS_W == 1u;
    var fp = s[0];
    if (!dense) { fp = fingerprint(&s); }
    if (ws_insert_state(fp, dense)) {
        ws_added = ws_count_add(ws_added, WsWord(1u, 0u));
        ws_check(invariants_hold(&s));
        let at = ws_allocation(min(ws_args.cap, arrayLength(&ws_output) / WS_STATE_WORDS));
        if (at != WS_SATURATED) {
            ws_store(at * WS_STATE_WORDS, s);
        }
    }
}

struct WsTotals {
    all_count: WsWord,
    in_count: WsWord,
    added: WsWord,
    err: u32,
    inv: u32,
}
var<workgroup> ws_totals: array<WsTotals, WS_LANES>;

fn ws_flush_errors(err: u32, inv: u32) {
    if (err != 0u) { atomicOr(&ws_stats[WS_ST_ERR], err); }
    if (inv != 0u) { atomicMax(&ws_stats[WS_ST_INV], inv); }
}

fn ws_flush_tree(lane: u32) {
    ws_totals[lane] = WsTotals(ws_gen_all, ws_gen_in, ws_added, ws_err, ws_inv);
    workgroupBarrier();
    for (var stride = WS_LANES / 2u; stride > 0u; stride /= 2u) {
        if (lane < stride) {
            let a = ws_totals[lane];
            let b = ws_totals[lane + stride];
            ws_totals[lane] = WsTotals(ws_count_add(a.all_count, b.all_count),
                ws_count_add(a.in_count, b.in_count), ws_count_add(a.added, b.added),
                a.err | b.err, max(a.inv, b.inv));
        }
        workgroupBarrier();
    }
    if (lane == 0u) {
        let t = ws_totals[0];
        ws_add64(WS_ST_GEN_ALL, t.all_count);
        ws_add64(WS_ST_GEN_IN, t.in_count);
        ws_add64(WS_ST_ADDED, t.added);
        ws_flush_errors(t.err, t.inv);
    }
}

fn ws_expand_one(at: u32) {
    if (at >= arrayLength(&ws_input) / WS_STATE_WORDS) {
        ws_err |= WS_ERR_FRONTIER_FULL;
        return;
    }
    var s = ws_load(at * WS_STATE_WORDS);
    let generated = successors(&s);
    if (generated == 0u && WS_CHECK_DEADLOCK && ws_args.deadlock != 0u) {
        ws_err |= WS_ERR_DEADLOCK;
    }
}

@compute @workgroup_size(WS_LANES)
fn ws_expand(@builtin(workgroup_id) group: vec3<u32>,
             @builtin(num_workgroups) grid: vec3<u32>, @builtin(local_invocation_index) lane: u32) {
    let tid = ws_index(group, grid, lane);
    ws_err = atomicLoad(&ws_stats[WS_ST_ERR]) & WS_ERR_TABLE_FULL;
    if (tid < atomicLoad(&ws_ctl[WS_CTL_N])) { ws_expand_one(tid); }
    ws_flush(lane);
}

@compute @workgroup_size(WS_LANES)
fn ws_seed(@builtin(workgroup_id) group: vec3<u32>,
           @builtin(num_workgroups) grid: vec3<u32>, @builtin(local_invocation_index) lane: u32) {
    let tid = ws_index(group, grid, lane);
    if (tid < ws_args.n) {
        if (tid < arrayLength(&ws_input) / WS_STATE_WORDS) {
            ws_sink_emit(ws_load(tid * WS_STATE_WORDS));
        } else {
            ws_err |= WS_ERR_FRONTIER_FULL;
        }
    }
    ws_flush(lane);
}

@compute @workgroup_size(1)
fn ws_seed_ordered(@builtin(global_invocation_id) id: vec3<u32>) {
    if (any(id != vec3<u32>(0u))) { return; }
    let n = min(ws_args.n, arrayLength(&ws_input) / WS_STATE_WORDS);
    if (n != ws_args.n) { ws_err |= WS_ERR_FRONTIER_FULL; }
    for (var i = 0u; i < n; i += 1u) { ws_sink_emit(ws_load(i * WS_STATE_WORDS)); }
    ws_add64(WS_ST_GEN_IN, ws_gen_in);
    ws_add64(WS_ST_ADDED, ws_added);
    ws_flush_errors(ws_err, ws_inv);
}

@compute @workgroup_size(1)
fn ws_step(@builtin(global_invocation_id) id: vec3<u32>) {
    if (any(id != vec3<u32>(0u))) { return; }
    let n = atomicLoad(&ws_ctl[WS_CTL_NEXT]);
    let stopped = atomicLoad(&ws_ctl[WS_CTL_STOPPED]);
    var dispatch = ws_grid(0u);
    if (stopped != 0u || atomicLoad(&ws_stats[WS_ST_ERR]) != 0u || n == 0u) {
        if (stopped == 0u) { atomicStore(&ws_ctl[WS_CTL_STOPPED], 1u); }
    } else {
        atomicStore(&ws_ctl[WS_CTL_N], n);
        let depth = atomicLoad(&ws_ctl[WS_CTL_DEPTH]);
        if (depth >= WS_SATURATED - 1u) {
            atomicStore(&ws_ctl[WS_CTL_DEPTH], WS_SATURATED);
            atomicStore(&ws_ctl[WS_CTL_STOPPED], 1u);
        } else {
            atomicStore(&ws_ctl[WS_CTL_DEPTH], depth + 1u);
            atomicMax(&ws_ctl[WS_CTL_WIDEST], n);
            for (var i = 0u; i < 4u; i += 1u) {
                atomicStore(&ws_ctl[WS_CTL_SNAP + i], atomicLoad(&ws_stats[i]));
            }
            atomicStore(&ws_ctl[WS_CTL_NEXT], 0u);
            let added = WsWord(atomicLoad(&ws_stats[WS_ST_ADDED]), atomicLoad(&ws_stats[WS_ST_ADDED + 1u]));
            if (ws_ucmp(added, WsWord(ws_args.grow_lo, ws_args.grow_hi)) >= 0i || n >= ws_args.front_at) {
                atomicStore(&ws_ctl[WS_CTL_STOPPED], 2u);
            } else {
                dispatch = ws_grid(n);
            }
        }
    }
    ws_io[0] = dispatch.x;
    ws_io[1] = dispatch.y;
    ws_io[2] = dispatch.z;
}

@compute @workgroup_size(WS_LANES)
fn ws_expand_sym(@builtin(workgroup_id) group: vec3<u32>,
                 @builtin(num_workgroups) grid: vec3<u32>, @builtin(local_invocation_index) lane: u32) {
    let tid = ws_index(group, grid, lane);
    ws_sym = true;
    ws_parent = tid;
    if (tid < ws_args.n) {
        if (tid > WS_SATURATED - ws_args.base) {
            ws_err |= WS_ERR_FRONTIER_FULL;
        } else {
            ws_expand_one(ws_args.base + tid);
        }
    }
    ws_flush(lane);
}

// The host supplies deduplicated candidate indices in parent and ordinal order.
@compute @workgroup_size(WS_LANES)
fn ws_sym_commit(@builtin(workgroup_id) group: vec3<u32>,
                 @builtin(num_workgroups) grid: vec3<u32>, @builtin(local_invocation_index) lane: u32) {
    let tid = ws_index(group, grid, lane);
    let cap = min(ws_args.cap, arrayLength(&ws_output) / WS_STATE_WORDS);
    if (tid < ws_args.n) {
        if (tid >= arrayLength(&ws_aux) || tid >= cap - min(cap, ws_args.base)) {
            ws_err |= WS_ERR_FRONTIER_FULL;
        } else {
            let src = ws_aux[tid];
            if (src >= arrayLength(&ws_input) / WS_CAND_WORDS) {
                ws_err |= WS_ERR_FRONTIER_FULL;
            } else {
                let at = src * WS_CAND_WORDS;
                let fp = WsWord(ws_input[at + WS_STATE_WORDS], ws_input[at + WS_STATE_WORDS + 1u]);
                if (ws_insert_state(fp, false)) {
                    var s = ws_load(at);
                    ws_added = WsWord(1u, 0u);
                    ws_check(invariants_hold(&s));
                    ws_store((ws_args.base + tid) * WS_STATE_WORDS, s);
                }
            }
        }
    }
    ws_flush(lane);
}

@compute @workgroup_size(WS_LANES)
fn ws_rehash(@builtin(workgroup_id) group: vec3<u32>,
              @builtin(num_workgroups) grid: vec3<u32>, @builtin(local_invocation_index) lane: u32) {
    let i = ws_index(group, grid, lane);
    let k = ws_args.old_k;
    if (ws_valid_k(k, arrayLength(&ws_input)) && i < (1u << k)) {
        let hi = ws_input[2u * i];
        let lo = ws_input[2u * i + 1u];
        if (hi != 0u) {
            let sh = 32u - k;
            let enc = (hi & 0x7fffffffu) - 1u;
            let d = WS_MAX_PROBE - 1u - (enc >> sh);
            let home = (i - d) & ((1u << k) - 1u);
            let fp = WsWord(((lo & 0x7fffffffu) << 1u) | (hi >> 31u),
                (home << sh) | (enc & ((1u << sh) - 1u)));
            if (ws_insert_state(fp, false)) {
                ws_added = WsWord(1u, 0u);
            } else {
                ws_err |= WS_ERR_TABLE_FULL;
            }
        }
    }
    ws_flush(lane);
}

// Three words per input state: fingerprint lo/hi and invariant code.
fn ws_eval_one(tid: u32) {
    if (tid >= ws_args.n) { return; }
    if (tid >= arrayLength(&ws_input) / WS_STATE_WORDS || tid >= arrayLength(&ws_output) / 3u) {
        atomicOr(&ws_stats[WS_ST_ERR], WS_ERR_FRONTIER_FULL);
        return;
    }
    var s = ws_load(tid * WS_STATE_WORDS);
    let key = fingerprint(&s);
    ws_output[3u * tid] = key.x;
    ws_output[3u * tid + 1u] = key.y;
    ws_output[3u * tid + 2u] = invariants_hold(&s);
}

@compute @workgroup_size(WS_LANES)
fn ws_init_eval(@builtin(workgroup_id) group: vec3<u32>,
                 @builtin(num_workgroups) grid: vec3<u32>, @builtin(local_invocation_index) lane: u32) {
    ws_eval_one(ws_index(group, grid, lane));
}

@compute @workgroup_size(WS_LANES)
fn ws_zero(@builtin(workgroup_id) group: vec3<u32>,
            @builtin(num_workgroups) grid: vec3<u32>, @builtin(local_invocation_index) lane: u32) {
    let tid = ws_index(group, grid, lane);
    if (tid < min(ws_args.n, arrayLength(&ws_output))) {
        ws_output[tid] = 0u;
    }
}
