// Trace record layouts, in u32 words:
// count: kept count, generated count, overflow slot, site lo/hi, pruned count
// kept: slot, invariant, fingerprint lo/hi, state
// pruned: slot, code, kept-before count, cursor
// ordered: slot, copy, outcome, code, site lo/hi, fingerprint lo/hi, invariant, cursor, state
// ws_aux holds n+1 pairs of exclusive prefix offsets (kept or ordered, pruned).
// ws_output holds count/kept/ordered records, and ws_io holds pruned records.
// The host rejects saturated counts before allocating and clears ws_stats[WS_ST_ERR]
// before emitting. A nonzero error after emission invalidates its output.

const WS_TR_COUNT_WORDS: u32 = 6u;
const WS_TR_KEPT_WORDS: u32 = 4u + WS_STATE_WORDS;
const WS_TR_PRUNED_WORDS: u32 = 3u + 2u * WS_FAMW;
const WS_TR_ORDERED_WORDS: u32 = 9u + 2u * WS_FAMW + WS_STATE_WORDS;

var<private> ws_tr_writing: bool;
var<private> ws_tr_kids: u32;
var<private> ws_tr_pruned_n: u32;
var<private> ws_tr_over: u32;
var<private> ws_tr_site: WsWord;
var<private> ws_tr_at: u32;
var<private> ws_tr_end: u32;
var<private> ws_tr_pat: u32;
var<private> ws_tr_pend: u32;

fn ws_tr_truncated(code: u32) -> bool {
    return WS_TRUNCATION != 0u && code == WS_TRUNCATION;
}

fn ws_tr_full() -> bool {
    atomicOr(&ws_stats[WS_ST_ERR], WS_ERR_FRONTIER_FULL);
    return true;
}

fn ws_sink_trace_kept(slot: u32, copies: u32, state: State) -> bool {
    if (ws_tr_writing) {
        if (copies > ws_tr_end - ws_tr_at) { return ws_tr_full(); }
        var s = state;
        let key = fingerprint(&s);
        let code = invariants_hold(&s);
        for (var copy = 0u; copy < copies; copy += 1u) {
            let at = ws_tr_at * WS_TR_KEPT_WORDS;
            ws_output[at] = slot;
            ws_output[at + 1u] = code;
            ws_output[at + 2u] = key.x;
            ws_output[at + 3u] = key.y;
            ws_store(at + 4u, s);
            ws_tr_at += 1u;
        }
    }
    ws_tr_kids = ws_sat_add(ws_tr_kids, copies);
    return false;
}

fn ws_sink_trace_overflow(slot: u32, site: WsWord, check: bool, cursor: WsCursor) -> bool {
    if (!ws_tr_writing && ws_tr_over == WS_NO_SLOT) {
        ws_tr_over = slot;
        ws_tr_site = site;
    }
    return false;
}

fn ws_sink_trace_pruned(slot: u32, code: u32, cursor: WsCursor) -> bool {
    if (ws_tr_truncated(code)) {
        if (!ws_tr_writing && ws_tr_over == WS_NO_SLOT) {
            ws_tr_over = slot;
            ws_tr_site = WS_TRUNCATED_SITE;
        }
    } else if ((code & WS_PRUNED_CHECK) == 0u) {
        if (ws_tr_writing) {
            if (ws_tr_pat >= ws_tr_pend) { return ws_tr_full(); }
            let at = ws_tr_pat * WS_TR_PRUNED_WORDS;
            ws_io[at] = slot;
            ws_io[at + 1u] = code;
            ws_io[at + 2u] = ws_tr_kids;
            for (var i = 0u; i < WS_FAMW; i += 1u) {
                ws_io[at + 3u + 2u * i] = cursor[i].x;
                ws_io[at + 4u + 2u * i] = cursor[i].y;
            }
            ws_tr_pat += 1u;
        }
        ws_tr_pruned_n = ws_sat_add(ws_tr_pruned_n, 1u);
    }
    return false;
}

fn ws_sink_trace_build(slot: u32, copies: u32, outcome: u32, code: u32, site: WsWord,
                       cursor: WsCursor, state: State) -> bool {
    if (copies > ws_tr_end - ws_tr_at) { return ws_tr_full(); }
    var key = WsWord(0u);
    var inv = 0u;
    var s = state;
    if (outcome == WS_TRACED_KEPT) {
        key = fingerprint(&s);
        inv = invariants_hold(&s);
    }
    for (var copy = 0u; copy < copies; copy += 1u) {
        let at = ws_tr_at * WS_TR_ORDERED_WORDS;
        ws_output[at] = slot;
        ws_output[at + 1u] = copy;
        ws_output[at + 2u] = outcome;
        ws_output[at + 3u] = code;
        ws_output[at + 4u] = site.x;
        ws_output[at + 5u] = site.y;
        ws_output[at + 6u] = key.x;
        ws_output[at + 7u] = key.y;
        ws_output[at + 8u] = inv;
        for (var i = 0u; i < WS_FAMW; i += 1u) {
            ws_output[at + 9u + 2u * i] = cursor[i].x;
            ws_output[at + 10u + 2u * i] = cursor[i].y;
        }
        ws_store(at + 9u + 2u * WS_FAMW, s);
        ws_tr_at += 1u;
    }
    return false;
}

fn ws_tr_offsets(tid: u32, stride: u32) -> bool {
    if (tid + 1u >= arrayLength(&ws_aux) / 2u) { return false; }
    ws_tr_at = ws_aux[2u * tid];
    ws_tr_end = ws_aux[2u * tid + 2u];
    return ws_tr_at <= ws_tr_end && ws_tr_end <= arrayLength(&ws_output) / stride;
}

@compute @workgroup_size(WS_LANES)
fn ws_tr_count(@builtin(workgroup_id) group: vec3<u32>,
                @builtin(num_workgroups) grid: vec3<u32>, @builtin(local_invocation_index) lane: u32) {
    let tid = ws_index(group, grid, lane);
    if (tid >= ws_args.n) { return; }
    if (tid >= arrayLength(&ws_input) / WS_STATE_WORDS || tid >= arrayLength(&ws_output) / WS_TR_COUNT_WORDS) {
        _ = ws_tr_full();
        return;
    }
    ws_tr_over = WS_NO_SLOT;
    ws_tr_site = WS_NO_SITE;
    var s = ws_load(tid * WS_STATE_WORDS);
    let generated = traced_successors(&s);
    let at = tid * WS_TR_COUNT_WORDS;
    ws_output[at] = ws_tr_kids;
    ws_output[at + 1u] = generated;
    ws_output[at + 2u] = ws_tr_over;
    ws_output[at + 3u] = ws_tr_site.x;
    ws_output[at + 4u] = ws_tr_site.y;
    ws_output[at + 5u] = ws_tr_pruned_n;
}

@compute @workgroup_size(WS_LANES)
fn ws_tr_emit(@builtin(workgroup_id) group: vec3<u32>,
               @builtin(num_workgroups) grid: vec3<u32>, @builtin(local_invocation_index) lane: u32) {
    let tid = ws_index(group, grid, lane);
    if (tid >= ws_args.n) { return; }
    if (tid >= arrayLength(&ws_input) / WS_STATE_WORDS || !ws_tr_offsets(tid, WS_TR_KEPT_WORDS)) {
        _ = ws_tr_full();
        return;
    }
    ws_tr_pat = ws_aux[2u * tid + 1u];
    ws_tr_pend = ws_aux[2u * tid + 3u];
    if (ws_tr_pat > ws_tr_pend || ws_tr_pend > arrayLength(&ws_io) / WS_TR_PRUNED_WORDS) {
        _ = ws_tr_full();
        return;
    }
    ws_tr_writing = true;
    var s = ws_load(tid * WS_STATE_WORDS);
    _ = traced_successors(&s);
    if (ws_tr_at != ws_tr_end || ws_tr_pat != ws_tr_pend) { _ = ws_tr_full(); }
}

@compute @workgroup_size(WS_LANES)
fn ws_tr_ordered(@builtin(workgroup_id) group: vec3<u32>,
                  @builtin(num_workgroups) grid: vec3<u32>, @builtin(local_invocation_index) lane: u32) {
    let tid = ws_index(group, grid, lane);
    if (tid >= ws_args.n) { return; }
    if (tid >= arrayLength(&ws_input) / WS_STATE_WORDS || !ws_tr_offsets(tid, WS_TR_ORDERED_WORDS)) {
        _ = ws_tr_full();
        return;
    }
    var s = ws_load(tid * WS_STATE_WORDS);
    _ = traced_ordered(&s);
    if (ws_tr_at != ws_tr_end) { _ = ws_tr_full(); }
}

// Three words per input state: fingerprint lo/hi and invariant code.
@compute @workgroup_size(WS_LANES)
fn ws_tr_eval(@builtin(workgroup_id) group: vec3<u32>,
               @builtin(num_workgroups) grid: vec3<u32>, @builtin(local_invocation_index) lane: u32) {
    ws_eval_one(ws_index(group, grid, lane));
}
