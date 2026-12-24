/* A model whose start sets two of TLC's registers, 0 and 1, before its one initial state
 * x = 0, and whose invariant Inv reads register 1, so it holds only once the start's second
 * write is done before x = 0 is checked. The second write's value reads register 0, which
 * the start set just before, as TLC reads a register its ASSUMEs or Init set earlier. TLC sets
 * both in the ASSUMEs and Init before it checks Inv: 2 states generated, 1 distinct, depth 1.
 * -DWS_REACH_TWO steps x up to 2 and has Inv fail there too, so the trace to it replays the
 * start's writes before x = 0 and x = 1 are checked again.
 *
 * Version 12 numbers each effect by the place in Init's order of the state after it, here 0
 * for both. -DABI_V11 stamps the table version 11, whose effect numbers say nothing of Init's
 * order: the second write is numbered 1, past x = 0's place, and a runner does every effect
 * before the first check. It has no ordered walk either, which the breadth-first search needs */
#include "model_abi.h"

static const ws_runtime *rt;

static void install(void *ctx, const ws_runtime *hooks) {
    (void)ctx;
    rt = hooks;
}

static void start(void *ctx) {
    (void)ctx;
    rt->reg_set(true, 0, 0, 41);
#ifdef ABI_V11
    rt->reg_set(true, 1, 1, rt->reg_get(0, 0) == 41);
#else
    rt->reg_set(true, 0, 1, rt->reg_get(0, 0) == 41);
#endif
}

static uint32_t init(void *ctx, ws_emit_state emit, void *user) {
    (void)ctx;
    const uint64_t x = 0;
    emit(user, &x);
    return 0;
}

static uint64_t step(const uint64_t *x) {
#ifdef WS_REACH_TWO
    return *x < 2 ? *x + 1 : *x;
#else
    return *x;
#endif
}

static uint32_t successors(void *ctx, const uint64_t *x, ws_emit_successor emit, void *user) {
    (void)ctx;
    const uint64_t y = step(x);
    emit(user, WS_SUCC_KEPT, &y);
    return 0;
}

static uint32_t traced(void *ctx, const uint64_t *x, ws_emit_traced emit, void *user) {
    (void)ctx;
    const uint64_t y = step(x);
    emit(user, 0, &y);
    return 0;
}

#ifndef ABI_V11
static uint32_t ordered(void *ctx, const uint64_t *x, ws_emit_build emit, void *user) {
    (void)ctx;
    const uint64_t y = step(x);
    emit(user, 0, 1, 0, 0, UINT64_MAX, NULL, 0, &y);
    return 1;
}
#endif

static uint32_t invariants(void *ctx, const uint64_t *x) {
    (void)ctx;
#ifdef WS_REACH_TWO
    if (*x >= 2) {
        return 1u;
    }
#else
    (void)x;
#endif
    return rt->reg_has(0, 1) && rt->reg_get(0, 1) == 1 ? 0u : 1u;
}

static uint32_t decode(void *ctx, const uint64_t *x, size_t var, const ws_value_visitor *out, void *user) {
    (void)ctx;
    (void)var;
    out->int_(user, (int64_t)*x);
    return 0;
}

static const ws_str vars[] = {WS_STR("x")};
static const ws_str slots[] = {WS_STR("Next")};
static const ws_str invs[] = {WS_STR("Inv")};
static const ws_model_meta meta = {
    .words = 1,
    .name = WS_STR("AbiRuntime"),
    .init_generated = 1,
    .var_names = vars,
    .n_vars = 1,
    .slot_names = slots,
    .n_slots = 1,
    .invariant_names = invs,
    .n_invariants = 1,
};
static const ws_model_runtime runtime = {
    .install = install,
    .start = start,
    .one_worker = true,
#ifndef ABI_V11
    /* both writes come before Init, and neither Init nor Next touches a register, so TLC
     * recovers a trace without doing them again */
    .recovery_known = true,
    .seeds = 2,
#endif
};
#ifndef ABI_V11
static const uint32_t init_at[] = {0};
static const uint32_t action_ids[] = {0};
#endif
static const ws_model_vtable model = {
#ifdef ABI_V11
    .abi_version = 11,
#else
    .abi_version = WS_ABI_VERSION,
    .init_at = {init_at, 1},
    .tlc_action_ids = {action_ids, 1},
    .traced_ordered = ordered,
#endif
    .meta = &meta,
    .init = init,
    .successors = successors,
    .traced_successors = traced,
    .invariants_hold = invariants,
    .decode_var = decode,
    .runtime = &runtime,
};

WS_EXPORT const ws_model_vtable *warpspec_model_vtable(void) {
    return &model;
}
