/* specs/regress/ViewAbi.tla against the model ABI: x = 0 steps to x = 1, and under the VIEW
 * x \div 2 both are one view, so Reach == <>(x = 1) holds only where the tableau reads the
 * successor Next generated rather than the state its view stands for.
 *
 * -DABI_V10 stamps the table version 10, whose runner reads neither tableau_atoms nor
 * live_tableau; -DNO_VIEW drops the VIEW (specs/regress/ViewAbiPlain.cfg); -DNO_TABLEAU_FN
 * leaves out the live_tableau callback version 11 requires */
#include "model_abi.h"

static uint32_t init(void *ctx, ws_emit_state emit, void *user) {
    (void)ctx;
    const uint64_t x = 0;
    emit(user, &x);
    return 0;
}

static uint32_t successors(void *ctx, const uint64_t *x, ws_emit_successor emit, void *user) {
    (void)ctx;
    const uint64_t y = 1;
    if (*x == 0) {
        emit(user, WS_SUCC_KEPT, &y);
    }
    return 0;
}

static uint32_t traced(void *ctx, const uint64_t *x, ws_emit_traced emit, void *user) {
    (void)ctx;
    const uint64_t y = 1;
    if (*x == 0) {
        emit(user, 0, &y);
    }
    return 0;
}

static uint32_t ordered(void *ctx, const uint64_t *x, ws_emit_build emit, void *user) {
    (void)ctx;
    const uint64_t y = 1;
    if (*x != 0) {
        return 0;
    }
    emit(user, 0, 1, 0, 0, UINT64_MAX, NULL, 0, &y);
    return 1;
}

static uint32_t inv(void *ctx, const uint64_t *x) {
    (void)ctx;
    (void)x;
    return 0;
}

static uint64_t fingerprint(void *ctx, const uint64_t *x) {
    (void)ctx;
#ifdef NO_VIEW
    return *x + 1;
#else
    /* the view x \div 2 */
    return *x / 2 + 1;
#endif
}

static uint32_t decode(void *ctx, const uint64_t *x, size_t var, const ws_value_visitor *v, void *user) {
    (void)ctx;
    (void)var;
    v->int_(user, (int64_t)*x);
    return 0;
}

/* state atom 0 is x # 1, which the tableau of ~Reach reads; 1 is ENABLED Next */
static uint32_t live_state(void *ctx, const uint64_t *x, bool init, uint64_t *out) {
    (void)ctx;
    (void)init;
    *out |= (*x != 1 ? 1u : 0u) | (*x == 0 ? 2u : 0u);
    return 0;
}

static uint32_t live_step(void *ctx, const uint64_t *x, const uint64_t *y, bool real, uint64_t *out) {
    (void)ctx;
    (void)real;
    *out |= *x == 0 && *y == 1;
    return 0;
}

static uint32_t live_tableau(void *ctx, const uint64_t *x, uint64_t *out) {
    (void)ctx;
    *out |= *x != 1 ? 1u : 0u;
    return 0;
}

static const ws_str vars[] = {WS_STR("x")};
static const ws_str slots[] = {WS_STR("Next")};
static const ws_str atoms[] = {WS_STR("x # 1"), WS_STR("ENABLED <<Next>>_x"), WS_STR("<<Next>>_x")};
/* the tableau of ~Reach == [](x # 1): one initial node, its own successor */
static const uint32_t literals[] = {0u << 2 | 1u};
static const uint32_t edges[] = {0};
static const ws_tableau_node nodes[] = {{true, {literals, 1}, {edges, 1}}};
static const ws_fairness fair[] = {{false, 1, 0}};
static const ws_liveness_check checks[] = {{WS_STR("Reach"), nodes, 1, NULL, 0}};
static const uint32_t tableau_atoms[] = {0};
static const ws_liveness_tables live = {
    .n_state_atoms = 2,
    .n_step_atoms = 1,
    .atom_names = atoms,
    .fairness = fair,
    .n_fairness = 1,
    .checks = checks,
    .n_checks = 1,
    .tableau_atoms = tableau_atoms,
    .n_tableau_atoms = 1,
};

static const ws_model_meta meta = {
    .words = 1,
    .name = WS_STR("ViewAbi"),
#ifdef NO_VIEW
    .check_deadlock = false,
    .has_view = false,
#else
    .check_deadlock = true,
    .has_view = true,
#endif
    .init_generated = 1,
    .var_names = vars,
    .n_vars = 1,
    .slot_names = slots,
    .n_slots = 1,
    .liveness = &live,
};

static const uint32_t action_ids[] = {0};

static const ws_model_vtable table = {
#ifdef ABI_V10
    .abi_version = 10,
#else
    .abi_version = WS_ABI_VERSION,
#endif
    .meta = &meta,
    .init = init,
    .successors = successors,
    .traced_successors = traced,
    .invariants_hold = inv,
    .fingerprint = fingerprint,
    .decode_var = decode,
    .live_state = live_state,
    .live_step = live_step,
    .tlc_action_ids = {action_ids, 1},
    .traced_ordered = ordered,
#ifndef NO_TABLEAU_FN
    .live_tableau = live_tableau,
#endif
};

WS_EXPORT const ws_model_vtable *warpspec_model_vtable(void) {
    return &table;
}
