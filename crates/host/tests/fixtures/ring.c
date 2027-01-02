/* A counter on a ring, written against the header of a release of the model ABI: x starts at 0,
 * Step adds one, Jump adds two, and Reset takes LAST back to 0. VERSION is the version the
 * table names, whose later fields are left out, and defaults to the header's own
 *
 * -DBELOW        INVARIANT Below == x < 4, whose shortest violation is 0, 2, 4
 * -DRAISES       Step divides by zero where x = 3
 * -DPRUNES       CONSTRAINT x <= 3
 * -DCHECKS       the table says which pruned successors fail Below
 * -DRUNTIME      prints "start" before Init and x in Step, and Below reads a register
 * -DEVENTUALLY   PROPERTY []<>(x = 0), which fails by stuttering, and holds with -DFAIR
 * -DARENA        the state is a handle of an interned-value arena
 * -DONE_NAME     calls each slot Next, as a library did whose Next names no action
 * -DBATCH        hands a state's successors over in one call
 */
#include "model_abi.h"

#ifndef VERSION
#define VERSION WS_ABI_VERSION
#endif

#define LAST 5u
#define SLOTS 3u

static uint64_t text(const char *s, uint32_t n) {
    uint64_t word = 0;
    for (uint32_t i = 0; i < n; i++) {
        word |= (uint64_t)(unsigned char)s[i] << (8 * i);
    }
    return word;
}

static const ws_runtime *rt;

static void install(void *ctx, const ws_runtime *hooks) {
    (void)ctx;
    rt = hooks;
}

static void start(void *ctx) {
    (void)ctx;
    uint64_t t = rt->pr_begin(true, 0);
    t = rt->pr_text(t, true, text("\"start\"", 7), 7);
    rt->pr_end(t, true);
    rt->reg_set(true, 0, 1, 1);
}

static void say(uint64_t x) {
    uint64_t t = rt->pr_begin(true, 1);
    t = rt->pr_int(t, true, (int64_t)x);
    rt->pr_end(t, true);
}

static bool enabled(uint64_t x, uint32_t slot) {
    switch (slot) {
    case 0: return x < LAST;
    case 1: return x + 2 <= LAST;
    default: return x == LAST;
    }
}

static uint64_t built(uint64_t x, uint32_t slot) {
    return slot == 2 ? 0 : x + slot + 1;
}

static bool raises(uint64_t x, uint32_t slot) {
#ifdef RAISES
    return slot == 0 && x == 3;
#else
    (void)x;
    (void)slot;
    return false;
#endif
}

static bool pruned(uint64_t x) {
#ifdef PRUNES
    return x > 3;
#else
    (void)x;
    return false;
#endif
}

static uint32_t below(uint64_t x) {
#ifdef BELOW
#ifdef RUNTIME
    if (!rt->reg_has(0, 1) || rt->reg_get(0, 1) != 1) {
        return 1;
    }
#endif
    return x < 4 ? 0 : 1;
#else
    (void)x;
    return 0;
#endif
}

static uint32_t init(void *ctx, ws_emit_state emit, void *user) {
    (void)ctx;
    const uint64_t x = 0;
    emit(user, &x);
    return 0;
}

static uint32_t successors(void *ctx, const uint64_t *x, ws_emit_successor emit, void *user) {
    (void)ctx;
#ifdef RUNTIME
    rt->expand_begin();
#endif
    for (uint32_t slot = 0; slot < SLOTS; slot++) {
        if (!enabled(*x, slot)) {
            continue;
        }
        const uint64_t y = built(*x, slot);
#ifdef RUNTIME
        if (slot == 0) {
            say(y);
        }
#endif
        if (raises(*x, slot)) {
            emit(user, WS_SUCC_OVERFLOW, NULL);
        } else if (!pruned(y)) {
            emit(user, WS_SUCC_KEPT, &y);
        } else {
            emit(user, WS_SUCC_CONSTRAINED, NULL);
#ifdef CHECKS
            const uint64_t code = below(y);
            if (code != 0) {
                emit(user, WS_SUCC_PRUNED, &code);
            }
#endif
        }
    }
    return 0;
}

static uint32_t traced(void *ctx, const uint64_t *x, ws_emit_traced emit, void *user) {
    (void)ctx;
    for (uint32_t slot = 0; slot < SLOTS; slot++) {
        const uint64_t y = built(*x, slot);
        if (enabled(*x, slot) && !raises(*x, slot) && !pruned(y)) {
            emit(user, slot, &y);
        }
    }
    return 0;
}

static uint32_t invariants(void *ctx, const uint64_t *x) {
    (void)ctx;
    return below(*x);
}

static uint32_t decode(void *ctx, const uint64_t *x, size_t var, const ws_value_visitor *v, void *user) {
    (void)ctx;
    (void)var;
    v->int_(user, (int64_t)*x);
    return 0;
}

static uint32_t overflow_slot(void *ctx, const uint64_t *x) {
    (void)ctx;
    return raises(*x, 0) ? 1 : 0;
}

/* state atoms: 0 is x = 0 and 1 is ENABLED <<Next>>_x; step atom 0 is <<Next>>_x */
static uint32_t live_state(void *ctx, const uint64_t *x, bool initial, uint64_t *out) {
    (void)ctx;
    (void)initial;
    *out |= (*x == 0 ? 1u : 0u) | 2u;
    return 0;
}

static uint32_t live_step(void *ctx, const uint64_t *x, const uint64_t *y, bool real, uint64_t *out) {
    (void)ctx;
    (void)real;
    *out |= *x != *y;
    return 0;
}

/* the tableau of <>[](x # 0): wait in node 0, then stay in node 1, where x # 0 */
static const uint32_t not_zero[] = {0u << 2};
static const uint32_t either[] = {0, 1};
static const uint32_t stay[] = {1};
static const uint32_t accepted[] = {1};
static const ws_tableau_node nodes[] = {{true, {NULL, 0}, {either, 2}}, {true, {not_zero, 1}, {stay, 1}}};
static const ws_u32_slice accepting[] = {{accepted, 1}};
static const ws_liveness_check live_checks[] = {{WS_STR("Returns"), nodes, 2, accepting, 1}};
static const ws_fairness fair[] = {{false, 1, 0}};
static const ws_str atoms[] = {WS_STR("x = 0"), WS_STR("ENABLED <<Next>>_x"), WS_STR("<<Next>>_x")};
static const ws_liveness_tables live = {
    .n_state_atoms = 2,
    .n_step_atoms = 1,
    .atom_names = atoms,
    .fairness = fair,
#ifdef FAIR
    .n_fairness = 1,
#endif
    .checks = live_checks,
    .n_checks = 1,
};

static const ws_str vars[] = {WS_STR("x")};
#ifdef ONE_NAME
static const ws_str slots[] = {WS_STR("Next"), WS_STR("Next"), WS_STR("Next")};
#else
static const ws_str slots[] = {WS_STR("Step"), WS_STR("Jump"), WS_STR("Reset")};
#endif
static const ws_str invs[] = {WS_STR("Below")};
static const ws_model_meta meta = {
    .words = 1,
    .name = WS_STR("Ring"),
    .check_deadlock = true,
    .init_generated = 1,
    .var_names = vars,
    .n_vars = 1,
    .slot_names = slots,
    .n_slots = SLOTS,
    .invariant_names = invs,
#ifdef BELOW
    .n_invariants = 1,
#endif
#ifdef EVENTUALLY
    .liveness = &live,
#endif
};

#if VERSION >= 4
static const ws_model_runtime runtime = {
    .install = install,
    .start = start,
#if VERSION >= 12
    .prints = true,
#else
    .one_worker = true,
#endif
};
#endif

#if VERSION >= 5
static uint32_t traced_pruned(void *ctx, const uint64_t *x, ws_emit_pruned emit, void *user) {
    (void)ctx;
    for (uint32_t slot = 0; slot < SLOTS; slot++) {
        const uint64_t y = built(*x, slot);
        if (enabled(*x, slot) && pruned(y) && below(y) != 0) {
            emit(user, slot, below(y), NULL, 0);
        }
    }
    return 0;
}

static uint32_t decode_pruned(void *ctx, const uint64_t *x, uint32_t slot, const uint64_t *it, size_t it_len, size_t var, const ws_value_visitor *v, void *user) {
    (void)it;
    (void)it_len;
    const uint64_t y = built(*x, slot);
    return decode(ctx, &y, var, v, user);
}

static uint32_t decode_init_pruned(void *ctx, size_t j, size_t var, const ws_value_visitor *v, void *user) {
    (void)ctx;
    (void)j;
    (void)var;
    (void)v;
    (void)user;
    return 1;
}

static const ws_model_pruned checks_pruned = {{NULL, 0}, traced_pruned, decode_pruned, decode_init_pruned};
#endif

#if VERSION >= 6
static uint32_t invariant_failed(void *ctx, const uint64_t *x, uint32_t k) {
    (void)k;
    return invariants(ctx, x);
}
#endif

#if VERSION >= 7
static uint32_t export_arena(void *ctx, ws_write_bytes write, void *user) {
    (void)ctx;
    const uint8_t byte = 1;
    write(user, &byte, 1);
    return 0;
}

static uint32_t install_arena(void *ctx, const uint8_t *bytes, size_t len) {
    (void)ctx;
    return len == 1 && bytes[0] == 1 ? 0 : 1;
}

static const ws_model_intern arena = {export_arena, install_arena};
#endif

#if VERSION >= 8
static uint32_t overflow_fault(void *ctx, const uint64_t *x) {
    (void)ctx;
#if VERSION >= 15
    return raises(*x, 0) ? 2u | WS_FAULT_MODULE : 0;
#else
    return raises(*x, 0) ? 2u : 0;
#endif
}
#endif

#if VERSION >= 9
static uint32_t successors_batch(void *ctx, const uint64_t *x, ws_successor_batch *out) {
    (void)ctx;
    static _Thread_local uint64_t kept[SLOTS];
    static _Thread_local uint64_t events[2 * SLOTS];
    size_t n_kept = 0, n_events = 0;
    for (uint32_t slot = 0; slot < SLOTS; slot++) {
        if (!enabled(*x, slot)) {
            continue;
        }
        const uint64_t y = built(*x, slot);
        if (raises(*x, slot)) {
            events[n_events++] = WS_SUCC_OVERFLOW;
        } else if (!pruned(y)) {
            kept[n_kept++] = y;
            events[n_events++] = WS_SUCC_KEPT;
        } else {
            events[n_events++] = WS_SUCC_CONSTRAINED;
#ifdef CHECKS
            if (below(y) != 0) {
                events[n_events++] = WS_SUCC_PRUNED | (uint64_t)below(y) << 32;
            }
#endif
        }
    }
    *out = (ws_successor_batch){kept, n_kept, events, n_events};
    return 0;
}
#endif

#if VERSION >= 10
static uint64_t overflow_site(void *ctx, const uint64_t *x) {
    (void)ctx;
    return raises(*x, 0) ? 1 : 0;
}
#endif

static const ws_model_vtable table = {
    .abi_version = VERSION,
    .meta = &meta,
    .init = init,
    .successors = successors,
    .traced_successors = traced,
    .invariants_hold = invariants,
    .decode_var = decode,
    .live_state = live_state,
    .live_step = live_step,
#if VERSION >= 2
    .overflow_slot = overflow_slot,
#endif
#if VERSION >= 4 && defined(RUNTIME)
    .runtime = &runtime,
#endif
#if VERSION >= 5 && defined(CHECKS)
    .pruned = &checks_pruned,
#endif
#if VERSION >= 6
    .invariant_failed = invariant_failed,
#endif
#if VERSION >= 7 && defined(ARENA)
    .intern = &arena,
#endif
#if VERSION >= 8
    .overflow_fault = overflow_fault,
#endif
#if VERSION >= 9 && defined(BATCH)
    .successors_batch = successors_batch,
#endif
#if VERSION >= 10
    .overflow_site = overflow_site,
#endif
};

WS_EXPORT const ws_model_vtable *warpspec_model_vtable(void) {
    return &table;
}
