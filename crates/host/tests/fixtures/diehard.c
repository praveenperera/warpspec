/* DieHard (specs' DieHard.tla) written by hand against the model ABI: two jugs of 5 and 3
 * gallons, TypeOK always, and NotSolved (big /= 4) when built with -DWS_NOT_SOLVED. With
 * -DWS_RAISE filling the small jug divides by zero where the big one holds 4 gallons
 *
 * A state is one word: big in bits 0..2, small in bits 3..4
 */
#include "model_abi.h"

static uint64_t pack(uint64_t big, uint64_t small) {
    return big | (small << 3);
}

static uint64_t big_of(const uint64_t *s) {
    return s[0] & 7;
}

static uint64_t small_of(const uint64_t *s) {
    return (s[0] >> 3) & 3;
}

#define SLOTS 6

/* the successor slot k builds from s, in Next's order */
static uint64_t step(const uint64_t *s, uint32_t k) {
    uint64_t big = big_of(s), small = small_of(s);
    switch (k) {
    case 0: return pack(big, 3);                             /* FillSmallJug */
    case 1: return pack(5, small);                           /* FillBigJug */
    case 2: return pack(big, 0);                             /* EmptySmallJug */
    case 3: return pack(0, small);                           /* EmptyBigJug */
    case 4:                                                  /* SmallToBig */
        return big + small <= 5 ? pack(big + small, 0) : pack(5, small - (5 - big));
    default:                                                 /* BigToSmall */
        return big + small <= 3 ? pack(0, big + small) : pack(big - (3 - small), 3);
    }
}

/* whether the successor of slot k raises TLC's error */
static bool raises(const uint64_t *s, uint32_t k) {
#ifdef WS_RAISE
    return k == 0 && big_of(s) == 4;
#else
    (void)s;
    (void)k;
    return false;
#endif
}

static uint32_t init(void *ctx, ws_emit_state emit, void *user) {
    (void)ctx;
    uint64_t s = pack(0, 0);
    emit(user, &s);
    return 0;
}

static uint32_t successors(void *ctx, const uint64_t *s, ws_emit_successor emit, void *user) {
    (void)ctx;
    for (uint32_t k = 0; k < SLOTS; k++) {
        uint64_t t = step(s, k);
        if (raises(s, k)) {
            emit(user, WS_SUCC_OVERFLOW, NULL);
        } else {
            emit(user, WS_SUCC_KEPT, &t);
        }
    }
    return 0;
}

static uint32_t traced_successors(void *ctx, const uint64_t *s, ws_emit_traced emit, void *user) {
    (void)ctx;
    for (uint32_t k = 0; k < SLOTS; k++) {
        uint64_t t = step(s, k);
        if (!raises(s, k)) {
            emit(user, k, &t);
        }
    }
    return 0;
}

#ifndef WS_BEFORE_ORDERED
static uint32_t traced_ordered(void *ctx, const uint64_t *s, ws_emit_build emit, void *user) {
    (void)ctx;
    for (uint32_t k = 0; k < SLOTS; k++) {
        uint64_t t = step(s, k);
        /* an error TLC raises names site 0, and a kept successor none */
        uint32_t stop = raises(s, k) ? emit(user, k, 1, 2, 2u | WS_FAULT_MODULE, 0, NULL, 0, &t)
                                     : emit(user, k, 1, 0, 0, UINT64_MAX, NULL, 0, &t);
        if (stop) {
            return k + 1;
        }
    }
    return SLOTS;
}
#endif

static uint32_t overflow_slot(void *ctx, const uint64_t *s) {
    (void)ctx;
    return raises(s, 0) ? 1 : 0;
}

static uint32_t overflow_fault(void *ctx, const uint64_t *s) {
    (void)ctx;
    return raises(s, 0) ? 2u | WS_FAULT_MODULE : 0;
}

static uint32_t overflow_next(void *ctx, const uint64_t *s, uint32_t *slot) {
    *slot = 0;
    return overflow_fault(ctx, s);
}

static uint64_t overflow_site(void *ctx, const uint64_t *s) {
    (void)ctx;
    return raises(s, 0) ? 1 : 0;
}

static uint32_t invariants_hold(void *ctx, const uint64_t *s) {
    (void)ctx;
    uint64_t big = big_of(s), small = small_of(s);
    if (!(big <= 5 && small <= 3)) {
        return 1; /* TypeOK */
    }
#ifdef WS_NOT_SOLVED
    if (big == 4) {
        return 2; /* NotSolved */
    }
#endif
    return 0;
}

static uint32_t decode_var(void *ctx, const uint64_t *s, size_t var, const ws_value_visitor *v, void *user) {
    (void)ctx;
    switch (var) {
    case 0: v->int_(user, (int64_t)big_of(s)); return 0;
    case 1: v->int_(user, (int64_t)small_of(s)); return 0;
    default: return 1;
    }
}

static const ws_str var_names[] = {WS_STR("big"), WS_STR("small")};
static const ws_str slot_names[] = {WS_STR("FillSmallJug"), WS_STR("FillBigJug"), WS_STR("EmptySmallJug"), WS_STR("EmptyBigJug"), WS_STR("SmallToBig"), WS_STR("BigToSmall")};
static const ws_str invariant_names[] = {WS_STR("TypeOK"), WS_STR("NotSolved")};

static const ws_model_meta meta = {
    .words = 1,
    .name = WS_STR("DieHard"),
    .check_deadlock = true,
    .init_generated = 1,
    .var_names = var_names,
    .n_vars = 2,
    .slot_names = slot_names,
    .n_slots = SLOTS,
    .invariant_names = invariant_names,
#ifdef WS_NOT_SOLVED
    .n_invariants = 2,
#else
    .n_invariants = 1,
#endif
    .liveness = NULL,
};

/* each slot is an action of its own */
static const uint32_t action_ids[] = {0, 1, 2, 3, 4, 5};

static const ws_model_vtable vtable = {
#ifdef WS_BEFORE_ORDERED
    .abi_version = 20,
#else
    .abi_version = WS_ABI_VERSION,
    .traced_ordered = traced_ordered,
#endif
    .meta = &meta,
    .ctx = NULL,
    .init = init,
    .successors = successors,
    .traced_successors = traced_successors,
    .invariants_hold = invariants_hold,
    .decode_var = decode_var,
    .overflow_slot = overflow_slot,
    .overflow_fault = overflow_fault,
    .overflow_site = overflow_site,
    .overflow_next = overflow_next,
    .tlc_action_ids = {action_ids, SLOTS},
};

WS_EXPORT const ws_model_vtable *warpspec_model_vtable(void) {
    return &vtable;
}
