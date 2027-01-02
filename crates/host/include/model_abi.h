/* The warpspec model ABI, version 21, for C99 (crates/host/src/model_abi is the reference)
 *
 * A model library exports `warpspec_model_vtable`, returning a table that stays valid while
 * the library is loaded. A state is `words` 64-bit words. Every callback may run on many
 * threads at once with the same `ctx`, and must not keep a pointer it is passed past the call.
 * Within one call the model calls the emit function or visitor it was handed from one thread
 * at a time, and every state it emits is 8-byte aligned and not NULL. The runner never calls
 * back into the model from inside an emit callback, except for a model with a runtime table,
 * whose successors events it acts on as they come, calling invariants_hold. A library with
 * temporal liveness checks (`checks`) must not set has_symmetry; initial and `[][A]_v`
 * conjuncts may. Version 2 appends overflow_slot to version 1's table. Version 3 keeps version
 * 2's layout: successors reports its first overflow where Next meets it among the kept
 * successors, and traced_successors reports each copy of a successor, which --dump-dot and
 * --coverage need. Version 4 appends runtime, which a model running TLC's TLCGet, TLCSet,
 * Print or PrintT sets. Version 5 appends pruned, for a model that checks the states CONSTRAINT
 * or ACTION_CONSTRAINT prunes. Version 6 appends invariant_failed, which checks one invariant
 * alone so --continue reports every invariant a state violates. Version 7 appends intern, for
 * a model whose states hold handles into an interned-value arena, so a checkpoint saves the
 * arena and a resumed run restores it. Version 8 appends overflow_fault and action_fault,
 * which tell a false Assert and an evaluation error from an encoding overflow, and
 * init_error. Version 9 appends successors_batch, which hands over a state's successors in one
 * call. Version 10 appends overflow_site, which names what an overflowing action's failed
 * check was. Version 11 appends tableau_atoms to the liveness tables and live_tableau to the
 * table, which a model with a VIEW gives; a runner checks no temporal property under a VIEW
 * for an older model. Version 12 appends init_at, the place in Init's order of each initial
 * state and pruned failure, numbers each effect runtime.start does by the place it follows,
 * and adds prints to ws_model_runtime so read-only runtime queries are not treated as printing.
 * Version 13 appends live_solutions, which gives TLC's liveness solutions in evaluation order
 * (checkAction, checkState, and ordered tableau node predicates). Version 14 lets
 * overflow_fault flag WS_FAULT_CONSTRAINT or WS_FAULT_ACTION_CONSTRAINT, a failed check of the
 * CONSTRAINT or ACTION_CONSTRAINT on the successor Next built, and appends
 * decode_overflow_var and overflow_next. Version 15 appends init_constraint_error and lets
 * overflow_fault and action_fault flag WS_FAULT_MODULE beside an evaluation error a standard
 * module's operator raised. Version 16 lets live_atom_fault and overflow_fault flag
 * WS_FAULT_UNDEFINED and appends live_safety_sinks, each safety-temporal check's accepting sink.
 * Version 17 appends fingerprint_hi, a second hash --fp128 pairs with fingerprint. Version 18
 * adds tlc_action_ids for trace recovery. Version 19 separates the runtime operations of Init
 * and Next from those of checks. Version 20 appends unanswered to ws_model_intern. Version 21
 * appends traced_ordered, the ordered trace walk, which names the action behind each build, and
 * lets overflow_fault and traced_ordered's codes flag WS_FAULT_FINGERPRINT.
 *
 * A runner reads versions 1 to 17, which releases had, and 21; no release had 18 to 20, so it
 * refuses them. What an older table does not say stays unknown: a run that depends on it stops
 * with the reason and gives no verdict. A table without `pruned`, whose CONSTRAINT or
 * ACTION_CONSTRAINT prunes a state that invariants or properties would check, does not say
 * whether those checks were made. A version 7 to 17 table with `intern` cannot say whether an
 * error its code raised is TLC's or an arena operation left unanswered. Before version 3 nothing
 * says which successors come before WS_SUCC_OVERFLOW, and before version 12 nothing says which
 * initial states come before an effect of runtime.start or before an initial state that fails.
 */
#ifndef WARPSPEC_MODEL_ABI_H
#define WARPSPEC_MODEL_ABI_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#define WS_ABI_VERSION 21u

/* successors events, in the order Next generates the successors */
#define WS_SUCC_KEPT 0u        /* generated, kept by the CONSTRAINT; `state` points at it */
#define WS_SUCC_CONSTRAINED 1u /* generated, pruned by the CONSTRAINT */
#define WS_SUCC_OVERFLOW 2u    /* a value left the encoding or raised an error; stops the run, and
                                  names no slot: its trace names overflow_slot's action, if any */
#define WS_SUCC_PRUNED 3u      /* version 5: a pruned successor failed a check TLC still makes; `state`
                                  points at one word holding the code, and it is no successor.
                                  It comes right after its successor's WS_SUCC_CONSTRAINED, or after
                                  a run of them, the last one's code first; without
                                  traced_ordered, a run with one anywhere else gives no verdict */

/* version 15: beside an evaluation error (2) in an overflow_fault or action_fault code: a standard module's
   operator raised it, such as \div by zero or Tail(<<>>), as TLC's EvalException with the
   module's code (TLC's exit 255 computing a successor) rather than its evaluator's runtime
   error (exit 75); a library that leaves it out reports every such error as the latter */
#define WS_FAULT_MODULE 16u
/* version 16: beside an evaluation error (2) in live_atom_fault / overflow_fault: an unassigned
   primed variable raised EC.TLC_CONFIG_UNDEFINED_OR_NO_OPERATOR (exit 151 on initial liveness
   atoms) */
#define WS_FAULT_UNDEFINED 32u
/* beside an evaluation error (2): core vs standard-module error class is unknown statically */
#define WS_FAULT_UNKNOWN 64u
/* beside an overflow (1): 4-bit TrapReason identifier (1..=9; 0 is bare EncodingLimit);
   bit 7 (128) is reserved for overflow_next's fork sentinel (129 = 128 | 1) */
#define WS_FAULT_TRAP_SHIFT 8u
#define WS_FAULT_TRAP_MASK (0xfu << 8)

/* flags in a pruned state's code, beside an invariants_hold code or 1 + a property's index */
#define WS_PRUNED_PROPERTY (1u << 28)
#define WS_PRUNED_TRUNCATED (1u << 27)

/* version 14: flags in an overflow_fault code whose check is the CONSTRAINT's or
   ACTION_CONSTRAINT's, on the successor Next built, which TLC counts as generated */
#define WS_FAULT_CONSTRAINT 4u
#define WS_FAULT_ACTION_CONSTRAINT 8u
/* version 21: fingerprinting the successor failed, which evaluates the VIEW and lists every set
   the successor holds unbuilt */
#define WS_FAULT_FINGERPRINT 4096u
#define WS_FAULT_ON_SUCCESSOR (WS_FAULT_CONSTRAINT | WS_FAULT_ACTION_CONSTRAINT | WS_FAULT_FINGERPRINT)

/* flags in an invariants_hold code, beside 1 + the failing invariant's index */
#define WS_INV_EVAL_ERROR (1u << 30)
#define WS_INV_OVERFLOW (1u << 29)
/* beside WS_INV_OVERFLOW alone: 4-bit TrapReason identifier (1..=9; 0 is bare overflow) */
#define WS_INV_TRAP_SHIFT 23u
#define WS_INV_TRAP_MASK (0xfu << 23)

/* WS_PRUNED_PROPERTY: bits 0..22 hold the 1-based index. With WS_INV_EVAL_ERROR
   alone, zero detail means core; both flags with zero detail mean false Assert */
#define WS_PRUNED_MODULE (13u << WS_INV_TRAP_SHIFT)
#define WS_PRUNED_UNDEFINED (14u << WS_INV_TRAP_SHIFT)
#define WS_PRUNED_UNKNOWN (15u << WS_INV_TRAP_SHIFT)

/* ws_value_visitor.open kinds */
#define WS_KIND_SET 0u
#define WS_KIND_SEQ 1u
#define WS_KIND_REC 2u
#define WS_KIND_FUN 3u

#if defined(_WIN32)
#define WS_EXPORT __declspec(dllexport)
#else
#define WS_EXPORT __attribute__((visibility("default")))
#endif

/* UTF-8 text, not NUL-terminated */
typedef struct {
    const char *ptr;
    size_t len;
} ws_str;

#define WS_STR(s) { (s), sizeof(s) - 1 }

typedef struct {
    const uint32_t *ptr;
    size_t len;
} ws_u32_slice;

typedef struct {
    bool strong;
    uint32_t enabled_atom;
    uint32_t step_atom;
} ws_fairness;

typedef struct {
    ws_str property;
    uint32_t atom;
} ws_property_atom;

typedef struct {
    bool initial;
    ws_u32_slice literals; /* atom << 2 | step << 1 | positive */
    ws_u32_slice successors;
} ws_tableau_node;

typedef struct {
    ws_str property;
    const ws_tableau_node *nodes;
    size_t n_nodes;
    const ws_u32_slice *accepting;
    size_t n_accepting;
} ws_liveness_check;

typedef struct {
    size_t n_state_atoms;
    size_t n_step_atoms;
    const ws_str *atom_names; /* exactly n_state_atoms + n_step_atoms: state atoms, then step atoms */
    const ws_fairness *fairness;
    size_t n_fairness;
    const ws_property_atom *init;
    size_t n_init;
    const ws_property_atom *action;
    size_t n_action;
    const ws_liveness_check *checks;
    size_t n_checks;
    /* version 11: the state atoms the checks' tableaux read, which TLC tests on each successor
     * as Next generates it rather than on the state its VIEW stands for */
    const uint32_t *tableau_atoms;
    size_t n_tableau_atoms;
} ws_liveness_tables;

typedef struct {
    size_t words;
    ws_str name;
    bool check_deadlock;
    bool has_symmetry;
    bool has_view;
    uint64_t init_generated;
    const ws_str *var_names;
    size_t n_vars;
    const ws_str *slot_names;
    size_t n_slots;
    const ws_str *invariant_names;
    size_t n_invariants;
    const ws_liveness_tables *liveness; /* NULL without liveness PROPERTIES */
} ws_model_meta;

typedef void (*ws_emit_state)(void *user, const uint64_t *state);
typedef void (*ws_emit_successor)(void *user, uint32_t kind, const uint64_t *state);
typedef void (*ws_emit_traced)(void *user, uint32_t slot, const uint64_t *state);
typedef void (*ws_emit_pruned)(void *user, uint32_t slot, uint32_t code, const uint64_t *it, size_t it_len);
/* version 21: one enabled build of the ordered walk: its slot, the copies TLC counts of it, its
   trace_build outcome, code and site, the slot's cursor before it (cursor_len words) and the
   successor it built (words words, partial for a failed build or a fork); nonzero stops the
   walk */
typedef uint32_t (*ws_emit_build)(void *user, uint32_t slot, uint32_t copies, uint32_t outcome, uint32_t code,
                                  uint64_t site, const uint64_t *cursor, size_t cursor_len,
                                  const uint64_t *state);

typedef struct {
    void (*int_)(void *user, int64_t v);
    void (*boolean)(void *user, bool v);
    void (*string)(void *user, ws_str s);
    void (*model_value)(void *user, ws_str name);
    void (*open)(void *user, uint32_t kind);
    void (*field)(void *user, ws_str name);
    void (*close)(void *user);
} ws_value_visitor;

/* The checker's runtime (host/src/rt.rs), which a model calls as it runs TLC's TLCGet, TLCSet,
   Print and PrintT; a print is built piece by piece, each piece passing on the token the one
   before it returned */
typedef struct {
    int64_t (*level)(void);
    bool (*reg_has)(uint64_t fx, int64_t i);
    int64_t (*reg_get)(uint64_t fx, int64_t i);
    uint64_t (*reg_set)(bool on, uint64_t fx, int64_t i, int64_t v);
    uint64_t (*pr_begin)(bool on, uint64_t fx);
    uint64_t (*pr_text)(uint64_t tok, bool on, uint64_t word, uint32_t n);
    uint64_t (*pr_int)(uint64_t tok, bool on, int64_t v);
    uint64_t (*pr_next)(uint64_t tok, bool on);
    uint64_t (*pr_end)(uint64_t tok, bool on);
    uint64_t (*expand_begin)(void);
} ws_runtime;

typedef struct {
    /* required: the runner hands over its runtime once, before any other callback */
    void (*install)(void *ctx, const ws_runtime *runtime);
    /* required: replays what Init printed and set; called once, before the search */
    void (*start)(void *ctx);
    /* the search runs on one worker, as it writes TLC's registers or draws; Init's writes,
       which start records, and the search's reads and prints leave it false */
    bool one_worker;
    /* version 12: the search prints with Print or PrintT, so one worker checks in TLC's
       order; Init's prints alone, which start records, leave it false */
    bool prints;
    /* version 19: startup seeds precede Init, Next effect ids are positive and
       increase in action order; check effects are zero or above the last cut */
    bool recovery_known;
    bool init_reads;
    size_t seeds;
    ws_u32_slice recovery_through; /* one inclusive cut per slot, empty for pure Next */
} ws_model_runtime;

/* version 5: what a model that checks the states CONSTRAINT or ACTION_CONSTRAINT prunes gives */
typedef struct {
    ws_u32_slice init_codes; /* Init's pruned states that fail a check, one code each */
    /* required: each pruned successor of state that fails a check, in successors' order */
    uint32_t (*traced)(void *ctx, const uint64_t *state, ws_emit_pruned emit, void *user);
    /* required: variable var of the pruned successor slot builds from state with cursor it */
    uint32_t (*decode_var)(void *ctx, const uint64_t *state, uint32_t slot, const uint64_t *it, size_t it_len, size_t var, const ws_value_visitor *v, void *user);
    /* required: variable var of the initial state at index j of init_codes */
    uint32_t (*decode_init_var)(void *ctx, size_t j, size_t var, const ws_value_visitor *v, void *user);
} ws_model_pruned;

/* where intern.export writes the arena's snapshot, in one or more pieces */
typedef void (*ws_write_bytes)(void *user, const uint8_t *bytes, size_t len);

/* version 7: what a model whose states hold handles into an interned-value arena gives */
typedef struct {
    /* required: writes the arena's snapshot, which preserves every handle; returns 0 */
    uint32_t (*export_arena)(void *ctx, ws_write_bytes write, void *user);
    /* required: restores a snapshot export_arena wrote, before the model first uses its arena;
       nonzero when it cannot, as once the model has used it */
    uint32_t (*install_arena)(void *ctx, const uint8_t *bytes, size_t len);
    /* version 20, required: when an operation the model asked of its arena got neither a value
       nor TLC's error, writes why and returns 1 for a declined operation or resource stop
       (unsettled) or 2 for an invalid arena handle (internal fault); returns 0 when every
       operation was answered. The runner reads it once the search ends and gives no verdict
       when it returns nonzero */
    uint32_t (*unanswered)(void *ctx, ws_write_bytes write, void *user);
} ws_model_intern;

/* version 9: one state's successors, as successors_batch hands them over */
typedef struct {
    const uint64_t *kept; /* the kept successors, n_kept states of words words back to back */
    size_t n_kept;
    /* every event in Next's order, its WS_SUCC_* kind in the low 32 bits and a WS_SUCC_PRUNED
       event's code in the high 32; NULL with n_events 0 when every event keeps a successor */
    const uint64_t *events;
    size_t n_events;
} ws_successor_batch;

typedef struct {
    ws_u32_slice action;
    ws_u32_slice state;
    size_t init_nodes;
    const ws_u32_slice *nodes;
    size_t n_nodes;
} ws_live_solution;

typedef struct {
    const ws_live_solution *solutions;
    size_t n_solutions;
} ws_live_solutions;

typedef struct {
    uint32_t abi_version; /* first in every version, so a runner reads it before the rest */
    const ws_model_meta *meta;
    void *ctx;
    uint32_t (*init)(void *ctx, ws_emit_state emit, void *user);
    /* one event per successor Next generates (none is a deadlock); returns 0 */
    uint32_t (*successors)(void *ctx, const uint64_t *state, ws_emit_successor emit, void *user);
    /* each kept successor with the slot that built it, once per copy, in successors' order */
    uint32_t (*traced_successors)(void *ctx, const uint64_t *state, ws_emit_traced emit, void *user);
    uint32_t (*invariants_hold)(void *ctx, const uint64_t *state);
    uint32_t (*decode_var)(void *ctx, const uint64_t *state, size_t var, const ws_value_visitor *v, void *user);
    uint64_t (*fingerprint)(void *ctx, const uint64_t *state);                     /* optional; never 0 */
    uint32_t (*canonicalize)(void *ctx, const uint64_t *state, uint64_t *out);     /* optional */
    uint32_t (*live_state)(void *ctx, const uint64_t *state, bool init, uint64_t *out);
    uint32_t (*live_step)(void *ctx, const uint64_t *s, const uint64_t *t, bool real, uint64_t *out);
    /* version 2, optional: 1 + the first slot, in the order successors tries them, whose action
       overflows from state, or 0 when the model cannot name one */
    uint32_t (*overflow_slot)(void *ctx, const uint64_t *state);
    /* version 4: for a model that calls the checker's runtime, else NULL */
    const ws_model_runtime *runtime;
    /* version 5: for a model that checks pruned states, else NULL. Without it a run that prunes
       a state some invariant or property would check gives no verdict */
    const ws_model_pruned *pruned;
    /* version 6, optional: the invariants_hold code of the invariant at the 1-based index k
       into invariant_names alone, 0 when it holds */
    uint32_t (*invariant_failed)(void *ctx, const uint64_t *state, uint32_t k);
    /* version 7: for a model whose states hold interned handles, else NULL */
    const ws_model_intern *intern;
    /* version 8, optional: what stopped the slot overflow_slot names from state, 1 an encoding
       overflow, 2 an evaluation error, 3 a false Assert, or 0 when the model cannot tell; from
       version 14 with WS_FAULT_CONSTRAINT or WS_FAULT_ACTION_CONSTRAINT set when the check was
       the CONSTRAINT's or ACTION_CONSTRAINT's, and from version 15 with WS_FAULT_MODULE beside
       a standard module's evaluation error, and from version 21 with WS_FAULT_FINGERPRINT when
       fingerprinting the successor failed */
    uint32_t (*overflow_fault)(void *ctx, const uint64_t *state);
    /* version 8, optional: the code, as overflow_fault's, of the first check that fails among
       the PROPERTY's [][A]_v conjuncts on s -> t, or 0 when none does or the model cannot tell */
    uint32_t (*action_fault)(void *ctx, const uint64_t *s, const uint64_t *t);
    /* version 8: TLC's error the branch of Init after the last state init emits raises, which
       stops the run once those states are checked; empty (len 0) when none does */
    ws_str init_error;
    /* version 9, optional: what successors would emit, in one call; out points into buffers of
       the model's own, unchanged until it is next called on this thread. NULL with a runtime
       table. From version 14 it may report a successor the CONSTRAINT pruned after kept ones
       Next generated after it (ws_successor_batch), so a runner that places them among the
       kept ones calls successors */
    uint32_t (*successors_batch)(void *ctx, const uint64_t *state, ws_successor_batch *out);
    /* version 10, optional: 1 + the overflow site overflow_slot's failed check left (0 for an
       error TLC raises too, UINT64_MAX - 1 for a sequence a pruned successor's capacity cut
       short, UINT64_MAX - 2 for a branch count past MULT_MAX, else an entry of the
       generator's site table, from 1), or 0 when the model cannot name one */
    uint64_t (*overflow_site)(void *ctx, const uint64_t *state);
    /* version 11, required with a has_view model's liveness tables that list tableau_atoms:
       sets bit k of out for each of those state atoms that holds in state, evaluating no
       other atom, and returns as live_state. TLC tests only its tableaux on a successor whose
       view another state stands for, so an atom it never evaluates there raises no error */
    uint32_t (*live_tableau)(void *ctx, const uint64_t *state, uint64_t *out);
    /* version 12: the place in Init's order of each state init emits, then of each
       pruned->init_codes entry (how many initial states Init generated before it); the
       effects runtime->start does pass their place as fx. Empty (len 0) when the places are
       the states' own indices, kept states first; the effects still pass those places. A
       runner does every effect of an older table's start before it checks the first state */
    ws_u32_slice init_at;
    /* version 13, with liveness: TLC's liveness solutions, in evaluation order, giving each
       solution's checkAction (atom << 1 | step), checkState (state atoms), and ordered tableau
       node predicates (first init_nodes initial, each literal atom << 1 | positive). NULL reads
       as every non-initial state atom found on admission */
    const ws_live_solutions *live_solutions;
    /* version 14, optional: variable var of the successor Next built from state whose
       CONSTRAINT or ACTION_CONSTRAINT check stopped the slot overflow_slot names (overflow_fault
       flags WS_FAULT_CONSTRAINT or WS_FAULT_ACTION_CONSTRAINT), visited as decode_var visits a
       state's; nonzero when the model cannot decode it or another check failed */
    uint32_t (*decode_overflow_var)(void *ctx, const uint64_t *state, size_t var, const ws_value_visitor *v, void *user);
    /* version 14, optional: the first build from state that fails in Next itself (skipping
       the checks WS_FAULT_ON_SUCCESSOR flags, which TLC does not run when rebuilding a trace's
       last step), returning its fault code (1 an encoding overflow, 2 an evaluation error, 3 a
       false Assert, 129 a fork past WS_MULT_MAX) and writing its slot to *slot_out, or 0 when every failing build from state
       was such a check. When omitted and overflow_fault reports one after a
       stop, whether Next itself fails during trace rebuild is unknown */
    uint32_t (*overflow_next)(void *ctx, const uint64_t *state, uint32_t *slot_out);
    /* version 15: TLC's error evaluating a CONSTRAINT on the initial state after the last state
       init emits, which stops the run once those states are checked; empty (len 0) when none
       does */
    ws_str init_constraint_error;
    /* version 16: per-check safety-temporal accepting sink node index (UINT32_MAX for none),
       parallel to liveness->checks; empty (len 0) when no check has a safety sink */
    ws_u32_slice live_safety_sinks;
    /* version 17, optional: a second 64-bit hash of the words fingerprint hashes, with a seed
       and mixer unrelated to its, never 0; --fp128 keys on the pair. A model with fingerprint
       and without it runs no --fp128; one without fingerprint needs neither */
    uint64_t (*fingerprint_hi)(void *ctx, const uint64_t *state);
    /* version 18: ordered TLC action index per slot, empty when unavailable */
    ws_u32_slice tlc_action_ids;
    /* version 21, optional: the ordered walk over state, which emits every enabled build in the
       order successors makes them until emit returns nonzero; returns the copies it counted
       through the last build it emitted, saturating at UINT32_MAX. The runner checks each build
       from inside emit. Without it, or without tlc_action_ids, the runner walks successors, whose
       events name no action, and names the action of a trace's steps by traced_successors */
    uint32_t (*traced_ordered)(void *ctx, const uint64_t *state, ws_emit_build emit, void *user);
} ws_model_vtable;

#endif
