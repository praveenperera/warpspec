//! `traced_successors`, which the counterexample kernels call (metal/msl/trace.metal, and
//! cuda/cu/bfs.cuh's `ws_tr_*`): the model's successors with the slot that built each, in MSL
//! or CUDA C++, over the slot functions every generated model has

use crate::Blocker;
use crate::c::Dialect;
use crate::gpu::Kind;
use crate::ir::{ConstVal, Module};
use warpspec_abi::trace_recovery::TraceSlots;

/// `traced_successors` around the build of one slot `k`, which `TRACED` or `TRACED_FAMILY`
/// supply
const TRACED_HEAD: &str = "
template <typename F> @FN@ @U32@ traced_successors(@T@const State& s, @T@F& f) {
    auto m = m_enabled(s);
    @U32@ n = 0u;
    for (@U64@ w = 0ul; w < m_MASK_WORDS; w++) {
        @U64@ b = m[w];
        while (b != 0ul) {
            @U32@ k = @U32@(w) * 64u + ws_trailing_zeros(b);
            b &= b - 1ul;
";
const TRACED_TAIL: &str = "        }
    }
    return n;
}
";
/// One build of slot `k`, reported once per copy TLC counts, as `successors` emits them
const TRACED: &str = "            @CURSOR@ from = ws_fill<@U64@, @FAMW@>(0ul);
            State t = s;
            @U32@ r = m_build(s, t, k);
@BODY@";
/// A family slot builds one successor per value its cursor walks, until the cursor is done;
/// `from` is the value that built the successor, before the build moved the cursor on
const TRACED_FAMILY: &str = "            @CURSOR@ it = ws_fill<@U64@, @FAMW@>(0ul);
            while (true) {
                @CURSOR@ from = it;
                State t = s;
                @U32@ r = m_build(s, t, k, it);
@BODY@                if (m_cursor_done(it)) {
                    break;
                }
            }
";
/// What one build reports: `f.emit(k, t)` per copy of a successor the CONSTRAINT keeps,
/// `f.overflow(k, site)` for a build that left the encoding, with the overflow site its failed
/// check left in the successor's first word, and `f.pruned(k, code, from)` for a pruned
/// successor that fails a check TLC still makes on it (`@PRUNED@`). A count past `MULT_MAX`,
/// which `build` packs as 0, is one copy and an overflow, as `successors` has it, at the
/// host's FORK_SITE where no check failed, and `n` saturates as there
const TRACED_BODY: &str = "            @U32@ j = r >> @COUNT_SHIFT@;
            bool wide = (r & @OUTCOME_MASK@u) != m_DISABLED && j == 0u;
            if (wide) {
                j = 1u;
            }
            if ((r & @OUTCOME_MASK@u) != m_DISABLED) {
                n = n > 0xffffffffu - j ? 0xffffffffu : n + j;
            }
            if ((r & @OUTCOME_MASK@u) == m_BUILT) {
                for (; j > 0u; j--) {
                    f.emit(k, t);
                }
            }
            if ((r & @OUTCOME_MASK@u) == m_OVERFLOW || wide) {
                f.overflow(k, (r & @OUTCOME_MASK@u) == m_OVERFLOW ? t[0] : @FORK_SITE@);
            }
@PRUNED@";
const TRACED_PRUNED: &str = "            if ((r & @OUTCOME_MASK@u) == m_CONSTRAINED) {
                @U32@ code = m_pruned(s, k, from);
                if (code != 0u) {
                    f.pruned(k, code, from);
                }
            }
";

/// The model's successors with the slot that built each, in the order `successors` emits
/// them: `f.emit(k, t)` for each successor `t` slot `k` builds, `f.overflow(k, site)` for each
/// build of slot `k` that left the encoding with the site its failed check left (the Rust
/// `trace::overflows`), and, for a model lowered
/// with its checks on pruned states, `f.pruned(k, code, from)` once for each build of a pruned
/// successor that fails one with `code`, the cursor at `from`; returns what `successors`
/// returns (0 is a deadlock). The kernels hold no copy of the Rust `trace` module, so this is
/// written over the slot functions every generated model has, `enabled` and `build`
/// The model's `FAM`, the words of its widest family cursor, at least 1
fn fam(m: &Module) -> Option<usize> {
    m.consts
        .iter()
        .find_map(|c| match (c.name.as_str(), &c.value) {
            ("FAM", ConstVal::Int(v)) => usize::try_from(*v).ok().map(|v| v.max(1)),
            _ => None,
        })
}

/// The words of the cursor each pruned successor's trace record carries: `FAM` for a model
/// with family slots, else 1. A family model without `FAM` has no traced successors at all
/// (`traced_successors` refuses it), so its 1 is never read
pub(crate) fn cursor_words(m: &Module) -> usize {
    match m.func("cursor_done") {
        Some(_) => fam(m).unwrap_or(1),
        None => 1,
    }
}

pub(crate) fn traced_successors(m: &Module, d: Dialect) -> Result<String, Blocker> {
    m.check_action_slots().map_err(unsupported)?;
    for name in ["enabled", "build"] {
        if m.func(name).is_none() {
            return Err(unsupported(format!("the model has no {name}")));
        }
    }
    let family = m.func("cursor_done").is_some();
    let famw = match (family, fam(m)) {
        (true, Some(f)) => f,
        (true, None) => return Err(unsupported("the model has cursor_done but no FAM".into())),
        // `pruned` takes a one-word cursor in a model without families
        (false, _) => 1,
    };
    let pruned = TraceSlots::from_model(
        m.meta.pruned_checks,
        m.meta.pruned_lowered,
        m.func("pruned").is_some(),
    )
    .map_err(|why| unsupported(why.into()))?
        == TraceSlots::WithPruned;
    let body = TRACED_BODY.replace("@PRUNED@", if pruned { TRACED_PRUNED } else { "" });
    let slot = if family { TRACED_FAMILY } else { TRACED };
    let (t, f, u32_, u64_, cursor) = match d {
        Dialect::Msl => (
            "thread ",
            "inline",
            "uint",
            "ulong",
            format!("array<ulong, {famw}>"),
        ),
        Dialect::Cuda => (
            "",
            "WS_FN",
            "ws_u32",
            "ws_u64",
            format!("ws_array<ws_u64, {famw}>"),
        ),
    };
    let fork_site = match d {
        Dialect::Msl => format!("{:#x}ul", TraceSlots::FORK_SITE),
        Dialect::Cuda => format!("{:#x}ull", TraceSlots::FORK_SITE),
    };
    let (mask, shift) = TraceSlots::PACKING;
    let text = TRACED_HEAD.to_string() + &slot.replace("@BODY@", &body) + TRACED_TAIL;
    Ok(text
        .replace("@CURSOR@", &cursor)
        .replace("@FAMW@", &famw.to_string())
        .replace("@FN@", f)
        .replace("@T@", t)
        .replace("@U32@", u32_)
        .replace("@U64@", u64_)
        .replace("@COUNT_SHIFT@", &shift.to_string())
        .replace("@OUTCOME_MASK@", &mask.to_string())
        .replace("@FORK_SITE@", &fork_site))
}

/// A generated model without the slot functions the trace kernels call, which no generator
/// writes, so it is warpspec's bug rather than the spec's
fn unsupported(why: String) -> Blocker {
    Blocker::new(
        Kind::UnsupportedConstruct,
        format!("the counterexample kernels cannot be lowered: {why}"),
        "none in the spec: report it with the spec",
    )
}
