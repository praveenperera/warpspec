//! The identifiers a module may use: what Rust, MSL, CUDA C++ and the runner reserve, and how a
//! hint becomes a valid local name

/// Whether `name` is a Rust strict or reserved keyword (through Edition 2024).
pub(crate) fn is_rust_keyword(name: &str) -> bool {
    matches!(
        name,
        "as" | "async"
            | "await"
            | "break"
            | "const"
            | "continue"
            | "crate"
            | "dyn"
            | "else"
            | "enum"
            | "extern"
            | "false"
            | "fn"
            | "for"
            | "gen"
            | "if"
            | "impl"
            | "in"
            | "let"
            | "loop"
            | "match"
            | "mod"
            | "move"
            | "mut"
            | "pub"
            | "ref"
            | "return"
            | "self"
            | "Self"
            | "static"
            | "struct"
            | "super"
            | "trait"
            | "true"
            | "type"
            | "unsafe"
            | "use"
            | "where"
            | "while"
            | "abstract"
            | "become"
            | "box"
            | "do"
            | "final"
            | "macro"
            | "override"
            | "priv"
            | "try"
            | "typeof"
            | "unsized"
            | "virtual"
            | "yield"
            | "_"
    )
}

/// Whether `name` is a valid ASCII Rust identifier and not a Rust keyword.
pub(crate) fn is_valid_ident(name: &str) -> bool {
    let mut bytes = name.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return false;
    }
    if !bytes.all(|b| b.is_ascii_alphanumeric() || b == b'_') {
        return false;
    }
    !is_rust_keyword(name)
}

/// Whether `name` is a reserved top-level model metadata item (`State`, `Sink`, `INIT`,
/// `INVARIANT_NAMES`, etc.) that a function name may not collide with.
pub(crate) fn is_reserved_meta_item(name: &str) -> bool {
    matches!(
        name,
        "W" | "State"
            | "Sink"
            | "INIT"
            | "INIT_GENERATED"
            | "CHECK_DEADLOCK"
            | "INVARIANT_NAMES"
            | "INV_EVAL_ERROR"
            | "INV_OVERFLOW"
            | "VIEW"
            | "INIT_ERROR"
            | "INV_ONE_CODE"
            | "DENSE_KEY_BITS"
            | "INIT_EVAL_ERROR"
            | "INIT_GENERATION"
            | "INIT_CONSTRAINT_ERROR"
            | "INIT_PRUNED"
            | "INIT_AT"
            | "HAS_PRUNED_CHECKS"
            | "PRUNED_PROPERTY"
            | "PRUNED_TRUNCATED"
            | "RT_ONE_WORKER"
            | "RT_PRINTS"
            | "load"
            | "store"
            | "slot_of"
            | "successors_inline"
    )
}

/// Whether `name` is a safety, traced, runtime, or symmetry model hook that must never be
/// defined inside `mod live` / `Live::funcs` (since backends like Cranelift look up optional
/// model hooks across `Module::func`).
pub(crate) fn is_non_live_model_hook(name: &str) -> bool {
    matches!(
        name,
        "successors"
            | "initial_states"
            | "initial_constraint"
            | "initial_view_fault"
            | "invariants_hold"
            | "invariant_failed"
            | "fingerprint"
            | "enabled"
            | "build"
            | "cursor_done"
            | "fault"
            | "pruned"
            | "pruned_var"
            | "init_pruned_var"
            | "rt_start"
            | "canon"
    ) || name
        .strip_prefix("pruned_")
        .is_some_and(|k| !k.is_empty() && k.bytes().all(|b| b.is_ascii_digit()))
}

pub(super) fn sanitize_local_hint(hint: &str) -> String {
    let cleaned: String = hint
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if cleaned.is_empty()
        || !cleaned
            .bytes()
            .next()
            .is_some_and(|b| b.is_ascii_alphabetic() || b == b'_')
        || is_rust_keyword(&cleaned)
        || is_c_reserved(&cleaned)
    {
        format!("v_{cleaned}")
    } else {
        cleaned
    }
}

/// Words that a C-family backend reserves or uses for its own names, which a local may not
/// keep; the IR's local names are safe in C, C++, CUDA and MSL alike
const RESERVED: &[&str] = &[
    "auto",
    "break",
    "case",
    "char",
    "const",
    "constant",
    "continue",
    "default",
    "device",
    "do",
    "double",
    "else",
    "enum",
    "extern",
    "float",
    "for",
    "goto",
    "half",
    "if",
    "inline",
    "int",
    "kernel",
    "long",
    "register",
    "restrict",
    "return",
    "short",
    "signed",
    "sizeof",
    "static",
    "struct",
    "switch",
    "template",
    "thread",
    "threadgroup",
    "typedef",
    "union",
    "unsigned",
    "void",
    "volatile",
    "while",
    "bool",
    "true",
    "false",
    "uint",
    "ulong",
    "uchar",
    "ushort",
    "array",
    "min",
    "max",
    "abs",
    "select",
    "all",
    "any",
    "clamp",
    "mix",
    "step",
    "sign",
    "popcount",
    "ctz",
    "clz",
    "as_type",
    "vec",
    "fragment",
    "vertex",
    "using",
    "namespace",
    "this",
    "new",
    "delete",
    "class",
    "private",
    "public",
    "protected",
    "operator",
    "friend",
    "virtual",
    "explicit",
    "mutable",
    "catch",
    "throw",
    "try",
    "typename",
    "static_cast",
    "const_cast",
    "dynamic_cast",
    "reinterpret_cast",
    "typeid",
    "wchar_t",
    "char8_t",
    "char16_t",
    "char32_t",
    "co_await",
    "co_return",
    "co_yield",
    "concept",
    "consteval",
    "constinit",
    "requires",
    "final",
    "override",
    "import",
    "module",
    "NULL",
    "_Alignas",
    "_Alignof",
    "_Atomic",
    "_Complex",
    "_Generic",
    "_Imaginary",
    "_Noreturn",
    "_Static_assert",
    "_Thread_local",
    "size_t",
    "ptrdiff_t",
    "and",
    "or",
    "not",
    "xor",
    "bitand",
    "bitor",
    "compl",
    "not_eq",
    "and_eq",
    "or_eq",
    "xor_eq",
    "asm",
    "export",
    "nullptr",
    "decltype",
    "alignas",
    "alignof",
    "constexpr",
    "static_assert",
    "noexcept",
    "thread_local",
    "metal",
    "State",
    "S",
    "W",
    "__global__",
    "__device__",
    "__host__",
    "__shared__",
    "__constant__",
    "threadIdx",
    "blockIdx",
    "blockDim",
    "gridDim",
    "warpSize",
    "_Bool",
    "inline_",
    "main",
];

/// Whether `name` is reserved by a C-family backend (C/C++/CUDA/MSL keyword, `ws_` helper
/// prefix, or `m_` global-constant prefix).
pub(crate) fn is_c_reserved(name: &str) -> bool {
    RESERVED.contains(&name) || name.starts_with("ws_") || name.starts_with("m_")
}

/// Reserved visitor index for a pruned value that could not be reconstructed
pub const INVALID_VISIT: u32 = u32::MAX;

/// The shared check body for a one-based invariant index
pub fn invariant_entry(index: usize) -> String {
    format!("check_invariant_{index}")
}
