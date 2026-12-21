//! C helpers over the arena, for models compiled to C or by Cranelift
//!
//! Each helper takes the arena, handles as `u32` ids, and writes its result through an out
//! pointer, returning an [`RtStatus`] code: 0 on success, the error's code otherwise, in
//! which case the out pointer is left alone. Callbacks get the caller's context, a handle
//! and an out pointer, and return 0 or a nonzero status, which the helper returns as
//! [`RtStatus::Callback`]
//!
//! Every helper requires that the arena pointer come from [`warpspec_arena_new`] and not be
//! freed, that out pointers be valid for writes, that array pointers be valid for their
//! lengths (or null with length 0), and that callback pointers be valid. An
//! unknown handle returns an error without writing a result

use std::ffi::c_void;

use crate::arena::InternArena;
use crate::error::{Rt, RtError, RtStatus};
use crate::symmetry::Perm;
use crate::value::{Handle, ModelId, StrId};

/// A callback over one handle: a predicate writes 0 or 1, a map writes a handle
pub type RtCallback = unsafe extern "C" fn(ctx: *mut c_void, h: u32, out: *mut u32) -> i32;

const INVALID: i32 = RtStatus::InvalidArgument as i32;

fn put<T>(out: *mut T, r: Rt<T>) -> i32 {
    match r {
        Ok(v) => {
            if out.is_null() {
                return INVALID;
            }
            // SAFETY: the caller passes an out pointer valid for writes
            unsafe { out.write(v) };
            RtStatus::Ok as i32
        }
        Err(e) => e.status() as i32,
    }
}

/// # Safety
///
/// `p` is null with `n` 0, or valid for `n` reads
unsafe fn slice<'a, T>(p: *const T, n: usize) -> Option<&'a [T]> {
    if n == 0 {
        Some(&[])
    } else if p.is_null() {
        None
    } else {
        // SAFETY: as the caller promises
        Some(unsafe { std::slice::from_raw_parts(p, n) })
    }
}

/// # Safety
///
/// `p` is null with `n` 0, or valid for `n` reads
unsafe fn utf8<'a>(p: *const u8, n: usize) -> Option<&'a str> {
    // SAFETY: as the caller promises
    std::str::from_utf8(unsafe { slice(p, n) }?).ok()
}

fn handles(xs: &[u32]) -> Vec<Handle> {
    xs.iter().map(|&x| Handle(x)).collect()
}

/// Calls a C callback, turning its status into an error
///
/// # Safety
///
/// `cb` is safe to call with `ctx`
unsafe fn call(cb: RtCallback, ctx: *mut c_void, h: Handle) -> Rt<u32> {
    let mut out = 0u32;
    // SAFETY: as the caller promises
    match unsafe { cb(ctx, h.0, &mut out) } {
        0 => Ok(out),
        code => Err(RtError::Callback(code)),
    }
}

/// A new arena with the default configuration; free it with [`warpspec_arena_free`]
#[unsafe(no_mangle)]
pub extern "C" fn warpspec_arena_new() -> *mut InternArena {
    Box::into_raw(Box::new(InternArena::new()))
}

/// Frees an arena from [`warpspec_arena_new`]
///
/// # Safety
///
/// `a` is null or came from [`warpspec_arena_new`], is freed once, and is not used after
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_arena_free(a: *mut InternArena) {
    if !a.is_null() {
        // SAFETY: as the caller promises
        drop(unsafe { Box::from_raw(a) });
    }
}

macro_rules! arena {
    ($a:expr) => {
        // SAFETY: the caller passes a live arena or null
        match unsafe { $a.as_ref() } {
            Some(a) => a,
            None => return INVALID,
        }
    };
}

macro_rules! helper1 {
    ($(#[doc = $doc:literal])* $name:ident, $method:ident) => {
        $(#[doc = $doc])*
        ///
        /// # Safety
        ///
        /// See the module documentation
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(a: *const InternArena, x: u32, out: *mut u32) -> i32 {
            let a = arena!(a);
            put(out, a.$method(Handle(x)).map(|h| h.0))
        }
    };
}

macro_rules! helper2 {
    ($(#[doc = $doc:literal])* $name:ident, $method:ident) => {
        $(#[doc = $doc])*
        ///
        /// # Safety
        ///
        /// See the module documentation
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(
            a: *const InternArena,
            x: u32,
            y: u32,
            out: *mut u32,
        ) -> i32 {
            let a = arena!(a);
            put(out, a.$method(Handle(x), Handle(y)).map(|h| h.0))
        }
    };
}

macro_rules! helper_bool2 {
    ($(#[doc = $doc:literal])* $name:ident, $method:ident) => {
        $(#[doc = $doc])*
        ///
        /// # Safety
        ///
        /// See the module documentation
        #[unsafe(no_mangle)]
        pub unsafe extern "C" fn $name(
            a: *const InternArena,
            x: u32,
            y: u32,
            out: *mut bool,
        ) -> i32 {
            let a = arena!(a);
            put(out, a.$method(Handle(x), Handle(y)))
        }
    };
}

/// `TRUE` or `FALSE`
///
/// # Safety
///
/// See the module documentation
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_intern_bool(
    a: *const InternArena,
    b: bool,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    put(out, a.intern_bool(b).map(Handle::raw))
}

/// An integer; [`RtStatus::IntOverflow`] outside 32 bits
///
/// # Safety
///
/// See the module documentation
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_intern_int(a: *const InternArena, i: i64, out: *mut u32) -> i32 {
    let a = arena!(a);
    put(out, a.intern_int(i).map(|h| h.0))
}

/// The id of a UTF-8 string, for record field names
///
/// # Safety
///
/// See the module documentation; `s` is valid for `len` bytes
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_str_id(
    a: *const InternArena,
    s: *const u8,
    len: usize,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    // SAFETY: as the caller promises
    let Some(s) = (unsafe { utf8(s, len) }) else {
        return INVALID;
    };
    put(out, a.str_id(s).map(|s| s.0))
}

/// A string value from UTF-8 bytes
///
/// # Safety
///
/// See the module documentation; `s` is valid for `len` bytes
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_intern_str(
    a: *const InternArena,
    s: *const u8,
    len: usize,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    // SAFETY: as the caller promises
    let Some(s) = (unsafe { utf8(s, len) }) else {
        return INVALID;
    };
    put(out, a.intern_str(s).map(|h| h.0))
}

/// The model value with this UTF-8 name, numbered when new
///
/// # Safety
///
/// See the module documentation; `name` is valid for `len` bytes
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_intern_model(
    a: *const InternArena,
    name: *const u8,
    len: usize,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    // SAFETY: as the caller promises
    let Some(name) = (unsafe { utf8(name, len) }) else {
        return INVALID;
    };
    put(out, a.intern_model_named(name).map(|h| h.0))
}

/// The set of `n` handles, sorted and deduplicated
///
/// # Safety
///
/// See the module documentation
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_intern_set(
    a: *const InternArena,
    xs: *const u32,
    n: usize,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    // SAFETY: as the caller promises
    let Some(xs) = (unsafe { slice(xs, n) }) else {
        return INVALID;
    };
    put(out, a.intern_set(handles(xs)).map(|h| h.0))
}

/// The sequence of `n` handles
///
/// # Safety
///
/// See the module documentation
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_intern_seq(
    a: *const InternArena,
    xs: *const u32,
    n: usize,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    // SAFETY: as the caller promises
    let Some(xs) = (unsafe { slice(xs, n) }) else {
        return INVALID;
    };
    put(out, a.intern_seq(&handles(xs)).map(|h| h.0))
}

/// The record with `n` fields, names given as string ids from [`warpspec_str_id`]
///
/// # Safety
///
/// See the module documentation
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_intern_record(
    a: *const InternArena,
    names: *const u32,
    vals: *const u32,
    n: usize,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    // SAFETY: as the caller promises
    let (Some(ns), Some(vs)) = (unsafe { slice(names, n) }, unsafe { slice(vals, n) }) else {
        return INVALID;
    };
    let fs = ns
        .iter()
        .zip(vs)
        .map(|(&n, &v)| (StrId(n), Handle(v)))
        .collect();
    put(out, a.intern_record(fs).map(|h| h.0))
}

/// The function with `n` key and value pairs, in canonical form
///
/// # Safety
///
/// See the module documentation
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_intern_func(
    a: *const InternArena,
    keys: *const u32,
    vals: *const u32,
    n: usize,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    // SAFETY: as the caller promises
    let (Some(ks), Some(vs)) = (unsafe { slice(keys, n) }, unsafe { slice(vals, n) }) else {
        return INVALID;
    };
    let kv = ks
        .iter()
        .zip(vs)
        .map(|(&k, &v)| (Handle(k), Handle(v)))
        .collect();
    put(out, a.intern_func(kv).map(|h| h.0))
}

/// `Len(s)`
///
/// # Safety
///
/// See the module documentation
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_rt_len(a: *const InternArena, s: u32, out: *mut i64) -> i32 {
    let a = arena!(a);
    put(out, a.rt_len(Handle(s)).map(|n| n as i64))
}

helper1!(
    /// `Head(s)`
    warpspec_rt_head,
    rt_head
);
helper1!(
    /// `Tail(s)`
    warpspec_rt_tail,
    rt_tail
);
helper2!(
    /// `Append(s, x)`
    warpspec_rt_append,
    rt_append
);
helper2!(
    /// `s \o t`
    warpspec_rt_concat,
    rt_concat
);

/// `SubSeq(s, m, n)`
///
/// # Safety
///
/// See the module documentation
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_rt_subseq(
    a: *const InternArena,
    s: u32,
    m: i64,
    n: i64,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    put(out, a.rt_subseq(Handle(s), m, n).map(|h| h.0))
}

/// `s[i]`, 1-based
///
/// # Safety
///
/// See the module documentation
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_rt_index(
    a: *const InternArena,
    s: u32,
    i: i64,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    put(out, a.rt_index(Handle(s), i).map(|h| h.0))
}

/// `SelectSeq(s, test)`, with `test` writing 0 or 1
///
/// # Safety
///
/// See the module documentation; `test` is safe to call with `ctx`
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_rt_select_seq(
    a: *const InternArena,
    s: u32,
    test: RtCallback,
    ctx: *mut c_void,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    // SAFETY: as the caller promises
    let r = a.rt_select_seq(Handle(s), |x| Ok(unsafe { call(test, ctx, x) }? != 0));
    put(out, r.map(|h| h.0))
}

helper_bool2!(
    /// `x \in s`
    warpspec_rt_mem,
    rt_mem
);
helper2!(
    /// `a \cup b`
    warpspec_rt_union,
    rt_union
);
helper2!(
    /// `a \cap b`
    warpspec_rt_intersect,
    rt_intersect
);
helper2!(
    /// `a \ b`
    warpspec_rt_diff,
    rt_diff
);
helper1!(
    /// `SUBSET s`
    warpspec_rt_subset,
    rt_subset
);
helper1!(
    /// `UNION s`
    warpspec_rt_big_union,
    rt_big_union
);
helper_bool2!(
    /// `a \subseteq b`
    warpspec_rt_is_subseteq,
    rt_is_subseteq
);

/// `Cardinality(s)`
///
/// # Safety
///
/// See the module documentation
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_rt_cardinality(
    a: *const InternArena,
    s: u32,
    out: *mut i64,
) -> i32 {
    let a = arena!(a);
    put(out, a.rt_cardinality(Handle(s)).map(|n| n as i64))
}

/// `{x \in s : p(x)}`, with `p` writing 0 or 1
///
/// # Safety
///
/// See the module documentation; `p` is safe to call with `ctx`
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_rt_filter(
    a: *const InternArena,
    s: u32,
    p: RtCallback,
    ctx: *mut c_void,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    // SAFETY: as the caller promises
    let r = a.rt_filter(Handle(s), |x| Ok(unsafe { call(p, ctx, x) }? != 0));
    put(out, r.map(|h| h.0))
}

/// `{f(x) : x \in s}`, with `f` writing a handle
///
/// # Safety
///
/// See the module documentation; `f` is safe to call with `ctx` and writes handles of
/// this arena
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_rt_map(
    a: *const InternArena,
    s: u32,
    f: RtCallback,
    ctx: *mut c_void,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    // SAFETY: as the caller promises
    let r = a.rt_map(Handle(s), |x| Ok(Handle(unsafe { call(f, ctx, x) }?)));
    put(out, r.map(|h| h.0))
}

helper1!(
    /// `DOMAIN f`
    warpspec_rt_domain,
    rt_domain
);
helper2!(
    /// `f[x]`
    warpspec_rt_apply,
    rt_apply
);
helper2!(
    /// `f @@ g`
    warpspec_rt_func_merge,
    rt_func_merge
);
helper2!(
    /// `x :> v`
    warpspec_rt_override,
    rt_override
);
helper_bool2!(
    /// `a = b`
    warpspec_rt_eq,
    rt_eq
);
helper1!(
    /// `CHOOSE x \in s : TRUE`
    warpspec_rt_choose_min,
    rt_choose_min
);

/// `CHOOSE x \in s : p(x)`, with `p` writing 0 or 1: the least member in TLC's order that
/// satisfies it
///
/// # Safety
///
/// See the module documentation; `p` is safe to call with `ctx`
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_rt_choose(
    a: *const InternArena,
    s: u32,
    p: RtCallback,
    ctx: *mut c_void,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    // SAFETY: as the caller promises
    let r = a.rt_choose(Handle(s), |x| Ok(unsafe { call(p, ctx, x) }? != 0));
    put(out, r.map(|h| h.0))
}

helper2!(
    /// `a + b`; [`RtStatus::IntOverflow`] outside 32 bits
    warpspec_rt_add,
    rt_add
);
helper2!(
    /// `a - b`; [`RtStatus::IntOverflow`] outside 32 bits
    warpspec_rt_sub,
    rt_sub
);
helper2!(
    /// `a * b`; [`RtStatus::IntOverflow`] outside 32 bits
    warpspec_rt_mul,
    rt_mul
);

/// `r.name`, with `name` a string id from [`warpspec_str_id`]
///
/// # Safety
///
/// See the module documentation
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_rt_field(
    a: *const InternArena,
    r: u32,
    name: u32,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    put(out, a.rt_field(Handle(r), StrId(name)).map(|h| h.0))
}

/// `[f EXCEPT ![x] = v]`
///
/// # Safety
///
/// See the module documentation
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_rt_except(
    a: *const InternArena,
    f: u32,
    x: u32,
    v: u32,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    put(
        out,
        a.rt_except(Handle(f), Handle(x), Handle(v)).map(|h| h.0),
    )
}

/// TLC's order: writes -1, 0 or 1
///
/// # Safety
///
/// See the module documentation
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_rt_cmp(
    a: *const InternArena,
    x: u32,
    y: u32,
    out: *mut i32,
) -> i32 {
    let a = arena!(a);
    put(out, a.rt_cmp(Handle(x), Handle(y)).map(|o| o as i32))
}

/// The value as TLC prints it, as UTF-8 without a terminator. Writes the length to `len`;
/// when it exceeds `cap` nothing is copied and [`RtStatus::BufferTooSmall`] is returned
///
/// # Safety
///
/// See the module documentation; `buf` is valid for `cap` bytes of writes
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_rt_fmt_tlc(
    a: *const InternArena,
    h: u32,
    buf: *mut u8,
    cap: usize,
    len: *mut usize,
) -> i32 {
    let a = arena!(a);
    if len.is_null() {
        return INVALID;
    }
    let Ok(s) = a.try_fmt_tlc(Handle(h)) else {
        return INVALID;
    };
    // SAFETY: as the caller promises
    unsafe { len.write(s.len()) };
    if s.len() > cap {
        return RtStatus::BufferTooSmall as i32;
    }
    if !s.is_empty() {
        if buf.is_null() {
            return INVALID;
        }
        // SAFETY: as the caller promises, and `s` fits
        unsafe { std::ptr::copy_nonoverlapping(s.as_ptr(), buf, s.len()) };
    }
    RtStatus::Ok as i32
}

/// The image of `h` under the permutation sending model value `from[i]` to `to[i]`
///
/// # Safety
///
/// See the module documentation
#[unsafe(no_mangle)]
pub unsafe extern "C" fn warpspec_rt_permute_handle(
    a: *const InternArena,
    h: u32,
    from: *const u32,
    to: *const u32,
    n: usize,
    out: *mut u32,
) -> i32 {
    let a = arena!(a);
    // SAFETY: as the caller promises
    let (Some(f), Some(t)) = (unsafe { slice(from, n) }, unsafe { slice(to, n) }) else {
        return INVALID;
    };
    if f.iter()
        .chain(t)
        .any(|&m| a.try_model(ModelId(m)).is_none())
    {
        return INVALID;
    }
    let pairs: Vec<(ModelId, ModelId)> = f
        .iter()
        .zip(t)
        .map(|(&x, &y)| (ModelId(x), ModelId(y)))
        .collect();
    let r = Perm::new(&pairs).and_then(|p| a.rt_permute_handle(Handle(h), &p));
    put(out, r.map(|h| h.0))
}
