//! Which register form holds the values of two, decided from the kinds and sizes alone, and how
//! the members of one universe map to another. `meet.rs` applies each decision to real forms

use super::Kind;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Form {
    Scalar(Kind),
    Handle,
    /// A word over every value of the kind the model names, and how many those are
    Bits(Kind, u32),
    Mask(usize),
    Members(u32),
    Sequence(u32),
    Tuple,
    Record,
    Function,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Join {
    Left,
    Right,
    Members(usize),
    Sequence(u32),
    Structural,
    Incompatible,
}

pub(in crate::pipeline::lower) fn symbol_offset(source: Kind, models: u32) -> Option<u32> {
    match source {
        Kind::Model => Some(0),
        Kind::Str => Some(models),
        Kind::Bool | Kind::Int | Kind::Symbol => None,
    }
}

fn rank<T: Eq>(domain: &[T], value: &T) -> Option<usize> {
    let mut i = 0;
    while i < domain.len() {
        if domain[i] == *value {
            return Some(i);
        }
        i += 1;
    }
    None
}

fn covers<T: Eq>(target: &[T], source: &[T]) -> bool {
    if source.len() > target.len() {
        return false;
    }
    let mut i = 0;
    while i < source.len() {
        if rank(target, &source[i]).is_none() {
            return false;
        }
        i += 1;
    }
    true
}

pub(super) fn masks<T: Eq>(a: &[T], b: &[T]) -> Join {
    if covers(a, b) {
        Join::Left
    } else if covers(b, a) {
        Join::Right
    } else {
        decide(Form::Mask(a.len()), Form::Mask(b.len()), false)
    }
}

pub(super) fn decide(a: Form, b: Form, allow_handle: bool) -> Join {
    use Form::*;
    use Join::{Incompatible, Left, Right, Structural};
    match (a, b) {
        (Handle, _) if allow_handle => Left,
        (_, Handle) if allow_handle => Right,
        (Scalar(x), Scalar(y)) | (Bits(x, _), Bits(y, _)) if x == y => Left,
        (Scalar(Kind::Symbol), Scalar(Kind::Str | Kind::Model)) => Left,
        (Scalar(Kind::Str | Kind::Model), Scalar(Kind::Symbol)) => Right,
        (Members(0), Bits(..) | Mask(_) | Members(_)) => Right,
        (Bits(..) | Mask(_) | Members(_), Members(0)) => Left,
        // a set of strings or of model values is also a set of symbols, which holds them at other
        // positions
        (Bits(Kind::Str | Kind::Model, x), Mask(y))
        | (Mask(y), Bits(Kind::Str | Kind::Model, x)) => Join::Members(y.max(x as usize)),
        (Bits(Kind::Str | Kind::Model, x), Members(y))
        | (Members(y), Bits(Kind::Str | Kind::Model, x)) => Join::Members(x.max(y) as usize),
        (Mask(x), Mask(y)) => Join::Members(x.max(y)),
        (Mask(x), Members(n)) | (Members(n), Mask(x)) => Join::Members(x.max(n as usize)),
        (Members(m), Members(n)) => Join::Members(m.max(n) as usize),
        (Sequence(0), Sequence(_) | Function) => Right,
        (Sequence(_) | Function, Sequence(0)) => Left,
        (Sequence(m), Sequence(n)) => Join::Sequence(m.max(n)),
        (Tuple, Tuple | Sequence(_))
        | (Sequence(_), Tuple)
        | (Record, Record)
        | (Function, Function) => Structural,
        _ => Incompatible,
    }
}

/// Emits each place of `source` with the one `rank` gives its value among those it goes to
pub(in crate::pipeline::lower) fn ranks<T>(
    source: &[T],
    rank: impl Fn(&T) -> Option<usize>,
    mut emit: impl FnMut(usize, usize),
) {
    let mut i = 0;
    while i < source.len() {
        if let Some(j) = rank(&source[i]) {
            emit(i, j);
        }
        i += 1;
    }
}

#[cfg(kani)]
mod proofs;
