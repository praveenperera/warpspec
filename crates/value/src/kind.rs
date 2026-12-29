//! Shared TLC value-kind comparison table (`Top`, `Clash`), set representation lattice
//! (`SetRep`), and canonical enumeration bounds.

/// TLC's default `-maxSetSize` bound (`TLCGlobals.setBound`) on constructed enumerated sets.
pub const DEFAULT_MAX_SET_SIZE: u64 = 1_000_000;

/// The capacity a TLC `ValueVec` starts at, which it fills without checking `-maxSetSize`
pub const VALUE_VEC_INITIAL: u64 = 10;

/// The most entries one growing TLC `ValueVec` holds before TLC raises its set-size error:
/// it starts at [`VALUE_VEC_INITIAL`] and checks `-maxSetSize` only when it grows past its
/// capacity, so it holds `max(10, max_set_size)`. A vector TLC preallocates to its final size
/// (a set literal, a powerset) never grows and is never checked
pub fn value_vec_limit(max_set_size: u64) -> u64 {
    crate::entries::Allocation::Growing
        .start()
        .limit(max_set_size)
}

/// The most members a lazy set may list during dynamic evaluation.
pub const LIST_LIMIT: u64 = 1 << 22;

/// The most elements a set may have for its `SUBSET` to be enumerated.
pub const MAX_SUBSET_BASE: usize = 20;

/// The most elements a set may have for its `SUBSET` to be held listed rather than symbolic.
pub const LISTED_SUBSET_BASE: usize = 12;

/// The most members a described finite function, record, or tuple set may have to be listed.
pub const MAX_LISTED: u128 = 1 << 24;

/// A value's kind, as TLC's equality tells kinds apart: tuples, records and functions are all
/// functions to it, and a model value is typed by [`warpspec_sema::model_type`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Top {
    Int,
    Bool,
    Str,
    Model(Option<char>),
    Fcn,
    Set,
    /// TLC's `Any`, which compares with no value but a model value.
    Any,
}

/// What TLC's `=` makes of two values that it does not compare by value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Clash {
    /// An untyped model value is unequal to any value of another kind.
    Unequal,
    /// TLC stops on comparing any other two kinds, or two differently typed model values.
    Error,
}

/// What TLC's comparison makes of values of kinds `a` and `b`; `None` when it compares them by
/// value.
#[inline]
pub fn clash(a: Top, b: Top) -> Option<Clash> {
    match (a, b) {
        // `Any = m` is false for any model value and so is `m = Any` for an untyped one,
        // where `a_X = Any` stops on a typed one, and Any stops on itself.
        (Top::Any, Top::Model(_)) | (Top::Model(None), Top::Any) => Some(Clash::Unequal),
        (Top::Any, _) | (_, Top::Any) => Some(Clash::Error),
        (Top::Model(None), Top::Model(_)) | (Top::Model(_), Top::Model(None)) => None,
        (Top::Model(Some(x)), Top::Model(Some(y))) => (x != y).then_some(Clash::Error),
        (Top::Model(None), _) | (_, Top::Model(None)) => Some(Clash::Unequal),
        (x, y) => (x != y).then_some(Clash::Error),
    }
}

/// How TLC holds a set, which the value alone does not show: a listed set may be a
/// `SetEnumValue`, an `IntervalValue`, or a set TLC keeps lazily, such as a small `SUBSET`. It
/// decides how `\cup` joins two sets (`OPCODE_cup`) and how a function built on the set looks a
/// key up (`FcnRcdValue` on an interval or listed).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SetRep {
    /// `a..b`, an `IntervalValue`.
    Interval,
    /// A literal, a set map, a filter or a `\cap` or `\` of a reducible set, or a union of two
    /// reducible sets: a `SetEnumValue`.
    Enum,
    /// Either a `SetEnumValue` or an `IntervalValue`, both of which are reducible.
    EnumOrInterval,
    /// Any other set, such as `SUBSET`, a product, a function or record set, or a union with a
    /// lazy part, which TLC tests with the set's own membership test.
    Lazy,
}

/// Values whose TLC set representation (`SetRep`) can be queried statically or dynamically.
pub trait HasSetRep {
    fn set_rep(&self) -> SetRep;
}

impl SetRep {
    /// Returns the TLC set representation of any value implementing [`HasSetRep`].
    #[inline]
    pub fn of<T: HasSetRep + ?Sized>(v: &T) -> SetRep {
        v.set_rep()
    }

    /// Whether TLC merges this set with another reducible one in a union (`Reducible`).
    #[inline]
    pub fn reducible(self) -> bool {
        matches!(
            self,
            SetRep::Interval | SetRep::Enum | SetRep::EnumOrInterval
        )
    }

    /// Joins two set representations when a branch may take either; `None` if one may be lazy
    /// while the other is reducible.
    #[inline]
    pub fn join(self, other: SetRep) -> Option<SetRep> {
        match (self, other) {
            (a, b) if a == b => Some(a),
            (a, b) if a.reducible() && b.reducible() => Some(SetRep::EnumOrInterval),
            _ => None,
        }
    }

    /// The representation of `a \cup b`: TLC merges two reducible sets into a literal, unless
    /// the left one is empty, which gives the right one itself, and holds a union with a lazy
    /// operand lazily (an empty reducible operand gives the lazy one itself). `None` where an
    /// operand's representation is not known.
    #[inline]
    pub fn cup(a: Option<SetRep>, a_empty: Option<bool>, b: Option<SetRep>) -> Option<SetRep> {
        match (a?, b?) {
            (a, SetRep::Enum) if a.reducible() => Some(SetRep::Enum),
            (a, b) if a.reducible() && b.reducible() => Some(match a_empty {
                Some(true) => b,
                Some(false) => SetRep::Enum,
                None => SetRep::EnumOrInterval,
            }),
            _ => Some(SetRep::Lazy),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn clash_matches_tlc_model_and_any_rules() {
        assert_eq!(clash(Top::Int, Top::Int), None);
        assert_eq!(clash(Top::Int, Top::Str), Some(Clash::Error));
        assert_eq!(clash(Top::Model(None), Top::Int), Some(Clash::Unequal));
        assert_eq!(clash(Top::Int, Top::Model(None)), Some(Clash::Unequal));
        assert_eq!(clash(Top::Model(Some('a')), Top::Int), Some(Clash::Error));
        assert_eq!(clash(Top::Model(Some('a')), Top::Model(Some('a'))), None);
        assert_eq!(
            clash(Top::Model(Some('a')), Top::Model(Some('b'))),
            Some(Clash::Error)
        );
        assert_eq!(clash(Top::Model(None), Top::Model(Some('a'))), None);
        assert_eq!(clash(Top::Any, Top::Model(Some('a'))), Some(Clash::Unequal));
        assert_eq!(clash(Top::Model(Some('a')), Top::Any), Some(Clash::Error));
        assert_eq!(clash(Top::Model(None), Top::Any), Some(Clash::Unequal));
        assert_eq!(clash(Top::Any, Top::Any), Some(Clash::Error));
    }

    #[test]
    fn set_rep_join_and_cup_follow_tlc_reducible_rules() {
        assert_eq!(
            SetRep::Interval.join(SetRep::Enum),
            Some(SetRep::EnumOrInterval)
        );
        assert_eq!(SetRep::Interval.join(SetRep::Lazy), None);
        assert_eq!(
            SetRep::cup(Some(SetRep::Interval), Some(false), Some(SetRep::Interval)),
            Some(SetRep::Enum)
        );
        assert_eq!(
            SetRep::cup(Some(SetRep::Interval), Some(true), Some(SetRep::Interval)),
            Some(SetRep::Interval)
        );
        assert_eq!(
            SetRep::cup(Some(SetRep::Enum), Some(false), Some(SetRep::Lazy)),
            Some(SetRep::Lazy)
        );
    }
}
