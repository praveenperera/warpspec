//! How TLC holds the result of `\cup`, `\cap`, `\` and `UNION` on constant sets
//!
//! TLC combines a set enumeration or an interval (a `Reducible`) with another at once: it
//! compares their members, raising its error on members of kinds it cannot compare, and
//! lists the result into a `ValueVec`, which `-maxSetSize` bounds. Any other combination it
//! keeps lazy (`SetCupValue`, `SetCapValue`, `SetDiffValue`, `UnionValue`), comparing nothing
//! and listing nothing until something normalizes it, so a membership test or an `x' \in`
//! walk never raises either error. The generator lists every constant set alike, so it tells
//! how TLC holds an operand from the value where it is described (`\X`, `SUBSET`, a large
//! interval) and otherwise from how the operand was written

use super::*;

/// The most definitions [`Gen::held_as_written`] reads through to tell how TLC holds a set
const MAX_HELD_DEPTH: u32 = 32;

/// How TLC holds a set, as far as its value or the way it was written tells
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum Held {
    /// A `SetEnumValue`, as an enumeration, a set map or a filter over a `Reducible` gives
    Enum,
    /// An `IntervalValue`
    Interval,
    /// A `SetEnumValue` or an `IntervalValue`, which TLC chooses as it combines them
    Reducible,
    /// A set TLC keeps lazy: `SUBSET`, `\X`, a set of functions or records, a filter over one
    Lazy,
    /// Neither the value nor the syntax tells
    Unknown,
}

impl Held {
    /// Whether TLC holds the set as a `Reducible`, None when that is not known
    fn reducible(self) -> Option<bool> {
        match self {
            Held::Enum | Held::Interval | Held::Reducible => Some(true),
            Held::Lazy => Some(false),
            Held::Unknown => None,
        }
    }
}

/// How TLC builds a constant set operation's result
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) enum SetBuild {
    /// Listed at once from `Reducible` operands: TLC compares their members and bounds the
    /// result by `-maxSetSize`
    Listed,
    /// Kept lazy: TLC compares nothing and bounds nothing until it normalizes the result
    Lazy,
    /// Not a set TLC builds: `a \subseteq b` tests each member of `a` in `b`, comparing them,
    /// with no result to bound
    Tested,
    /// Not known, so a comparison or a bound that fails refuses the spec rather than raise
    /// an error TLC may never raise
    Unknown,
}

impl SetBuild {
    /// How TLC builds `l op r` for operands it holds as `l` and `r`
    pub(super) fn of(op: &str, l: Held, r: Held) -> SetBuild {
        let (l, r) = (l.reducible(), r.reducible());
        match op {
            // SetEnumValue.cup and IntervalValue.cup list only beside another Reducible
            "\\cup" => match (l, r) {
                (Some(true), Some(true)) => SetBuild::Listed,
                (Some(false), _) | (_, Some(false)) => SetBuild::Lazy,
                _ => SetBuild::Unknown,
            },
            // OPCODE_cap takes either Reducible's cap, and a SetCapValue without one
            "\\cap" => match (l, r) {
                (Some(true), _) | (_, Some(true)) => SetBuild::Listed,
                (Some(false), Some(false)) => SetBuild::Lazy,
                _ => SetBuild::Unknown,
            },
            // OPCODE_setdiff takes a Reducible left side's diff, and a SetDiffValue otherwise
            _ => match l {
                Some(true) => SetBuild::Listed,
                Some(false) => SetBuild::Lazy,
                None => SetBuild::Unknown,
            },
        }
    }

    /// The refusal for a comparison or bound TLC raises only when it builds the result listed
    pub(super) fn unknown(op: &str, what: &str) -> String {
        format!(
            "{op} of constant sets {what}, which TLC raises an error for only when it holds both \
             as set enumerations or intervals, which the generator cannot tell here"
        )
    }
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// Keep the domain and its nested function obligations together across shared bounds
    pub(super) fn carried_domain(&self, cx: &Cx, env: &Env<'a>, set: &'a Ast, v: V) -> Carried<V> {
        Carried::new(v, self.materialization(Some(cx), env, set, MAX_HELD_DEPTH))
    }

    /// How TLC holds `v`, as its value tells: a set the generator describes rather than lists
    pub(super) fn value_held(v: &V) -> Held {
        match v {
            V::C(Value::Lazy(s)) if matches!(**s, Lazy::Interval(..)) => Held::Interval,
            // TLC's Permutations lists its functions into a SetEnumValue, as `SetRep::of` says
            V::C(Value::Lazy(s)) if matches!(**s, Lazy::Perms(_)) => Held::Enum,
            V::C(Value::Lazy(_)) => Held::Lazy,
            _ => Held::Unknown,
        }
    }

    /// How TLC holds the set `s` evaluates to, `v`: from the value where it is described, and
    /// from how `s` was written otherwise
    pub(super) fn held_of(&self, env: &Env<'a>, s: &'a Ast, v: &V) -> Held {
        match Self::value_held(v) {
            Held::Unknown => self.held_as_written(env, s, 0),
            h => h,
        }
    }

    /// How TLC holds the set `s` evaluates to, as the way it was written alone tells: a filter
    /// over a set held other than [`Held::Lazy`] TLC builds as it evaluates it
    pub(super) fn held_written(&self, env: &Env<'a>, s: &'a Ast) -> Held {
        self.held_as_written(env, s, 0)
    }

    /// How TLC builds `a op b` for `\cup`, `\cap` or `\`, whose values are `x` and `y`
    pub(super) fn set_build(
        &self,
        env: &Env<'a>,
        op: &str,
        (a, x): (&'a Ast, &V),
        (b, y): (&'a Ast, &V),
    ) -> SetBuild {
        SetBuild::of(op, self.held_of(env, a, x), self.held_of(env, b, y))
    }

    /// How TLC builds `UNION s`: listed at once, deduplicated as it goes, when `s` is a set
    /// enumeration of set enumerations (`UnionValue.union`), and lazy otherwise
    pub(super) fn union_build(&self, env: &Env<'a>, s: &'a Ast) -> SetBuild {
        self.union_build_at(env, s, 0)
    }

    /// How TLC builds `UNION {x : ...}`: a set map is a set enumeration, so as each image
    /// `x` is held
    pub(super) fn image_union_build(&self, env: &Env<'a>, x: &'a Ast) -> SetBuild {
        match self.held_as_written(env, x, 0) {
            Held::Enum => SetBuild::Listed,
            Held::Interval | Held::Lazy => SetBuild::Lazy,
            Held::Reducible | Held::Unknown => SetBuild::Unknown,
        }
    }

    fn union_build_at(&self, env: &Env<'a>, s: &'a Ast, depth: u32) -> SetBuild {
        if depth > MAX_HELD_DEPTH {
            return SetBuild::Unknown;
        }
        match s {
            Ast::SetEnum(xs) => {
                let held: Vec<Held> = xs
                    .iter()
                    .map(|x| self.held_as_written(env, x, depth + 1))
                    .collect();
                if held.iter().all(|h| *h == Held::Enum) {
                    SetBuild::Listed
                } else if held
                    .iter()
                    .any(|h| matches!(h, Held::Interval | Held::Lazy))
                {
                    SetBuild::Lazy
                } else {
                    SetBuild::Unknown
                }
            }
            Ast::Ident(n) => match lookup(env, n) {
                Some(Bind::Lazy(body, benv, _)) => self.union_build_at(benv, body, depth + 1),
                Some(_) => SetBuild::Unknown,
                None => match self.global_def(env, n) {
                    Some(body) => self.union_build_at(&None, body, depth + 1),
                    None => SetBuild::Unknown,
                },
            },
            // UNION of a set TLC holds other than as an enumeration is a UnionValue
            s => match self.held_as_written(env, s, depth + 1) {
                Held::Interval | Held::Lazy => SetBuild::Lazy,
                _ => SetBuild::Unknown,
            },
        }
    }

    /// How TLC holds the set `s` evaluates to, as the way it was written tells
    fn held_as_written(&self, env: &Env<'a>, s: &'a Ast, depth: u32) -> Held {
        if depth > MAX_HELD_DEPTH {
            return Held::Unknown;
        }
        let held = |e: &'a Ast| self.held_as_written(env, e, depth + 1);
        match s {
            Ast::SetEnum(_) | Ast::SetMap(..) => Held::Enum,
            Ast::Bin("..", ..) => Held::Interval,
            // OPCODE_sso lists a Reducible's members that pass into a SetEnumValue
            Ast::SetFilter(b, _) => match held(&b.set) {
                Held::Enum | Held::Interval | Held::Reducible => Held::Enum,
                h => h,
            },
            Ast::Bin(op @ ("\\cup" | "\\cap" | "\\"), a, b) => {
                let (l, r) = (held(a), held(b));
                match SetBuild::of(op, l, r) {
                    SetBuild::Listed if l == Held::Enum && (*op != "\\cup" || r == Held::Enum) => {
                        Held::Enum
                    }
                    SetBuild::Listed => Held::Reducible,
                    SetBuild::Lazy => Held::Lazy,
                    SetBuild::Tested | SetBuild::Unknown => Held::Unknown,
                }
            }
            Ast::Prefix("SUBSET", _) | Ast::Product(_) | Ast::FuncSet(..) | Ast::RecordSet(_) => {
                Held::Lazy
            }
            Ast::Prefix("UNION", y) => match self.union_build_at(env, y, depth + 1) {
                SetBuild::Listed => Held::Enum,
                SetBuild::Lazy => Held::Lazy,
                SetBuild::Tested | SetBuild::Unknown => Held::Unknown,
            },
            Ast::Apply(n, _) if n.strip_prefix(STANDARD).unwrap_or(n) == "Seq" => Held::Lazy,
            // a call of a user operator holds what its body holds, its parameters read
            // through the arguments
            Ast::Apply(n, args) => match self.user_call_from(env, n, args, LazyFrom::Expr) {
                Ok(Some((body, e))) => self.held_as_written(&e, body, depth + 1),
                _ => Held::Unknown,
            },
            Ast::Let(defs, body) => {
                self.held_as_written(&self.bind_let(env, defs), body, depth + 1)
            }
            Ast::Ident(n)
                if matches!(
                    n.strip_prefix(STANDARD).unwrap_or(n),
                    "Nat" | "Int" | "Real" | "STRING"
                ) =>
            {
                Held::Lazy
            }
            Ast::Ident(n) => match lookup(env, n) {
                Some(Bind::Lazy(body, benv, _)) => self.held_as_written(benv, body, depth + 1),
                Some(_) => Held::Unknown,
                None => match self.global_def(env, n) {
                    Some(body) => self.held_as_written(&None, body, depth + 1),
                    None => Held::Unknown,
                },
            },
            _ => Held::Unknown,
        }
    }
}
