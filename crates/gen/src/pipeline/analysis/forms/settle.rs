//! Whether an expression gives the same value, held the same way, at every use

use std::cell::Cell;
use std::rc::Rc;

use warpspec_sema::alias::Local;
use warpspec_sema::evaluation::FunctionTarget;
use warpspec_sema::hir::{Bind, BuiltinId, Expr, ExprKind, Literal, PathEl, VarId};
use warpspec_sema::overrides::BagCheck;
use warpspec_sema::startup::ConstantForm;

use super::super::callgraph::kept;
use super::super::{BagCall, BitCall, SearchCall, SearchGives};
use super::calls::{Answer, Question};
use super::class::{SetClass, bound};
use super::scope::Slots;
use super::variables::Given;
use super::{
    Asked, DEPTH, ExceptUpdate, Forms, HeldClass, MAX_REPEATS, Origin, STEPS, ShapeFrames,
};

impl<'a, 'v> Forms<'a, 'v> {
    /// Whether every set and function inside `e` satisfies `asked`
    pub(super) fn settled_as<F: ShapeFrames<'a>>(
        &self,
        asked: Asked,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        self.query_as(asked, |forms| forms.settled(e, frames, depth))
    }

    fn query_as(&self, asked: Asked, query: impl FnOnce(&Self) -> bool) -> bool {
        let forms = Forms {
            asked,
            steps: Cell::new(self.steps.get()),
            calls: self.calls.clone(),
            ..*self
        };
        let res = query(&forms);
        self.steps.set(forms.steps.get());
        res
    }

    /// Asks of a value read from the successor, which TLC may not have fingerprinted yet
    pub(super) fn in_successor(&self, query: impl FnOnce(&Self) -> bool) -> bool {
        let forms = Forms {
            vars: self.vars.fingerprinted(false, false),
            asked: match self.asked {
                Asked::Listable if self.vars.fingerprinted => Asked::Computed,
                asked => asked,
            },
            steps: Cell::new(self.steps.get()),
            calls: Rc::default(),
            ..*self
        };
        let result = query(&forms);
        self.steps.set(forms.steps.get());
        result
    }

    /// A member or subset may be settled even if its enclosing set is lazy
    pub(super) fn given<F: ShapeFrames<'a>>(&self, given: Given, e: &'a Expr, frames: &F) -> bool {
        if matches!(given, Given::Part) && matches!(self.asked, Asked::Graph | Asked::WholeKey) {
            return self.settled_parts(e, frames, DEPTH);
        }
        if self.settled(e, frames, DEPTH) {
            return true;
        }
        if matches!(given, Given::Part) {
            self.steps.set(STEPS);
            return self.settled_parts(e, frames, DEPTH);
        }
        false
    }

    /// Whether the value of `e` and every part of it has what is asked
    pub(super) fn settled<F: ShapeFrames<'a>>(&self, e: &'a Expr, frames: &F, depth: u32) -> bool {
        use BuiltinId as B;
        let Some(next) = self.next(depth) else {
            return false;
        };
        let counted = matches!(self.asked, Asked::Unique | Asked::FewRepeats);
        // startup normalizes the enumerations in a definition's value, but lists no lazy union
        if counted
            && matches!(&e.kind, ExprKind::Call(op, _) if kept(self.input, *op))
            && self.settled_as(Asked::EnumSets, e, frames, next)
        {
            return true;
        }
        if let Some((body, inner)) = self.follow(e, frames) {
            let question = Question::Settled(self.asked);
            let ask = || {
                let settled = |s: &Self| s.settled(body, &inner, next);
                Answer::Holds(self.through_alias(e, body, frames, settled))
            };
            let answer = self.remembered(question, (e, body), frames, next, ask);
            return matches!(answer, Answer::Holds(true));
        }
        let of = |x: &'a Expr| self.settled(x, frames, next);
        let all = |xs: &'a [Expr]| xs.iter().all(&of);
        let tuples = self.asked == Asked::Tuples;
        let built = self.asked == Asked::Built;
        if matches!(self.asked, Asked::Graph | Asked::WholeKey) {
            return self.receiver(e, frames, next);
        }
        let listed = matches!(self.asked, Asked::Listed | Asked::Records);
        let enum_sets = self.asked == Asked::EnumSets;
        let non_interval = matches!(self.asked, Asked::NonInterval | Asked::Alike);
        let class = match self.asked {
            Asked::Without(class) => Some(class),
            _ => None,
        };
        // what TLC computed or listed, which a value that holds no set settles, and so does
        // startup for one it normalized
        let of_sets = !(built || tuples || listed || enum_sets || non_interval || class.is_some());
        let no_record = class == Some(HeldClass::Record);
        let no_tuple = class == Some(HeldClass::Tuple);
        let unfiltered = self.asked == Asked::Unfiltered;
        match &e.kind {
            ExprKind::Lit(_)
            | ExprKind::EvalError(_)
            | ExprKind::And(_)
            | ExprKind::Or(_)
            | ExprKind::Not(_)
            | ExprKind::Implies(..)
            | ExprKind::Equiv(..)
            | ExprKind::Eq(..)
            | ExprKind::Neq(..)
            | ExprKind::In(..)
            | ExprKind::NotIn(..)
            | ExprKind::Quant(..) => true,
            ExprKind::Const(c) => match self.input.startup.cfg.form(*c) {
                ConstantForm::Scalar => true,
                ConstantForm::ScalarSet => true,
                ConstantForm::Listed => matches!(
                    self.asked,
                    Asked::Unique
                        | Asked::FewRepeats
                        | Asked::EmptyReduced
                        | Asked::Computed
                        | Asked::Listable
                        | Asked::Keyed
                        | Asked::Tuples
                        | Asked::Without(_)
                        | Asked::Unfiltered
                ),
                ConstantForm::Unknown => {
                    matches!(
                        self.asked,
                        Asked::Computed
                            | Asked::Listable
                            | Asked::Keyed
                            | Asked::Tuples
                            | Asked::Unfiltered
                    )
                }
            },
            ExprKind::Local(slot)
                if (built || non_interval || class.is_some()) && frames.functionless(*slot) =>
            {
                true
            }
            ExprKind::Local(slot) => match match of_sets {
                true => frames.origin(*slot),
                false => frames.source(*slot),
            } {
                Origin::Unknown => false,
                // startup keeps the value alone, not how TLC holds a sequence or interval in it
                Origin::Settled => of_sets,
                Origin::Constant(props) => match self.asked {
                    Asked::Unique | Asked::FewRepeats | Asked::EmptyReduced => props.enum_sets,
                    Asked::Computed | Asked::Listable | Asked::Keyed | Asked::Unfiltered => true,
                    // a captured scalar cannot contain a lambda
                    Asked::Built | Asked::Graph | Asked::WholeKey => props.listed,
                    Asked::Tuples => false,
                    Asked::Without(_) => props.listed,
                    Asked::Listed | Asked::Records => props.listed,
                    Asked::EnumSets => props.enum_sets,
                    // startup captures no function TLC keeps unbuilt
                    Asked::NonInterval | Asked::Alike => props.non_interval,
                },
                Origin::MemberOf(set, at) => self.settled_parts(set, &at, next),
                Origin::ValueOf(x, at) => self.settled(x, &at, next),
                Origin::PartOf(u, at) => self.settled_after(u.base, u.earlier, &at, next),
                Origin::Parameter(body, i) => !self.holders().lost.contains(&(body, i)),
            },
            ExprKind::Var(v) => self.vars.holds(*v, false, self.asked),
            ExprKind::Primed(v) => self.vars.holds(*v, true, self.asked),
            ExprKind::Fresh(f) => {
                self.vars
                    .holds(VarId::from_index(f.slot as usize), true, self.asked)
            }
            ExprKind::Prime(x) => match self.vars.slots {
                Slots::Stored => self.in_successor(|s| s.settled(x, frames, next)),
                Slots::Primed(..) => false,
                Slots::Witness(witness) => {
                    let shifted = Forms {
                        vars: self.vars.primed(witness),
                        frozen: None,
                        steps: Cell::new(self.steps.get()),
                        calls: Rc::default(),
                        ..*self
                    };
                    let result = shifted.settled(x, frames, next);
                    self.steps.set(shifted.steps.get());
                    result
                }
            },
            ExprKind::If(c, a, b) => match &c.kind {
                ExprKind::Lit(Literal::Bool(true)) => of(a),
                ExprKind::Lit(Literal::Bool(false)) => of(b),
                _ => of(a) && of(b),
            },
            ExprKind::Case(arms, other) => {
                arms.iter().all(|(_, x)| of(x)) && other.as_deref().is_none_or(of)
            }
            ExprKind::SetEnum(xs) => {
                (match self.asked {
                    Asked::Unique => self.distinct_entries(xs),
                    Asked::FewRepeats => xs.len() <= MAX_REPEATS as usize,
                    _ => true,
                }) && all(xs)
            }
            ExprKind::Tuple(xs) => !listed && !no_tuple && all(xs),
            ExprKind::Record(fs) => {
                self.asked != Asked::Listed && !no_record && fs.iter().all(|(_, x)| of(x))
            }
            // TLC lists none of these when it builds one
            ExprKind::Product(xs) => match self.asked {
                // each of a part's repeats is walked with every member of the others
                Asked::FewRepeats => self.settled_as(Asked::Unique, e, frames, next),
                Asked::Unique => all(xs),
                Asked::Without(_) => !no_tuple && all(xs),
                _ => (built || tuples || non_interval || unfiltered) && all(xs),
            },
            ExprKind::RecordSet(fs) => match self.asked {
                Asked::FewRepeats => self.settled_as(Asked::Unique, e, frames, next),
                Asked::Unique => fs.iter().all(|(_, x)| of(x)),
                Asked::Without(_) => !no_record && fs.iter().all(|(_, x)| of(x)),
                _ => {
                    (built || tuples || non_interval || unfiltered) && fs.iter().all(|(_, x)| of(x))
                }
            },
            ExprKind::FuncSet(d, r) => match self.asked {
                Asked::Tuples => self.no_sequence(d) && of(r),
                Asked::Without(class) => {
                    self.keeps_out_of(class, d, frames, next) && of(d) && of(r)
                }
                Asked::NonInterval | Asked::Alike => {
                    self.class(d, frames, next) == SetClass::Enumerated && of(d) && of(r)
                }
                Asked::Built | Asked::Unfiltered => of(d) && of(r),
                Asked::Unique
                | Asked::FewRepeats
                | Asked::EmptyReduced
                | Asked::Computed
                | Asked::Listable
                | Asked::Keyed
                | Asked::Graph
                | Asked::WholeKey
                | Asked::Listed
                | Asked::Records
                | Asked::EnumSets => false,
            },
            ExprKind::Choose(b, _) => self.settled_parts(&b.set, frames, next),
            ExprKind::SetFilter(b, _) => {
                if listed || enum_sets {
                    self.class(&b.set, frames, next).reduces() == Some(true)
                        && self.settled_parts(&b.set, frames, next)
                } else if non_interval
                    || class.is_some()
                    || (self.asked == Asked::Listable && !self.vars.fingerprinted)
                {
                    self.settled_parts(&b.set, frames, next)
                } else {
                    of(&b.set)
                        // a filter repeats no member its set does not
                        && (built
                            || tuples
                            || counted
                            || self.class(&b.set, frames, next).reduces() == Some(true))
                }
            }
            ExprKind::SetMap(body, binds) => {
                !counted && self.settled(body, &bound(frames, binds), next)
            }
            ExprKind::FuncCons(binds, body) => {
                // over a set TLC keeps, the function keeps it as its domain
                let computed = |b: &'a Bind| {
                    self.class(&b.set, frames, next).reduces() == Some(true) && of(&b.set)
                };
                let keys = match self.asked {
                    // DOMAIN gives an unbuilt function's bound, and a built one's distinct keys
                    Asked::Unique | Asked::Unfiltered => binds.iter().all(|b| of(&b.set)),
                    Asked::FewRepeats => match binds.as_slice() {
                        [b] => of(&b.set),
                        _ => (binds.iter())
                            .all(|b| self.settled_as(Asked::Unique, &b.set, frames, next)),
                    },
                    Asked::EmptyReduced => false,
                    Asked::Computed | Asked::Listable | Asked::EnumSets => true,
                    // eager construction uses the actual domain members. A later
                    // application can instead give the body an equal argument
                    Asked::Graph | Asked::WholeKey | Asked::Built => {
                        return self.func_cons_builds(e, binds, frames, next)
                            && binds.iter().all(|b| of(&b.set))
                            && self.settled(body, &bound(frames, binds), next);
                    }
                    // a function of several arguments may give its domain as a product
                    Asked::Keyed => {
                        matches!(binds.as_slice(), [b] if !b.tuple && b.n == 1 && computed(b))
                    }
                    Asked::Tuples => binds.len() > 1 || self.no_sequence(&binds[0].set),
                    Asked::Without(class) => {
                        let keys = match binds.as_slice() {
                            [b] => self.keeps_out_of(class, &b.set, frames, next),
                            // the keys are tuples, and there may be none
                            _ => !matches!(class, HeldClass::Tuple | HeldClass::OnList),
                        };
                        keys && binds.iter().all(|b| of(&b.set))
                    }
                    Asked::Records => false,
                    Asked::Listed => {
                        self.func_cons_builds(e, binds, frames, next)
                            && (binds.len() > 1
                                || self.class(&binds[0].set, frames, next) == SetClass::Enumerated)
                            && binds.iter().all(|b| of(&b.set))
                    }
                    Asked::NonInterval => {
                        binds.len() > 1
                            || matches!(
                                self.class(&binds[0].set, frames, next),
                                SetClass::Enumerated | SetClass::Lazy(_)
                            ) && of(&binds[0].set)
                    }
                    Asked::Alike => {
                        self.func_cons_builds(e, binds, frames, next)
                            && self.settled_as(Asked::NonInterval, e, frames, next)
                            || matches!(binds.as_slice(), [b]
                                if !b.tuple && self.of_one_kind(&b.set, frames, next) && of(&b.set))
                    }
                };
                // an entry may be the key, whose form is the domain's
                let inner = match class {
                    Some(_) => bound(frames, binds),
                    None => binds.iter().fold(frames.clone(), |f, _| f.values()),
                };
                keys && self.settled(body, &inner, next)
            }
            // application sets KeepLazy for the entire receiver, even inside a
            // tuple or record. Field selection passes the current control through
            ExprKind::App(x, args) if built => all(args) && self.entries(x, frames, 1, next),
            ExprKind::Call(op, _) if built => {
                let def = &self.input.program.ops[*op];
                !def.rec_fn && !self.holders().results.contains(&def.body.id())
            }
            ExprKind::CallLocal(slot, _) if built => match frames.local(*slot) {
                Local::Let(d, _) => !self.holders().results.contains(&d.body.id()),
                _ => false,
            },
            ExprKind::App(x, _) => {
                self.under_target(FunctionTarget::KeepLazy, |s| s.settled(x, frames, next))
            }
            ExprKind::Field(x, _) => of(x),
            ExprKind::Except(f, ups) => self.settled_after(f, ups, frames, next),
            ExprKind::Builtin(b, args) => match b {
                B::Plus
                | B::Minus
                | B::Times
                | B::Div
                | B::Mod
                | B::Pow
                | B::Neg
                | B::Lt
                | B::Gt
                | B::Le
                | B::Ge
                | B::Boolean
                | B::Subseteq
                | B::Cardinality
                | B::IsFiniteSet
                | B::Len
                | B::PrintT
                | B::Assert
                | B::TlcSet => true,
                // an integer or a Boolean
                B::Java(_)
                    if BitCall::of(*b, args).is_some() || BagCall::of(*b, args).is_some() =>
                {
                    true
                }
                B::Range => !(listed || enum_sets),
                B::Union => {
                    if listed || enum_sets {
                        self.class(e, frames, next) == SetClass::Enumerated && all(args)
                    } else if non_interval || unfiltered || class.is_some() {
                        all(args)
                    } else {
                        (built || tuples || self.class_of_operands(args, frames, next)) && all(args)
                    }
                }
                // built at once or kept lazily, each walks one operand and keeps some of its
                // entries. A difference walks the left one, an intersection either
                B::SetMinus if counted => of(&args[0]),
                B::Intersect if counted => all(args),
                B::Intersect | B::SetMinus => {
                    if listed || enum_sets || non_interval || class.is_some() {
                        (non_interval
                            || class.is_some()
                            || self.class(e, frames, next) == SetClass::Enumerated)
                            && self.settled_parts(e, frames, next)
                    } else {
                        (built
                            || tuples
                            || unfiltered
                            || self.class_of_operands(args, frames, next))
                            && all(args)
                    }
                }
                B::Head if no_tuple => all(args),
                B::Head | B::Tail | B::Append | B::Concat | B::SubSeq => {
                    !listed && !no_tuple && all(args)
                }
                // every element it keeps is one of the sequence's, whatever its test gives
                B::SelectSeq => !listed && !no_tuple && of(&args[0]),
                _ if let Some(call) = SearchCall::of(*b, args) => match call.gives {
                    SearchGives::Found | SearchGives::Position => true,
                    SearchGives::Rest => !listed && !no_tuple && of(call.sequence),
                },
                B::ColonGt if let Some(class) = class => {
                    self.key_kept_out(class, &args[0], frames) && all(args)
                }
                // it makes an `FcnRcdValue` of a tuple or a record
                B::AtAt if class.is_some() => (no_record || no_tuple) && all(args),
                B::ColonGt | B::AtAt => !tuples && self.asked != Asked::Records && all(args),
                B::Domain if counted => of(&args[0]),
                B::Domain if self.asked == Asked::EmptyReduced => false,
                B::Domain => {
                    if enum_sets {
                        self.domain_class(&args[0], frames, next).class == SetClass::Enumerated
                            && of(&args[0])
                    } else if built || listed || non_interval || unfiltered || class.is_some() {
                        of(&args[0])
                    } else {
                        !tuples && self.settled_as(Asked::Keyed, &args[0], frames, next)
                    }
                }
                // SetToBag lists the members of its set as the domain, with a count of 1
                B::BagMethod(BagCheck::Set) => match self.asked {
                    Asked::Records => false,
                    Asked::Graph | Asked::WholeKey => true,
                    Asked::Tuples => self.no_sequence(&args[0]) && of(&args[0]),
                    Asked::Without(class) => {
                        self.keeps_out_of(class, &args[0], frames, next)
                            && self.settled_parts(&args[0], frames, next)
                    }
                    Asked::Unique
                    | Asked::FewRepeats
                    | Asked::EmptyReduced
                    | Asked::Computed
                    | Asked::Listable
                    | Asked::Keyed
                    | Asked::Built
                    | Asked::Listed
                    | Asked::EnumSets
                    | Asked::NonInterval
                    | Asked::Alike
                    | Asked::Unfiltered => self.settled_parts(&args[0], frames, next),
                },
                // the definition's own body gives a bag operation's result
                B::BagMethod(_) if built => all(&args[..args.len() - 1]),
                B::BagMethod(_) => args.last().is_some_and(of),
                B::Nat | B::IntSet | B::Strings | B::Real | B::ToString | B::JavaTime
                    if built || unfiltered =>
                {
                    true
                }
                B::Permutations | B::TlcEval if built => all(args),
                B::Print if built => args.last().is_some_and(of),
                B::RandomElement if built => self.settled_parts(&args[0], frames, next),
                // UNION keeps the repeats of every set it lists, not of one
                B::BigUnion if self.asked == Asked::FewRepeats => {
                    self.settled_as(Asked::Unique, e, frames, next)
                }
                B::BigUnion => {
                    (built
                        || tuples
                        || non_interval
                        || class.is_some()
                        || unfiltered
                        || self.enumerates_sets(&args[0], frames, next))
                        && of(&args[0])
                }
                B::Permutations if self.asked == Asked::Records => false,
                B::Permutations if let Some(class) = class => {
                    self.keeps_out_of(class, &args[0], frames, next) && of(&args[0])
                }
                B::TlcEval | B::Print if class.is_some() => args.last().is_some_and(of),
                // TLCEval of an enumeration is that one, at most sorted
                B::TlcEval if of_sets => {
                    self.class(&args[0], frames, next).reduces() == Some(true) && of(&args[0])
                }
                B::RandomElement if class.is_some() => self.settled_parts(&args[0], frames, next),
                B::Nat | B::IntSet | B::Strings | B::Real | B::ToString | B::JavaTime
                    if class.is_some() =>
                {
                    true
                }
                B::Permutations if non_interval || listed || enum_sets => args
                    .first()
                    .is_some_and(|x| self.is_empty_enum(x, frames, next)),
                B::Subset if counted || self.asked == Asked::EmptyReduced => of(&args[0]),
                B::Seq if no_tuple => false,
                B::Subset | B::Seq => {
                    (built || tuples || non_interval || unfiltered || class.is_some())
                        && of(&args[0])
                }
                _ => false,
            },
            _ => false,
        }
    }

    /// All parts can come from the base or any completed update, including through `@`
    fn settled_after<F: ShapeFrames<'a>>(
        &self,
        base: &'a Expr,
        updates: &'a [(Vec<PathEl>, Expr)],
        frames: &F,
        depth: u32,
    ) -> bool {
        self.settled(base, frames, depth)
            && ExceptUpdate::walk(base, updates)
                .all(|u| self.settled(u.value, &frames.updated(u), depth))
    }
}

impl<'a> Forms<'a, '_> {
    /// Whether every member of the set `e` is settled, however TLC holds the set itself
    pub(super) fn settled_parts<F: ShapeFrames<'a>>(
        &self,
        e: &'a Expr,
        frames: &F,
        depth: u32,
    ) -> bool {
        let Some(next) = self.next(depth) else {
            return false;
        };
        if let Some((body, inner)) = self.follow(e, frames) {
            return self.through_alias(e, body, frames, |s| s.settled_parts(body, &inner, next));
        }
        let of = |x: &'a Expr| self.settled_parts(x, frames, next);
        if matches!(self.asked, Asked::Graph | Asked::WholeKey)
            && !matches!(
                e.kind,
                ExprKind::SetEnum(_)
                    | ExprKind::SetMap(..)
                    | ExprKind::SetFilter(..)
                    | ExprKind::FuncSet(..)
                    | ExprKind::RecordSet(_)
                    | ExprKind::Product(_)
            )
        {
            return self.settled_as(Asked::Built, e, frames, next)
                || matches!(e.kind, ExprKind::Builtin(_, _))
                    && self.query_as(Asked::Built, |forms| forms.settled_parts(e, frames, next));
        }
        match &e.kind {
            ExprKind::SetEnum(xs)
                if matches!(
                    self.asked,
                    Asked::Graph | Asked::WholeKey | Asked::Unique | Asked::FewRepeats
                ) =>
            {
                xs.iter().all(|x| self.settled(x, frames, next))
            }
            ExprKind::SetMap(body, binds)
                if matches!(
                    self.asked,
                    Asked::Graph | Asked::WholeKey | Asked::Unique | Asked::FewRepeats
                ) =>
            {
                self.settled(body, &bound(frames, binds), next)
            }
            ExprKind::RecordSet(_) | ExprKind::Product(_)
                if matches!(self.asked, Asked::Graph | Asked::WholeKey) =>
            {
                true
            }
            ExprKind::FuncSet(d, r) => {
                let keys = match self.asked {
                    Asked::EmptyReduced => false,
                    // each function in it is built on the distinct members of the domain
                    Asked::Unique | Asked::FewRepeats | Asked::Unfiltered => of(d),
                    Asked::Computed | Asked::Listable | Asked::EnumSets => true,
                    Asked::Keyed | Asked::Built => of(d),
                    Asked::Graph | Asked::WholeKey => return true,
                    Asked::Tuples => self.no_sequence(d),
                    Asked::Without(class) => self.keeps_out_of(class, d, frames, next) && of(d),
                    Asked::Listed => self.class(d, frames, next) == SetClass::Enumerated && of(d),
                    Asked::Records => false,
                    Asked::NonInterval | Asked::Alike => {
                        matches!(
                            self.class(d, frames, next),
                            SetClass::Enumerated | SetClass::Lazy(_)
                        ) && of(d)
                    }
                };
                keys && of(r)
            }
            ExprKind::RecordSet(fs) => {
                !matches!(
                    self.asked,
                    Asked::Listed | Asked::Without(HeldClass::Record)
                ) && fs.iter().all(|(_, x)| of(x))
            }
            ExprKind::Product(xs) => {
                !matches!(
                    self.asked,
                    Asked::Listed | Asked::Records | Asked::Without(HeldClass::Tuple)
                ) && xs.iter().all(of)
            }
            ExprKind::SetFilter(b, _) => of(&b.set),
            ExprKind::Builtin(b, args) => match (b, args.as_slice()) {
                (BuiltinId::Nat | BuiltinId::IntSet | BuiltinId::Strings | BuiltinId::Range, _) => {
                    true
                }
                (BuiltinId::Subset, [x]) => of(x),
                (BuiltinId::Seq, [x]) => {
                    !matches!(
                        self.asked,
                        Asked::Listed | Asked::Records | Asked::Without(HeldClass::Tuple)
                    ) && of(x)
                }
                (BuiltinId::Union, [a, b]) => of(a) && of(b),
                (BuiltinId::Intersect, [a, b]) => {
                    self.intersection_sources(a, b, frames, next).all(of)
                }
                (BuiltinId::SetMinus, [a, _]) => of(a),
                _ => self.settled(e, frames, next),
            },
            _ => self.settled(e, frames, next),
        }
    }
}
