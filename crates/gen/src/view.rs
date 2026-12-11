//! TLC's `-view`: each counterexample state printed as the cfg's VIEW of it rather than its
//! variables (`TLCStateMut.toString`)
//!
//! TLC prints the VIEW's value through its body (`OpApplNode.toString(IValue)`): a tuple with
//! as many elements as the body has parameters (SANY's `allParams`, the constants and
//! variables it reads, directly or through the definitions it uses) prints one line
//! `/\ p = v` per parameter, the parameters in the order of the variables, the tuple's
//! elements in its own order; any other value, and any value of a body that is no operator
//! application, such as a LET, prints as itself on one line, without the newline that ends a
//! state's lines, so no blank line follows it
//!
//! TLC orders the parameters in a set that holds one of those that are not variables, the
//! first SANY's hash set of them yields, which follows each node's unique id, which warpspec
//! does not know: with one such parameter the lines are known, and with more a tuple printed
//! per parameter is refused. TLC prints the value as it evaluated it, unnormalized, so a
//! record the body builds lists its fields as the body does, through the definitions it
//! calls, while a state variable's value prints normalized, as fingerprinting it normalized
//! it. A record whose order the body does not show, and a tuple whose class (TLC's
//! `TupleValue` or a function over `1..n`) it does not show, are refused rather than printed
//! some other way, and the CLI then stops rather than print the state's variables

use std::collections::BTreeMap;
use std::rc::Rc;

use serde_json::{Value, json};
use warpspec_syntax::lower::{Ast, Def};

use crate::alias::{Aliased, FirstStop, const_bool, first_stop, fold, print};
use crate::const_eval::to_tlc_string;
use crate::cv::CV;
use crate::stage::{Cx, Gen, Unreadable, V};

/// The cfg's VIEW, as `-view` prints a state through it
pub struct View {
    name: String,
    def: Rc<Def>,
    /// The body's parameters as TLC orders them for the lines it prints: the variables in
    /// their order, after the other parameters, which share one place, which one of them
    /// takes when there are several being unknown (`Err` with them)
    lines: Result<Vec<String>, Vec<String>>,
    /// How many parameters the body has, which a tuple's length is compared with
    params: usize,
}

impl View {
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The VIEW `name`, whose definition as its module wrote it is `def`, with SANY's
    /// parameters of its body `all_params`; `vars` are the spec's variables in order
    pub fn new(name: &str, def: Rc<Def>, all_params: &[String], vars: &[String]) -> Self {
        // TLC sorts them in a set ordered by each name's variable index, which is -1 for any
        // other name, so the set keeps one of those, the first its hash set yields
        let mut ranked: Vec<(Option<usize>, &String)> = all_params
            .iter()
            .map(|p| (vars.iter().position(|v| v == p), p))
            .collect();
        ranked.sort_by_key(|(at, _)| *at);
        let others: Vec<String> = (ranked.iter())
            .filter(|(at, _)| at.is_none())
            .map(|(_, p)| (*p).clone())
            .collect();
        ranked.dedup_by_key(|(at, _)| *at);
        Self {
            name: name.to_string(),
            def,
            lines: match others.len() {
                0 | 1 => Ok(ranked.into_iter().map(|(_, p)| p.clone()).collect()),
                _ => Err(others),
            },
            params: all_params.len(),
        }
    }

    /// The VIEW of `state` as `--eval-alias` reports it under `-view`: the state's text; for
    /// a state whose VIEW fails to evaluate, TLC's error (`kind` "eval_error"), where TLC
    /// stops printing the trace; and for a state it cannot print, why (`kind` "refused"),
    /// which then prints its variables
    pub fn step(&self, g: &Gen, state: &[(String, CV)]) -> Value {
        let raw = |m: &str| {
            let refused = Aliased::Refused(m.to_string());
            print(&refused, state)
                .expect("a state's variables print")
                .text
        };
        match self.text(g, state) {
            Ok(text) => json!({"kind": "view", "text": text}),
            Err(Unprinted::Fails(m)) => {
                json!({"kind": "eval_error", "message": m, "text": raw(&m)})
            }
            Err(Unprinted::Refused(m)) => json!({"kind": "refused", "message": m, "text": raw(&m)}),
        }
    }

    fn text(&self, g: &Gen, state: &[(String, CV)]) -> Result<String, Unprinted> {
        // each variable read as the model read it, its sets held as TLC holds them; the VIEW
        // refuses where it reads one whose places the model's reps do not follow
        let (over, now) = g.read_printed_state(state.iter().map(|(k, v)| (k, v)));
        let over = Rc::new(over);
        let unreadable = Rc::new(Unreadable {
            now,
            next: BTreeMap::new(),
        });
        let v = self.eval(g, &over, &unreadable)?;
        let body = &self.def.body;
        let p = Printer {
            g,
            over,
            unreadable,
        };
        let unordered = || {
            Unprinted::Refused(format!(
                "-view: VIEW {} gives a record whose fields TLC lists in the order it built them, which warpspec does not know",
                self.name
            ))
        };
        match &v {
            // a LET is no operator application, whose value TLC prints as itself; a function
            // over `1..n` (normalized to CV::Tup) is a TLC function value rather than a
            // TupleValue, so TLC prints it whole on one line too
            CV::Tup(xs) if xs.len() == self.params && !matches!(body, Ast::Let(..)) => {
                match p.is_tuple(body, &[], 0) {
                    Some(true) => {
                        let lines = self.lines.as_ref().map_err(|others| {
                            Unprinted::Refused(format!(
                                "-view: VIEW {} reads the constants {}, and which of them TLC names on its first line follows SANY's internal ids, which warpspec does not know",
                                self.name,
                                others.join(", ")
                            ))
                        })?;
                        let mut text = String::new();
                        for (i, (name, x)) in lines.iter().zip(xs).enumerate() {
                            let x = match p.element(body, i) {
                                Some((e, scope)) => p.printed(&e, &scope, x, 0),
                                None => normalized(x),
                            };
                            text.push_str(&format!("/\\ {name} = {}\n", x.ok_or_else(unordered)?));
                        }
                        Ok(text)
                    }
                    Some(false) => p.printed(body, &[], &v, 0).ok_or_else(unordered),
                    None => Err(Unprinted::Refused(format!(
                        "-view: VIEW {} evaluates to a sequence of {} elements, and whether TLC produces a tuple or a function value is not known",
                        self.name, self.params
                    ))),
                }
            }
            _ => p.printed(body, &[], &v, 0).ok_or_else(unordered),
        }
    }

    fn eval(
        &self,
        g: &Gen,
        over: &Rc<BTreeMap<String, V>>,
        unreadable: &Rc<Unreadable>,
    ) -> Result<CV, Unprinted> {
        let name = &self.name;
        let cannot =
            |why: &str| Unprinted::Refused(format!("-view: VIEW {name} cannot be printed: {why}"));
        let mut cx = Cx {
            over: Some(over.clone()),
            unreadable: unreadable.clone(),
            ..Default::default()
        };
        let v = g.ev(&mut cx, &None, &self.def.body);
        // a check that stops the evaluation comes before the value or later error the staging
        // went on to
        match first_stop(&cx.checks) {
            Some(FirstStop::Placeholder(c)) => {
                return Err(cannot(&format!(
                    "the model stops on its own limit evaluating it, past which TLC's value is unknown: {c}"
                )));
            }
            Some(FirstStop::Raises(_) | FirstStop::Unsure(_)) => {
                return Err(cannot(
                    "evaluating it fails or depends on more than the state, where TLC's printing stops",
                ));
            }
            None => {}
        }
        let v = v.map_err(|m| match crate::cv::eval_message(&m) {
            Some(m) => Unprinted::Fails(m.to_string()),
            None => cannot(&m),
        })?;
        if let Some(m) = cx.failed.take() {
            return Err(Unprinted::Fails(m));
        }
        if !cx
            .checks
            .iter()
            .all(|(code, _)| const_bool(code.code()) == Some(true))
        {
            return Err(cannot(
                "evaluating it fails or depends on more than the state, where TLC's printing stops",
            ));
        }
        // a set read from a variable is its members, as the trace prints it
        fold(v).ok_or_else(|| cannot("its value depends on more than the state's variables"))
    }
}

/// Why a state does not print through the VIEW
enum Unprinted {
    /// Evaluating it fails with TLC's error, which stops TLC printing the trace there
    Fails(String),
    /// The generator cannot evaluate it, for this reason, where TLC would
    Refused(String),
}

/// How deep [`printed`] follows definitions, past which a value prints normalized
const PRINT_DEPTH: usize = 32;

/// The definition `name` names, past the cfg's substitution, when it takes no parameters
fn def_body<'a>(g: &Gen<'a>, name: &str) -> Option<&'a Ast> {
    let name = g.subst.get(name).map_or(name, String::as_str);
    g.defs
        .get(name)
        .filter(|d| d.params.is_empty())
        .map(|d| &d.body)
}

/// The body of operator `n`, which `scope` or the module defines, applied to `args` written
/// in `scope`, and the definitions it sees: its parameters stand for the arguments, each
/// read where the definitions before it are, as a LET's are. None for one that takes an
/// operator, or where binding a parameter would capture a name a later argument reads
fn applied(g: &Gen, scope: &[Rc<Def>], n: &str, args: &[Ast]) -> Option<(Ast, Vec<Rc<Def>>)> {
    // a LET's own definitions shadow the module's, and see the LET's earlier ones
    let (d, mut inner): (&Def, Vec<Rc<Def>>) = match scope.iter().rev().position(|d| d.name == n) {
        Some(back) => {
            let at = scope.len() - 1 - back;
            (&scope[at], scope[..at].to_vec())
        }
        None => (g.defs.get(g.resolved(n))?, Vec::new()),
    };
    if d.params.len() != args.len() || d.op_arity.iter().any(|a| *a > 0) {
        return None;
    }
    // parameter `j`'s argument, and the caller's definitions it is read with, see the
    // parameters bound before it
    let captured = (1..d.params.len()).any(|j| {
        d.params[..j].iter().any(|q| {
            crate::pinst::mentions(&args[j], q)
                || scope.iter().any(|s| crate::pinst::mentions(&s.body, q))
        })
    });
    if captured {
        return None;
    }
    for (p, a) in d.params.iter().zip(args) {
        let body = match scope {
            [] => a.clone(),
            _ => Ast::Let(scope.to_vec(), Box::new(a.clone())),
        };
        inner.push(Rc::new(Def {
            name: p.clone(),
            params: Vec::new(),
            op_arity: Vec::new(),
            body,
        }));
    }
    Some((d.body.clone(), inner))
}

/// The definition `n` in `scope`, the innermost, with the definitions before it, which its
/// body sees, as a LET's definition does not see itself or those after it
fn before<'s>(scope: &'s [Rc<Def>], n: &str) -> Option<(&'s Def, &'s [Rc<Def>])> {
    let at = scope.iter().rposition(|d| d.name == n)?;
    Some((&scope[at], &scope[..at]))
}

/// `v` normalized, as TLC prints it whatever order it built it in: when no record in it has
/// more than one field, whose order TLC prints as it built the record. None otherwise
fn normalized(v: &CV) -> Option<String> {
    fn ordered(v: &CV) -> bool {
        match v {
            CV::Rec(fs) => fs.len() > 1 || fs.iter().any(|(_, x)| ordered(x)),
            CV::Tup(xs) | CV::Set(xs) => xs.iter().any(ordered),
            CV::Fun(kv) => kv.iter().any(|(k, x)| ordered(k) || ordered(x)),
            CV::Sym(_) | CV::Bool(_) | CV::Int(_) | CV::Str(_) | CV::Model(_) => false,
        }
    }
    (!ordered(v)).then(|| to_tlc_string(v))
}

/// What prints a VIEW's value over one state as TLC evaluated it
struct Printer<'g, 'a> {
    g: &'g Gen<'a>,
    over: Rc<BTreeMap<String, V>>,
    unreadable: Rc<Unreadable>,
}

impl Printer<'_, '_> {
    /// The expression of element `i` of the tuple `body` builds, when it builds one, through
    /// the definitions, LETs and branches TLC evaluated, and the definitions it sees
    fn element(&self, body: &Ast, i: usize) -> Option<(Ast, Vec<Rc<Def>>)> {
        self.element_in(body, &[], i)
    }

    fn element_in(&self, body: &Ast, scope: &[Rc<Def>], i: usize) -> Option<(Ast, Vec<Rc<Def>>)> {
        let (mut body, mut scope) = (body.clone(), scope.to_vec());
        for _ in 0..PRINT_DEPTH {
            (body, scope) = match &body {
                Ast::Tuple(es) => return Some((es.get(i)?.clone(), scope)),
                // a LET's own definitions shadow the module's
                Ast::Ident(n) => match before(&scope, n) {
                    Some((d, outer)) if d.params.is_empty() => (d.body.clone(), outer.to_vec()),
                    Some(_) => return None,
                    None => (def_body(self.g, n)?.clone(), Vec::new()),
                },
                Ast::Apply(n, args) => applied(self.g, &scope, n, args)?,
                Ast::Let(defs, b) => {
                    let inner = scope.iter().chain(defs).cloned().collect();
                    ((**b).clone(), inner)
                }
                Ast::If(c, t, e) => match self.holds(&scope, c)? {
                    true => ((**t).clone(), scope),
                    false => ((**e).clone(), scope),
                },
                // TLC takes the first arm whose guard holds, else OTHER
                Ast::Case(arms, other) => {
                    let mut taken = None;
                    for (guard, arm) in arms {
                        if self.holds(&scope, guard)? {
                            taken = Some(arm.clone());
                            break;
                        }
                    }
                    (taken.or_else(|| other.as_deref().cloned())?, scope)
                }
                _ => return None,
            };
        }
        None
    }

    /// Whether `body` evaluates to a TLC `TupleValue` (as opposed to a function value whose
    /// domain happens to be `1..n`, which TLC prints whole rather than per-parameter under
    /// `-view`), through definitions, LETs and branches; `None` when indeterminate
    fn is_tuple(&self, body: &Ast, scope: &[Rc<Def>], depth: usize) -> Option<bool> {
        if depth > PRINT_DEPTH {
            return None;
        }
        let next = |b: &Ast, sc: &[Rc<Def>]| self.is_tuple(b, sc, depth + 1);
        match body {
            Ast::Tuple(_) | Ast::Bin("\\o" | "\\circ", ..) => Some(true),
            Ast::FuncCons(..) | Ast::Bin(":>" | "@@", ..) => Some(false),
            Ast::Except(base, _) => next(base, scope),
            Ast::Ident(n) => {
                if let Some((d, outer)) = before(scope, n) {
                    return match d.params.is_empty() {
                        true => next(&d.body, outer),
                        false => None,
                    };
                }
                if let Some(b) = def_body(self.g, n) {
                    return next(b, &[]);
                }
                // a cfg constant whose value is a tuple was written `<<...>>`
                if self.g.consts.contains_key(n) {
                    return Some(true);
                }
                None
            }
            Ast::Apply(n, args) => match applied(self.g, scope, n, args) {
                Some((b, inner)) => next(&b, &inner),
                None => match n.as_str() {
                    "Append" | "Tail" | "SubSeq" | "SelectSeq" | "SortSeq" => Some(true),
                    "Head" => {
                        let [seq] = args.as_slice() else {
                            return None;
                        };
                        let (e, sc) = self.element_in(seq, scope, 0)?;
                        next(&e, &sc)
                    }
                    _ => None,
                },
            },
            Ast::Let(defs, b) => {
                let inner: Vec<Rc<Def>> = scope.iter().chain(defs).cloned().collect();
                next(b, &inner)
            }
            Ast::If(c, t, e) => match self.holds(scope, c)? {
                true => next(t, scope),
                false => next(e, scope),
            },
            Ast::Case(arms, other) => {
                for (guard, arm) in arms {
                    if self.holds(scope, guard)? {
                        return next(arm, scope);
                    }
                }
                next(other.as_deref()?, scope)
            }
            Ast::Choose(bound, _) => self.set_elements_are_tuples(&bound.set, scope, depth + 1),
            Ast::App(f, _) => match f.as_ref() {
                Ast::FuncCons(_, body) => next(body, scope),
                _ => None,
            },
            _ => None,
        }
    }

    /// Whether every element of set expression `set` is a TLC `TupleValue` (`Some(true)`) or
    /// a non-tuple function value (`Some(false)`)
    fn set_elements_are_tuples(&self, set: &Ast, scope: &[Rc<Def>], depth: usize) -> Option<bool> {
        if depth > PRINT_DEPTH {
            return None;
        }
        match set {
            Ast::Product(_) => Some(true),
            Ast::FuncSet(..) => Some(false),
            Ast::SetEnum(es) if !es.is_empty() => {
                let first = self.is_tuple(&es[0], scope, depth + 1)?;
                es[1..]
                    .iter()
                    .all(|e| self.is_tuple(e, scope, depth + 1) == Some(first))
                    .then_some(first)
            }
            Ast::SetFilter(bound, _) => self.set_elements_are_tuples(&bound.set, scope, depth + 1),
            Ast::SetMap(e, _) => self.is_tuple(e, scope, depth + 1),
            Ast::Apply(n, _) if n == "Seq" => Some(true),
            Ast::Ident(n) => {
                if let Some((d, outer)) = before(scope, n) {
                    return match d.params.is_empty() {
                        true => self.set_elements_are_tuples(&d.body, outer, depth + 1),
                        false => None,
                    };
                }
                let b = def_body(self.g, n)?;
                self.set_elements_are_tuples(b, &[], depth + 1)
            }
            _ => None,
        }
    }

    /// `v`, the value of `body`, as TLC prints it without normalizing it: a record `body`
    /// builds lists its fields in the order `body` does, through the definitions, LETs and
    /// branches TLC evaluated, a state variable's value prints normalized, and anything else
    /// prints normalized when that is TLC's text whatever order TLC built it in. None where
    /// TLC's text is not known. `scope` holds the LET definitions `body` sees
    fn printed(&self, body: &Ast, scope: &[Rc<Def>], v: &CV, depth: usize) -> Option<String> {
        if depth > PRINT_DEPTH {
            return normalized(v);
        }
        let next = |b: &Ast, v: &CV| self.printed(b, scope, v, depth + 1);
        match (body, v) {
            (Ast::Ident(n), _) => {
                // a LET's own definitions shadow the module's, and are read where the
                // definitions before them are
                if let Some((d, outer)) = before(scope, n) {
                    return match d.params.is_empty() {
                        true => self.printed(&d.body, outer, v, depth + 1),
                        false => normalized(v),
                    };
                }
                match def_body(self.g, n) {
                    Some(b) => self.printed(b, &[], v, depth + 1),
                    // TLC normalized the state's values as it fingerprinted the state
                    None if self.g.vars.contains(n) => Some(to_tlc_string(v)),
                    None => normalized(v),
                }
            }
            // an operator's body, its parameters standing for the arguments
            (Ast::Apply(n, args), _) => match applied(self.g, scope, n, args) {
                Some((b, inner)) => self.printed(&b, &inner, v, depth + 1),
                None => normalized(v),
            },
            (Ast::Let(defs, b), _) => {
                let scope: Vec<Rc<Def>> = scope.iter().chain(defs).cloned().collect();
                self.printed(b, &scope, v, depth + 1)
            }
            (Ast::If(c, t, e), _) => match self.holds(scope, c) {
                Some(true) => next(t, v),
                Some(false) => next(e, v),
                None => normalized(v),
            },
            // TLC takes the first arm whose guard holds, else OTHER
            (Ast::Case(arms, other), _) => {
                for (guard, arm) in arms {
                    match self.holds(scope, guard) {
                        Some(true) => return next(arm, v),
                        Some(false) => {}
                        None => return normalized(v),
                    }
                }
                match other {
                    Some(o) => next(o, v),
                    None => normalized(v),
                }
            }
            (Ast::Record(fs), CV::Rec(vals)) if fs.len() == vals.len() => {
                let fields: Option<Vec<String>> = fs
                    .iter()
                    .map(|(n, e)| {
                        let (_, x) = vals.iter().find(|(k, _)| k == n)?;
                        Some(format!("{n} |-> {}", next(e, x)?))
                    })
                    .collect();
                Some(format!("[{}]", fields?.join(", ")))
            }
            (Ast::Tuple(es), CV::Tup(xs)) if es.len() == xs.len() => {
                let xs: Option<Vec<String>> = es.iter().zip(xs).map(|(e, x)| next(e, x)).collect();
                Some(format!("<<{}>>", xs?.join(", ")))
            }
            _ => normalized(v),
        }
    }

    /// The value of the condition `c` over the state, which sees the LET definitions
    /// `scope`; None when it is not a Boolean the state gives
    fn holds(&self, scope: &[Rc<Def>], c: &Ast) -> Option<bool> {
        let e = match scope {
            [] => c.clone(),
            _ => Ast::Let(scope.to_vec(), Box::new(c.clone())),
        };
        let mut cx = Cx {
            over: Some(self.over.clone()),
            unreadable: self.unreadable.clone(),
            ..Default::default()
        };
        match self.g.ev(&mut cx, &None, &e) {
            Ok(V::C(CV::Bool(b)))
                if cx.failed.is_none()
                    && (cx.checks.iter())
                        .all(|(code, _)| const_bool(code.code()) == Some(true)) =>
            {
                Some(b)
            }
            _ => None,
        }
    }
}
