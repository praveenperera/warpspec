//! Runtime loops over a set's members
//!
//! A quantifier or filter over a runtime set stages its body once per member the set may
//! hold, which folds each member to a constant but grows the code with the set's universe. Past
//! [`LOOP_ELEMS`] members of a bitset, or [`LOOP_SLOTS`] slots of a sparse set, the body is
//! staged once, inside a loop that walks the members at run time: a packed bitset's set bits by `trailing_zeros`, in TLC's value order, and a sparse
//! set's used slots by index, which already hold TLC's order. Each iteration raises the body's
//! checks in their staged order and stops at the first that fails, and a quantifier stops at
//! the first member that decides it, so the loop raises exactly the errors TLC's walk reaches.
//! A body the loop cannot hold (one that assigns, forks, runs a TLC runtime operator, reads a
//! value an Append cut short, or normalizes a cached function) is staged member by member
//! instead, as it was before

use super::*;

/// A runtime bitset whose members number more than this is walked by a loop rather than staged
/// once per member; at most this many unroll, as a liveness atom unrolls them
pub(crate) const LOOP_ELEMS: usize = LIVE_UNROLL;

/// A sparse set of more slots than this is walked by a loop rather than staged once per slot:
/// each slot decodes its member's whole packed value, so past half the slots a sparse set may
/// have (`Cardinality` bounds up to 64) a loop costs less code than the copies
pub(crate) const LOOP_SLOTS: usize = 32;

/// How a runtime loop walks a set: `pre` declares the cursor before the loop, `head` opens each
/// iteration, breaking once the set is spent and binding the member's index or key, and `tail`
/// closes it. A liveness atom's walk over an integer range drops the body's CONSTRAINT checks
/// (`drop_constrained`), which prune no state an atom reads
pub(super) struct RtWalk {
    pre: String,
    head: String,
    tail: String,
    drop_constrained: bool,
}

/// What a runtime loop computes from the body's Boolean on each member
#[derive(Clone, PartialEq, Eq, Debug)]
pub(super) enum RtFold {
    /// `\A`: TRUE until a member fails the body, where it stops
    All,
    /// `\E`: FALSE until a member satisfies the body, where it stops
    Any,
    /// `{x \in S : P}` over a bitset of `words` words: the bit of each member that satisfies
    /// the body, at the universe index the walk binds to `member`
    Filter { words: usize, member: String },
}

/// What a runtime loop gives back: the temp holding its result code (the quantifier's 0 or 1,
/// or a failed check's code from 2), and for a filter the temps of its words
pub(super) struct RtOut {
    pub(super) res: String,
    pub(super) words: Vec<String>,
}

/// The parts of a staged body a runtime loop cannot hold, compared before and after staging it
struct Held<'c> {
    assigns: usize,
    family: usize,
    mult: usize,
    cut: usize,
    truncs: usize,
    effects_run: usize,
    effects_start: usize,
    fn_norms: &'c Option<Rc<HashMap<crate::stage::CacheId, crate::stage::LocalNorm>>>,
    stored_fn_norms: usize,
}

impl<'c> Held<'c> {
    fn of(cx: &'c Cx) -> Self {
        Held {
            assigns: cx.assigns.len(),
            family: cx.family.len(),
            mult: cx.mult.len(),
            cut: cx.cut.len(),
            truncs: cx.truncs,
            effects_run: cx.effects.run().len(),
            effects_start: cx.effects.start().len(),
            fn_norms: &cx.fn_norms,
            stored_fn_norms: cx.stored_fn_norms.len(),
        }
    }

    /// Whether `sub`, staged from the context this was taken of, changed nothing the loop
    /// cannot hold
    fn kept_by(&self, sub: &Cx) -> bool {
        let same_norms = match (self.fn_norms, &sub.fn_norms) {
            (None, None) => true,
            (Some(a), Some(b)) => Rc::ptr_eq(a, b),
            _ => false,
        };
        self.assigns == sub.assigns.len()
            && self.family == sub.family.len()
            && self.mult == sub.mult.len()
            && self.cut == sub.cut.len()
            && self.truncs == sub.truncs
            && self.effects_run == sub.effects.run().len()
            && self.effects_start == sub.effects.start().len()
            && self.stored_fn_norms == sub.stored_fn_norms.len()
            && same_norms
            && sub.failed.is_none()
            && !sub.dead
    }
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<GenCore<'a>>> Gen<'a, B, C> {
    /// A fresh id for a runtime loop's names
    fn loop_id(&self) -> usize {
        let id = self.tmp.get();
        self.tmp.set(id + 1);
        id
    }

    /// The walk over the members of bitset `ws` over universe `u`, in TLC's value order where
    /// `tlc_order` is set and in the universe's order otherwise, and the name the member's
    /// universe index is bound to in each iteration; None where TLC's order of the universe is
    /// wanted and not known
    pub(super) fn bitset_walk(
        &self,
        u: &Univ,
        ws: &[(String, u64)],
        tlc_order: bool,
    ) -> Option<(RtWalk, String)> {
        let id = self.loop_id();
        // TLC enumerates a set in its own value order, which a universe need not list, as it
        // lists strings and field names by their text: the walk then visits the members' bits
        // permuted into TLC's order
        let perm = if !tlc_order || self.in_tlc_order(&u.list) {
            None
        } else {
            Some(self.order.members(&u.list.iter().collect::<Vec<_>>())?)
        };
        let word = |k: usize| -> String {
            match ws.get(k) {
                Some((c, m)) if *m != 0 => format!("(({c}) & {m:#x}u64)"),
                _ => "0u64".to_string(),
            }
        };
        let words: Vec<String> = match &perm {
            None => (0..ws.len().max(1)).map(word).collect(),
            Some(perm) => perm
                .chunks(64)
                .map(|qs| {
                    let terms: Vec<String> = qs
                        .iter()
                        .enumerate()
                        .filter(|&(_, &i)| {
                            ws.get(i / 64).is_some_and(|(_, m)| m >> (i % 64) & 1 == 1)
                        })
                        .map(|(b, &i)| format!("(({} >> {}) & 1u64) << {b}", word(i / 64), i % 64))
                        .collect();
                    if terms.is_empty() {
                        "0u64".to_string()
                    } else {
                        format!("({})", terms.join(" | "))
                    }
                })
                .collect(),
        };
        let n = words.len();
        let (qa, qk, qb, qp, qm) = (
            format!("qa{id}"),
            format!("qk{id}"),
            format!("qb{id}"),
            format!("qp{id}"),
            format!("qm{id}"),
        );
        let pre = format!(
            "let {qa}: [u64; {n}] = [{}]; let mut {qk}: usize = 0; let mut {qb}: u64 = {qa}[0];",
            words.join(", ")
        );
        // the member at TLC position `qp`, as its index into the universe
        let member = match &perm {
            None => qp.clone(),
            Some(perm) => {
                fn pick(cur: &str, perm: &[usize], lo: usize) -> String {
                    if perm.len() == 1 {
                        return format!("{}u64", perm[0]);
                    }
                    let mid = perm.len() / 2;
                    format!(
                        "if {cur} < {} {{ {} }} else {{ {} }}",
                        lo + mid,
                        pick(cur, &perm[..mid], lo),
                        pick(cur, &perm[mid..], lo + mid)
                    )
                }
                pick(&qp, perm, 0)
            }
        };
        let head = format!(
            "while {qb} == 0u64 {{ {qk} = {qk} + 1; if {qk} >= {n} {{ break; }} {qb} = {qa}[{qk}]; }} \
             if {qb} == 0u64 {{ break; }} \
             let {qp}: u64 = (({qk} as u64) << 6) | ({qb}.trailing_zeros() as u64); \
             {qb} = {qb} & {qb}.wrapping_sub(1); \
             let {qm}: u64 = {member};"
        );
        Some((
            RtWalk {
                pre,
                head,
                tail: String::new(),
                drop_constrained: false,
            },
            qm,
        ))
    }

    /// The walk over the used slots of a sparse set of `count` members in slots `keys`, in slot
    /// order, and the name each iteration binds the slot's order key to
    pub(super) fn sparse_walk(&self, count: &str, keys: &[String]) -> (RtWalk, String) {
        let id = self.loop_id();
        let n = keys.len();
        let (qa, qn, qi, qkey) = (
            format!("qa{id}"),
            format!("qn{id}"),
            format!("qi{id}"),
            format!("qkey{id}"),
        );
        let pre = format!(
            "let {qa}: [u64; {n}] = [{}]; let {qn}: u64 = {count}; let mut {qi}: usize = 0;",
            keys.join(", ")
        );
        let head = format!(
            "if {qi} >= {n} || ({qi} as u64) >= {qn} {{ break; }} let {qkey}: u64 = {qa}[{qi}]; {qi} = {qi} + 1;"
        );
        (
            RtWalk {
                pre,
                head,
                tail: String::new(),
                drop_constrained: false,
            },
            qkey,
        )
    }

    /// The walk over `lo..hi`, ascending, binding each integer to the name it gives
    pub(super) fn range_walk(&self, lo: &str, hi: &str) -> (RtWalk, String) {
        let id = self.loop_id();
        let (it, end) = (format!("qi{id}"), format!("qe{id}"));
        let pre = format!("let mut {it}: i64 = {lo}; let {end}: i64 = {hi};");
        let head = format!("if {it} > {end} {{ break; }}");
        let tail = format!(" if {it} == {end} {{ break; }} {it} = {it}.wrapping_add(1);");
        (
            RtWalk {
                pre,
                head,
                tail,
                drop_constrained: true,
            },
            it,
        )
    }

    /// Stages `body`, a member's Boolean, once inside a loop that walks `walk`, folding it as
    /// `fold` says, and raises in `cx` the checks the body raised, each where the loop stopped
    /// on it. None where the body does what one loop cannot hold, with nothing staged in `cx`
    /// and the runtime operators' tracking as it was, so the caller stages it member by member
    pub(super) fn rt_loop(
        &self,
        cx: &mut Cx,
        walk: RtWalk,
        fold: RtFold,
        body: impl FnOnce(&Self, &mut Cx) -> R<Option<V>>,
    ) -> R<Option<RtOut>> {
        let rt_snap = self.rt.snap();
        let rt_before = self.rt.mark();
        // a constant function normalized or lazily applied in the body is reached only when a
        // member runs, which unrolling records under each member's guard and one loop cannot;
        // fallback restores both normalization maps and startup cache
        let fn_snap = self.snap_fn_norms();
        let startup_before = self.const_fn_startup.borrow().clone();
        let mut sub = cx.clone();
        sub.stmts = Stmts::default();
        sub.checks = Vec::new();
        sub.narrowing = Vec::new();
        sub.check_ix = HashMap::new();
        sub.check_floor = 0;
        // preserve TLC's check order inside the loop body so a later check cannot merge into an
        // earlier one across an intervening error, and drop any inherited memo entries that
        // carry checks, outer guards, guarded code, or volatile reads so they restage under
        // `sub.no_merge = true` and `sub.conds = []`
        sub.no_merge = true;
        sub.memo = cx.memo_filtered(|_, m| {
            m.checks.is_empty() && m.conds.is_empty() && !m.reach && m.volatile_at.is_empty()
        });
        sub.err_at = Vec::new();
        sub.logs = Vec::new();
        sub.conds = Vec::new();
        sub.guard_tmps = HashMap::new();
        sub.raised = 0;
        sub.unlogged = 0;
        sub.used_prime = false;
        // the loop raises the body's checks again in the caller's predicate scope, which maps them
        sub.pred_scopes = Vec::new();
        let held = Held::of(cx);
        let staged = match body(self, &mut sub) {
            Ok(v) => Ok(v),
            // an error wherever a member is reached stops the loop at the first member
            Err(m) if m.starts_with(crate::cv::EVAL_ERROR) => {
                self.check(&mut sub, "false".into(), Self::eval_error_check_kind(&m));
                Ok(None)
            }
            Err(m) => Err(m),
        };
        let kept = held.kept_by(&sub)
            && self.rt.mark() == rt_before
            && *self.global_fn_norms.borrow() == fn_snap.norms
            && *self.global_fn_lazy_used.borrow() == fn_snap.lazy_used
            && *self.const_fn_startup.borrow() == startup_before;
        let rv = match staged {
            Ok(rv) if kept => rv,
            // the body is staged member by member instead, from what was tracked before it
            _ => {
                self.rt.restore(&rt_snap);
                self.restore_fn_norms(fn_snap);
                *self.const_fn_startup.borrow_mut() = startup_before;
                return Ok(None);
            }
        };
        let sub_checks: Vec<(Cond, Kind)> = sub
            .checks
            .into_iter()
            .filter(|(ok, k)| !ok.is_true() && !(walk.drop_constrained && *k == Kind::Constrained))
            .collect();
        if sub_checks
            .iter()
            .any(|(_, k)| !matches!(k, Kind::Error(_) | Kind::Assert | Kind::Overflow(_)))
        {
            self.rt.restore(&rt_snap);
            self.restore_fn_norms(fn_snap);
            *self.const_fn_startup.borrow_mut() = startup_before;
            return Ok(None);
        }
        cx.vars_read.extend(sub.vars_read);
        cx.used_prime |= sub.used_prime;
        cx.arena_calls = sub.arena_calls;
        cx.primed_seen = sub.primed_seen;
        cx.lazy_dom = None;
        let open = self.conds_guard(cx);
        if open.is_some() {
            self.mark_guarded();
        }
        let RtWalk {
            pre, head, tail, ..
        } = walk;
        // the loop's own names, apart from any loop its body nests
        let id = self.loop_id();
        let (qr, qo) = (format!("qr{id}"), format!("qo{id}"));
        let res = match &fold {
            RtFold::Filter { words, .. } => format!("{qo}[{words}]"),
            _ => qr.clone(),
        };
        let mut body_src = format!("{pre} loop {{ {head} ");
        body_src.push_str(&Stmt::join_rendered(&sub.stmts));
        for (k, (ok, _)) in sub_checks.iter().enumerate() {
            let code = k as u64 + 2;
            body_src.push_str(&format!(" if !({ok}) {{ {res} = {code}u64; break; }}"));
        }
        // the code that ends the walk where the member's Boolean `c` decides it, or for a
        // filter sets the member's bit where `c` keeps it
        let decide = |c: &str| match &fold {
            RtFold::Any => format!(" if {c} {{ {res} = 1u64; break; }}"),
            RtFold::All => format!(" if !({c}) {{ {res} = 0u64; break; }}"),
            RtFold::Filter { member, .. } => format!(
                " if {c} {{ {qo}[({member} >> 6) as usize] = {qo}[({member} >> 6) as usize] | (1u64 << ({member} & 63)); }}"
            ),
        };
        match &rv {
            None => {}
            Some(V::C(CV::Bool(b))) => {
                body_src.push_str(&decide(if *b { "true" } else { "false" }))
            }
            Some(V::B(c)) => body_src.push_str(&decide(c)),
            Some(v) => unreachable!("a runtime loop's body is a Boolean, got {v:?}"),
        }
        body_src.push_str(&tail);
        body_src.push_str(" }");
        let out = match &fold {
            RtFold::Any | RtFold::All => {
                let init_r = u64::from(fold == RtFold::All);
                let block = match open {
                    Some(g) => format!(
                        "{{ let mut {qr}: u64 = {init_r}u64; if {g} {{ {body_src} }} {qr} }}"
                    ),
                    None => format!("{{ let mut {qr}: u64 = {init_r}u64; {body_src} {qr} }}"),
                };
                RtOut {
                    res: self.fresh(cx, "u64", block),
                    words: Vec::new(),
                }
            }
            &RtFold::Filter { words, .. } => {
                // the words of the members kept, and past them the result code
                let n = words + 1;
                let block = match open {
                    Some(g) => format!(
                        "{{ let mut {qo}: [u64; {n}] = [0u64; {n}]; if {g} {{ {body_src} }} {qo} }}"
                    ),
                    None => {
                        format!("{{ let mut {qo}: [u64; {n}] = [0u64; {n}]; {body_src} {qo} }}")
                    }
                };
                let arr = self.fresh(cx, &format!("[u64; {n}]"), block);
                let ws = (0..words)
                    .map(|k| self.t(cx, "u64", format!("{arr}[{k}]")))
                    .collect();
                RtOut {
                    res: self.t(cx, "u64", format!("{arr}[{words}]")),
                    words: ws,
                }
            }
        };
        for (k, (_, kind)) in sub_checks.into_iter().enumerate() {
            let code = k as u64 + 2;
            self.check(cx, format!("{} != {code}u64", out.res), kind);
        }
        Ok(Some(out))
    }
}

/// The least of universe `u`'s members where they are the integers of one interval, in order
fn interval_base(u: &Univ) -> Option<i64> {
    let lo = match u.list.first()? {
        CV::Int(i) => *i,
        _ => return None,
    };
    u.list
        .iter()
        .enumerate()
        .all(|(k, x)| matches!(x, CV::Int(i) if i128::from(*i) == i128::from(lo) + k as i128))
        .then_some(lo)
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<GenCore<'a>>> Gen<'a, B, C> {
    /// The member at universe index `member` of `u`: an integer of an interval universe as
    /// that integer, with its bounds, rather than an index whose every use converts it member by
    /// member; any other member as its index
    fn loop_member(&self, sub: &mut Cx, u: &Rc<Univ>, member: &str) -> V {
        match interval_base(u) {
            Some(lo) => {
                let hi = lo.saturating_add(u.len() as i64 - 1);
                self.ti(
                    sub,
                    format!("(({member} as i64) + {lo}i64)"),
                    Some((lo, hi)),
                )
            }
            None => V::E(u.clone(), member.to_string()),
        }
    }

    /// Whether `body` with its bound `name` at the constant `member` folds to a constant, or
    /// to an error TLC raises wherever it is reached, staging no runtime code: unrolled, such a
    /// body reduces to the members' bits, which a few masks test a word at a time, at less
    /// cost than any loop. Nothing it stages is kept
    fn body_folds(
        &self,
        cx: &Cx,
        env: &Env<'a>,
        name: &str,
        mrep: Option<SetRep>,
        member: &CV,
        body: &dyn Fn(&Self, &mut Cx, &Env<'a>) -> R<V>,
    ) -> bool {
        let mut p = cx.clone();
        let staged = p.stmts.len();
        let checks = p.checks.len();
        let fn_snap = self.snap_fn_norms();
        let startup = self.const_fn_startup.borrow().clone();
        let (folds, _) = self.rt.probe(|| {
            let e2 = bind_with_meta(
                env,
                name,
                Bind::Val(V::C(member.clone())),
                OriginTree::default(),
                mrep,
                None,
            );
            match body(self, &mut p, &e2) {
                Ok(V::C(_)) => p.stmts.len() == staged && p.checks.len() == checks,
                Err(m) => m.starts_with(crate::cv::EVAL_ERROR),
                Ok(_) => false,
            }
        });
        self.restore_fn_norms(fn_snap);
        *self.const_fn_startup.borrow_mut() = startup;
        folds
    }

    /// [`Gen::body_folds`] at the first member bitset `ws` over `u` may hold
    #[allow(clippy::too_many_arguments)]
    fn folds_on_first(
        &self,
        cx: &Cx,
        env: &Env<'a>,
        name: &str,
        mrep: Option<SetRep>,
        u: &Univ,
        ws: &[(String, u64)],
        body: &dyn Fn(&Self, &mut Cx, &Env<'a>) -> R<V>,
    ) -> bool {
        let first = ws
            .iter()
            .enumerate()
            .find(|(_, (_, m))| *m != 0)
            .map(|(k, (_, m))| 64 * k + m.trailing_zeros() as usize);
        first
            .and_then(|i| u.list.get(i))
            .is_some_and(|x| self.body_folds(cx, env, name, mrep, x, body))
    }

    /// `\E x \in S : body`, or `\A` where `forall` is set, over the runtime set `s` that `b`'s
    /// set evaluated to in `cx`, which must hold no cached function, as a runtime loop where
    /// S is a bitset of more than [`LOOP_ELEMS`] members or a sparse set of more than
    /// [`LOOP_SLOTS`] slots; None where it unrolls, with `cx` as it was
    pub(super) fn ev_quant_set_loop(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        forall: bool,
        b: &'a Bound,
        body: &'a Ast,
        s: &V,
    ) -> R<Option<V>> {
        if b.tuple || b.names.len() != 1 {
            return Ok(None);
        }
        let mut probe = cx.clone();
        let s = match self.wide_elems(&mut probe, s) {
            Ok(w) => w.unwrap_or_else(|| s.clone()),
            Err(_) => return Ok(None),
        };
        let mrep = self.member_rep(None, env, &b.set, MEMBER_REP_DEPTH);
        let name = b.names[0].as_str();
        let fold = if forall { RtFold::All } else { RtFold::Any };
        let eval = |g: &Self, sub: &mut Cx, x: V| -> R<Option<V>> {
            let e2 = bind_with_meta(env, name, Bind::Val(x), OriginTree::default(), mrep, None);
            let v = g.ev(sub, &e2, body)?;
            g.expect_bool(sub, v).map(Some)
        };
        let out = match &s {
            V::Set(u, ws) => {
                let may: usize = ws.iter().map(|(_, m)| m.count_ones() as usize).sum();
                if may <= LOOP_ELEMS
                    || self.folds_on_first(&probe, env, name, mrep, u, ws, &|g, sub, e2| {
                        g.ev(sub, e2, body)
                    })
                {
                    return Ok(None);
                }
                // TLC sorts the set before it ranges over it
                let Some((walk, member)) = self.bitset_walk(u, ws, true) else {
                    return Ok(None);
                };
                self.rt_loop(&mut probe, walk, fold, |g, sub| {
                    let x = g.loop_member(sub, u, &member);
                    eval(g, sub, x)
                })?
            }
            V::Sparse(t, n, ks) => {
                // a sparse set's slots are in TLC's order only where its keys pack in it
                if ks.len() <= LOOP_SLOTS || !packs_in_tlc_order(t, &self.order) {
                    return Ok(None);
                }
                let (walk, key) = self.sparse_walk(n, ks);
                self.rt_loop(&mut probe, walk, fold, |g, sub| {
                    let e = Self::code_expr(t, &key)?;
                    let code = if e == key { e } else { g.t(sub, "u64", e) };
                    let x = g.decode(sub, t, &code)?;
                    eval(g, sub, x)
                })?
            }
            _ => return Ok(None),
        };
        let Some(out) = out else {
            return Ok(None);
        };
        *cx = probe;
        cx.fn_origins = OriginTree::default();
        Ok(Some(V::B(self.t(
            cx,
            "bool",
            format!("{} == 1u64", out.res),
        ))))
    }

    /// `{x \in S : pred}` over the runtime bitset `s`, already free of any cached function, as
    /// a runtime loop where S may hold more than [`LOOP_ELEMS`] members: the members kept, as
    /// a bitset over S's universe. TLC lists the filter in the universe's order, as the
    /// unrolled staging tests each member, and raises P's errors in `scope`; `build` is how
    /// TLC builds it, and `lazy_base` whether it keeps S lazy. None where it unrolls, with `cx`
    /// as it was
    #[allow(clippy::too_many_arguments)]
    pub(super) fn ev_filter_set_loop(
        &self,
        cx: &mut Cx,
        env: &Env<'a>,
        b: &'a Bound,
        pred: &'a Ast,
        s: &V,
        scope: PredRaise,
        build: SetBuild,
        lazy_base: bool,
    ) -> R<Option<V>> {
        let V::Set(u, ws) = s else {
            return Ok(None);
        };
        if b.tuple || b.names.len() != 1 {
            return Ok(None);
        }
        let may: usize = ws.iter().map(|(_, m)| m.count_ones() as usize).sum();
        // TLC bounds the members a filter it lists keeps, which the unrolled staging refuses
        if may <= LOOP_ELEMS || (build != SetBuild::Lazy && may as u64 > self.value_vec_bound()) {
            return Ok(None);
        }
        let mrep = self.member_rep(None, env, &b.set, MEMBER_REP_DEPTH);
        let name = b.names[0].as_str();
        if self.folds_on_first(cx, env, name, mrep, u, ws, &|g, sub, e2| {
            g.ev(sub, e2, pred)
        }) {
            return Ok(None);
        }
        let Some((walk, member)) = self.bitset_walk(u, ws, false) else {
            return Ok(None);
        };
        let words = ws.len();
        let mut probe = cx.clone();
        let at = member.clone();
        let out = self.rt_loop(
            &mut probe,
            walk,
            RtFold::Filter { words, member },
            |g, sub| {
                let x = g.loop_member(sub, u, &at);
                let e2 = bind_with_meta(env, name, Bind::Val(x), OriginTree::default(), mrep, None);
                g.filter_pred_ev(sub, &e2, &V::C(CV::Bool(true)), pred, scope)
            },
        )?;
        let Some(out) = out else {
            return Ok(None);
        };
        *cx = probe;
        let kept: Vec<(String, u64)> = out
            .words
            .into_iter()
            .zip(ws.iter().map(|(_, m)| *m))
            .collect();
        let filtered = V::Set(u.clone(), kept);
        cx.fn_origins = OriginTree::default();
        Ok(Some(if lazy_base {
            V::X(Box::new(SetX::Filter(
                Box::new(s.clone()),
                Box::new(filtered),
            )))
        } else {
            filtered
        }))
    }
}
