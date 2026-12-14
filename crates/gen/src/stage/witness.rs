//! Witness searches over runtime domains: `ENABLED`, and the liveness atoms that search an
//! action (`ENABLED <<A>>_v`, `<<A>>_v`, `[A]_v`), walk a domain known only at run time as a
//! family slot does, through loop levels over a cursor, instead of unrolling a branch per
//! candidate. The branches one `\\E`'s body forks into become one inline loop over its level
//! that, at each value, tries the branches in turn, stopping at the first whose guards hold,
//! as TLC's search tries every disjunct for a value before the next value and stops at its
//! first witness. A branch that walks an `\\E` of its own, inside the body or in a conjunct
//! after it, loops over that level within its turn, as TLC walks the rest of a disjunct before
//! the next one. The checks the branches raise are evaluated in the loop, each where the levels
//! before it have a value, so an error on a value before the witness stops the run as TLC's
//! does, and one past it is never raised

use super::*;
use crate::stage::BindTy;

/// The witness loop's result when it found a witness. It stops at its first result, so a
/// failed check's result is its own code past this one, one per kind of check it stops the
/// run with, overflow sites apart (`Codes`), and 0 is no result
const FOUND: u64 = 1;

/// The result codes of a witness loop's failed checks, one per kind the check stops the run
/// with: code `i + 2` for entry `i`
#[derive(Default)]
struct Codes(Vec<Kind>);

impl Codes {
    fn of(&mut self, k: Kind) -> u64 {
        let i = self.0.iter().position(|&x| x == k).unwrap_or_else(|| {
            self.0.push(k);
            self.0.len() - 1
        });
        i as u64 + 2
    }
}

/// Consecutive branches of a witness search that walk the same first loop level, which forked
/// from one `\\E`'s body, as the groups one witness loop each walks; a branch with no loop
/// level is a group of its own
pub fn witness_groups(brs: Vec<Cx>) -> Vec<Vec<Cx>> {
    let mut out: Vec<Vec<Cx>> = Vec::new();
    for b in brs {
        let first = b.family.first().map(|l| l.id);
        match out.last_mut() {
            Some(g) if first.is_some() && g[0].family.first().map(|l| l.id) == first => g.push(b),
            _ => out.push(vec![b]),
        }
    }
    out
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>> + Clone>
    Gen<'a, B, C>
{
    /// A fresh name for the cursor array the loops of one witness search step
    pub fn loop_cursor(&self) -> usize {
        let n = self.tmp.get();
        self.tmp.set(n + 1);
        n
    }

    /// A loop level of a fresh `\\E` binding, at the value in `cur`
    pub fn loop_level(
        &self,
        site: usize,
        cur: Root,
        has: Root,
        next: impl Into<StageExpr>,
    ) -> Level {
        let id = self.tmp.get();
        self.tmp.set(id + 1);
        Level {
            id,
            site,
            cur,
            has: StageExpr::from(has),
            next: next.into(),
        }
    }

    /// The branches of a witness search in `group` (see `witness_groups`), as one loop over
    /// their cursor that stops at the first value and branch where the branch's guards hold:
    /// whether some value witnesses a branch, and the checks that must hold after the loop.
    /// `open` holds where no earlier branch witnessed the action, and the statements of the
    /// branches that `seen` lists are already in `out`
    pub fn witness_loop(
        &self,
        out: &mut Cx,
        group: &[Cx],
        seen: &HashSet<crate::stage::Stmt>,
        open: &V,
    ) -> R<(V, Vec<(Root, Kind)>)> {
        let first = group.first().ok_or("an empty witness search")?;
        let cur = first
            .cursor
            .ok_or("a loop level outside a witness search")?;
        // statements the checks and the guards need, which read the loop's values, go in its
        // body with the branches' own
        let mut inner = Cx {
            src: out.src,
            ..Default::default()
        };
        // where the first `k` levels have a value: `fok{k-1}`
        let at = |k: usize| {
            if k == 0 {
                Root::from(true)
            } else {
                Root::reached(k - 1)
            }
        };
        let open_code = bv(open)?;
        // each branch's checks, then its witness, in the order TLC tries them at a value
        let mut tests: Vec<Vec<(Root, u64)>> = Vec::new();
        let mut codes = Codes::default();
        for b in group {
            let mut mine = Vec::new();
            let mut guard = V::C(CV::Bool(true));
            for c in b.pre.iter().chain(&b.post) {
                guard = self.and(&mut inner, guard, V::B(c.clone()))?;
            }
            let gd = bv(&guard)?;
            for (ok, np, nq, nf, _, k, _) in &b.err_at {
                if ok.is_true() {
                    continue;
                }
                let mut pg = V::C(CV::Bool(true));
                for c in b.pre[..*np].iter().chain(&b.post[..*nq]) {
                    pg = self.and(&mut inner, pg, V::B(c.clone()))?;
                }
                mine.push((
                    Root::from(&at(*nf))
                        .binary(BinOp::And, Root::from(&open_code))
                        .binary(BinOp::And, Root::from(&bv(&pg)?))
                        .binary(BinOp::And, Root::from(&ok).not()),
                    codes.of(k.stopping()),
                ));
            }
            let all = Root::from(&at(b.family.len()))
                .binary(BinOp::And, Root::from(&open_code))
                .binary(BinOp::And, Root::from(&gd));
            if b.failed.is_some() {
                mine.push((
                    all.clone(),
                    codes.of(Kind::Error(crate::stage::Raise::Core)),
                ));
            }
            for (ok, k) in &b.checks {
                if k.overflows()
                    && !ok.is_true()
                    && !b
                        .err_at
                        .iter()
                        .any(|(eo, _, _, _, _, ek, _)| eo == ok && ek == k)
                {
                    mine.push((
                        Root::from(&all).binary(BinOp::And, Root::from(&ok).not()),
                        codes.of(*k),
                    ));
                }
            }
            if !(b.dead || b.failed.is_some()) {
                mine.push((all, FOUND));
            }
            tests.push(mine);
        }

        let mut stmts = Vec::new();
        let mut put = HashSet::new();
        for st in group
            .iter()
            .flat_map(|b| &b.stmts)
            .filter(|st| !seen.contains(*st))
            .chain(&inner.stmts)
        {
            if put.insert(st) {
                stmts.push(st.clone());
            }
        }
        let op = expr::RuntimeOp::Witness {
            cursor: cur,
            levels: group.iter().map(|b| b.family.clone()).collect(),
            body: stmts,
            tests: tests
                .iter()
                .map(|xs| xs.iter().map(|(x, v)| (StageExpr::from(x), *v)).collect())
                .collect(),
        };
        let w = self.fresh_expr(out, BindTy::U64, StageExpr::runtime(op));
        let found = if tests.iter().flatten().any(|(_, c)| *c == FOUND) {
            V::B(self.t(
                out,
                BindTy::Bool,
                Root::from(&w).binary(BinOp::Eq, Root::from(&FOUND)),
            ))
        } else {
            V::C(CV::Bool(false))
        };
        let oks = (codes.0.iter().enumerate())
            .map(|(i, &k)| (Root::from(&w).binary(BinOp::Ne, Root::from(&i + 2)), k))
            .collect();
        Ok((found, oks))
    }
}

pub(super) fn render(
    cur: &str,
    group: &[Vec<Level>],
    stmts: &[Stmt],
    tests: &[Vec<(StageExpr, u64)>],
) -> String {
    let n = group.iter().map(Vec::len).max().unwrap_or(0);
    let idx: Vec<_> = (0..group.len()).collect();
    let stmts = stmts.iter().map(|s| format!("{s} ")).collect::<String>();
    let body = if group
        .iter()
        .all(|b| b.iter().map(|l| l.id).eq(group[0].iter().map(|l| l.id)))
    {
        witness_flat(cur, &group[0], &stmts, tests)
    } else {
        let mut body = String::new();
        witness_nested(&mut body, cur, group, &idx, 0, &stmts, tests);
        body
    };
    let zeros = vec!["0"; n].join(", ");
    format!("{{ let mut {cur}: [u64; {n}] = [{zeros}]; let mut w: u64 = 0; 'w: {{ {body} }} w }}")
}

/// The loop of branches that all walk the levels `lv`, which steps their cursor as the
/// slot builder's odometer does (`emit::slot_body`): the innermost level with a value after
/// its current one advances, and the levels inside it restart
fn witness_flat(cur: &str, lv: &[Level], stmts: &str, tests: &[Vec<(StageExpr, u64)>]) -> String {
    let mut body = stmts.to_string();
    for (j, l) in lv.iter().enumerate() {
        let outer = if j == 0 {
            String::new()
        } else {
            format!("fok{} && ", j - 1)
        };
        body.push_str(&format!("let fok{j}: bool = {outer}{}; ", l.has));
    }
    for (c, code) in tests.iter().flatten() {
        body.push_str(&format!("if {c} {{ w = {code}; break 'w; }} "));
    }
    body.push_str("let mut adv = false; ");
    for (j, l) in lv.iter().enumerate().rev() {
        body.push_str(&format!(
            "if !adv {{ let nx: u64 = if fok{j} {{ {} }} else {{ 0 }}; {cur}[{j}] = nx; adv = nx != 0; }} ",
            l.next
        ));
    }
    body.push_str("if !adv { break; }");
    format!("loop {{ {body} }}")
}

/// Code that tries the branches `idx` of `group` in turn, where the levels before `d` have
/// a value: a branch with no level past them is tested there, and consecutive ones that
/// walk one level `d` share a loop over it, which restarts at its first value and tries
/// them at each value. Every loop body computes `stmts` again, since the statements read
/// the levels' values; a level past the loop's is at its first value then, so they are
/// defined as in a loop over every level at once, and a loop leaves its level
/// at 0 when it ends
fn witness_nested(
    body: &mut String,
    cur: &str,
    group: &[Vec<Level>],
    idx: &[usize],
    d: usize,
    stmts: &str,
    tests: &[Vec<(StageExpr, u64)>],
) {
    let mut i = 0;
    while i < idx.len() {
        let b = &group[idx[i]];
        let Some(l) = b.get(d) else {
            for (c, code) in &tests[idx[i]] {
                body.push_str(&format!("if {c} {{ w = {code}; break 'w; }} "));
            }
            i += 1;
            continue;
        };
        let mut j = i + 1;
        while j < idx.len() && group[idx[j]].get(d).map(|m| m.id) == Some(l.id) {
            j += 1;
        }
        let outer = if d == 0 {
            String::new()
        } else {
            format!("fok{} && ", d - 1)
        };
        body.push_str(&format!(
            "{cur}[{d}] = 0; loop {{ {stmts}let fok{d}: bool = {outer}{}; ",
            l.has
        ));
        witness_nested(body, cur, group, &idx[i..j], d + 1, stmts, tests);
        body.push_str(&format!(
            "let nx: u64 = if fok{d} {{ {} }} else {{ 0 }}; {cur}[{d}] = nx; if nx == 0 {{ break; }} }} ",
            l.next
        ));
        i = j;
    }
}
