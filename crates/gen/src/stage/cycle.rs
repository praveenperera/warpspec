//! Recursion that walks runtime data, such as a chain of blocks through a ledger, unrolled
//! to a bound rather than until it bottoms out
//!
//! A recursive call on runtime values that no loop computes is split into one staging per
//! constant case of its arguments (`Gen::call_split`). Where the recursion walks data the
//! state holds, as `BalanceAt(ledger, block.previous)` does, the cases never run out: each
//! staging of a call stages the calls it makes on every value the data may hold, among them
//! the call itself. Staged as a tree, that never ends; with each call cut where it reaches
//! itself, it is a tree of every simple path through the calls, which grows as a factorial
//!
//! Every call a region of recursion stages (`Region`) is keyed by its operator and its
//! argument values, runtime ones by the code that computes them. TLC's evaluation of a call
//! that reaches a call of the same key in the same state never ends, and stops with TLC's
//! error. So an evaluation that ends nests at most as many calls as there are keys, and a
//! staging bounded at that depth is exact: where a path of calls runs past it, some key
//! repeats on it, and TLC fails there too. Bounded, a call's staging no longer depends on
//! the path to it, only on its key and the depth left, so it is staged once per pair and the
//! region costs keys times depth stagings
//!
//! A region is staged first as before, unbounded; a call that reaches itself stops it, and
//! it is staged again bounded at the keys it reached, then at the keys a bounded staging
//! reached until those fit the bound. The bound an operator settled on starts its next
//! region

use super::*;

/// What stops an unbounded staging of a region whose call reached itself, for its root to
/// stage it again bounded
const REVISIT: &str = "recursion that reaches itself";

/// The recursion a call of a recursive operator on runtime values stages
#[derive(Default)]
pub(super) struct Region {
    /// what tells this staging's bounded calls from another's: the keys a staging reached
    /// bound it only where it counted the calls its stagings made, so one staging reuses
    /// none of another's
    id: usize,
    /// the keys of the calls in progress, outermost first
    stack: Vec<String>,
    /// the key of every call staged
    keys: HashSet<String>,
    /// how deep calls nest: None while unbounded
    bound: Option<usize>,
    /// an unbounded staging's call reached itself
    revisited: bool,
    /// a path of calls ran past the bound
    exhausted: bool,
    /// the bounded calls that failed to stage, by key and depth left, with their error
    failed: HashMap<String, crate::univ::Fault>,
}

impl<'a, B: crate::const_eval::BuiltinsAccess, C: std::borrow::Borrow<super::GenCore<'a>>>
    Gen<'a, B, C>
{
    /// Stages a call of recursive operator `op` that no loop computes: the root of a region
    /// of recursion where `args` has a runtime value and no region is in progress
    pub(super) fn call_region(&self, cx: &mut Cx, op: &Bind<'a>, args: Vec<V>) -> R<V> {
        let Bind::Op(_, _, body, scope) = op else {
            return self.call_split(cx, op, args);
        };
        if self.rec.region.borrow().is_some() || args.iter().all(is_const) {
            return self.call_split(cx, op, args);
        }
        let sig = format!(
            "{:x}.{}",
            *body as *const Ast as usize,
            op_scope_id(body, scope)
        );
        let mut bound = self.rec.bounds.borrow().get(&sig).copied();
        let saved = cx.clone();
        loop {
            let id = self.tmp.get();
            self.tmp.set(id + 1);
            *self.rec.region.borrow_mut() = Some(Region {
                id,
                bound,
                ..Default::default()
            });
            let r = self.call_split(cx, op, args.clone());
            let reg = self.rec.region.borrow_mut().take().unwrap_or_default();
            let keys = reg.keys.len();
            let next = match reg.bound {
                None if !reg.revisited => return r,
                None => keys.max(2),
                Some(b) if !reg.exhausted || keys <= b => {
                    self.rec.bounds.borrow_mut().insert(sig, b);
                    return r;
                }
                Some(b) => keys.max(2 * b),
            };
            *cx = saved.clone();
            if next > MAX_CALL_DEPTH as usize {
                return Err(format!(
                    "calls nest past {MAX_CALL_DEPTH}; {RUNTIME_RECURSION} reaches too many calls to unroll at generation time (TLC checks it)"
                ).into());
            }
            bound = Some(next);
        }
    }

    /// Calls recursive operator `op` on `args`, one case of a split call, as a call of the
    /// region in progress
    pub(super) fn call_frame(&self, cx: &mut Cx, op: &Bind<'a>, args: Vec<V>) -> R<V> {
        let Bind::Op(_, _, body, scope) = op else {
            return self.call_vals(cx, op, args);
        };
        let mut reg = self.rec.region.borrow_mut();
        let Some(r) = reg.as_mut() else {
            drop(reg);
            return self.call_vals(cx, op, args);
        };
        // the staging is thrown away, so the rest of it stops at once
        if r.revisited {
            return Err(REVISIT.into());
        }
        let key = ctx_key(
            cx,
            format!(
                "{:x}.{}.{}",
                *body as *const Ast as usize,
                op_scope_id(body, scope),
                crate::univ::with_univ_digests(|| format!("{args:?}"))
            ),
        );
        r.keys.insert(key.clone());
        let left = match r.bound {
            None if r.stack.contains(&key) => {
                r.revisited = true;
                return Err(REVISIT.into());
            }
            None => None,
            // a path this deep repeats a key, where TLC's evaluation never ends
            Some(b) if r.stack.len() >= b => {
                r.exhausted = true;
                return Err(crate::univ::eval_error(format!(
                    "{RUNTIME_RECURSION} recurses without end"
                )));
            }
            Some(b) => Some(format!("B{}.{}.{key}", r.id, b - r.stack.len())),
        };
        // a bounded call's staging is the same wherever it is reached with as much depth
        // left. One that failed fails again, and the checks it raised before it did hold
        // where the error it fails with is caught, which covers every path through it
        if let Some(m) = left.as_ref().and_then(|d| r.failed.get(d)) {
            return Err(m.clone());
        }
        r.stack.push(key);
        drop(reg);
        let v = match &left {
            Some(d) => self.memo_ev(cx, d.clone(), |cx| self.call_body(cx, op, args)),
            None => self.call_vals(cx, op, args),
        };
        if let Some(r) = self.rec.region.borrow_mut().as_mut() {
            r.stack.pop();
            if let (Err(m), Some(d)) = (&v, left) {
                r.failed.insert(d, m.clone());
            }
        }
        v
    }

    /// Whether a region's staging is being thrown away, so what fails in it says nothing
    /// of its own staging
    pub(super) fn region_dropped(&self) -> bool {
        self.rec
            .region
            .borrow()
            .as_ref()
            .is_some_and(|r| r.revisited)
    }
}
