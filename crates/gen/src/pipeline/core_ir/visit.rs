//! One structural walk for read-only Core analyses. Statements precede their children.
//! A visitor can take over a region when its result depends on control flow.

use super::{
    Action, Block, Collect, CoreBinOp, CoreExpr, CoreProgram, CoreVal, Def, Domain, Effect, End,
    EntryKeys, FoldPlan, FoldSource, Generated, IterPlan, Judge, SetSource, Sort, Stmt, TempId,
};
use warpspec_value::canon::CanonValue;

/// How an operand participates in a lookup. Only keys add bare integers to a universe.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Use {
    Value,
    Key,
    MembershipSet,
    /// The set a loop walks
    Domain,
}

/// Binding and operand events, in evaluation order.
pub(crate) enum Seen<'a> {
    /// The temporary a node is bound to, its sort and the node
    Let(TempId, &'a Sort, &'a CoreExpr),
    /// The value a successor gives a variable, which [`Seen::Val`] also visits
    State(usize, &'a CoreVal),
    Producer(&'a Sort, u32),
    /// A value coerced into a target sort (e.g., an `If` arm or `Fold` accumulator)
    Coerce(&'a CoreVal, &'a Sort),
    /// A constant key put into a function
    Key(&'a CanonValue),
    Val(&'a CoreVal, Use),
}

pub(crate) trait Visit<'a> {
    fn seen(&mut self, _: Seen<'a>) {}
    fn image(&mut self, _: &'a [(CanonValue, CanonValue)]) {}
    fn yields(&mut self, _: &'a Block, _: &'a Sort) {}
    fn fault(&mut self) {}

    fn read(&mut self, v: &'a CoreVal) {
        self.seen(Seen::Val(v, Use::Value));
    }

    fn plan(&mut self, plan: &'a IterPlan) {
        for bound in &plan.bounds {
            match &bound.domain {
                Domain::Set(set) => self.seen(Seen::Val(set, Use::Domain)),
                Domain::Interval { lo, hi } => {
                    self.read(lo);
                    self.read(hi);
                }
            }
        }
    }

    fn expr(&mut self, expr: &'a CoreExpr) {
        match expr {
            CoreExpr::Val(v) | CoreExpr::Unary(_, v) | CoreExpr::First(v) => self.read(v),
            CoreExpr::Convert { value, .. } => {
                self.read(value);
                self.fault();
            }
            CoreExpr::ReadVar(_) | CoreExpr::ReadPrime(_) => {}
            CoreExpr::Binary(CoreBinOp::In, a, b) => {
                self.seen(Seen::Val(a, Use::Key));
                self.seen(Seen::Val(b, Use::MembershipSet));
            }
            CoreExpr::Binary(CoreBinOp::Apply, a, b) => {
                self.read(a);
                self.seen(Seen::Val(b, Use::Key));
            }
            CoreExpr::Binary(_, a, b) => {
                self.read(a);
                self.read(b);
            }
            CoreExpr::Select {
                cond,
                then_val,
                else_val,
            } => {
                self.read(cond);
                self.read(then_val);
                self.read(else_val);
            }
            CoreExpr::Set(set) => match &set.source {
                SetSource::Listed(xs) => xs.iter().for_each(|v| self.read(v)),
                SetSource::Combine(_, x, y) => {
                    self.read(x);
                    self.read(y);
                }
                SetSource::Power(x) | SetSource::Flatten(x) => self.read(x),
                SetSource::Image { base, graph } => {
                    self.read(base);
                    self.image(graph);
                }
                SetSource::Comprehension { plan, body, .. } => {
                    self.plan(plan);
                    self.block(body);
                }
            },
            CoreExpr::MakeSeq(xs) => xs.iter().for_each(|v| self.read(v)),
            CoreExpr::Arena { args: xs, .. } => {
                self.fault();
                xs.iter().for_each(|v| self.read(v))
            }
            CoreExpr::MakeRecord(fs) => fs.iter().for_each(|(_, v)| self.read(v)),
            CoreExpr::Except { base, key, value } => {
                self.read(base);
                self.seen(Seen::Val(key, Use::Key));
                self.read(value);
            }
            CoreExpr::Put {
                base,
                key,
                value,
                domain,
            } => {
                self.read(base);
                domain.listed.iter().for_each(|k| self.seen(Seen::Key(k)));
                self.seen(Seen::Val(key, Use::Key));
                self.read(value);
            }
            CoreExpr::Insert { base, key, value } => {
                self.read(base);
                self.seen(Seen::Key(key));
                self.read(value);
            }
        }
    }

    fn stmts(&mut self, stmts: &'a [Stmt]) {
        for s in stmts {
            self.inside(s);
        }
    }

    fn inside(&mut self, s: &'a Stmt) {
        match s {
            Stmt::Let {
                dst,
                sort,
                def: Def::Expr(expr),
            } => {
                self.seen(Seen::Let(*dst, sort, expr));
                if let CoreExpr::Set(set) = expr {
                    self.seen(Seen::Producer(sort, set.capacity));
                    if let SetSource::Comprehension {
                        kind: Collect::Map,
                        body,
                        ..
                    } = &set.source
                        && let Sort::Set(elem) = sort
                    {
                        self.yields(body, elem);
                    }
                }
                self.expr(expr);
            }
            Stmt::Let {
                def: Def::ReadRegister { .. },
                ..
            } => {}
            Stmt::Check { cond, .. } => {
                self.read(cond);
                self.fault();
            }
            Stmt::Effect { effect, .. } => match effect {
                Effect::Print { value, label } => {
                    self.read(value);
                    self.read(label);
                }
                Effect::PrintT { value } | Effect::WriteRegister { value, .. } => self.read(value),
            },
            Stmt::If {
                cond,
                sort,
                then,
                els,
                ..
            } => {
                self.read(cond);
                self.yields(then, sort);
                self.yields(els, sort);
                self.block(then);
                self.block(els);
            }
            Stmt::Fold { plan, body, .. } => match plan {
                FoldPlan::Quantifier { plan, .. } => {
                    self.plan(plan);
                    self.block(body);
                }
                FoldPlan::Value { seed, sort, source } => {
                    self.read(seed);
                    self.seen(Seen::Coerce(seed, sort));
                    self.yields(body, sort);
                    match source {
                        FoldSource::Members(plan) | FoldSource::Backward(plan) => self.plan(plan),
                        FoldSource::Copies { count, .. } => {
                            self.read(count);
                            self.fault();
                        }
                        FoldSource::While { .. } => {}
                    }
                    self.block(body);
                }
                FoldPlan::Entries { elem, keys, .. } => {
                    if let EntryKeys::Listed(keys) = keys {
                        keys.iter().for_each(|key| self.seen(Seen::Key(key)));
                    }
                    self.yields(body, elem);
                    self.block(body);
                }
            },
            Stmt::Witness { search, .. } => self.action(&search.body),
        }
    }

    fn block(&mut self, b: &'a Block) {
        self.stmts(&b.stmts);
        match &b.end {
            End::Yield(v) => self.read(v),
            End::Raise(_) => self.fault(),
            End::If { cond, then, els } => {
                self.read(cond);
                self.block(then);
                self.block(els);
            }
        }
    }

    fn action(&mut self, a: &'a Action) {
        match a {
            Action::Disabled | Action::Found => {}
            Action::Raise(_) => self.fault(),
            Action::Do(stmts, rest) => {
                self.stmts(stmts);
                self.action(rest);
            }
            Action::Choose(xs) => xs.iter().for_each(|x| self.action(x)),
            Action::If { cond, then, els } => {
                self.read(cond);
                self.action(then);
                self.action(els);
            }
            Action::ForEach { plan, body } => {
                self.plan(plan);
                self.action(body);
            }
            Action::Generate(Generated::Intermediate) => {}
            Action::Generate(Generated::Incomplete { assigned, .. }) => {
                assigned.iter().flatten().for_each(|v| self.read(v));
            }
            Action::Generate(Generated::Complete { state, judge }) => {
                self.candidate(state);
                for (i, v) in state.iter().enumerate() {
                    if let Some(v) = v {
                        self.state(i, v);
                    }
                }
                self.judge(judge);
            }
        }
    }

    /// A complete candidate, before its values
    fn candidate(&mut self, _: &'a [Option<CoreVal>]) {}

    fn state(&mut self, var: usize, v: &'a CoreVal) {
        self.read(v);
        self.seen(Seen::State(var, v));
    }

    fn judge(&mut self, j: &'a Judge) {
        match j {
            Judge::Constraint { check, .. } | Judge::Fingerprint(check) => self.judge(check),
            Judge::Keep(late) | Judge::Prune(late) => {
                late.iter().for_each(|(v, x)| self.state(v.index(), x))
            }
            Judge::Raise(_) => self.fault(),
            Judge::Do(stmts, rest) => {
                self.stmts(stmts);
                self.judge(rest);
            }
            Judge::If { cond, then, els } => {
                self.read(cond);
                self.judge(then);
                self.judge(els);
            }
        }
    }

    fn view(&mut self, body: &'a Block) {
        self.block(body);
    }

    /// Init is evaluated separately, before search workers run.
    fn search(&mut self, p: &'a CoreProgram) {
        for slot in &p.next {
            self.action(&slot.body);
        }
        for inv in &p.invariants {
            self.block(&inv.body);
        }
        if let Some(v) = &p.view {
            self.view(v);
        }
        if let Some(live) = &p.live {
            for body in live.blocks() {
                self.block(body);
            }
        }
    }
}
