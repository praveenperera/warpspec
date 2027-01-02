//! The canonical bytes of a compiler input, which every compile cache key hashes
//!
//! Every field a pass reads is destructured by name, so one added to the input does not
//! compile until the key covers it

use std::collections::HashMap;

use warpspec_sema::hir::{self, ExprId};
use warpspec_sema::startup::{
    ActionArgs, ActiveCheck, ActiveChecks, ActiveConstraint, CanonStartup, CapturedBinding,
    CapturedScope, CheckerOptions, CompileRequest, CompilerView, DeferredBinding, StartupAction,
    TemporalAtom, TemporalPlan, TemporalReplay, TemporalTest, UnderSymmetry,
};
use warpspec_sema::symmetry::SymmetryGroup;
use warpspec_value::canon::{AdmissionError, CanonValue, Tree};

use super::options::CompilePlan;

/// Feeds every field of `input` that `pipeline::compile` observes into `sink` in a
/// deterministic byte stream independent of process-global `ExprId` and `TableId` counters,
/// so cache keys remain stable across runs while invalidating whenever any startup value,
/// action, check, temporal plan, permutation, or effect changes
pub fn feed_compiler_input(
    input: &warpspec_sema::startup::CompilerInput<'_>,
    plan: CompilePlan,
    sink: &mut impl FnMut(&[u8]),
) {
    let CompilerView {
        jvm,
        identity,
        program,
        plan: check_plan,
        names,
        made_models,
        startup,
        config,
        output: _,
        checks,
        actions,
        let_groups,
        symmetry,
        under_symmetry,
        temporal,
        request,
    } = &**input;

    let scan = scan_input_run_constants(
        program,
        check_plan,
        startup,
        checks,
        actions,
        let_groups,
        temporal.as_ref(),
    );

    let mut key = InputEncoder { sink, let_groups };
    key.bytes(identity.name.as_bytes());
    key.tag(u8::from(jvm.cdot_disabled().is_some()));
    key.run_constants(jvm, config, &scan);
    key.startup(startup, names, made_models);
    key.options(config, scan.reads_config, *request, plan);
    key.checks(checks);
    key.list(actions, InputEncoder::action);
    key.symmetry(symmetry, *under_symmetry);
    key.temporal(temporal.as_ref());
}

fn scan_input_run_constants<'a>(
    program: &'a warpspec_sema::plan::ResolvedProgram,
    check_plan: &'a warpspec_sema::plan::CheckPlan,
    startup: &CanonStartup,
    checks: &ActiveChecks<'a>,
    actions: &[StartupAction<'a>],
    let_groups: &HashMap<ExprId, &'a hir::LetGroup>,
    temporal: Option<&TemporalPlan<'a>>,
) -> warpspec_sema::run_constants::RunConstantScan {
    let mut roots: Vec<&'a hir::Expr> = Vec::new();
    roots.extend(check_plan.init.as_ref());
    roots.extend(check_plan.view.as_ref());
    roots.extend(actions.iter().map(|a| a.expr));
    for list in [
        &checks.invariants,
        &checks.init,
        &checks.action,
        &checks.temporal,
    ] {
        roots.extend(list.iter().map(|c| c.expr));
    }
    roots.extend(checks.constraints.iter().map(|c| c.expr));
    roots.extend(checks.action_constraints.iter().map(|c| c.expr));
    if let Some(t) = temporal {
        let mut push_atom = |a: &TemporalAtom<'a>| match a.test {
            TemporalTest::Pred(e) | TemporalTest::Bare(e) => roots.push(e),
            TemporalTest::Enabled { act, sub }
            | TemporalTest::Angle { act, sub, .. }
            | TemporalTest::Square { act, sub }
            | TemporalTest::Implied { act, sub } => {
                roots.push(act);
                roots.push(sub);
            }
        };
        for a in t.state.iter().chain(&t.step) {
            push_atom(a);
        }
        if let Some(r) = &t.replay {
            for a in r.state.iter().chain(&r.step) {
                push_atom(a);
            }
        }
    }
    for group in let_groups.values() {
        roots.extend(group.defs.iter().map(|d| &d.body));
    }
    let kept = |id: hir::OpId| {
        program.ops[id].params.is_empty()
            && matches!(startup.memos.get(id.index()), Some(Some(Ok(_))))
    };
    warpspec_sema::run_constants::scan_run_constants(
        &program.names,
        program.ops.as_slice(),
        roots,
        kept,
    )
}

struct InputEncoder<'a, F> {
    sink: &'a mut F,
    let_groups: &'a HashMap<ExprId, &'a hir::LetGroup>,
}

impl<F: FnMut(&[u8])> InputEncoder<'_, F> {
    fn startup(&mut self, startup: &CanonStartup, names: &[String], made_models: &[String]) {
        let CanonStartup {
            tree,
            cfg,
            memos,
            rec_doms,
            registers,
            had_effects,
        } = startup;
        self.tag(u8::from(*had_effects));
        self.names(tree, names);
        self.names(tree, made_models);
        self.num(cfg.len() as u64);
        for entry in cfg {
            self.canon_result(entry);
        }
        self.num(memos.len() as u64);
        for entry in memos {
            match entry {
                None => self.tag(0),
                Some(r) => {
                    self.tag(1);
                    self.canon_result(r);
                }
            }
        }
        self.num(rec_doms.len() as u64);
        for entry in rec_doms {
            match entry {
                None => self.tag(0),
                Some(xs) => {
                    self.tag(1);
                    self.list(xs, Self::canon_result);
                }
            }
        }
        self.num(registers.len() as u64);
        for (reg, val) in registers.iter() {
            self.bytes(format!("{reg:?}").as_bytes());
            self.canon_result(val);
        }
    }

    fn names(&mut self, tree: &Tree, names: &[String]) {
        self.num(names.len() as u64);
        for name in names {
            self.bytes(name.as_bytes());
            if let Some(ranked) = tree.names().get(name) {
                self.tag(1);
                self.canon_name(&ranked);
            } else {
                self.tag(0);
            }
        }
    }

    fn run_constants(
        &mut self,
        jvm: &warpspec_sema::JvmProperties,
        config: &CheckerOptions,
        scan: &warpspec_sema::run_constants::RunConstantScan,
    ) {
        if scan.reads_all_jvm {
            self.tag(1);
            self.bytes(format!("{:?}", jvm.profile()).as_bytes());
            let entries: Vec<_> = jvm.iter().collect();
            self.num(entries.len() as u64);
            for (k, v) in entries {
                self.bytes(k.as_bytes());
                self.bytes(v.as_bytes());
            }
        } else {
            self.tag(0);
            let rc = warpspec_sema::run_constants::RunConstants::new(jvm, config);
            self.num(scan.jvm_keys.len() as u64);
            for k in &scan.jvm_keys {
                self.bytes(k.as_bytes());
                let outcome = rc.resolve_outcome(
                    &warpspec_sema::run_constants::RunConstant::JvmProperty(k.clone()),
                );
                self.bytes(format!("{outcome:?}").as_bytes());
            }
        }
    }

    fn options(
        &mut self,
        config: &CheckerOptions,
        reads_config: bool,
        request: CompileRequest,
        plan: CompilePlan,
    ) {
        self.tag(u8::from(reads_config));
        if reads_config {
            self.bytes(format!("{config:?}").as_bytes());
        } else {
            self.bytes(format!("{:?}", cache_config(config)).as_bytes());
        }
        self.bytes(format!("{request:?}").as_bytes());
        self.bytes(format!("{:?}", plan.cache_projection()).as_bytes());
    }

    fn checks(&mut self, checks: &ActiveChecks<'_>) {
        let ActiveChecks {
            invariants,
            init,
            action,
            temporal: temporal_checks,
            constraints,
            action_constraints,
        } = checks;
        for list in [invariants, init, action, temporal_checks] {
            self.list(list, Self::active_check);
        }
        for list in [constraints, action_constraints] {
            self.list(list, Self::active_constraint);
        }
    }

    fn action(&mut self, action: &StartupAction<'_>) {
        let StartupAction {
            name,
            args,
            split,
            expr: act_expr,
            scope: act_scope,
        } = action;
        self.bytes(name.as_bytes());
        match args {
            ActionArgs::None => self.tag(0),
            ActionArgs::Values(vs) => {
                self.tag(1);
                self.list(vs, Self::canon_result);
            }
            ActionArgs::Operator(op) => {
                self.tag(2);
                self.bytes(op.as_bytes());
            }
        }
        self.num(*split);
        self.expr(act_expr);
        self.scope(act_scope);
    }

    fn symmetry(
        &mut self,
        symmetry: &SymmetryGroup<CanonValue>,
        under_symmetry: Option<&UnderSymmetry>,
    ) {
        self.num(symmetry.factors().len() as u64);
        for factor in symmetry.factors() {
            self.list(factor.atoms(), Self::canon_value);
        }
        self.num(symmetry.listed().count() as u64);
        for (factor, images) in symmetry.listed() {
            self.num(factor as u64);
            images.iter().for_each(|&to| self.num(u64::from(to)));
        }

        match under_symmetry {
            None => self.tag(0),
            Some(us) => {
                self.tag(1);
                self.bytes(format!("{us:?}").as_bytes());
            }
        }
    }

    fn temporal(&mut self, temporal: Option<&TemporalPlan<'_>>) {
        let Some(TemporalPlan {
            state,
            step,
            schedule,
            replay,
        }) = temporal
        else {
            return self.tag(0);
        };
        self.tag(1);
        self.list(state, Self::temporal_atom);
        self.list(step, Self::temporal_atom);
        self.bytes(format!("{schedule:?}").as_bytes());
        let Some(TemporalReplay {
            state,
            step,
            formulas,
        }) = replay
        else {
            return self.tag(0);
        };
        self.tag(1);
        self.list(state, Self::temporal_atom);
        self.list(step, Self::temporal_atom);
        self.bytes(format!("{formulas:?}").as_bytes());
    }

    fn list<T>(&mut self, entries: &[T], emit: impl Fn(&mut Self, &T)) {
        self.num(entries.len() as u64);
        for entry in entries {
            emit(self, entry);
        }
    }

    fn bytes(&mut self, b: &[u8]) {
        (self.sink)(&(b.len() as u64).to_le_bytes());
        (self.sink)(b);
    }

    fn tag(&mut self, t: u8) {
        (self.sink)(&[t]);
    }

    fn num(&mut self, n: u64) {
        (self.sink)(&n.to_le_bytes());
    }

    fn opt_str(&mut self, s: Option<&str>) {
        match s {
            None => self.tag(0),
            Some(s) => {
                self.tag(1);
                self.bytes(s.as_bytes());
            }
        }
    }

    fn canon_name(&mut self, name: &warpspec_value::canon::Name) {
        self.num(u64::from(name.rank()));
        self.bytes(name.as_str().as_bytes());
        match name.model_type() {
            None => self.tag(0),
            Some(c) => {
                self.tag(1);
                self.num(u64::from(c as u32));
            }
        }
    }

    fn canon_value(&mut self, v: &CanonValue) {
        use warpspec_value::canon::Node;
        match v.node() {
            Node::Bool(b) => {
                self.tag(1);
                self.tag(u8::from(b));
            }
            Node::Int(i) => {
                self.tag(2);
                (self.sink)(&i.to_le_bytes());
            }
            Node::Str(name) => {
                self.tag(3);
                self.canon_name(name);
            }
            Node::Model(name) => {
                self.tag(4);
                self.canon_name(name);
            }
            Node::Set(xs) => {
                self.tag(5);
                self.list(xs, Self::canon_value);
            }
            Node::Seq(xs) => {
                self.tag(6);
                self.list(xs, Self::canon_value);
            }
            Node::Rec(fs) => {
                self.tag(7);
                self.num(fs.len() as u64);
                for (k, x) in fs {
                    self.canon_name(k);
                    self.canon_value(x);
                }
            }
            Node::Fun(kv) => {
                self.tag(8);
                self.num(kv.len() as u64);
                for (k, x) in kv {
                    self.canon_value(k);
                    self.canon_value(x);
                }
            }
        }
    }

    fn canon_result(&mut self, r: &Result<CanonValue, AdmissionError>) {
        match r {
            Ok(v) => {
                self.tag(1);
                self.canon_value(v);
            }
            Err(e) => {
                self.tag(0);
                self.bytes(e.to_string().as_bytes());
            }
        }
    }

    fn bind(&mut self, b: &hir::Bind) {
        self.num(u64::from(b.n));
        self.tag(u8::from(b.tuple));
        self.tag(u8::from(b.shares_set));
        self.expr(&b.set);
    }

    fn let_group(&mut self, group: &hir::LetGroup) {
        self.num(group.defs.len() as u64);
        for d in &group.defs {
            self.bytes(d.name.as_bytes());
            self.tag(u8::from(d.literal_body));
            self.num(d.params.len() as u64);
            for &p in &d.params {
                self.num(u64::from(p));
            }
            self.expr(&d.body);
            self.tag(u8::from(d.memo));
            self.tag(u8::from(d.uses_cfg_replace));
            self.tag(u8::from(d.recursive));
            self.bytes(format!("{:?}", d.instance).as_bytes());
        }
    }

    fn scope(&mut self, sc: &CapturedScope) {
        self.num(sc.frames.len() as u64);
        for frame in &sc.frames {
            self.num(frame.len() as u64);
            for slot in frame {
                match slot {
                    CapturedBinding::Value(r) => {
                        self.tag(1);
                        self.canon_result(r);
                    }
                    CapturedBinding::Deferred(DeferredBinding::Argument) => self.tag(2),
                    CapturedBinding::Deferred(DeferredBinding::Operator) => self.tag(3),
                    CapturedBinding::Deferred(DeferredBinding::Definition(id)) => {
                        self.tag(4);
                        match self.let_groups.get(id).copied() {
                            None => self.tag(0),
                            Some(group) => {
                                self.tag(1);
                                self.let_group(group);
                            }
                        }
                    }
                }
            }
        }
    }

    fn active_check(&mut self, c: &ActiveCheck<'_>) {
        self.bytes(c.source.property.as_bytes());
        self.bytes(c.source.name.as_bytes());
        self.expr(c.expr);
        self.scope(&c.scope);
    }

    fn active_constraint(&mut self, c: &ActiveConstraint<'_>) {
        self.opt_str(c.name);
        self.expr(c.expr);
    }

    fn temporal_atom(&mut self, a: &TemporalAtom<'_>) {
        self.bytes(a.label.as_bytes());
        match a.test {
            TemporalTest::Pred(e) => {
                self.tag(1);
                self.expr(e);
            }
            TemporalTest::Enabled { act, sub } => {
                self.tag(2);
                self.expr(act);
                self.expr(sub);
            }
            TemporalTest::Angle { act, sub, enabled } => {
                self.tag(3);
                self.expr(act);
                self.expr(sub);
                match enabled {
                    None => self.tag(0),
                    Some(i) => {
                        self.tag(1);
                        self.num(i as u64);
                    }
                }
            }
            TemporalTest::Square { act, sub } => {
                self.tag(4);
                self.expr(act);
                self.expr(sub);
            }
            TemporalTest::Implied { act, sub } => {
                self.tag(5);
                self.expr(act);
                self.expr(sub);
            }
            TemporalTest::Bare(act) => {
                self.tag(6);
                self.expr(act);
            }
        }
        self.scope(&a.scope);
    }

    fn literal(&mut self, lit: &hir::Literal) {
        use hir::Literal;
        match lit {
            Literal::Int(i) => {
                self.tag(1);
                (self.sink)(&i.to_le_bytes());
            }
            Literal::Str(n) => {
                self.tag(2);
                self.num(n.index() as u64);
            }
            Literal::Bool(b) => {
                self.tag(3);
                self.tag(u8::from(*b));
            }
        }
    }

    fn path_element(&mut self, el: &hir::PathEl) {
        use hir::PathEl;
        match el {
            PathEl::Idx(xs) => {
                self.tag(1);
                self.list(xs, Self::expr);
            }
            PathEl::Field(n) => {
                self.tag(2);
                self.num(n.index() as u64);
            }
        }
    }

    fn record_fields(&mut self, fields: &[(hir::Name, hir::Expr)]) {
        self.list(fields, |key, (n, v)| {
            key.num(n.index() as u64);
            key.expr(v);
        });
    }

    fn operands<const N: usize>(&mut self, tag: u8, operands: [&hir::Expr; N]) {
        self.tag(tag);
        for operand in operands {
            self.expr(operand);
        }
    }

    fn expr(&mut self, e: &hir::Expr) {
        self.tag(u8::from(e.named_as_variable));
        self.tag(u8::from(e.let_private));
        match e.reference() {
            None => self.tag(0),
            Some(r) => {
                self.tag(1);
                self.tag(match r.entry {
                    hir::Entry::Direct => 0,
                    hir::Entry::Substituted => 1,
                });
                self.num(u64::from(r.synthetic_args));
            }
        }
        match &e.level_body {
            None => self.tag(0),
            Some(lb) => {
                self.tag(1);
                self.expr(lb);
            }
        }

        self.kind(&e.kind);
    }

    fn kind(&mut self, kind: &hir::ExprKind) {
        use hir::ExprKind;
        match kind {
            ExprKind::Lit(lit) => {
                self.tag(1);
                self.literal(lit);
            }
            ExprKind::Const(c) => {
                self.tag(2);
                self.num(c.index() as u64);
            }
            ExprKind::EvalError(msg) => {
                self.tag(3);
                self.bytes(msg.as_bytes());
            }
            ExprKind::Unsupported(msg) => {
                self.tag(4);
                self.bytes(msg.as_bytes());
            }
            ExprKind::Local(slot) => {
                self.tag(5);
                self.num(u64::from(slot.depth));
                self.num(u64::from(slot.idx));
            }
            ExprKind::Label(inner) => self.operands(6, [inner]),
            ExprKind::Var(v) => {
                self.tag(7);
                self.num(v.index() as u64);
            }
            ExprKind::Primed(v) => {
                self.tag(8);
                self.num(v.index() as u64);
            }
            ExprKind::Prime(inner) => self.operands(9, [inner]),
            ExprKind::Fresh(f) => {
                self.tag(10);
                self.num(u64::from(f.slot));
                self.expr(&f.sub);
            }
            ExprKind::Call(op, args) => {
                self.tag(11);
                self.num(op.index() as u64);
                self.list(args, Self::expr);
            }
            ExprKind::CallLocal(slot, args) => {
                self.tag(12);
                self.num(u64::from(slot.depth));
                self.num(u64::from(slot.idx));
                self.list(args, Self::expr);
            }
            ExprKind::Lambda(lam) => {
                self.tag(13);
                self.num(u64::from(lam.params));
                self.tag(u8::from(lam.literal_body));
                self.expr(&lam.body);
            }
            ExprKind::OpRef(op) => {
                self.tag(14);
                self.num(op.index() as u64);
            }
            ExprKind::Builtin(b, args) => {
                self.tag(15);
                self.bytes(format!("{b:?}").as_bytes());
                self.list(args, Self::expr);
            }
            ExprKind::And(xs) => {
                self.tag(16);
                self.list(xs, Self::expr);
            }
            ExprKind::Or(xs) => {
                self.tag(17);
                self.list(xs, Self::expr);
            }
            ExprKind::Not(x) => self.operands(18, [x]),
            ExprKind::Implies(a, b) => self.operands(19, [a, b]),
            ExprKind::Equiv(a, b) => self.operands(20, [a, b]),
            ExprKind::Eq(a, b) => self.operands(21, [a, b]),
            ExprKind::Neq(a, b) => self.operands(22, [a, b]),
            ExprKind::In(a, b) => self.operands(23, [a, b]),
            ExprKind::NotIn(a, b) => self.operands(24, [a, b]),
            ExprKind::If(c, t, f) => self.operands(25, [c, t, f]),
            ExprKind::Case(arms, other) => {
                self.tag(26);
                self.num(arms.len() as u64);
                for (g, b) in arms {
                    self.expr(g);
                    self.expr(b);
                }
                match other {
                    None => self.tag(0),
                    Some(o) => {
                        self.tag(1);
                        self.expr(o);
                    }
                }
            }
            ExprKind::Let(group, body) => {
                self.tag(27);
                self.let_group(group);
                self.expr(body);
            }
            ExprKind::Quant(all, binds, body) => {
                self.tag(28);
                self.tag(u8::from(*all));
                self.list(binds, Self::bind);
                self.expr(body);
            }
            ExprKind::Choose(b, body) => {
                self.tag(29);
                self.bind(b);
                self.expr(body);
            }
            ExprKind::SetEnum(xs) => {
                self.tag(30);
                self.list(xs, Self::expr);
            }
            ExprKind::SetFilter(b, body) => {
                self.tag(31);
                self.bind(b);
                self.expr(body);
            }
            ExprKind::SetMap(body, binds) => {
                self.tag(32);
                self.expr(body);
                self.list(binds, Self::bind);
            }
            ExprKind::FuncCons(binds, body) => {
                self.tag(33);
                self.list(binds, Self::bind);
                self.expr(body);
            }
            ExprKind::FuncSet(a, b) => self.operands(34, [a, b]),
            ExprKind::Record(fs) => {
                self.tag(35);
                self.record_fields(fs);
            }
            ExprKind::RecordSet(fs) => {
                self.tag(36);
                self.record_fields(fs);
            }
            ExprKind::Except(base, specs) => {
                self.tag(37);
                self.expr(base);
                self.num(specs.len() as u64);
                for (path, v) in specs {
                    self.list(path, Self::path_element);
                    self.expr(v);
                }
            }
            ExprKind::App(f, args) => {
                self.tag(38);
                self.expr(f);
                self.list(args, Self::expr);
            }
            ExprKind::Field(base, n) => {
                self.tag(39);
                self.expr(base);
                self.num(n.index() as u64);
            }
            ExprKind::Tuple(xs) => {
                self.tag(40);
                self.list(xs, Self::expr);
            }
            ExprKind::Product(xs) => {
                self.tag(41);
                self.list(xs, Self::expr);
            }
            ExprKind::Unchanged(x) => self.operands(42, [x]),
            ExprKind::SquareAct(a, v) => self.operands(43, [a, v]),
            ExprKind::AngleAct(a, v) => self.operands(44, [a, v]),
            ExprKind::Compose(a, b) => self.operands(45, [a, b]),
            ExprKind::Enabled(x) => self.operands(46, [x]),
            ExprKind::Temporal(t, xs) => {
                self.tag(47);
                self.bytes(format!("{t:?}").as_bytes());
                self.list(xs, Self::expr);
            }
        }
    }
}

/// When the search does not read `TLCGet("config")`, only the scheduler's worker count and
/// random-walk parameters can vary between runs of the same code. Expansion policy stays part of
/// the key. Any worker count the model observed at startup is already in the startup values and
/// registers serialized separately.
fn cache_config(config: &CheckerOptions) -> CheckerOptions {
    CheckerOptions {
        workers: 1,
        walk: None,
        ..config.clone()
    }
}
