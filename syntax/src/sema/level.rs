//! SANY's level checking (`levelCheck` of each `LevelNode` subclass)
//!
//! The checker computes, for every node it visits, the fields of SANY's `LevelNode` (held in
//! [`LevelData`]) and, for definitions, the fields of `AnyDefNode` (held in [`DefLevels`]),
//! reporting SANY's level errors. It ports the Java node by node, including the places where
//! SANY's behavior is odd; those are marked where they happen
//!
//! Three SANY quirks shape how level data is read rather than computed:
//!
//! - `AssumeNode` and `LabelNode` override the `LevelNode` getters to return their body's data
//!   (except `getNonLeibnizParams`, which they leave alone), so their own fields stay unused
//! - `OpArgNode` and `NewSymbNode` alias some of their fields to the HashSets of the node they
//!   wrap instead of copying them, so later in-place growth of those sets shows through
//! - `InstanceNode.getLevel` always returns 0
//!
//! The private getters below follow those rules; [`exported_level`] gives what SANY's XML
//! export writes as a node's level

mod appl;
mod builtins;
mod defs;
mod proof;
mod subst;
#[cfg(test)]
mod tests;

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use crate::diag::Phase;
use crate::sema::Report;
use crate::sema::graph::{
    ArgLevelParam, DefLevels, Graph, LevelData, NodeId, NodeKind, OpDefKind, ParamAndPosition,
    kind, levels,
};

/// Sets the level data of the built-in operators, as SANY's `OpDefNode` built-in constructor
/// does from `BuiltInOperators`' table
///
/// Built-ins are the `OpDefNode`s of kind [`OpDefKind::BuiltIn`]; each one named in the table
/// gets its level, `maxLevels`, `weights` and Leibniz flags and is marked checked (iteration
/// 99), so SANY never level-checks it again. `.` and `\neg` have no table entry in SANY either
/// and stay unchecked
pub fn install_builtin_levels(graph: &mut Graph) {
    for id in graph.ids() {
        let NodeKind::OpDef(def) = &graph[id].kind else {
            continue;
        };
        if def.kind != OpDefKind::BuiltIn {
            continue;
        }
        let Some(entry) = builtins::lookup(&def.name) else {
            continue;
        };
        let arity = def.arity;
        let node = &mut graph[id];
        let NodeKind::OpDef(def) = &mut node.kind else {
            unreachable!("matched above");
        };
        def.levels = builtins::def_levels(entry, arity);
        node.level.level = entry.op_level;
        node.level.checked = 99;
    }
}

/// Sets an `OpDeclNode`'s level data as SANY's constructor does; call it when creating every
/// CONSTANT, VARIABLE and NEW declaration
///
/// The level follows from the declaration's kind (the level the generator passes SANY's
/// constructor always does): constants and NEW CONSTANTs 0, variables and NEW VARIABLE or
/// STATE 1, NEW ACTION 2, NEW TEMPORAL 3. Only a module-level CONSTANT puts itself in its
/// `levelParams` and `allParams`; SANY does not do so for a NEW CONSTANT. The node counts as
/// checked from the start (`levelChecked = 1`)
pub fn init_decl_levels(graph: &mut Graph, decl: NodeId) {
    let node = &mut graph[decl];
    let NodeKind::OpDecl(d) = &node.kind else {
        panic!("init_decl_levels called on a node that is not an OpDeclNode");
    };
    let decl_kind = d.kind;
    let level = match decl_kind {
        kind::VARIABLE_DECL | kind::NEW_VARIABLE | kind::NEW_STATE => levels::VARIABLE,
        kind::NEW_ACTION => levels::ACTION,
        kind::NEW_TEMPORAL => levels::TEMPORAL,
        _ => levels::CONSTANT,
    };
    node.level.level = level;
    node.level.checked = 1;
    if decl_kind == kind::CONSTANT_DECL {
        node.level.level_params.insert(decl);
        node.level.all_params.insert(decl);
    }
}

/// Sets a user-defined `OpDefNode`'s [`DefLevels`] as SANY's constructor does; call it when
/// creating every `OpDefNode` of kind [`OpDefKind::UserDefined`] (definitions, LAMBDAs, the
/// definitions an INSTANCE creates, and RECURSIVE declarations)
///
/// Every argument starts at the least restrictive `maxLevels` entry (3) with weight 0 and
/// Leibniz. The arrays are sized by the params the node has now: for a RECURSIVE declaration
/// that is the declaration's placeholder params, and SANY does not resize them when the
/// definition later replaces the params. Built-ins get their data from
/// [`install_builtin_levels`]; module instance names have none
pub fn init_def_levels(graph: &mut Graph, def: NodeId) {
    let NodeKind::OpDef(d) = &mut graph[def].kind else {
        panic!("init_def_levels called on a node that is not an OpDefNode");
    };
    if d.kind != OpDefKind::UserDefined {
        return;
    }
    let n = d.params.len();
    d.levels = DefLevels {
        max_levels: vec![levels::MAX; n],
        weights: vec![0; n],
        min_max_level: Vec::new(),
        op_level_cond: Vec::new(),
        is_leibniz: true,
        is_leibniz_arg: vec![true; n],
    };
}

/// `ModuleNode.levelCheck(errors)`: level-checks a module (with the next iteration number, as
/// SANY's driver does), reporting errors to `report`
pub fn check_module(graph: &mut Graph, module: NodeId, report: &mut Report) {
    let module_name: Rc<str> = graph[module]
        .name()
        .cloned()
        .unwrap_or_else(|| Rc::from(""));
    let itr = graph[module].level.checked + 1;
    let mut checker = Checker {
        g: graph,
        report,
        module_name,
    };
    checker.check(module, itr);
}

/// The level SANY's XML export writes for a node: what its `getLevel()` returns, or `None`
/// where that throws because the node was never level-checked (the export then omits it)
pub fn exported_level(graph: &Graph, id: NodeId) -> Option<i32> {
    let node = &graph[id];
    match &node.kind {
        // `getLevel` always returns 0
        NodeKind::Instance(_) => Some(levels::CONSTANT),
        // `getLevel` always throws
        NodeKind::Module(_) => None,
        // `getLevel` returns the expression's, without checking the node itself
        NodeKind::Assume(assume) => exported_level(graph, assume.expr),
        NodeKind::Label(label) => {
            if node.level.checked == 0 {
                None
            } else {
                exported_level(graph, label.body)
            }
        }
        _ => (node.level.checked != 0).then_some(node.level.level),
    }
}

/// The `LevelNode` fields a getter can return
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Field {
    Level,
    LevelParams,
    AllParams,
    LevelConstraints,
    ArgLevelConstraints,
    ArgLevelParams,
}

/// The node whose own field `field` of node `id` SANY's getter returns
///
/// `getNonLeibnizParams` is never overridden or aliased, so it has no entry here
fn owner(graph: &Graph, mut id: NodeId, field: Field) -> NodeId {
    loop {
        let node = &graph[id];
        let next = match &node.kind {
            NodeKind::Assume(assume) => Some(assume.expr),
            NodeKind::Label(label) => Some(label.body),
            // aliased in `levelCheck` (its `level`, `levelConstraints` and
            // `argLevelConstraints` are copied there instead: the level is an int, and an
            // `OpDefNode` replaces rather than updates its constraint maps)
            NodeKind::OpArg(arg)
                if node.level.checked > 0
                    && matches!(
                        field,
                        Field::LevelParams | Field::AllParams | Field::ArgLevelParams
                    ) =>
            {
                Some(arg.op)
            }
            // aliased in `levelCheck` when there is a set
            NodeKind::NewSymb(new) if node.level.checked > 0 && field != Field::Level => new.set,
            _ => None,
        };
        match next {
            Some(next) => id = next,
            None => return id,
        }
    }
}

/// `getLevel()`
fn level_of(graph: &Graph, id: NodeId) -> i32 {
    graph[owner(graph, id, Field::Level)].level.level
}

/// `getLevelParams()`
fn level_params_of(graph: &Graph, id: NodeId) -> &BTreeSet<NodeId> {
    &graph[owner(graph, id, Field::LevelParams)]
        .level
        .level_params
}

/// The names of the parameters `getAllParams()` holds for a node: the constants, variables and
/// formal parameters that appear in it, directly or through the definitions it uses
pub fn exported_all_params(graph: &Graph, id: NodeId) -> Vec<&str> {
    all_params_of(graph, id)
        .iter()
        .map(|&p| name_of(graph, p))
        .collect()
}

/// `getAllParams()`
fn all_params_of(graph: &Graph, id: NodeId) -> &BTreeSet<NodeId> {
    &graph[owner(graph, id, Field::AllParams)].level.all_params
}

/// `getNonLeibnizParams()`
fn non_leibniz_params_of(graph: &Graph, id: NodeId) -> &BTreeSet<NodeId> {
    &graph[id].level.non_leibniz_params
}

/// `getLevelConstraints()`
fn level_constraints_of(graph: &Graph, id: NodeId) -> &BTreeMap<NodeId, i32> {
    &graph[owner(graph, id, Field::LevelConstraints)]
        .level
        .level_constraints
}

/// `getArgLevelConstraints()`
fn arg_level_constraints_of(graph: &Graph, id: NodeId) -> &BTreeMap<ParamAndPosition, i32> {
    &graph[owner(graph, id, Field::ArgLevelConstraints)]
        .level
        .arg_level_constraints
}

/// `getArgLevelParams()`
fn arg_level_params_of(graph: &Graph, id: NodeId) -> &BTreeSet<ArgLevelParam> {
    &graph[owner(graph, id, Field::ArgLevelParams)]
        .level
        .arg_level_params
}

/// `SetOfLevelConstraints.put`: keeps the lower level
fn put_level_constraint(set: &mut BTreeMap<NodeId, i32>, param: NodeId, level: i32) {
    let entry = set.entry(param).or_insert(levels::MAX);
    *entry = (*entry).min(level);
}

/// `SetOfArgLevelConstraints.put`: keeps the higher level
fn put_arg_level_constraint(
    set: &mut BTreeMap<ParamAndPosition, i32>,
    pap: ParamAndPosition,
    level: i32,
) {
    let entry = set.entry(pap).or_insert(levels::MIN);
    *entry = (*entry).max(level);
}

/// `SymbolNode.isParam()`: an `OpDeclNode` or `FormalParamNode`
fn is_param(graph: &Graph, id: NodeId) -> bool {
    matches!(
        graph[id].kind,
        NodeKind::OpDecl(_) | NodeKind::FormalParam(_)
    )
}

/// Whether the node implements `AnyDefNode`: an `OpDefNode` or `ThmOrAssumpDefNode`
fn is_any_def(graph: &Graph, id: NodeId) -> bool {
    matches!(
        graph[id].kind,
        NodeKind::OpDef(_) | NodeKind::ThmOrAssumpDef(_)
    )
}

/// `SymbolNode.getArity()`
fn arity_of(graph: &Graph, id: NodeId) -> i32 {
    match &graph[id].kind {
        NodeKind::OpDef(d) => d.arity,
        NodeKind::OpDecl(d) => d.arity,
        NodeKind::FormalParam(p) => p.arity,
        NodeKind::ThmOrAssumpDef(d) => d.arity,
        NodeKind::OpArg(a) => a.arity,
        NodeKind::Label(l) => l.arity,
        NodeKind::Module(_) => -2,
        _ => 0,
    }
}

/// The arity as a loop bound (an arity of -1 or -2 gives no iterations)
fn arity_len(graph: &Graph, id: NodeId) -> usize {
    usize::try_from(arity_of(graph, id)).unwrap_or(0)
}

/// The symbol's name, as `getName().toString()` gives it
fn name_of(graph: &Graph, id: NodeId) -> &str {
    graph[id].name().map_or("", |name| name.as_ref())
}

/// An `AnyDefNode`'s level results, params and arity
fn any_def(graph: &Graph, id: NodeId) -> (&DefLevels, &[NodeId], i32) {
    match &graph[id].kind {
        NodeKind::OpDef(d) => (&d.levels, &d.params, d.arity),
        NodeKind::ThmOrAssumpDef(d) => (&d.levels, &d.params, d.arity),
        _ => panic!("not an AnyDefNode"),
    }
}

/// `AnyDefNode.getMaxLevel(i)`; an argument past the end of `maxLevels` (where SANY would
/// throw, which no well-formed graph reaches) allows any level
fn max_level(graph: &Graph, def: NodeId, i: usize) -> i32 {
    let (levels, _, arity) = any_def(graph, def);
    let idx = if arity == -1 { 0 } else { i };
    levels.max_levels.get(idx).copied().unwrap_or(levels::MAX)
}

/// `AnyDefNode.getWeight(i)`; past the end (unreachable, as for [`max_level`]) it is 0
fn weight(graph: &Graph, def: NodeId, i: usize) -> i32 {
    let (levels, _, arity) = any_def(graph, def);
    let idx = if arity == -1 { 0 } else { i };
    levels.weights.get(idx).copied().unwrap_or(0)
}

/// `AnyDefNode.getMinMaxLevel(i, j)`: `ConstantLevel` while `minMaxLevel` is still null
/// (built-ins, and definitions not yet checked)
fn min_max_level(graph: &Graph, def: NodeId, i: usize, j: usize) -> i32 {
    let (levels, _, _) = any_def(graph, def);
    levels
        .min_max_level
        .get(i)
        .and_then(|row| row.get(j))
        .copied()
        .unwrap_or(levels::CONSTANT)
}

/// `AnyDefNode.getOpLevelCond(i, j, k)`: false while `opLevelCond` is still null
fn op_level_cond(graph: &Graph, def: NodeId, i: usize, j: usize, k: usize) -> bool {
    let (levels, _, _) = any_def(graph, def);
    levels
        .op_level_cond
        .get(i)
        .and_then(|row| row.get(j))
        .and_then(|row| row.get(k))
        .copied()
        .unwrap_or(false)
}

/// `AnyDefNode.getIsLeibnizArg()[i]`
fn is_leibniz_arg(graph: &Graph, def: NodeId, i: usize) -> bool {
    let (levels, _, _) = any_def(graph, def);
    levels.is_leibniz_arg.get(i).copied().unwrap_or(true)
}

/// `ArgLevelParam.occur(symbols)`
fn alp_occurs(alp: &ArgLevelParam, symbols: &[NodeId]) -> bool {
    symbols.contains(&alp.op) || symbols.contains(&alp.param)
}

/// `LevelNode.addTemporalLevelConstraintToConstants`: constrains every CONSTANT among `params`
/// to `ActionLevel` (despite the name, which SANY's code does not match)
fn add_temporal_level_constraint_to_constants(
    graph: &Graph,
    params: &BTreeSet<NodeId>,
    constraints: &mut BTreeMap<NodeId, i32>,
) {
    for &param in params {
        if graph[param].kind_number() == kind::CONSTANT_DECL {
            put_level_constraint(constraints, param, levels::ACTION);
        }
    }
}

/// One level-checking run over a module and whatever it reaches
struct Checker<'a> {
    g: &'a mut Graph,
    report: &'a mut Report,
    /// The module `check_module` was called on, for errors at nodes without a location
    module_name: Rc<str>,
}

impl Checker<'_> {
    fn data(&mut self, id: NodeId) -> &mut LevelData {
        &mut self.g[id].level
    }

    /// Reports a level error at `at`'s location
    fn error(&mut self, at: NodeId, message: String) {
        let loc = self.g[at].loc.clone();
        self.report
            .error(Phase::Level, &self.module_name, loc.as_ref(), message);
    }

    /// `levelCheck(itr, errors)`: dispatches on the node's class
    fn check(&mut self, id: NodeId, itr: i32) -> bool {
        match &self.g[id].kind {
            NodeKind::OpAppl(_) => self.check_op_appl(id, itr),
            NodeKind::OpDef(_) => self.check_op_def(id, itr),
            NodeKind::ThmOrAssumpDef(_) => self.check_thm_or_assump_def(id, itr),
            NodeKind::Module(_) => self.check_module(id, itr),
            NodeKind::LetIn(_) => self.check_let_in(id, itr),
            NodeKind::SubstIn(_) => self.check_subst_in(id, itr),
            NodeKind::Instance(_) => self.check_instance(id, itr),
            NodeKind::Assume(_) => self.check_assume(id, itr),
            NodeKind::Theorem(_) => self.check_theorem(id, itr),
            NodeKind::AssumeProve(_) => self.check_assume_prove(id, itr),
            NodeKind::NewSymb(_) => self.check_new_symb(id, itr),
            NodeKind::LeafProof(p) => {
                let facts = p.facts.clone();
                self.check_subnodes(id, itr, &facts)
            }
            NodeKind::NonLeafProof(p) => {
                let subs: Vec<NodeId> = p.steps.iter().chain(&p.insts).copied().collect();
                self.check_subnodes(id, itr, &subs)
            }
            NodeKind::DefStep(d) => {
                let defs = d.defs.clone();
                self.check_subnodes(id, itr, &defs)
            }
            NodeKind::UseOrHide(u) => {
                // the defs are not level-checked
                let facts = u.facts.clone();
                self.check_subnodes(id, itr, &facts)
            }
            NodeKind::Label(_) => self.check_label(id, itr),
            NodeKind::At(_) => self.check_at(id, itr),
            NodeKind::OpArg(_) => self.check_op_arg(id, itr),
            NodeKind::FormalParam(_) => {
                // there is never a need to do this more than once
                let data = self.data(id);
                if data.checked == 0 {
                    data.checked = itr;
                    data.level_params.insert(id);
                    data.all_params.insert(id);
                }
                true
            }
            NodeKind::Numeral(_) | NodeKind::Decimal(_) | NodeKind::Str(_) => {
                self.data(id).checked = itr;
                true
            }
            // its level data is set when it is created
            NodeKind::OpDecl(_) => true,
        }
    }

    /// `LevelNode.levelCheckSubnodes`: combines the level data of `subs`, skipping modules
    /// and module instance names (which only appear among the facts of a proof)
    fn check_subnodes(&mut self, id: NodeId, itr: i32, subs: &[NodeId]) -> bool {
        if self.g[id].level.checked >= itr {
            return self.g[id].level.correct;
        }
        self.combine_subnodes(id, itr, subs)
    }

    /// The body of [`Self::check_subnodes`] after its already-checked test
    fn combine_subnodes(&mut self, id: NodeId, itr: i32, subs: &[NodeId]) -> bool {
        self.data(id).checked = itr;
        for &sub in subs {
            let skip = match &self.g[sub].kind {
                NodeKind::Module(_) => true,
                NodeKind::OpDef(d) => d.kind == OpDefKind::ModuleInstance,
                _ => false,
            };
            if skip {
                continue;
            }
            let sub_correct = self.check(sub, itr);
            let data = &mut self.g[id].level;
            data.correct = sub_correct && data.correct;
            let level = level_of(self.g, sub);
            let data = self.data(id);
            data.level = data.level.max(level);
            self.add_level_params(id, sub);
            self.put_all_level_constraints(id, sub);
            self.put_all_arg_level_constraints(id, sub);
            self.add_arg_level_params(id, sub);
            self.add_all_params(id, sub);
            self.add_non_leibniz_params(id, sub);
        }
        self.g[id].level.correct
    }

    /// `this.levelParams.addAll(from.getLevelParams())`
    fn add_level_params(&mut self, to: NodeId, from: NodeId) {
        let add: Vec<NodeId> = level_params_of(self.g, from).iter().copied().collect();
        self.data(to).level_params.extend(add);
    }

    /// `this.allParams.addAll(from.getAllParams())`
    fn add_all_params(&mut self, to: NodeId, from: NodeId) {
        let add: Vec<NodeId> = all_params_of(self.g, from).iter().copied().collect();
        self.data(to).all_params.extend(add);
    }

    /// `this.nonLeibnizParams.addAll(from.getNonLeibnizParams())`
    fn add_non_leibniz_params(&mut self, to: NodeId, from: NodeId) {
        let add: Vec<NodeId> = non_leibniz_params_of(self.g, from)
            .iter()
            .copied()
            .collect();
        self.data(to).non_leibniz_params.extend(add);
    }

    /// `this.levelConstraints.putAll(from.getLevelConstraints())`
    fn put_all_level_constraints(&mut self, to: NodeId, from: NodeId) {
        let add: Vec<(NodeId, i32)> = level_constraints_of(self.g, from)
            .iter()
            .map(|(&p, &l)| (p, l))
            .collect();
        let set = &mut self.data(to).level_constraints;
        for (param, level) in add {
            put_level_constraint(set, param, level);
        }
    }

    /// `this.argLevelConstraints.putAll(from.getArgLevelConstraints())`
    fn put_all_arg_level_constraints(&mut self, to: NodeId, from: NodeId) {
        let add: Vec<(ParamAndPosition, i32)> = arg_level_constraints_of(self.g, from)
            .iter()
            .map(|(&p, &l)| (p, l))
            .collect();
        let set = &mut self.data(to).arg_level_constraints;
        for (pap, level) in add {
            put_arg_level_constraint(set, pap, level);
        }
    }

    /// `this.argLevelParams.addAll(from.getArgLevelParams())`
    fn add_arg_level_params(&mut self, to: NodeId, from: NodeId) {
        let add: Vec<ArgLevelParam> = arg_level_params_of(self.g, from).iter().copied().collect();
        self.data(to).arg_level_params.extend(add);
    }

    /// `LabelNode.levelCheck`: checks the params and body; the label's level data is its
    /// body's (see [`owner`])
    fn check_label(&mut self, id: NodeId, itr: i32) -> bool {
        if self.g[id].level.checked >= itr {
            return true;
        }
        self.data(id).checked = itr;
        let NodeKind::Label(label) = &self.g[id].kind else {
            unreachable!()
        };
        let params = label.params.clone();
        let body = label.body;
        for param in params {
            self.check(param, itr);
        }
        self.check(body, itr)
    }

    /// `AtNode.levelCheck`: the level data of the EXCEPT's function and of the clauses before
    /// the one holding the `@`
    fn check_at(&mut self, id: NodeId, itr: i32) -> bool {
        if self.g[id].level.checked >= itr {
            return true;
        }
        self.data(id).checked = itr;
        let NodeKind::At(at) = &self.g[id].kind else {
            unreachable!()
        };
        let component = at.except_component_ref;
        let NodeKind::OpAppl(except) = &self.g[at.except_ref].kind else {
            panic!("an AtNode's exceptRef is an OpApplNode");
        };
        let args: Vec<NodeId> = except
            .operands
            .iter()
            .map(|arg| arg.expect("an EXCEPT has no null operands"))
            .collect();
        // the args before the clause holding the `@`; SANY still checks that clause itself
        let mut prefix = 0;
        if let Some((&first, rest)) = args.split_first() {
            self.check(first, itr);
            let level = level_of(self.g, first);
            self.data(id).level = level;
            prefix = 1;
            for &arg in rest {
                self.check(arg, itr);
                if arg == component {
                    break;
                }
                let level = level_of(self.g, arg);
                let data = self.data(id);
                data.level = data.level.max(level);
                prefix += 1;
            }
        }
        for &arg in &args[..prefix] {
            self.add_level_params(id, arg);
            self.add_all_params(id, arg);
            self.put_all_level_constraints(id, arg);
            self.put_all_arg_level_constraints(id, arg);
            self.add_arg_level_params(id, arg);
        }
        true
    }

    /// `OpArgNode.levelCheck`: takes the operator's level data (its param sets by alias, see
    /// [`owner`])
    fn check_op_arg(&mut self, id: NodeId, itr: i32) -> bool {
        if self.g[id].level.checked >= itr {
            return self.g[id].level.correct;
        }
        self.data(id).checked = itr;
        let NodeKind::OpArg(arg) = &self.g[id].kind else {
            unreachable!()
        };
        let op = arg.op;
        let correct = self.check(op, itr);
        let level = level_of(self.g, op);
        let constraints = level_constraints_of(self.g, op).clone();
        let arg_constraints = arg_level_constraints_of(self.g, op).clone();
        let data = self.data(id);
        data.correct = correct;
        data.level = level;
        data.level_constraints = constraints;
        data.arg_level_constraints = arg_constraints;
        correct
    }
}
