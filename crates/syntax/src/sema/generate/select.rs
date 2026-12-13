//! `selectorToNode`: the resolution of a `!`-separated name such as `I(a)!Op(b)`,
//! `Def!lab!2` or `<1>3!<<`

use std::rc::Rc;

use super::builtins::op;
use super::context::CtxId;
use super::{Gen, Generator, UserOpDef};
use crate::ast::{GeneralId, OpArgs, OpOrExpr, PathKind};
use crate::diag::Range;
use crate::sema::graph::{NodeId, NodeKind, kind};

/// `NameSel`: an identifier, operator symbol or step number
const NAME_SEL: i32 = -1;
/// `NullSel`: `!(args)`
const NULL_SEL: i32 = -2;
/// `GGSel`: `!>>`
const GG_SEL: i32 = -3;
/// `LLSel`: `!<<`
const LL_SEL: i32 = -4;
/// `ColonSel`: `!:`
const COLON_SEL: i32 = -5;
/// `AtSel`: `!@`
const AT_SEL: i32 = -6;
/// `UnknownSel`: an unexpected selector token such as `N_IdentifierTuple`
const UNKNOWN_SEL: i32 = 0;

/// SANY's `Selector`: one entry per `!`-separated element
pub(super) struct Selector<'a> {
    /// `ops`: a selector code above, or the operand number of `!i`
    ops: Vec<i32>,
    /// `opNames`: the element's name, or `N_StructOp` and `N_OpArgs` as SANY spells the
    /// numbered and argument-only selectors
    names: Vec<Rc<str>>,
    /// `opsSTN`: where each element's selector is, without its `!` or arguments
    ranges: Vec<Range>,
    /// `args`: each element's arguments
    args: Vec<Option<&'a OpArgs>>,
    /// `selSTN`: the whole name
    range: Range,
}

impl<'a> Selector<'a> {
    /// `genIdToSelector`
    pub(super) fn new(gid: &'a GeneralId, generator: &mut Generator<'_>) -> Self {
        let mut sel = Selector {
            ops: Vec::new(),
            names: Vec::new(),
            ranges: Vec::new(),
            args: Vec::new(),
            range: gid.range,
        };
        for elem in &gid.path {
            let (code, name, range) = match &elem.kind {
                PathKind::Name(ident) => (NAME_SEL, ident.name.clone(), ident.range),
                PathKind::Args => (
                    NULL_SEL,
                    Rc::from("N_OpArgs"),
                    elem.args.as_ref().map_or(elem.range, |args| args.range),
                ),
                PathKind::Struct(s) => {
                    let range = struct_token_range(elem.range, s);
                    match &**s {
                        ">>" => (GG_SEL, s.clone(), range),
                        "<<" => (LL_SEL, s.clone(), range),
                        ":" => (COLON_SEL, s.clone(), range),
                        "@" => (AT_SEL, s.clone(), range),
                        digits => (digits.parse().unwrap_or(-1), Rc::from("N_StructOp"), range),
                    }
                }
                PathKind::IdentTuple => {
                    generator.error(Some(elem.range), "Unexpected token found.".to_owned());
                    (UNKNOWN_SEL, Rc::from("N_IdentifierTuple"), elem.range)
                }
            };
            sel.ops.push(code);
            sel.names.push(name);
            sel.ranges.push(range);
            sel.args.push(elem.args.as_ref());
        }
        sel
    }

    fn len(&self) -> usize {
        self.ops.len()
    }

    /// `selectorItemToString`
    fn item(&self, idx: usize) -> String {
        match &*self.names[idx] {
            "N_StructOp" => format!("argument selector {}", self.ops[idx]),
            "N_OpArgs" => "!(...)".to_owned(),
            name => name.to_owned(),
        }
    }

    fn arg_count(&self, idx: usize) -> usize {
        self.arg_items(idx).len()
    }

    fn arg_items(&self, idx: usize) -> &'a [OpOrExpr] {
        self.args[idx].map_or(&[], |args| &args.items)
    }
}

/// Where the selector token of a `!<<`, `!>>`, `!:`, `!@` or `!i` element is: the element
/// ends with it, since structural selectors take no arguments and fit on one line
fn struct_token_range(elem: Range, text: &str) -> Range {
    let len = text.chars().count() as u32;
    Range {
        begin_line: elem.end_line,
        begin_col: elem.end_col + 1 - len,
        ..elem
    }
}

/// `ArgNum`: the operand an `!i`, `!<<` or `!>>` selects among `arity`, or -1
fn arg_num(op: i32, arity: usize) -> i32 {
    let arity = arity as i32;
    if op > 0 {
        return if op <= arity { op } else { -1 };
    }
    match op {
        LL_SEL if arity > 0 => 1,
        GG_SEL if arity == 2 => 2,
        _ => -1,
    }
}

/// `params` and `allArgs`: the parameters a selection instantiates so far, and the
/// arguments it gives them; the selection is an application of a LAMBDA over the parameters
#[derive(Default)]
struct Instantiation {
    params: Vec<NodeId>,
    args: Vec<Option<NodeId>>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    FindingOpName,
    FollowingLabels,
    FindingSubExpr,
    Start,
}

impl Generator<'_> {
    /// Reports an error and gives `nullOAN`, as `selectorToNode`'s error exits do
    fn sel_fail(&mut self, range: Range, message: String) -> Gen<NodeId> {
        self.error(Some(range), message);
        Ok(self.null_oan())
    }

    /// `reportSelectorError`
    fn report_selector_error(&mut self, sel: &Selector<'_>, idx: usize) -> Gen<NodeId> {
        let item = sel.item(idx);
        self.sel_fail(
            sel.ranges[idx],
            format!("Nonexistent operand specified by `{item}'."),
        )
    }

    /// `isNullSelection`
    fn is_null_selection(&mut self, node: Option<NodeId>, sel: &Selector<'_>, idx: usize) -> bool {
        if node.is_none() {
            let item = sel.item(idx);
            self.error(
                Some(sel.ranges[idx]),
                format!(
                    "An unexpected null node specified by '{item}'.\nThis is probably due to a previous error."
                ),
            );
        }
        node.is_none()
    }

    fn labels_of(&self, node: NodeId, name: &str) -> Option<NodeId> {
        let labels = match &self.graph[node].kind {
            NodeKind::OpDef(d) => d.labels.as_ref(),
            NodeKind::ThmOrAssumpDef(d) => d.labels.as_ref(),
            NodeKind::Label(l) => l.labels.as_ref(),
            _ => None,
        };
        labels.and_then(|l| l.get(name).copied())
    }

    /// `illegalLabelRef`
    fn illegal_label_ref(&mut self, label: NodeId, range: Range) -> Gen<bool> {
        let NodeKind::Label(l) = &self.graph[label].kind else {
            return Ok(false);
        };
        let Some(goal) = l.goal else {
            return Ok(false);
        };
        let clause = l.goal_clause;
        let def = self.thm_def(goal);
        let suffices = def.suffices;
        match def.body.map(|b| &self.graph[b].kind) {
            Some(NodeKind::AssumeProve(ap)) => Ok(ap
                .in_scope_of_decl
                .get(clause as usize)
                .copied()
                .unwrap_or(false)
                && suffices == ap.in_proof),
            _ => Err(self.abort(
                Some(range),
                "Internal error: Expecting label to be in AssumeProveNode, but it's not."
                    .to_owned(),
            )),
        }
    }

    /// `illegalAPPosRef`
    fn illegal_ap_pos_ref(&self, ap: NodeId, pos: usize) -> bool {
        let NodeKind::AssumeProve(ap) = &self.graph[ap].kind else {
            return false;
        };
        ap.in_scope_of_decl[pos - 1]
            && ap
                .goal
                .is_none_or(|goal| self.thm_def(goal).suffices == ap.in_proof)
    }

    /// `selectorToNode`: what `sel` names; `expected_arity` is 0 for an expression, the
    /// arity of the operator argument wanted, or -1 for a DEF entry
    pub(super) fn selector_to_node(
        &mut self,
        sel: &Selector<'_>,
        expected_arity: i32,
        is_fact: bool,
        is_def: bool,
        cm: NodeId,
    ) -> Gen<NodeId> {
        let n = sel.len();
        let mut subst_in_prefix: Vec<NodeId> = Vec::new();
        let mut inst = Instantiation::default();
        let mut cur_name: Option<Rc<str>> = None;
        let mut cur_name_loc: Option<Range> = None;
        let mut cur_node: Option<NodeId> = None;
        let mut idx = 0;
        let mut mode = Mode::FindingOpName;
        let mut prev_mode = Mode::Start;
        let mut let_in_context: Option<CtxId> = None;
        let mut op_def_arity_found = 0i32;
        let mut op_def_args: Vec<Option<NodeId>> = Vec::new();
        let mut first_finding_op_name = true;
        let mut sub_expr_of: Option<NodeId> = None;
        let mut in_ap_suffices = false;

        while idx < n {
            if ((sel.ops[idx] != NAME_SEL && sel.ops[idx] != NULL_SEL) || expected_arity != 0)
                && sel.args[idx].is_some()
            {
                let item = sel.item(idx);
                return self.sel_fail(
                    sel.ranges[idx],
                    format!("Selector `{item}' should not have argument(s)."),
                );
            }
            match mode {
                Mode::FindingOpName | Mode::Start => {
                    let mut new_symbol = None;
                    let mut new_name: Option<Rc<str>> = None;
                    let mut temp_args: Vec<&OpOrExpr> = Vec::new();
                    while new_symbol.is_none() && idx < n {
                        new_name = (sel.ops[idx] == NAME_SEL).then(|| match &cur_name {
                            None => sel.names[idx].clone(),
                            Some(cur) => Rc::from(format!("{cur}!{}", sel.names[idx])),
                        });
                        if cur_name.is_none() && sel.ops[idx] != NAME_SEL {
                            if idx == 0 {
                                return self.sel_fail(
                                    sel.ranges[idx],
                                    format!(
                                        "Need name or step number here, not `{}'.",
                                        sel.names[idx]
                                    ),
                                );
                            }
                            return Err(self.abort(
                                Some(sel.ranges[idx]),
                                "Internal error: should have name here.".to_owned(),
                            ));
                        }
                        if let Some(name) = &new_name {
                            new_symbol = match let_in_context {
                                None => self.resolve_symbol(name),
                                Some(ctx) => self.table.contexts[ctx.0].symbol(name),
                            };
                        }
                        if new_symbol.is_none() {
                            if let Some(name) = new_name.clone() {
                                cur_name_loc = Some(extended_by(cur_name_loc, sel.ranges[idx]));
                                cur_name = Some(name);
                            }
                            temp_args.extend(sel.arg_items(idx));
                            idx += 1;
                        }
                    }
                    let Some(symbol) = new_symbol else {
                        let name = cur_name.clone().unwrap_or_else(|| Rc::from(""));
                        return self.sel_fail(
                            cur_name_loc.unwrap_or(sel.range),
                            format!("Unknown operator: `{name}'."),
                        );
                    };
                    cur_node = Some(symbol);
                    cur_name_loc = Some(extended_by(cur_name_loc, sel.ranges[idx]));
                    cur_name = new_name;
                    let name = cur_name.clone().unwrap_or_else(|| Rc::from(""));
                    let k = self.kind_of(symbol);
                    match k {
                        kind::CONSTANT_DECL
                        | kind::VARIABLE_DECL
                        | kind::FORMAL_PARAM
                        | kind::BUILT_IN
                        | kind::NEW_CONSTANT
                        | kind::NEW_VARIABLE
                        | kind::NEW_STATE
                        | kind::NEW_ACTION
                        | kind::NEW_TEMPORAL
                        | kind::NUMBERED_PROOF_STEP => {
                            if idx != 0 {
                                return Err(self.abort(
                                    Some(sel.range),
                                    "Internal error: impossible naming of declaration.".to_owned(),
                                ));
                            }
                            if n != 1 {
                                return self.sel_fail(
                                    sel.ranges[idx],
                                    format!("Cannot take subexpression of `{name}'."),
                                );
                            }
                        }
                        kind::USER_DEFINED_OP | kind::THM_OR_ASSUMP_DEF | kind::MODULE_INSTANCE => {
                        }
                        _ => {
                            return Err(self.abort(
                                Some(sel.ranges[idx]),
                                "Internal error: unexpected node kind.".to_owned(),
                            ));
                        }
                    }
                    let node_arity = self.arity(symbol);
                    if expected_arity == 0 {
                        temp_args.extend(sel.arg_items(idx));
                        if op_def_arity_found + temp_args.len() as i32 != node_arity {
                            let range = sel.args[idx].map_or(sel.range, |args| args.range);
                            let needed = node_arity - op_def_arity_found;
                            return self.sel_fail(
                                range,
                                format!("The operator {name} requires {needed} arguments."),
                            );
                        }
                        for (i, arg) in temp_args.iter().enumerate() {
                            let generated = self.generate_expr_or_op_arg(
                                Some(symbol),
                                sel.ranges[idx],
                                i + op_def_arity_found as usize,
                                arg,
                                cm,
                            )?;
                            op_def_args.push(generated);
                        }
                    }
                    op_def_arity_found = node_arity;
                    if k == kind::MODULE_INSTANCE {
                        if idx == n - 1 && !(is_def || is_fact) {
                            return self.sel_fail(
                                sel.ranges[idx],
                                format!("Operator name {name} is incomplete."),
                            );
                        }
                    } else {
                        if k == kind::USER_DEFINED_OP && !self.op_def(symbol).is_defined && n != 1 {
                            return self.sel_fail(
                                sel.ranges[idx],
                                format!(
                                    "Subexpression of  `{name}' used inside the operator's definition."
                                ),
                            );
                        }
                        if first_finding_op_name
                            && (k == kind::USER_DEFINED_OP || k == kind::THM_OR_ASSUMP_DEF)
                        {
                            sub_expr_of = Some(symbol);
                        }
                        if idx != n - 1 {
                            let (op_params, new_node) = match &self.graph[symbol].kind {
                                NodeKind::OpDef(d) => (d.params.clone(), d.body),
                                NodeKind::ThmOrAssumpDef(d) => (d.params.clone(), d.body),
                                _ => (Vec::new(), None),
                            };
                            inst.params.extend(op_params);
                            cur_name = None;
                            cur_name_loc = None;
                            mode = if sel.ops[idx + 1] == NAME_SEL {
                                Mode::FollowingLabels
                            } else {
                                Mode::FindingSubExpr
                            };
                            inst.args.append(&mut op_def_args);
                            op_def_arity_found = 0;
                            let mut new_node = new_node;
                            if let Some(mut node) = new_node {
                                while let NodeKind::SubstIn(s) = &self.graph[node].kind
                                    && !s.ap
                                {
                                    subst_in_prefix.push(node);
                                    node = s.body;
                                }
                                while let NodeKind::SubstIn(s) = &self.graph[node].kind
                                    && s.ap
                                {
                                    subst_in_prefix.push(node);
                                    node = s.body;
                                }
                                new_node = Some(node);
                            }
                            if mode == Mode::FindingSubExpr {
                                cur_node = new_node;
                            }
                        }
                    }
                    prev_mode = Mode::FindingOpName;
                }
                Mode::FollowingLabels => {
                    let cur = cur_node.expect("a node to follow labels of");
                    let k = self.kind_of(cur);
                    if (prev_mode == Mode::FindingOpName
                        && k != kind::USER_DEFINED_OP
                        && k != kind::THM_OR_ASSUMP_DEF)
                        || (prev_mode != Mode::FindingOpName && k != kind::LABEL)
                    {
                        return Err(self.abort(
                            Some(sel.range),
                            "Unexpected node kind in FollowingLabels mode.".to_owned(),
                        ));
                    }
                    let label_name = sel.names[idx].clone();
                    let Some(label) = self.labels_of(cur, &label_name) else {
                        return self.sel_fail(
                            sel.ranges[idx],
                            format!("Cannot find label `{label_name}'."),
                        );
                    };
                    cur_node = Some(label);
                    if self.illegal_label_ref(label, sel.ranges[idx])? {
                        return self.sel_fail(
                            sel.ranges[idx],
                            format!(
                                "Accessing subexpression labeled `{label_name}' of ASSUME/PROVE clause within the scope of a declaration\n from outside that declaration's scope."
                            ),
                        );
                    }
                    let NodeKind::Label(l) = &self.graph[label].kind else {
                        unreachable!("labels map to label nodes");
                    };
                    let (label_params, label_body) = (l.params.clone(), l.body);
                    if expected_arity == 0 {
                        if label_params.len() != sel.arg_count(idx) {
                            return self.sel_fail(
                                sel.ranges[idx],
                                format!(
                                    "Label `{label_name}' used with wrong number of arguments."
                                ),
                            );
                        }
                        for arg in sel.arg_items(idx) {
                            inst.args.push(self.generate_arg_expr(arg, cm)?);
                        }
                    }
                    inst.params.extend(label_params);
                    if idx < n - 1 && sel.ops[idx + 1] != NAME_SEL {
                        mode = Mode::FindingSubExpr;
                    }
                    if mode == Mode::FindingSubExpr {
                        cur_node = Some(label_body);
                    }
                    prev_mode = Mode::FollowingLabels;
                }
                Mode::FindingSubExpr => {
                    let op = sel.ops[idx];
                    if op == COLON_SEL {
                        if prev_mode == Mode::FindingSubExpr
                            || !((idx == n - 1 && prev_mode == Mode::FindingOpName)
                                || (idx < n - 1 && sel.ops[idx + 1] == NAME_SEL))
                        {
                            return self.sel_fail(
                                sel.ranges[idx],
                                "`!:' can be used only after a name and either at the end after an\noperator name or before an operator name.".to_owned(),
                            );
                        }
                    } else if let Some(cur) = cur_node {
                        match self.select_operand(
                            sel,
                            &mut idx,
                            cur,
                            &mut inst,
                            &mut in_ap_suffices,
                            cm,
                        )? {
                            Ok(next) => cur_node = next,
                            Err(fail) => return Ok(fail),
                        }
                    } else {
                        return self.sel_fail(
                            sel.ranges[idx],
                            "Subexpression selection failed, probably due to an error in the selected expression.".to_owned(),
                        );
                    }
                    if self.is_null_selection(cur_node, sel, idx) {
                        return Ok(self.null_oan());
                    }
                    if idx != n - 1 {
                        if sel.ops[idx + 1] == NAME_SEL {
                            let mut cur = cur_node.expect("checked above");
                            while let NodeKind::Label(l) = &self.graph[cur].kind {
                                cur = l.body;
                            }
                            cur_node = Some(cur);
                            if matches!(self.graph[cur].kind, NodeKind::LetIn(_)) {
                                let_in_context = self.table.let_contexts.get(&cur).copied();
                                mode = Mode::FindingOpName;
                                first_finding_op_name = false;
                            } else {
                                return self.sel_fail(
                                    sel.ranges[idx],
                                    "A name selector here must be from a LET clause.".to_owned(),
                                );
                            }
                        } else if sel.ops[idx + 1] == COLON_SEL {
                            return self.sel_fail(
                                sel.ranges[idx],
                                "!: should not follow an operand selector.".to_owned(),
                            );
                        }
                    }
                    prev_mode = Mode::FindingSubExpr;
                }
            }
            idx += 1;
        }

        let Some(mut cur) = cur_node else {
            return Ok(self.null_oan());
        };
        let mut k = self.kind_of(cur);
        if k == kind::ASSUME_PROVE {
            if is_fact {
                return Ok(cur);
            }
            return self.sel_fail(
                sel.range,
                "Selected ASSUME/PROVE instead of expression.".to_owned(),
            );
        }
        if k == kind::NEW_SYMB {
            if is_fact {
                return Ok(cur);
            }
            return self.sel_fail(
                sel.range,
                "Selected a NEW declaration as an expression or operator.".to_owned(),
            );
        }
        if expected_arity < 0 {
            if prev_mode != Mode::FindingOpName
                || !(k == kind::USER_DEFINED_OP
                    || k == kind::THM_OR_ASSUMP_DEF
                    || k == kind::NUMBERED_PROOF_STEP
                    || (k == kind::MODULE_INSTANCE && is_def))
            {
                return self.sel_fail(
                    sel.range,
                    "DEF clause entry should describe a defined operator.".to_owned(),
                );
            }
            if k == kind::NUMBERED_PROOF_STEP
                && self
                    .op_def(cur)
                    .step_node
                    .is_none_or(|s| self.kind_of(s) != kind::DEF_STEP)
            {
                return self.sel_fail(
                    sel.range,
                    "DEF clause entry refers to a non-definition step.".to_owned(),
                );
            }
            return Ok(cur);
        }
        if k == kind::NUMBERED_PROOF_STEP {
            let message = if is_fact {
                "Step number of non-fact used as a fact"
            } else {
                "Step number of non-expression step used as an expression."
            };
            return self.sel_fail(sel.range, message.to_owned());
        }
        if expected_arity > 0 {
            let mut temp = inst.params.len() as i32;
            if k == kind::OP_ARG || prev_mode == Mode::FindingOpName {
                temp += self.arity(cur);
            }
            if expected_arity != temp {
                return self.sel_fail(
                    sel.range,
                    format!("Expected arity {expected_arity} but found operator of arity {temp}."),
                );
            }
        }
        let op_def_arg_array = op_def_args.clone();
        if prev_mode == Mode::FindingOpName && inst.params.len() + subst_in_prefix.len() > 0 {
            let node_params = match &self.graph[cur].kind {
                NodeKind::OpDef(d) if k == kind::USER_DEFINED_OP => d.params.clone(),
                NodeKind::ThmOrAssumpDef(d) => d.params.clone(),
                _ => {
                    return Err(self.abort(
                        Some(sel.ranges[n - 1]),
                        "Internal Error: Found unexpected node kind after FindingOpName".to_owned(),
                    ));
                }
            };
            inst.args.extend(op_def_arg_array.iter().copied());
            let mut temp = Vec::new();
            for pm in node_params {
                let arity = self.arity(pm);
                // SANY gives the fresh parameter the selected definition's syntax node,
                // including the source module when the selector crosses an INSTANCE
                let param = &self.graph[pm];
                let new_pm = self.graph.add(param.loc.clone(), param.kind.clone());
                let arg = if arity == 0 {
                    self.appl_checked(new_pm, Vec::new(), sel.range)?
                } else {
                    self.op_arg(new_pm, sel.range)
                };
                temp.push(Some(arg));
                inst.params.push(new_pm);
            }
            cur = self.appl_checked(cur, temp, sel.range)?;
            k = kind::OP_APPL;
        }
        if let NodeKind::OpArg(arg) = &self.graph[cur].kind {
            let (arg_op, arg_arity) = (arg.op, arg.arity);
            if expected_arity == 0 {
                return self.sel_fail(
                    sel.range,
                    "Selected operator argument when expression expected.".to_owned(),
                );
            }
            let temp = inst.params.len() as i32 + arg_arity;
            if expected_arity != temp {
                return self.sel_fail(
                    sel.range,
                    format!(
                        "Expected operator of arity {expected_arity} but selected operator has arity {temp}."
                    ),
                );
            }
            if inst.params.len() + subst_in_prefix.len() > 0 {
                for i in 0..arg_arity {
                    let p = self.formal_param(Rc::from(format!("NewParam{i}")), 0, None, false);
                    inst.params.push(p);
                }
                cur = self.appl_checked(arg_op, op_def_arg_array.clone(), sel.range)?;
                k = kind::OP_APPL;
            }
        }
        if !is_fact {
            let ap_body = match &self.graph[cur].kind {
                NodeKind::ThmOrAssumpDef(d) => d
                    .body
                    .is_some_and(|b| matches!(self.graph[b].kind, NodeKind::AssumeProve(_))),
                NodeKind::Label(l) => l.is_assume_prove,
                _ => false,
            };
            if ap_body {
                return self.sel_fail(
                    sel.range,
                    "ASSUME/PROVE used where an expression is required.".to_owned(),
                );
            }
            if let NodeKind::ThmOrAssumpDef(d) = &self.graph[cur].kind
                && let Some(body) = d.body
                && let NodeKind::OpAppl(appl) = &self.graph[body].kind
            {
                let what = match &*self.name(appl.operator) {
                    op::QED => Some("QED step"),
                    op::PFCASE => Some("CASE"),
                    op::HAVE => Some("HAVE"),
                    op::TAKE => Some("TAKE"),
                    op::PICK => Some("PICK"),
                    op::WITNESS => Some("WITNESS"),
                    op::SUFFICES => Some("SUFFICES"),
                    _ => None,
                };
                if let Some(what) = what {
                    return self.sel_fail(
                        sel.range,
                        format!("{what} proof step selected instead of expression."),
                    );
                }
            }
        }
        if matches!(
            k,
            kind::USER_DEFINED_OP
                | kind::CONSTANT_DECL
                | kind::VARIABLE_DECL
                | kind::FORMAL_PARAM
                | kind::BUILT_IN
                | kind::BOUND_SYMBOL
                | kind::THM_OR_ASSUMP_DEF
                | kind::NEW_CONSTANT
                | kind::NEW_VARIABLE
                | kind::NEW_STATE
                | kind::NEW_ACTION
                | kind::NEW_TEMPORAL
        ) && !matches!(self.graph[cur].kind, NodeKind::OpAppl(_))
        {
            if expected_arity > 0 {
                return Ok(self.op_arg(cur, sel.range));
            }
            let oan = self.appl_checked(cur, op_def_arg_array, sel.range)?;
            self.set_subexpression_of(oan, sub_expr_of);
            return Ok(oan);
        }
        if matches!(self.graph[cur].kind, NodeKind::OpArg(_)) {
            return Ok(cur);
        }
        if k == kind::MODULE_INSTANCE {
            if is_fact || is_def {
                return Ok(cur);
            }
            return self.sel_fail(
                sel.range,
                "Module instantiation selected instead of expression.".to_owned(),
            );
        }
        if !matches!(
            self.graph[cur].kind,
            NodeKind::OpAppl(_)
                | NodeKind::LetIn(_)
                | NodeKind::At(_)
                | NodeKind::Numeral(_)
                | NodeKind::Decimal(_)
                | NodeKind::Str(_)
                | NodeKind::Label(_)
        ) && !matches!(&self.graph[cur].kind, NodeKind::SubstIn(s) if !s.ap)
        {
            return Err(self.abort(
                Some(sel.range),
                "Internal error: Expected expression node.".to_owned(),
            ));
        }
        let mut cur_expr = cur;
        for &subst in subst_in_prefix.iter().rev() {
            let NodeKind::SubstIn(s) = &self.graph[subst].kind else {
                unreachable!("the prefix holds substitutions");
            };
            let (substs, instantiating, instantiated) =
                (s.substs.clone(), s.instantiating, s.instantiated);
            let range = self.range_of(subst).unwrap_or(sel.range);
            // SANY rewraps an APSubstInNode as a SubstInNode
            cur_expr = self.subst_in(false, substs, cur_expr, instantiating, instantiated, range);
        }
        let new_lambda = (!inst.params.is_empty()).then(|| {
            self.user_op_def(UserOpDef {
                name: Rc::from("LAMBDA"),
                params: inst.params.clone(),
                local: false,
                body: Some(cur_expr),
                module: Some(cm),
                range: sel.range,
                defined: true,
                source: None,
            })
        });
        if expected_arity > 0 {
            if inst.params.len() as i32 != expected_arity {
                return self.sel_fail(
                    sel.range,
                    format!(
                        "Expected operator argument with arity {expected_arity} but found one of arity {}.",
                        inst.params.len()
                    ),
                );
            }
            let lambda = new_lambda.expect("parameters make a LAMBDA");
            return Ok(self.op_arg(lambda, sel.range));
        }
        if inst.params.len() != inst.args.len() {
            return self.sel_fail(
                sel.range,
                format!(
                    "Expected {} arguments but found {}.",
                    inst.params.len(),
                    inst.args.len()
                ),
            );
        }
        let Some(lambda) = new_lambda else {
            let node = self.appl(op::NOP, vec![Some(cur_expr)], sel.range);
            self.set_subexpression_of(node, sub_expr_of);
            return Ok(node);
        };
        let oan = self.appl_checked(lambda, inst.args, sel.range)?;
        self.set_subexpression_of(oan, sub_expr_of);
        Ok(oan)
    }

    fn set_subexpression_of(&mut self, node: NodeId, of: Option<NodeId>) {
        if let NodeKind::OpAppl(appl) = &mut self.graph[node].kind {
            appl.subexpression_of = of;
        }
    }

    /// One step of `FindingSubExpr` mode on `cur`: the selected node (`Ok`), or the
    /// `nullOAN` an error gives (`Err`)
    fn select_operand(
        &mut self,
        sel: &Selector<'_>,
        idx: &mut usize,
        cur: NodeId,
        inst: &mut Instantiation,
        in_ap_suffices: &mut bool,
        cm: NodeId,
    ) -> Gen<Result<Option<NodeId>, NodeId>> {
        let i = *idx;
        let op = sel.ops[i];
        let fail = |this: &mut Self, message: String| -> Gen<Result<Option<NodeId>, NodeId>> {
            this.sel_fail(sel.ranges[i], message).map(Err)
        };
        match self.graph[cur].kind.clone() {
            NodeKind::LetIn(let_in) => {
                if arg_num(op, 1) == 1 {
                    Ok(Ok(Some(let_in.body)))
                } else {
                    fail(self, "A LET/IN expression has only one operand.".to_owned())
                }
            }
            NodeKind::OpAppl(appl) => {
                let op_node = appl.operator;
                let op_kind = self.kind_of(op_node);
                let operand = |j: i32| appl.operands.get(j as usize - 1).copied().flatten();
                if matches!(
                    op_kind,
                    kind::FORMAL_PARAM | kind::CONSTANT_DECL | kind::USER_DEFINED_OP
                ) {
                    let temp = arg_num(op, self.arity(op_node).max(0) as usize);
                    if temp == -1 {
                        return self.report_selector_error(sel, i).map(Err);
                    }
                    return Ok(Ok(operand(temp)));
                }
                if op_kind != kind::BUILT_IN {
                    let item = sel.item(i);
                    return fail(
                        self,
                        format!("Choosing operand `{item}' of subexpression with no operands."),
                    );
                }
                let name = self.name(op_node);
                match &*name {
                    op::RCD_CONSTRUCTOR | op::SET_OF_RCDS => {
                        let temp = arg_num(op, appl.operands.len());
                        if temp == -1 {
                            return self.report_selector_error(sel, i).map(Err);
                        }
                        let pair = self.pair_operands(operand(temp), sel.ranges[i])?;
                        Ok(Ok(pair[1]))
                    }
                    op::CASE => {
                        if i == sel.len() - 1 {
                            return fail(
                                self,
                                "Subexpression of CASE must have form !i!j.".to_owned(),
                            );
                        }
                        let temp = arg_num(op, appl.operands.len());
                        if temp == -1 {
                            return self.report_selector_error(sel, i).map(Err);
                        }
                        let pair = self.pair_operands(operand(temp), sel.ranges[i])?;
                        *idx += 1;
                        let j = *idx;
                        let temp = arg_num(sel.ops[j], 2);
                        if temp == -1 {
                            return self
                                .sel_fail(
                                    sel.ranges[j],
                                    "Second selector for CASE subexpression must specify  one of two operands.".to_owned(),
                                )
                                .map(Err);
                        }
                        match pair[temp as usize - 1] {
                            Some(node) => Ok(Ok(Some(node))),
                            None => self
                                .sel_fail(
                                    sel.ranges[j],
                                    "Selecting OTHER in a CASE statement.".to_owned(),
                                )
                                .map(Err),
                        }
                    }
                    op::EXCEPT => {
                        let temp = arg_num(op, appl.operands.len());
                        if temp == -1 {
                            return self.report_selector_error(sel, i).map(Err);
                        }
                        if temp > 1 {
                            return fail(
                                self,
                                "Selecting subexpression of an EXCEPT not yet implemented."
                                    .to_owned(),
                            );
                        }
                        Ok(Ok(operand(temp)))
                    }
                    _ => {
                        let bounded = super::expr::bounded_symbol_count(&appl);
                        let unbounded = appl.unbounded.as_ref().map_or(0, Vec::len);
                        if bounded == 0 && unbounded == 0 {
                            let temp = arg_num(op, appl.operands.len());
                            if temp == -1 {
                                return self.report_selector_error(sel, i).map(Err);
                            }
                            return Ok(Ok(operand(temp)));
                        }
                        if op == NULL_SEL || op == AT_SEL {
                            let symbols: Vec<NodeId> = if bounded > 0 {
                                appl.bounded.clone().unwrap_or_default().concat()
                            } else {
                                appl.unbounded.clone().unwrap_or_default()
                            };
                            inst.params.extend(symbols.iter().copied());
                            if op == NULL_SEL {
                                let count = sel.arg_count(i);
                                if symbols.len() != count {
                                    return fail(
                                        self,
                                        format!(
                                            "Selector with {count} argument(s) used for quantifier with {} bound identifier(s).",
                                            symbols.len()
                                        ),
                                    );
                                }
                                for arg in sel.arg_items(i) {
                                    inst.args.push(self.generate_arg_expr(arg, cm)?);
                                }
                            }
                            return Ok(Ok(appl.operands.first().copied().flatten()));
                        }
                        let temp = arg_num(op, appl.ranges.len());
                        if temp == -1 {
                            return self.report_selector_error(sel, i).map(Err);
                        }
                        Ok(Ok(Some(appl.ranges[temp as usize - 1])))
                    }
                }
            }
            NodeKind::AssumeProve(ap) => {
                if ap.suffices && !*in_ap_suffices {
                    if arg_num(op, 1) != 1 {
                        return fail(
                            self,
                            "Accessing non-existent subexpression of a SUFFICES".to_owned(),
                        );
                    }
                    *in_ap_suffices = true;
                    return Ok(Ok(Some(cur)));
                }
                *in_ap_suffices = false;
                let temp = arg_num(op, 1 + ap.assumes.len());
                if temp == -1 {
                    return self.report_selector_error(sel, i).map(Err);
                }
                let temp = temp as usize;
                if self.illegal_ap_pos_ref(cur, temp) {
                    return fail(
                        self,
                        "Accessing ASSUME/PROVE clause within the scope of a declaration\n from outside that declaration's scope.".to_owned(),
                    );
                }
                if temp <= ap.assumes.len() {
                    let node = ap.assumes[temp - 1];
                    if matches!(self.graph[node].kind, NodeKind::NewSymb(_)) && i != sel.len() - 1 {
                        return fail(
                            self,
                            "Selected a subexpression of a NEW clause of an ASSUME.".to_owned(),
                        );
                    }
                    Ok(Ok(Some(node)))
                } else {
                    Ok(Ok(Some(ap.prove)))
                }
            }
            NodeKind::OpArg(arg) => {
                let is_lambda = matches!(
                    &self.graph[arg.op].kind,
                    NodeKind::OpDef(d) if d.kind == crate::sema::graph::OpDefKind::UserDefined && &*d.name == "LAMBDA"
                );
                if !is_lambda {
                    return fail(
                        self,
                        "Trying to select subexpression of an operator argument.".to_owned(),
                    );
                }
                if op != NULL_SEL && op != AT_SEL {
                    return fail(
                        self,
                        format!(
                            "Cannot use !{} to select subexpression of a LAMBDA.",
                            sel.names[i]
                        ),
                    );
                }
                let def = self.op_def(arg.op).clone();
                if op == NULL_SEL {
                    let count = sel.arg_count(i);
                    if def.arity as usize != count {
                        return fail(
                            self,
                            format!(
                                "Selector with {count} arguments used for LAMBDA expression taking {} arguments.",
                                def.arity
                            ),
                        );
                    }
                    for a in sel.arg_items(i) {
                        inst.args.push(self.generate_arg_expr(a, cm)?);
                    }
                }
                inst.params
                    .extend(def.params.iter().take(def.arity.max(0) as usize).copied());
                Ok(Ok(def.body))
            }
            NodeKind::OpDef(_) => Err(self.abort(
                Some(sel.ranges[i]),
                "Internal error:  Should not have been able to select this node.".to_owned(),
            )),
            NodeKind::At(_)
            | NodeKind::Decimal(_)
            | NodeKind::Numeral(_)
            | NodeKind::Str(_)
            | NodeKind::FormalParam(_)
            | NodeKind::OpDecl(_) => fail(
                self,
                "Selecting subexpression of expression that has none.".to_owned(),
            ),
            NodeKind::Label(label) => {
                // SANY steps into the label's body and applies this selector again
                *idx -= 1;
                Ok(Ok(Some(label.body)))
            }
            _ => Err(self.abort(
                Some(sel.ranges[i]),
                "Internal error: Unknown node kind.".to_owned(),
            )),
        }
    }

    /// The two operands of a `$Pair`
    fn pair_operands(&mut self, node: Option<NodeId>, range: Range) -> Gen<[Option<NodeId>; 2]> {
        if let Some(node) = node
            && let NodeKind::OpAppl(appl) = &self.graph[node].kind
            && &*self.name(appl.operator) == op::PAIR
        {
            return Ok([
                appl.operands.first().copied().flatten(),
                appl.operands.get(1).copied().flatten(),
            ]);
        }
        Err(self.abort(
            Some(range),
            "Internal error: Expecting $Pair and didn't find it.".to_owned(),
        ))
    }
}

/// `extendedBy`: from the start of `name` to the end of `part`
fn extended_by(name: Option<Range>, part: Range) -> Range {
    match name {
        None => part,
        Some(name) => Range {
            begin_line: name.begin_line,
            begin_col: name.begin_col,
            end_line: part.end_line,
            end_col: part.end_col,
        },
    }
}
