//! Subexpression selectors: `Def!lab`, `Q!(2)`, `Ar!<<`, `I!Def!2!LetName`
//!
//! SANY's `selectorToNode` makes a selector the selected subexpression of a definition's
//! body, as an application of a LAMBDA over the parameters the selection instantiates: the
//! definition's own, the bound names of each quantifier `!@` or `!(args)` steps into, the
//! parameters of each label it follows and of the LET definition it ends at. The lowering
//! gives that LAMBDA a name instead: the selection is a definition named by its path
//! ([`selection_name`]), `Q!@(k) == k + x >= x + 2`, put right after the definition it selects
//! from, so a selector is an ordinary application `Apply("Q!@", [2])`, an operator argument
//! `Q!@` names it, and an INSTANCE renames and substitutes it as it does any other definition
//!
//! Which selections to define comes from the selectors written in the modules lowered
//! together ([`Selections`]); the resolution here mirrors `selectorToNode` on the syntax tree,
//! which still has the labels, parentheses and operand structure SANY selects by. It runs only
//! on a spec SANY accepted, so a selection that does not resolve here is one a module merely
//! names alike (a selector `I!Def!lab` is tried as label `Def` of a definition named `I` too),
//! and is skipped

use std::collections::{BTreeSet, HashMap};
use std::sync::Arc;

use crate::ast::{self, DefKind, Expr, ExprKind, GeneralId, Ident, LetItem, OpOrExpr, PathKind};

use super::{Ast, Def, Lowerer, Name, R, name, op_param_name};

/// One `!`-separated element of a selector after the definition it starts from
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Step {
    /// A label, a LET definition, or, before the selection starts, a definition or instance
    Name(String),
    /// `!i`: the i-th operand
    Operand(usize),
    /// `!<<`: the first operand
    First,
    /// `!>>`: the second of two operands
    Second,
    /// `!:`: the body itself, before a LET definition's name or at the end
    Colon,
    /// `!@` or `!(args)`: a binder's body, its bound names becoming parameters
    Body,
}

impl Step {
    /// The element of `elem`'s selector
    fn of(elem: &ast::PathElem) -> Step {
        match &elem.kind {
            PathKind::Name(n) => Step::Name(name(&n.name)),
            PathKind::Args => Step::Body,
            PathKind::Struct(s) => match &**s {
                "<<" => Step::First,
                ">>" => Step::Second,
                ":" => Step::Colon,
                "@" => Step::Body,
                digits => Step::Operand(digits.parse().unwrap_or(0)),
            },
            // SANY rejects PathKind::IdentTuple during semantic analysis before lowering
            PathKind::IdentTuple => Step::Name("N_IdentifierTuple".to_owned()),
        }
    }

    fn text(&self) -> String {
        match self {
            Step::Name(n) => n.clone(),
            Step::Operand(i) => i.to_string(),
            Step::First => "<<".to_owned(),
            Step::Second => ">>".to_owned(),
            Step::Colon => ":".to_owned(),
            Step::Body => "@".to_owned(),
        }
    }

    fn is_name(&self) -> bool {
        matches!(self, Step::Name(_))
    }
}

/// The name of the definition the selection `steps` of definition `def` lowers to, and of
/// the name a selector `def!steps` lowers to: the elements joined by `!`, with `!(args)`
/// spelled `@` as `!@` is, since both select the same body
pub fn selection_name(def: &str, steps: &[Step]) -> String {
    let mut out = def.to_owned();
    for s in steps {
        out.push('!');
        out.push_str(&s.text());
    }
    out
}

/// The elements of a possibly qualified or selecting name `I!J!Def!lab`
pub(super) fn path_steps(id: &GeneralId) -> Vec<Step> {
    id.path.iter().map(Step::of).collect()
}

/// The name `path` lowers to: [`selection_name`] of its first element and the rest
pub(super) fn path_name(path: &[Step]) -> String {
    path.iter().map(Step::text).collect::<Vec<_>>().join("!")
}

/// The subexpression selections the modules lowered together write, by the name of the
/// definition each selects from
///
/// Lowering defines each selection, `Def!steps`, in the module or LET that defines `Def`, for
/// a selector anywhere in the set may reach that definition through an EXTENDS or INSTANCE
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Selections {
    by_def: HashMap<String, BTreeSet<Vec<Step>>>,
}

impl Selections {
    /// The selections `module` and the modules nested in it write
    pub fn of(module: &ast::Module) -> Result<Selections, crate::diag::Diagnostic> {
        super::wanted(module)
    }

    /// Adds the selections of `other`
    pub fn extend(&mut self, other: Selections) {
        for (def, steps) in other.by_def {
            self.by_def.entry(def).or_default().extend(steps);
        }
    }

    /// Whether no selector is written
    pub fn is_empty(&self) -> bool {
        self.by_def.is_empty()
    }

    /// Records the selector `path`: the definition it selects from is one of its leading
    /// names, which syntax alone cannot tell from instance names and labels, so each is
    /// recorded
    pub(super) fn want(&mut self, path: &[Step]) {
        let names = path.iter().take_while(|s| s.is_name()).count();
        for k in 1..=names.min(path.len() - 1) {
            let Step::Name(def) = &path[k - 1] else {
                unreachable!("the leading steps are names");
            };
            self.by_def
                .entry(def.clone())
                .or_default()
                .insert(path[k..].to_vec());
        }
    }

    fn of_def(&self, def: &str) -> Vec<Vec<Step>> {
        self.by_def
            .get(def)
            .map(|s| s.iter().cloned().collect())
            .unwrap_or_default()
    }
}

/// What a selection is at: an expression, or one of the nodes SANY builds that the syntax
/// tree has no expression for
#[derive(Clone, Copy)]
enum Node<'e> {
    Expr(&'e Expr),
    /// `f[a, b]`'s argument, the tuple `<<a, b>>`
    Tuple(&'e [Expr]),
    /// The name of a field of `r.f`, a string
    Field(&'e Ident),
    /// An operator argument `LAMBDA x : e`
    Lambda(&'e ast::Lambda),
    /// An operator symbol passed as an argument, which has no subexpressions
    Op,
    /// A function definition `f[x \in S] == e`, SANY's `$FcnSpec` over the bounds
    Fcn(&'e ast::Def, &'e [ast::QuantBound], &'e Expr),
    /// A selector `Q!1` written as an expression, the selected subexpression of another
    /// definition, which this lowering selects no further into
    Selector(&'e Expr),
}

impl<'e> Node<'e> {
    fn arg(a: &'e OpOrExpr) -> Node<'e> {
        match a {
            OpOrExpr::Expr(e) => Node::Expr(e),
            OpOrExpr::Lambda(l) => Node::Lambda(l),
            OpOrExpr::Op(_) => Node::Op,
        }
    }
}

/// How SANY selects within a node
enum Shape<'e> {
    /// An application: its operands, in order
    Operands(Vec<Node<'e>>),
    /// A binder: the sets its bounds range over (SANY's ranges), the names it binds, and
    /// the body they scope
    Binder(Vec<&'e Expr>, Vec<&'e Ident>, &'e Expr),
    /// `CASE`: the arms, then OTHER
    Case(&'e [(Expr, Expr)], Option<&'e Expr>),
    /// `LET`, whose only operand is its body
    Let(&'e [LetItem], &'e Expr),
    /// A label or parentheses, which an operand selector applies through
    Through(&'e Expr),
    /// No subexpressions
    Leaf,
}

fn shape<'e>(node: Node<'e>) -> Shape<'e> {
    let e = match node {
        Node::Expr(e) => e,
        Node::Tuple(es) => return Shape::Operands(es.iter().map(Node::Expr).collect()),
        Node::Lambda(l) => {
            return Shape::Binder(Vec::new(), l.params.iter().collect(), &l.body);
        }
        Node::Fcn(_, bounds, body) => return binder(bounds, body),
        Node::Field(_) | Node::Op | Node::Selector(_) => return Shape::Leaf,
    };
    let exprs = |es: &'e [Expr]| Shape::Operands(es.iter().map(Node::Expr).collect());
    let two = |a: &'e Expr, b: &'e Expr| Shape::Operands(vec![Node::Expr(a), Node::Expr(b)]);
    match &e.kind {
        // SANY's node for a selector without arguments, `Q!1`, has one operand, the
        // subexpression it selects; one with arguments, `F(1)!2`, has its arguments
        ExprKind::Name(id)
            if id.path.iter().all(|el| el.args.is_none())
                && id
                    .path
                    .iter()
                    .any(|el| matches!(el.kind, PathKind::Struct(_))) =>
        {
            Shape::Operands(vec![Node::Selector(e)])
        }
        // an application's operands are its arguments; a plain name has none
        ExprKind::Name(id) => Shape::Operands(
            id.path
                .iter()
                .flat_map(|el| el.args.iter().flat_map(|a| &a.items))
                .map(Node::arg)
                .collect(),
        ),
        ExprKind::Prefix(_, x) | ExprKind::Postfix(_, x) => Shape::Operands(vec![Node::Expr(x)]),
        ExprKind::Infix(_, l, r) => two(l, r),
        ExprKind::Times(v)
        | ExprKind::SetEnum(v)
        | ExprKind::Tuple(v)
        | ExprKind::Conj(v)
        | ExprKind::Disj(v) => exprs(v),
        // SANY applies a function to the tuple of two or more arguments
        ExprKind::FcnAppl(f, args) => Shape::Operands(vec![
            Node::Expr(f),
            match args.as_slice() {
                [a] => Node::Expr(a),
                _ => Node::Tuple(args),
            },
        ]),
        ExprKind::Select(r, f) => Shape::Operands(vec![Node::Expr(r), Node::Field(f)]),
        ExprKind::Paren(x) => Shape::Through(x),
        ExprKind::Label { body, .. } => Shape::Through(body),
        ExprKind::SubsetOf(b, p) => Shape::Binder(vec![&b.set], b.names.iter().collect(), p),
        ExprKind::SetOfAll(body, bounds)
        | ExprKind::FcnConst(bounds, body)
        | ExprKind::Quant { bounds, body, .. } => binder(bounds, body),
        ExprKind::UnboundQuant { names, body, .. }
        | ExprKind::TemporalQuant { names, body, .. } => {
            Shape::Binder(Vec::new(), names.iter().collect(), body)
        }
        ExprKind::Choose {
            names, set, body, ..
        } => Shape::Binder(
            set.iter().map(|s| &**s).collect(),
            names.iter().collect(),
            body,
        ),
        ExprKind::SetOfFcns(a, b) => two(a, b),
        // a record's operands are its fields' values
        ExprKind::Record(fields) | ExprKind::RecordSet(fields) => {
            Shape::Operands(fields.iter().map(|(_, v)| Node::Expr(v)).collect())
        }
        // SANY selects only the function of an EXCEPT
        ExprKind::Except(f, _) => Shape::Operands(vec![Node::Expr(f)]),
        ExprKind::Action { action, sub, .. } => two(action, sub),
        ExprKind::Fairness { sub, action, .. } => {
            Shape::Operands(vec![Node::Expr(sub), Node::arg(action)])
        }
        ExprKind::If(c, a, b) => Shape::Operands(vec![Node::Expr(c), Node::Expr(a), Node::Expr(b)]),
        ExprKind::Case { arms, other } => Shape::Case(arms, other.as_deref()),
        ExprKind::Let(items, body) => Shape::Let(items, body),
        ExprKind::Number(_)
        | ExprKind::Decimal(..)
        | ExprKind::Str(_)
        | ExprKind::BareBracket { .. } => Shape::Leaf,
    }
}

fn binder<'e>(bounds: &'e [ast::QuantBound], body: &'e Expr) -> Shape<'e> {
    Shape::Binder(
        bounds.iter().map(|b| &b.set).collect(),
        bounds.iter().flat_map(|b| &b.names).collect(),
        body,
    )
}

/// `ArgNum`: the operand `step` selects among `arity`, 1-based
fn arg_num(step: &Step, arity: usize) -> Option<usize> {
    match step {
        Step::Operand(i) if (1..=arity).contains(i) => Some(*i),
        Step::First if arity > 0 => Some(1),
        Step::Second if arity == 2 => Some(2),
        _ => None,
    }
}

/// A definition a selection starts from: a module's or a LET's operator or function
/// definition, a named ASSUME or a named THEOREM's statement
pub(super) struct Target<'e> {
    /// The definition's lowered name
    pub(super) name: String,
    /// Its parameters with their arities
    params: Vec<(String, usize)>,
    /// Its body
    body: Node<'e>,
}

impl<'e> Target<'e> {
    /// The operator or function definition `def`; none for a named INSTANCE
    pub(super) fn def(def: &'e ast::Def) -> Option<Target<'e>> {
        let (params, body) = match &def.kind {
            DefKind::Op { params, body } => (
                params.iter().map(|p| (op_param_name(p), p.arity)).collect(),
                Node::Expr(body),
            ),
            DefKind::Fcn { bounds, body } => (Vec::new(), Node::Fcn(def, bounds, body)),
            DefKind::Instance { .. } => return None,
        };
        Some(Target {
            name: name(&def.name.name),
            params,
            body,
        })
    }

    /// A named ASSUME or THEOREM stating `body`
    pub(super) fn statement(name: &Ident, body: &'e Expr) -> Target<'e> {
        Target {
            name: name.name.to_string(),
            params: Vec::new(),
            body: Node::Expr(body),
        }
    }
}

/// What a selection resolves to on the syntax tree
struct Resolved<'e> {
    /// The parameters it instantiates, in the order its arguments come
    params: Vec<(String, usize)>,
    /// The LETs around the selected subexpression inside the definition, outermost first,
    /// whose definitions it may name
    lets: Vec<&'e [LetItem]>,
    /// What is selected
    end: End<'e>,
}

enum End<'e> {
    /// A subexpression
    Node(Node<'e>),
    /// A LET definition, applied to its parameters
    LetDef(&'e ast::Def),
}

/// `selectorToNode`'s modes after the first definition is found
enum Mode<'e> {
    /// `FollowingLabels`: a name is a label of this node's definition or label
    Labels(Node<'e>),
    /// `FindingSubExpr`
    Sub,
    /// `FindingOpName` in a LET: a name is one of its definitions
    LetName,
}

fn resolve<'e>(target: &Target<'e>, steps: &[Step]) -> Option<Resolved<'e>> {
    let mut params = target.params.clone();
    let mut lets: Vec<&'e [LetItem]> = Vec::new();
    let mut cur = target.body;
    let mut mode = if steps.first()?.is_name() {
        Mode::Labels(target.body)
    } else {
        Mode::Sub
    };
    let mut i = 0;
    while i < steps.len() {
        let last = i + 1 == steps.len();
        let next_is_name = steps.get(i + 1).is_some_and(Step::is_name);
        match mode {
            Mode::Labels(owner) => {
                let Step::Name(lab) = &steps[i] else {
                    return None;
                };
                let (label_params, body) = find_label(owner, lab, &mut lets)?;
                params.extend(label_params.iter().map(|p| (p.name.to_string(), 0)));
                cur = Node::Expr(body);
                // a label's own labels are those in its body
                mode = if last || next_is_name {
                    Mode::Labels(cur)
                } else {
                    Mode::Sub
                };
            }
            Mode::Sub => {
                if steps[i] != Step::Colon {
                    cur = operand(cur, steps, &mut i, &mut params, &mut lets)?;
                }
                if steps.get(i + 1).is_some_and(Step::is_name) {
                    // a name after an operand selector is a definition of the LET selected
                    let (items, _) = let_of(cur)?;
                    lets.push(items);
                    mode = Mode::LetName;
                }
            }
            Mode::LetName => {
                let Step::Name(n) = &steps[i] else {
                    return None;
                };
                let def = lets.last()?.iter().find_map(|item| match item {
                    LetItem::Def(d) if name(&d.name.name) == *n => Some(d),
                    _ => None,
                })?;
                let found = Target::def(def)?;
                params.extend(found.params);
                if last {
                    return Some(Resolved {
                        params,
                        lets,
                        end: End::LetDef(def),
                    });
                }
                cur = found.body;
                mode = if next_is_name {
                    Mode::Labels(cur)
                } else {
                    Mode::Sub
                };
            }
        }
        i += 1;
    }
    Some(Resolved {
        params,
        lets,
        end: End::Node(cur),
    })
}

/// The LET `node` is, through labels and parentheses
fn let_of(node: Node<'_>) -> Option<(&[LetItem], &Expr)> {
    match shape(node) {
        Shape::Let(items, body) => Some((items, body)),
        Shape::Through(x) => let_of(Node::Expr(x)),
        _ => None,
    }
}

/// One step of `FindingSubExpr` on `cur`, which may consume the next step too (`CASE`'s
/// `!i!j`)
fn operand<'e>(
    cur: Node<'e>,
    steps: &[Step],
    i: &mut usize,
    params: &mut Vec<(String, usize)>,
    lets: &mut Vec<&'e [LetItem]>,
) -> Option<Node<'e>> {
    let step = &steps[*i];
    match shape(cur) {
        // SANY steps into a label and applies the same selector again
        Shape::Through(x) => operand(Node::Expr(x), steps, i, params, lets),
        Shape::Let(items, body) => {
            arg_num(step, 1)?;
            lets.push(items);
            Some(Node::Expr(body))
        }
        Shape::Operands(ops) => Some(ops[arg_num(step, ops.len())? - 1]),
        Shape::Binder(ranges, names, body) => {
            if *step == Step::Body {
                params.extend(names.iter().map(|n| (n.name.to_string(), 0)));
                return Some(Node::Expr(body));
            }
            Some(Node::Expr(ranges[arg_num(step, ranges.len())? - 1]))
        }
        Shape::Case(arms, other) => {
            let k = arg_num(step, arms.len() + usize::from(other.is_some()))?;
            *i += 1;
            let which = arg_num(steps.get(*i)?, 2)?;
            match (arms.get(k - 1), which) {
                (Some((guard, _)), 1) => Some(Node::Expr(guard)),
                (Some((_, value)), _) => Some(Node::Expr(value)),
                // OTHER has no guard to select
                (None, 1) => None,
                (None, _) => other.map(Node::Expr),
            }
        }
        Shape::Leaf => None,
    }
}

/// The label `name` of the definition or label `owner`: its parameters and body, with the
/// LETs whose bodies it is in pushed on `lets`
///
/// A label belongs to the innermost definition or label around it, so the search stops at
/// another label and at a LET's definitions, as SANY's label sets do
fn find_label<'e>(
    owner: Node<'e>,
    name: &str,
    lets: &mut Vec<&'e [LetItem]>,
) -> Option<(&'e [Ident], &'e Expr)> {
    fn search<'e>(
        e: &'e Expr,
        name: &str,
        lets: &mut Vec<&'e [LetItem]>,
    ) -> Option<(&'e [Ident], &'e Expr)> {
        match &e.kind {
            ExprKind::Label {
                name: n,
                params,
                body,
            } => (&*n.name == name).then_some((params.as_slice(), &**body)),
            ExprKind::Let(items, body) => {
                lets.push(items);
                let found = search(body, name, lets);
                if found.is_none() {
                    lets.pop();
                }
                found
            }
            _ => {
                let mut subs = Vec::new();
                sub_exprs(e, &mut subs);
                subs.into_iter().find_map(|x| search(x, name, lets))
            }
        }
    }
    match owner {
        Node::Expr(e) => search(e, name, lets),
        Node::Fcn(_, bounds, body) => bounds
            .iter()
            .map(|b| &b.set)
            .chain([body])
            .find_map(|x| search(x, name, lets)),
        Node::Lambda(l) => search(&l.body, name, lets),
        Node::Tuple(_) | Node::Field(_) | Node::Op | Node::Selector(_) => None,
    }
}

/// The direct subexpressions of `e` a label search looks in: all but a LET's definitions
fn sub_exprs<'e>(e: &'e Expr, out: &mut Vec<&'e Expr>) {
    let arg = |a: &'e OpOrExpr, out: &mut Vec<&'e Expr>| match a {
        OpOrExpr::Expr(x) => out.push(x),
        OpOrExpr::Lambda(l) => out.push(&l.body),
        OpOrExpr::Op(_) => {}
    };
    match &e.kind {
        ExprKind::Name(id) => {
            for item in id
                .path
                .iter()
                .flat_map(|el| el.args.iter().flat_map(|a| &a.items))
            {
                arg(item, out);
            }
        }
        ExprKind::Prefix(_, x)
        | ExprKind::Postfix(_, x)
        | ExprKind::Paren(x)
        | ExprKind::Select(x, _) => out.push(x),
        ExprKind::Label { body, .. } => out.push(body),
        ExprKind::Infix(_, l, r) | ExprKind::SetOfFcns(l, r) => out.extend([&**l, &**r]),
        ExprKind::Times(v)
        | ExprKind::SetEnum(v)
        | ExprKind::Tuple(v)
        | ExprKind::Conj(v)
        | ExprKind::Disj(v)
        | ExprKind::BareBracket { args: v, .. } => out.extend(v),
        ExprKind::FcnAppl(f, args) => {
            out.push(f);
            out.extend(args);
        }
        ExprKind::SubsetOf(b, p) => out.extend([&b.set, &**p]),
        ExprKind::SetOfAll(body, bounds)
        | ExprKind::FcnConst(bounds, body)
        | ExprKind::Quant { bounds, body, .. } => {
            out.extend(bounds.iter().map(|b| &b.set));
            out.push(body);
        }
        ExprKind::UnboundQuant { body, .. } | ExprKind::TemporalQuant { body, .. } => {
            out.push(body)
        }
        ExprKind::Choose { set, body, .. } => {
            out.extend(set.as_deref());
            out.push(body);
        }
        ExprKind::Record(fields) | ExprKind::RecordSet(fields) => {
            out.extend(fields.iter().map(|(_, v)| v));
        }
        ExprKind::Except(f, specs) => {
            out.push(f);
            for spec in specs {
                for c in &spec.path {
                    if let ast::ExceptComponent::Index(ix) = c {
                        out.extend(ix);
                    }
                }
                out.push(&spec.value);
            }
        }
        ExprKind::Action { action, sub, .. } => out.extend([&**action, &**sub]),
        ExprKind::Fairness { sub, action, .. } => {
            out.push(sub);
            arg(action, out);
        }
        ExprKind::If(c, a, b) => out.extend([&**c, &**a, &**b]),
        ExprKind::Case { arms, other } => {
            for (g, v) in arms {
                out.extend([g, v]);
            }
            out.extend(other.as_deref());
        }
        ExprKind::Let(_, body) => out.push(body),
        ExprKind::Number(_) | ExprKind::Decimal(..) | ExprKind::Str(_) => {}
    }
}

impl Lowerer<'_> {
    /// The definitions of the selections the lowered modules write of `target`, in the
    /// order of their names; each resolves as SANY's `selectorToNode` does
    pub(super) fn selections(&mut self, target: &Target<'_>) -> R<Vec<Arc<Def>>> {
        let mut out = Vec::new();
        for steps in self.selections.of_def(&target.name) {
            let Some(resolved) = resolve(target, &steps) else {
                continue;
            };
            let mut params = resolved.params;
            let body = match resolved.end {
                // a LAMBDA argument selected is the operator it writes, over its parameters
                End::Node(Node::Lambda(l)) => {
                    params.extend(l.params.iter().map(|p| (p.name.to_string(), 0)));
                    self.expr(&l.body)?
                }
                End::Node(node) => match self.node(node)? {
                    Some(body) => body,
                    // an operator argument or function definition selected as a whole has no
                    // expression to define
                    None => continue,
                },
                End::LetDef(def) => {
                    let n = name(&def.name.name);
                    match &def.kind {
                        DefKind::Op { params, .. } if !params.is_empty() => Ast::Apply(
                            Name::new(n),
                            params
                                .iter()
                                .map(|p| Ast::Ident(Name::new(op_param_name(p))))
                                .collect(),
                        ),
                        _ => Ast::Ident(Name::new(n)),
                    }
                }
            };
            let mut body = body;
            for items in resolved.lets.iter().rev() {
                body = self.let_wrap(items, body)?;
            }
            let (params, op_arity) = params.into_iter().unzip();
            out.push(Arc::new(Def {
                name: selection_name(&target.name, &steps),
                params,
                op_arity,
                body,
                in_recursive: false,
                origin: None,
                instance: Default::default(),
            }));
        }
        Ok(out)
    }

    /// The selected `node` lowered; none for one that is no expression
    fn node(&mut self, node: Node<'_>) -> R<Option<Ast>> {
        Ok(Some(match node {
            Node::Expr(e) => self.expr(e)?,
            Node::Tuple(es) => Ast::Tuple(self.all(es)?),
            Node::Field(f) => Ast::Str(f.name.to_string()),
            // the function a definition `f[x \in S] == e` defines is `f` itself
            Node::Fcn(def, ..) => Ast::Ident(Name::new(name(&def.name.name))),
            Node::Selector(e) => self.expr(e)?,
            Node::Lambda(_) | Node::Op => return Ok(None),
        }))
    }
}
