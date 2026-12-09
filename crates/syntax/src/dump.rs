//! The normalized dump of a checked root module, the form the SANY parity harness compares
//!
//! The dump mirrors the XML that SANY's `tla2sany.xml.XMLExporter` writes, so the harness can
//! render SANY's XML and this crate's semantic graph the same way and compare the lines. Each
//! line is one entry of the XML `context` table, rendered with these rules:
//!
//! - an entry is selected when its element has a `location` whose `filename` is the root
//!   module's name (SANY records the outermost module's name for nodes of inner modules too)
//! - `location` elements are dropped
//! - a reference element (a tag ending in `Ref` holding one `UID`) renders as
//!   `TargetTag:name`, where `TargetTag` is the tag of the entry the UID names and `name` is
//!   that entry's `uniquename` text, or `_` when it has none, then the begin of the entry's
//!   `location`: `@line:column` when the entry is selected, `@file:line:column` when it is in
//!   another file, and nothing for a built-in, so references to two same-named symbols
//!   (formal parameters, bound variables, LET definitions) stay distinct
//! - an element with child elements renders as `(tag child child ...)`, children separated by
//!   one space, except that the children of a `ModuleNode` and of a `substs` element are
//!   sorted, since SANY lists a module's symbols and an instance's substitutions in hash order
//! - an element without child elements renders as `tag="text"` with its exact text as a
//!   JSON string (escaping `"`, `\` and control characters), or as `(tag)` when it has no text;
//!   the text is not trimmed, since a string value's spaces are part of it
//! - `pre-comments` elements are dropped
//!
//! The module's dump is the sorted list of its entries' lines, a multiset: lines repeat when
//! SANY has several entries that render the same, such as two formal parameters named `x`

use std::collections::{HashSet, VecDeque};
use std::fmt::Write;

use crate::sema::graph::{Graph, Node, NodeId, NodeKind, OpDefKind, Subst};
use crate::sema::level;

/// The dump of the root module `root` (the last module SANY analyzes)
pub fn dump(graph: &Graph, modules: &[NodeId], root: &str) -> Vec<String> {
    let Some(&root_module) = modules.last() else {
        return Vec::new();
    };
    let mut walk = Walk {
        graph,
        root,
        seen: HashSet::new(),
        queue: VecDeque::new(),
    };
    walk.reference(root_module);
    let mut lines = Vec::new();
    while let Some(entry) = walk.queue.pop_front() {
        lines.push(walk.entry(entry));
    }
    lines.sort();
    lines
}

/// SANY's XMLExporter walk: entries are the symbols (and theorems and assumptions) reached
/// from the root module; every other node renders inline where it is used
struct Walk<'a> {
    graph: &'a Graph,
    root: &'a str,
    seen: HashSet<NodeId>,
    /// Selected entries not yet rendered
    queue: VecDeque<NodeId>,
}

/// The XML tag of an entry, and the name its references render with
fn entry_tag(node: &Node) -> Option<&'static str> {
    Some(match &node.kind {
        NodeKind::OpDef(def) => match def.kind {
            OpDefKind::BuiltIn => "BuiltInKind",
            OpDefKind::UserDefined => "UserDefinedOpKind",
            OpDefKind::ModuleInstance => "ModuleInstanceKind",
            OpDefKind::NumberedProofStep => "NumberedProofStepKind",
        },
        NodeKind::OpDecl(_) => "OpDeclNode",
        NodeKind::FormalParam(_) => "FormalParamNode",
        NodeKind::Module(_) => "ModuleNode",
        NodeKind::ThmOrAssumpDef(def) => {
            if def.theorem {
                "TheoremDefNode"
            } else {
                "AssumeDef"
            }
        }
        NodeKind::Theorem(_) => "TheoremNode",
        NodeKind::Assume(_) => "AssumeNode",
        _ => return None,
    })
}

/// `tag="text"`, or `(tag)` for empty text
fn leaf(tag: &str, text: &str) -> String {
    if text.is_empty() {
        format!("({tag})")
    } else {
        format!("{tag}={}", json_string(text))
    }
}

/// `text` as a JSON string, escaped the way `serde_json` escapes it
fn json_string(text: &str) -> String {
    let mut out = String::with_capacity(text.len() + 2);
    out.push('"');
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            ch if (ch as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", ch as u32);
            }
            ch => out.push(ch),
        }
    }
    out.push('"');
    out
}

/// `(tag children...)`, or `(tag)` with no children
fn element(tag: &str, children: Vec<String>) -> String {
    if children.is_empty() {
        format!("({tag})")
    } else {
        format!("({tag} {})", children.join(" "))
    }
}

impl Walk<'_> {
    /// A reference to an entry, queueing the entry when it belongs to the root module
    fn reference(&mut self, id: NodeId) -> String {
        let node = &self.graph[id];
        let tag = entry_tag(node).expect("a reference to an entry node");
        let name = node.name().map_or("_", |name| name.as_ref());
        let Some(loc) = &node.loc else {
            return format!("{tag}:{name}");
        };
        let (line, col) = (loc.range.begin_line, loc.range.begin_col);
        if &*loc.module != self.root {
            return format!("{tag}:{name}@{}:{line}:{col}", loc.module);
        }
        if self.seen.insert(id) {
            self.queue.push_back(id);
        }
        format!("{tag}:{name}@{line}:{col}")
    }

    /// SANY's `export`: a reference for an entry node, else the node's element
    fn export(&mut self, id: NodeId) -> String {
        if entry_tag(&self.graph[id]).is_some() {
            self.reference(id)
        } else {
            self.inline(id)
        }
    }

    fn exports(&mut self, ids: &[NodeId]) -> Vec<String> {
        ids.iter().map(|&id| self.export(id)).collect()
    }

    /// The `level` child, present only when SANY's `getLevel()` does not throw
    fn level(&self, id: NodeId) -> Option<String> {
        level::exported_level(self.graph, id).map(|level| leaf("level", &level.to_string()))
    }

    fn substs(&mut self, substs: &[Subst]) -> String {
        let mut parts: Vec<String> = substs
            .iter()
            .map(|subst| {
                let op = self.export(subst.op);
                let expr = self.export(subst.expr);
                element("Subst", vec![op, expr])
            })
            .collect();
        parts.sort();
        element("substs", parts)
    }

    /// An entry's definition element (`exportDefinition`)
    fn entry(&mut self, id: NodeId) -> String {
        let graph = self.graph;
        let node = &graph[id];
        let tag = entry_tag(node).expect("an entry node");
        let mut kids: Vec<String> = self.level(id).into_iter().collect();
        match &node.kind {
            NodeKind::OpDef(def) => {
                kids.push(leaf("uniquename", &def.name));
                match def.kind {
                    OpDefKind::UserDefined => {
                        kids.push(leaf("arity", &def.arity.to_string()));
                        let source = def.source.unwrap_or(id);
                        kids.push(element("originalOperator", vec![self.reference(source)]));
                        let module = def
                            .originally_defined_in
                            .expect("a user definition has a module");
                        kids.push(element(
                            "originallyDefinedInModule",
                            vec![self.reference(module)],
                        ));
                        let body = def.body.expect("a defined operator has a body");
                        kids.push(element("body", vec![self.export(body)]));
                        let params = self.params(&def.params, &def.levels.is_leibniz_arg);
                        kids.push(element("params", params));
                        if def.in_recursive {
                            kids.push("(recursive)".to_owned());
                        }
                        if def.recursive_section >= 0 {
                            kids.push(leaf("recursiveSection", &def.recursive_section.to_string()));
                        }
                        if def.local {
                            kids.push("(local)".to_owned());
                        }
                    }
                    OpDefKind::BuiltIn => {
                        kids.push(leaf("arity", &def.arity.to_string()));
                        let params = self.params(&def.params, &def.levels.is_leibniz_arg);
                        kids.push(element("params", params));
                    }
                    OpDefKind::ModuleInstance => {
                        if def.local {
                            kids.push("(local)".to_owned());
                        }
                    }
                    // a DEF list may name a DEFINE step by number; only its name is rendered
                    OpDefKind::NumberedProofStep => {}
                }
            }
            NodeKind::OpDecl(decl) => {
                kids.push(leaf("uniquename", &decl.name));
                kids.push(leaf("arity", &decl.arity.to_string()));
                kids.push(leaf("kind", &decl.kind.to_string()));
            }
            NodeKind::FormalParam(param) => {
                kids.push(leaf("uniquename", &param.name));
                kids.push(leaf("arity", &param.arity.to_string()));
            }
            NodeKind::Module(module) => {
                // SANY never gives a module a level
                kids.clear();
                kids.push(leaf("uniquename", &module.name));
                let mut extends: Vec<&str> = module
                    .extendees
                    .iter()
                    .filter_map(|&m| graph[m].name().map(|name| name.as_ref()))
                    .collect();
                extends.sort_unstable();
                extends.dedup();
                kids.push(element(
                    "extends",
                    extends
                        .iter()
                        .map(|name| leaf("uniquename", name))
                        .collect(),
                ));
                kids.extend(self.exports(&module.constant_decls));
                kids.extend(self.exports(&module.variable_decls));
                kids.extend(self.exports(&module.op_defs));
                kids.extend(self.exports(&module.top_level));
                kids.extend(self.exports(&module.mod_defs));
                kids.sort();
            }
            NodeKind::ThmOrAssumpDef(def) => {
                kids.push(leaf("uniquename", &def.name));
                let body = def.body.expect("a theorem or assumption has a body");
                kids.push(self.export(body));
            }
            NodeKind::Theorem(theorem) => {
                if let Some(def) = theorem.def {
                    kids.push(element("definition", vec![self.reference(def)]));
                }
                kids.push(element("body", vec![self.export(theorem.expr)]));
                if let Some(proof) = theorem.proof {
                    kids.push(self.export(proof));
                }
                if theorem.suffices {
                    kids.push("(suffices)".to_owned());
                }
            }
            NodeKind::Assume(assume) => {
                if let Some(def) = assume.def {
                    kids.push(element("definition", vec![self.reference(def)]));
                }
                kids.push(element("body", vec![self.export(assume.expr)]));
            }
            _ => unreachable!("not an entry"),
        }
        element(tag, kids)
    }

    fn params(&mut self, params: &[NodeId], leibniz: &[bool]) -> Vec<String> {
        params
            .iter()
            .enumerate()
            .map(|(i, &param)| {
                let mut lp = vec![self.reference(param)];
                if leibniz.get(i).copied().unwrap_or(false) {
                    lp.push("(leibniz)".to_owned());
                }
                element("leibnizparam", lp)
            })
            .collect()
    }

    /// A node rendered where it is used (`getLevelElement` with its level)
    fn inline(&mut self, id: NodeId) -> String {
        let graph = self.graph;
        let node = &graph[id];
        let mut kids: Vec<String> = self.level(id).into_iter().collect();
        let tag = match &node.kind {
            NodeKind::OpAppl(appl) => {
                kids.push(element("operator", vec![self.reference(appl.operator)]));
                let operands = appl
                    .operands
                    .iter()
                    .map(|operand| match operand {
                        Some(operand) => self.export(*operand),
                        // the OTHER arm of a CASE, which SANY exports as this string
                        None => element("StringNode", vec![leaf("StringValue", "$Other")]),
                    })
                    .collect();
                kids.push(element("operands", operands));
                if appl.unbounded.is_some() || appl.bounded.is_some() {
                    let mut vars = Vec::new();
                    let tuple = |i: usize| appl.tuple_ors.get(i).copied().unwrap_or(false);
                    for (i, &symbol) in appl.unbounded.iter().flatten().enumerate() {
                        let mut bvar = vec![self.reference(symbol)];
                        if tuple(i) {
                            bvar.push("(tuple)".to_owned());
                        }
                        vars.push(element("unbound", bvar));
                    }
                    for (i, group) in appl.bounded.iter().flatten().enumerate() {
                        let mut bvar: Vec<String> =
                            group.iter().map(|&symbol| self.reference(symbol)).collect();
                        if tuple(i) {
                            bvar.push("(tuple)".to_owned());
                        }
                        bvar.push(self.export(appl.ranges[i]));
                        vars.push(element("bound", bvar));
                    }
                    kids.push(element("boundSymbols", vars));
                }
                "OpApplNode"
            }
            NodeKind::LetIn(let_in) => {
                kids.push(element("body", vec![self.export(let_in.body)]));
                let defs = self.exports(&let_in.op_defs);
                kids.push(element("opDefs", defs));
                "LetInNode"
            }
            NodeKind::SubstIn(subst_in) => {
                kids.push(self.substs(&subst_in.substs));
                kids.push(element("body", vec![self.export(subst_in.body)]));
                kids.push(element(
                    "instFrom",
                    vec![self.reference(subst_in.instantiating)],
                ));
                kids.push(element(
                    "instTo",
                    vec![self.reference(subst_in.instantiated)],
                ));
                if subst_in.ap {
                    "APSubstInNode"
                } else {
                    "SubstInNode"
                }
            }
            NodeKind::At(at) => {
                // the EXCEPT's function and the `$Seq` of the clause's components
                kids.push(self.first_operand(at.except_ref));
                kids.push(self.first_operand(at.except_component_ref));
                "AtNode"
            }
            NodeKind::Numeral(numeral) => {
                kids.push(leaf("IntValue", &numeral.value));
                "NumeralNode"
            }
            NodeKind::Decimal(decimal) => {
                kids.push(leaf("mantissa", &decimal.mantissa));
                kids.push(leaf("exponent", &decimal.exponent.to_string()));
                kids.push(leaf("integralPart", &decimal.integral_part));
                kids.push(leaf("fractionalPart", &decimal.fractional_part));
                "DecimalNode"
            }
            NodeKind::Str(value) => {
                kids.push(leaf("StringValue", value));
                "StringNode"
            }
            NodeKind::OpArg(arg) => {
                kids.push(element("argument", vec![self.reference(arg.op)]));
                "OpArgNode"
            }
            NodeKind::Label(label) => {
                kids.push(leaf("uniquename", &label.name));
                kids.push(leaf("arity", &label.arity.to_string()));
                kids.push(element("body", vec![self.export(label.body)]));
                let params = self.exports(&label.params);
                kids.push(element("params", params));
                "LabelNode"
            }
            NodeKind::Instance(instance) => {
                if let Some(name) = &instance.name {
                    kids.push(leaf("uniquename", name));
                }
                let module = graph[instance.module]
                    .name()
                    .map_or_else(String::new, |name| name.to_string());
                kids.push(leaf("module", &module));
                kids.push(self.substs(&instance.substs));
                let params = self.exports(&instance.params);
                kids.push(element("params", params));
                if instance.local {
                    kids.push("(local)".to_owned());
                }
                "InstanceNode"
            }
            NodeKind::AssumeProve(ap) => {
                let assumes = self.exports(&ap.assumes);
                kids.push(element("assumes", assumes));
                kids.push(element("prove", vec![self.export(ap.prove)]));
                if ap.suffices {
                    kids.push("(suffices)".to_owned());
                }
                if ap.is_box {
                    kids.push("(boxed)".to_owned());
                }
                "AssumeProveNode"
            }
            NodeKind::NewSymb(new) => {
                kids.push(self.reference(new.decl));
                if let Some(set) = new.set {
                    kids.push(self.export(set));
                }
                "NewSymbNode"
            }
            NodeKind::LeafProof(proof) => {
                if proof.omitted {
                    "omitted"
                } else if proof.facts.is_empty() && proof.defs.is_empty() {
                    "obvious"
                } else {
                    let facts = self.exports(&proof.facts);
                    kids.push(element("facts", facts));
                    let defs = self.exports(&proof.defs);
                    kids.push(element("defs", defs));
                    if proof.only {
                        kids.push("(only)".to_owned());
                    }
                    "by"
                }
            }
            NodeKind::NonLeafProof(proof) => {
                kids.push(leaf("proofLevel", &proof.proof_level.to_string()));
                kids.extend(self.exports(&proof.steps));
                "steps"
            }
            NodeKind::DefStep(step) => {
                kids.extend(self.exports(&step.defs));
                "DefStepNode"
            }
            NodeKind::UseOrHide(use_or_hide) => {
                let facts = self.exports(&use_or_hide.facts);
                kids.push(element("facts", facts));
                let defs = self.exports(&use_or_hide.defs);
                kids.push(element("defs", defs));
                if use_or_hide.only {
                    kids.push("(only)".to_owned());
                }
                if use_or_hide.hide {
                    kids.push("(hide)".to_owned());
                }
                "UseOrHideNode"
            }
            NodeKind::OpDef(_)
            | NodeKind::OpDecl(_)
            | NodeKind::FormalParam(_)
            | NodeKind::Module(_)
            | NodeKind::ThmOrAssumpDef(_)
            | NodeKind::Theorem(_)
            | NodeKind::Assume(_) => unreachable!("entries render as references"),
        };
        element(tag, kids)
    }

    /// The first operand of an `OpApplNode`, which `AtNode` exports
    fn first_operand(&mut self, appl: NodeId) -> String {
        match &self.graph[appl].kind {
            NodeKind::OpAppl(appl) => {
                let first = appl.operands[0].expect("an EXCEPT operand");
                self.export(first)
            }
            other => unreachable!("an AtNode refers to an application, not {other:?}"),
        }
    }
}
