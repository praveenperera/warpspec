//! Staging mechanisms and stage order in the generator

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::str::FromStr;

use proc_macro2::TokenStream;
use quote::ToTokens;
use syn::{Fields, ImplItem, Item, UseTree};

use super::report::{Found, RuleKind};
use super::rules::{GEN_SRC, HEAP_LATTICES, Legacy, PRE_LOWER_STAGES};
use super::scan::{
    Omit, Tok, flatten, ident_at, impl_item_attrs, item_attrs, parse, path_pairs, path_sep_at, rel,
    rust_files,
};

/// A module of the generator crate, as its path from the crate root
pub(super) type ModPath = Vec<String>;

/// A type the generator defines, for finding what a compiled model holds
pub(super) struct TypeDef {
    name: String,
    module: ModPath,
    file: PathBuf,
    line: usize,
    /// Each type path its fields name, as written in `module`, generic arguments apart
    mentions: Vec<Vec<String>>,
}

/// The names a module's `use` declarations bring in, as written there
#[derive(Default)]
pub(super) struct Imports {
    /// Each name's targets; a name has several when `cfg`-gated `use`s import it
    /// differently, and every one counts
    named: BTreeMap<String, Vec<Vec<String>>>,
    globs: Vec<Vec<String>>,
}

impl Imports {
    fn name(&mut self, name: String, target: Vec<String>) {
        self.named.entry(name).or_default().push(target);
    }
}

/// What a name in a generator module stands for
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Entity {
    Module(ModPath),
    Type(usize),
}

/// The generator's modules, type definitions and imports, for resolving the types a
/// compiled model holds by module rather than by bare name
#[derive(Default)]
pub(super) struct GenIndex {
    defs: Vec<TypeDef>,
    by_path: BTreeMap<(ModPath, String), Vec<usize>>,
    by_name: BTreeMap<String, Vec<usize>>,
    modules: BTreeSet<ModPath>,
    imports: BTreeMap<ModPath, Imports>,
}

/// A name lookup in progress, so a cycle of glob imports or re-exports ends
pub(super) type Visiting = BTreeSet<(ModPath, String)>;

impl GenIndex {
    fn define(&mut self, def: TypeDef) {
        let id = self.defs.len();
        self.by_path
            .entry((def.module.clone(), def.name.clone()))
            .or_default()
            .push(id);
        self.by_name.entry(def.name.clone()).or_default().push(id);
        self.defs.push(def);
    }

    fn imports_name(&self, module: &[String], name: &str) -> bool {
        self.imports
            .get(module)
            .is_some_and(|i| i.named.contains_key(name))
    }

    /// What `name` stands for in `module`: the types and child module it defines, else what
    /// its named imports bring in, else what its glob imports do, as rustc shadows them
    fn names(&self, module: &[String], name: &str, visiting: &mut Visiting) -> BTreeSet<Entity> {
        let mut out = BTreeSet::new();
        if let Some(ids) = self.by_path.get(&(module.to_vec(), name.to_owned())) {
            out.extend(ids.iter().copied().map(Entity::Type));
        }
        let child = [module, &[name.to_owned()]].concat();
        if self.modules.contains(&child) {
            out.insert(Entity::Module(child));
        }
        let Some(imports) = self.imports.get(module) else {
            return out;
        };
        if !out.is_empty() || !visiting.insert((module.to_vec(), name.to_owned())) {
            return out;
        }
        if let Some(targets) = imports.named.get(name) {
            for target in targets {
                out.extend(self.resolve_path(module, target, visiting));
            }
        } else {
            for glob in &imports.globs {
                for at in self.resolve_path(module, glob, visiting) {
                    if let Entity::Module(at) = at {
                        out.extend(self.names(&at, name, visiting));
                    }
                }
            }
        }
        visiting.remove(&(module.to_vec(), name.to_owned()));
        out
    }

    /// What `segs`, written in `module`, stands for, each segment looked up in what the one
    /// before it names; empty for a path into another crate
    fn resolve_path(
        &self,
        module: &[String],
        segs: &[String],
        visiting: &mut Visiting,
    ) -> BTreeSet<Entity> {
        let Some((first, rest)) = segs.split_first() else {
            return BTreeSet::new();
        };
        let mut at = match first.as_str() {
            "crate" => BTreeSet::from([Entity::Module(Vec::new())]),
            "self" => BTreeSet::from([Entity::Module(module.to_vec())]),
            "super" => module
                .split_last()
                .map(|(_, parent)| Entity::Module(parent.to_vec()))
                .into_iter()
                .collect(),
            _ => {
                let here = self.names(module, first, visiting);
                // a crate root module named from below it, as 2015-style paths and macro
                // expansions still do
                let root = vec![first.clone()];
                if here.is_empty()
                    && !self.imports_name(module, first)
                    && self.modules.contains(&root)
                {
                    BTreeSet::from([Entity::Module(root)])
                } else {
                    here
                }
            }
        };
        for seg in rest {
            let mut next = BTreeSet::new();
            for entity in &at {
                let Entity::Module(m) = entity else {
                    continue;
                };
                match seg.as_str() {
                    "self" => {
                        next.insert(entity.clone());
                    }
                    "super" => next.extend(
                        m.split_last()
                            .map(|(_, parent)| Entity::Module(parent.to_vec())),
                    ),
                    _ => next.extend(self.names(m, seg, visiting)),
                }
            }
            at = next;
        }
        at
    }

    /// The type definitions `segs`, written in `module`, names
    fn resolve(&self, module: &[String], segs: &[String]) -> Vec<usize> {
        let found: Vec<usize> = self
            .resolve_path(module, segs, &mut Visiting::new())
            .into_iter()
            .filter_map(|e| match e {
                Entity::Type(id) => Some(id),
                Entity::Module(_) => None,
            })
            .collect();
        if !found.is_empty() {
            return found;
        }
        // a name the walk cannot place (a macro's import, a prelude the module builds) still
        // resolves when the crate defines exactly one type of that name; a name the module
        // imports by name is placed already, even when it lies in another crate
        match (segs, segs.last().and_then(|n| self.by_name.get(n))) {
            ([name], Some(ids)) if ids.len() == 1 && !self.imports_name(module, name) => {
                ids.clone()
            }
            _ => Vec::new(),
        }
    }
}

pub(super) fn check_gen(root: &Path, found: &mut Found) {
    let src = root.join(GEN_SRC);
    let mut files = Vec::new();
    if let Err(e) = rust_files(&src, &mut files) {
        found.at_path(
            RuleKind::MissingSource,
            Path::new(GEN_SRC),
            None,
            format!("cannot list the generator's sources, so no legacy rule reads them: {e}"),
        );
        return;
    }
    if files.is_empty() {
        found.at_path(
            RuleKind::MissingSource,
            Path::new(GEN_SRC),
            None,
            "has no Rust files, so no legacy rule reads anything; update GEN_SRC in \
             xtask/src/arch/rules.rs if the generator moved"
                .to_owned(),
        );
        return;
    }
    files.sort();
    let mut index = GenIndex::default();
    for path in &files {
        let module = file_module(&src, path);
        // every ancestor is a module too, whether or not it has a file of its own
        for n in 0..=module.len() {
            index.modules.insert(module[..n].to_vec());
        }
    }
    for path in files {
        let key = rel(root, &path);
        let Some((text, file)) = parse(root, &path, found) else {
            continue;
        };
        // a whole-file lex keeps macro bodies, whose names syn leaves as raw tokens
        match TokenStream::from_str(&text) {
            Ok(ts) => {
                let mut toks = Vec::new();
                flatten(ts, &mut toks, false);
                scan_gen_tokens(&key, &toks, found);
            }
            Err(e) => found.at_path(
                RuleKind::UnparsableSource,
                &key,
                None,
                format!("does not lex: {e}"),
            ),
        }
        let module = file_module(&src, &path);
        scan_gen_items(&key, &module, &file.items, &mut index, found);
        check_pipeline_stage_imports(&key, &module, &file.items, found);
    }
    check_context_in_model(&index, found);
}

/// Whether `segs`, written inside `module` (relative to `crates/gen/src`), reaches
/// `crate::pipeline::lower`
pub(super) fn resolves_to_pipeline_lower(module: &[String], segs: &[String]) -> bool {
    let Some((first, rest)) = segs.split_first() else {
        return false;
    };
    let mut cur: Vec<&str> = match first.as_str() {
        "crate" => Vec::new(),
        "self" => module.iter().map(String::as_str).collect(),
        "super" => {
            let mut m: Vec<&str> = module.iter().map(String::as_str).collect();
            if m.pop().is_none() {
                return false;
            }
            m
        }
        "pipeline" => vec!["pipeline"],
        _ => return false,
    };
    for seg in rest {
        match seg.as_str() {
            "self" => {}
            "super" => {
                if cur.pop().is_none() {
                    return false;
                }
            }
            name => cur.push(name),
        }
        if cur.len() >= 2 && cur[0] == "pipeline" && cur[1] == "lower" {
            return true;
        }
    }
    cur.len() >= 2 && cur[0] == "pipeline" && cur[1] == "lower"
}

/// Every qualified path `a::b::...` in `ts`, with the 1-based line of its first segment
pub(super) fn qualified_paths(ts: TokenStream) -> Vec<(Vec<String>, usize)> {
    let mut toks = Vec::new();
    flatten(ts, &mut toks, true);
    let mut paths = Vec::new();
    let mut i = 0;
    while i < toks.len() {
        let Some((first, line)) = ident_at(&toks, i) else {
            i += 1;
            continue;
        };
        if !path_sep_at(&toks, i + 1) {
            i += 1;
            continue;
        }
        let mut segs = vec![first.to_owned()];
        i += 1;
        while path_sep_at(&toks, i) {
            i += 2;
            if let Some((next, _)) = ident_at(&toks, i) {
                segs.push(next.to_owned());
                i += 1;
            } else {
                break;
            }
        }
        paths.push((segs, line));
    }
    paths
}

pub(super) fn check_use_stage(
    tree: &UseTree,
    prefix: &mut Vec<String>,
    module: &[String],
    out: &mut Vec<usize>,
) {
    match tree {
        UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            if resolves_to_pipeline_lower(module, prefix) {
                out.push(p.ident.span().start().line);
            } else {
                check_use_stage(&p.tree, prefix, module, out);
            }
            prefix.pop();
        }
        UseTree::Name(n) => {
            if n.ident != "self" {
                prefix.push(n.ident.to_string());
            }
            if resolves_to_pipeline_lower(module, prefix) {
                out.push(n.ident.span().start().line);
            }
            if n.ident != "self" {
                prefix.pop();
            }
        }
        UseTree::Rename(r) => {
            if r.ident != "self" {
                prefix.push(r.ident.to_string());
            }
            if resolves_to_pipeline_lower(module, prefix) {
                out.push(r.ident.span().start().line);
            }
            if r.ident != "self" {
                prefix.pop();
            }
        }
        UseTree::Glob(g) => {
            if resolves_to_pipeline_lower(module, prefix) {
                out.push(g.star_token.span.start().line);
            }
        }
        UseTree::Group(g) => {
            for item in &g.items {
                check_use_stage(item, prefix, module, out);
            }
        }
    }
}

pub(super) fn check_pipeline_stage_imports(
    path: &Path,
    module: &[String],
    items: &[Item],
    found: &mut Found,
) {
    let Some(stage) = module
        .first()
        .filter(|m| m.as_str() == "pipeline")
        .and_then(|_| module.get(1))
        .and_then(|s| PRE_LOWER_STAGES.iter().copied().find(|&p| p == s.as_str()))
    else {
        return;
    };
    let rule = RuleKind::PipelineStageInversion {
        stage,
        target: "lower",
    };
    let reason = || {
        format!(
            "pipeline::{stage} must not import or reference pipeline::lower; move shared layout \
             or error types into pipeline::types instead"
        )
    };
    for item in items {
        if Omit::Tests.omits(item_attrs(item)) {
            continue;
        }
        match item {
            Item::Use(u) => {
                let mut lines = Vec::new();
                check_use_stage(&u.tree, &mut Vec::new(), module, &mut lines);
                for line in lines {
                    found.at_path(rule, path, Some(line), reason());
                }
            }
            Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    let inner_module = [module, &[m.ident.to_string()]].concat();
                    check_pipeline_stage_imports(path, &inner_module, inner, found);
                }
            }
            Item::Impl(imp) => {
                let mut imp = imp.clone();
                imp.items.retain(|i| !Omit::Tests.omits(impl_item_attrs(i)));
                for (segs, line) in qualified_paths(imp.to_token_stream()) {
                    if resolves_to_pipeline_lower(module, &segs) {
                        found.at_path(rule, path, Some(line), reason());
                    }
                }
            }
            _ => {
                for (segs, line) in qualified_paths(item.to_token_stream()) {
                    if resolves_to_pipeline_lower(module, &segs) {
                        found.at_path(rule, path, Some(line), reason());
                    }
                }
            }
        }
    }
}

/// The module the file at `path` under `src` defines: `a/b.rs` and `a/b/mod.rs` are
/// `a::b`, and the crate roots are the root
pub(super) fn file_module(src: &Path, path: &Path) -> ModPath {
    let mut module: ModPath = path
        .strip_prefix(src)
        .unwrap_or(path)
        .with_extension("")
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect();
    if module.last().is_some_and(|m| m == "mod")
        || (module.len() == 1 && (module[0] == "lib" || module[0] == "main"))
    {
        module.pop();
    }
    module
}

pub(super) fn scan_gen_tokens(path: &Path, toks: &[Tok], found: &mut Found) {
    let mut add = |legacy: Legacy, line: usize, what: &str| {
        found.at_path(
            RuleKind::LegacyMechanism(legacy),
            path,
            Some(line),
            format!("{what}: {}", legacy.why()),
        )
    };
    for (i, tok) in toks.iter().enumerate() {
        let Tok::Ident(name, line) = tok else {
            continue;
        };
        let line = *line;
        let name = name.strip_prefix("r#").unwrap_or(name);
        if let Some(&lattice) = HEAP_LATTICES.iter().find(|l| **l == name) {
            add(Legacy::HeapLattice(lattice), line, &format!("`{lattice}`"));
        }
        match name {
            "StoredSets" => add(Legacy::StoredSets, line, "`StoredSets`"),
            "Feedback" => add(Legacy::FeedbackRetry, line, "`Feedback`"),
            "thread_local" if matches!(toks.get(i + 1), Some(Tok::Punct('!', _))) => {
                add(Legacy::ThreadLocal, line, "`thread_local!`")
            }
            _ => {}
        }
    }
    for line in path_pairs(toks, "ExprKind", "Runtime") {
        add(Legacy::RuntimeRustText, line, "`ExprKind::Runtime`");
    }
    for line in path_pairs(toks, "temp", "refs") {
        add(Legacy::CodeTextScan, line, "`temp::refs`");
    }
}

/// The type paths in `ts`, each as its segment names, with generic arguments as paths of
/// their own: `Vec<crate::stage::Slot>` is `Vec` and `crate::stage::Slot`
pub(super) fn type_paths(ts: TokenStream) -> Vec<Vec<String>> {
    let mut toks = Vec::new();
    flatten(ts, &mut toks, true);
    let mut paths = Vec::new();
    let mut cur: Vec<String> = Vec::new();
    let mut joined = false;
    let mut i = 0;
    while i < toks.len() {
        if let Tok::Ident(name, _) = &toks[i] {
            if !joined && !cur.is_empty() {
                paths.push(std::mem::take(&mut cur));
            }
            cur.push(name.clone());
            joined = false;
            i += 1;
        } else if !cur.is_empty() && path_sep_at(&toks, i) {
            joined = true;
            i += 2;
        } else {
            if !cur.is_empty() {
                paths.push(std::mem::take(&mut cur));
            }
            joined = false;
            i += 1;
        }
    }
    if !cur.is_empty() {
        paths.push(cur);
    }
    paths
}

pub(super) fn fields_paths(fields: &Fields) -> Vec<Vec<String>> {
    fields
        .iter()
        .flat_map(|f| type_paths(f.ty.to_token_stream()))
        .collect()
}

/// Records what `tree`, under the path `prefix`, brings into a module
pub(super) fn collect_use(tree: &UseTree, prefix: &mut Vec<String>, imports: &mut Imports) {
    match tree {
        UseTree::Path(p) => {
            prefix.push(p.ident.to_string());
            collect_use(&p.tree, prefix, imports);
            prefix.pop();
        }
        UseTree::Name(n) if n.ident == "self" => {
            if let Some(last) = prefix.last() {
                imports.name(last.clone(), prefix.clone());
            }
        }
        UseTree::Name(n) => {
            let name = n.ident.to_string();
            let target = [prefix.as_slice(), std::slice::from_ref(&name)].concat();
            imports.name(name, target);
        }
        UseTree::Rename(r) => {
            let target = if r.ident == "self" {
                prefix.clone()
            } else {
                [prefix.as_slice(), &[r.ident.to_string()]].concat()
            };
            imports.name(r.rename.to_string(), target);
        }
        UseTree::Glob(_) => imports.globs.push(prefix.clone()),
        UseTree::Group(g) => g.items.iter().for_each(|t| collect_use(t, prefix, imports)),
    }
}

/// Whether a signature takes text: a `str` or `String` anywhere in its inputs, generics or
/// where clause, whatever the wrapper or bound
pub(super) fn takes_text(sig: &syn::Signature) -> bool {
    let mut ts = sig.inputs.to_token_stream();
    ts.extend(sig.generics.params.to_token_stream());
    ts.extend(sig.generics.where_clause.to_token_stream());
    type_paths(ts)
        .iter()
        .flatten()
        .any(|seg| seg == "str" || seg == "String")
}

pub(super) fn scan_gen_items(
    path: &Path,
    module: &[String],
    items: &[Item],
    index: &mut GenIndex,
    found: &mut Found,
) {
    let in_temp = module.iter().any(|m| m == "temp");
    let def = |name: &syn::Ident, mentions: Vec<Vec<String>>| TypeDef {
        name: name.to_string(),
        module: module.to_vec(),
        file: path.to_path_buf(),
        line: name.span().start().line,
        mentions,
    };
    let mut text_fns = Vec::new();
    for item in items {
        match item {
            Item::Struct(s) => index.define(def(&s.ident, fields_paths(&s.fields))),
            Item::Enum(e) => {
                let mut mentions = Vec::new();
                for v in &e.variants {
                    mentions.extend(fields_paths(&v.fields));
                    if e.ident == "ExprKind" && v.ident == "Runtime" {
                        found.at_path(
                            RuleKind::LegacyMechanism(Legacy::RuntimeRustText),
                            path,
                            Some(v.ident.span().start().line),
                            format!(
                                "the `ExprKind::Runtime` variant: {}",
                                Legacy::RuntimeRustText.why()
                            ),
                        );
                    }
                }
                index.define(def(&e.ident, mentions));
            }
            Item::Type(t) => index.define(def(&t.ident, type_paths(t.ty.to_token_stream()))),
            Item::Use(u) => collect_use(
                &u.tree,
                &mut Vec::new(),
                index.imports.entry(module.to_vec()).or_default(),
            ),
            Item::Fn(f) if in_temp => text_fns.push(&f.sig),
            Item::Impl(imp) if in_temp => {
                text_fns.extend(imp.items.iter().filter_map(|i| match i {
                    ImplItem::Fn(f) => Some(&f.sig),
                    _ => None,
                }))
            }
            Item::Mod(m) => {
                if let Some((_, inner)) = &m.content {
                    let inner_module = [module, &[m.ident.to_string()]].concat();
                    index.modules.insert(inner_module.clone());
                    scan_gen_items(path, &inner_module, inner, index, found);
                }
            }
            _ => {}
        }
    }
    for sig in text_fns.into_iter().filter(|s| takes_text(s)) {
        found.at_path(
            RuleKind::LegacyMechanism(Legacy::CodeTextScan),
            path,
            Some(sig.ident.span().start().line),
            format!(
                "`{}` in the temp module takes code text: {}",
                sig.ident,
                Legacy::CodeTextScan.why()
            ),
        );
    }
}

/// A staging context type: `Cx` or a split per-walk `*Cx`
pub(super) fn is_context(name: &str) -> bool {
    name.ends_with("Cx")
}

/// A compiled model or slot type
pub(super) fn is_model(name: &str) -> bool {
    name.ends_with("Model") || name.ends_with("Slot")
}

pub(super) fn check_context_in_model(index: &GenIndex, found: &mut Found) {
    for (id, def) in index.defs.iter().enumerate() {
        if !is_model(&def.name) {
            continue;
        }
        if let Some(chain) = context_chain(id, index) {
            found.at_path(
                RuleKind::LegacyMechanism(Legacy::ContextInModel),
                &def.file,
                Some(def.line),
                format!(
                    "`{}` holds a staging context through {}: {}",
                    def.name,
                    chain.join(" -> "),
                    Legacy::ContextInModel.why()
                ),
            );
        }
    }
}

/// The shortest chain of generator types from the definition `start` to a context type it
/// holds, each type resolved in the module that names it
pub(super) fn context_chain(start: usize, index: &GenIndex) -> Option<Vec<String>> {
    let mut parent: BTreeMap<usize, usize> = BTreeMap::new();
    let mut seen = BTreeSet::from([start]);
    let mut queue = VecDeque::from([start]);
    let chain_to = |mut at: usize, parent: &BTreeMap<usize, usize>| {
        let mut chain = vec![index.defs[at].name.clone()];
        while let Some(&p) = parent.get(&at) {
            chain.push(index.defs[p].name.clone());
            at = p;
        }
        chain.reverse();
        chain
    };
    while let Some(at) = queue.pop_front() {
        let def = &index.defs[at];
        for mention in &def.mentions {
            if let Some(last) = mention.last().filter(|n| is_context(n)) {
                let mut chain = chain_to(at, &parent);
                chain.push(last.clone());
                return Some(chain);
            }
            for next in index.resolve(&def.module, mention) {
                // a context imported or aliased under another name is still a context
                if is_context(&index.defs[next].name) {
                    let mut chain = chain_to(at, &parent);
                    chain.push(index.defs[next].name.clone());
                    return Some(chain);
                }
                if seen.insert(next) {
                    parent.insert(next, at);
                    queue.push_back(next);
                }
            }
        }
    }
    None
}
