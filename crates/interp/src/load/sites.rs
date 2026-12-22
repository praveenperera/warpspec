//! Where the spec writes each action, and the parameters it gives them, as TLC's coverage and
//! a counterexample's steps name them

use std::collections::{HashMap, HashSet, VecDeque};
use std::rc::Rc;

use warpspec_syntax::Range;
use warpspec_syntax::ast::{DefKind, Module, Unit};

use super::SpecLoc;

/// Where one action is written
pub(crate) struct ActionSite<'a> {
    /// Its name and parameters, `Step(i)`, or the instance it is reached through
    pub(crate) head: &'a SpecLoc,
    /// The INSTANCE it is reached through, which TLC places its steps at; none for a
    /// definition of its own, whose steps TLC places at what they evaluate
    pub(crate) instance: Option<&'a SpecLoc>,
    /// Its parameters by name
    pub(crate) params: &'a [String],
    /// Where its module comes among those read, the root first
    pub(crate) place: usize,
}

struct Def {
    name: SpecLoc,
    head: SpecLoc,
    whole: SpecLoc,
    kind: Kind,
}

enum Kind {
    Op(Vec<String>),
    Instance(String),
}

#[derive(Default)]
struct Source {
    extends: Vec<String>,
    defs: HashMap<String, Def>,
    /// The unnamed INSTANCEs, each module with its statement's place
    instances: Vec<(String, SpecLoc)>,
}

/// The definitions of the spec's modules by where they are written
pub(crate) struct Sites {
    /// The root module and those it extends, in the order TLC lists their coverage in
    order: Vec<String>,
    sources: HashMap<String, Source>,
    /// The initial predicate the cfg or its SPECIFICATION names
    pub(crate) init: Option<String>,
}

impl Sites {
    pub(crate) fn new(
        root: &str,
        parsed: &HashMap<String, Rc<Module>>,
        init: Option<String>,
    ) -> Self {
        let sources: HashMap<_, _> = parsed
            .iter()
            .map(|(name, module)| (name.clone(), source(module)))
            .collect();
        let (mut order, mut seen) = (Vec::new(), HashSet::new());
        let mut queue = VecDeque::from([root.to_owned()]);
        while let Some(name) = queue.pop_front() {
            if seen.insert(name.clone()) {
                if let Some(s) = sources.get(&name) {
                    queue.extend(s.extends.iter().cloned());
                }
                order.push(name);
            }
        }
        Self {
            order,
            sources,
            init,
        }
    }

    /// Where the action named `name` is written, `I!A` through the instance `I`; none where
    /// the spec's own text does not show it
    pub(crate) fn action(&self, name: &str) -> Option<ActionSite<'_>> {
        let (first, rest) = match name.split_once('!') {
            Some((i, rest)) => (i, Some(rest)),
            None => (name, None),
        };
        for (place, module) in self.order.iter().enumerate() {
            let Some(source) = self.sources.get(module) else {
                continue;
            };
            if let Some(def) = source.defs.get(first) {
                return match (&def.kind, rest) {
                    (Kind::Op(params), None) => Some(ActionSite {
                        head: &def.head,
                        instance: None,
                        params,
                        place,
                    }),
                    (Kind::Instance(to), Some(rest)) => Some(ActionSite {
                        head: &def.name,
                        instance: Some(&def.whole),
                        params: self.params(to, rest)?,
                        place,
                    }),
                    _ => None,
                };
            }
            // an unnamed INSTANCE brings the names of its module in where it stands
            if rest.is_none()
                && let Some((params, at)) = source
                    .instances
                    .iter()
                    .find_map(|(to, at)| Some((self.params(to, name)?, at)))
            {
                return Some(ActionSite {
                    head: at,
                    instance: Some(at),
                    params,
                    place,
                });
            }
        }
        None
    }

    /// The parameters of `name`, as module `from` and those it extends or instantiates
    /// define it
    fn params<'a>(&'a self, from: &'a str, name: &str) -> Option<&'a [String]> {
        self.params_in(from, name, &mut HashSet::new())
    }

    fn params_in<'a>(
        &'a self,
        from: &'a str,
        name: &str,
        seen: &mut HashSet<&'a str>,
    ) -> Option<&'a [String]> {
        if !seen.insert(from) {
            return None;
        }
        let source = self.sources.get(from)?;
        let (first, rest) = match name.split_once('!') {
            Some((i, rest)) => (i, Some(rest)),
            None => (name, None),
        };
        match (source.defs.get(first).map(|d| &d.kind), rest) {
            (Some(Kind::Op(params)), None) => return Some(params),
            (Some(Kind::Instance(to)), Some(rest)) => return self.params(to, rest),
            (Some(_), _) => return None,
            (None, _) => {}
        }
        source
            .extends
            .iter()
            .chain(source.instances.iter().map(|(to, _)| to))
            .find_map(|to| self.params_in(to, name, seen))
    }
}

fn source(module: &Module) -> Source {
    let at = |range: Range| SpecLoc {
        module: module.name.name.to_string(),
        begin_line: range.begin_line,
        begin_col: range.begin_col,
        end_line: range.end_line,
        end_col: range.end_col,
    };
    let mut out = Source {
        extends: module.extends.iter().map(|e| e.name.to_string()).collect(),
        ..Source::default()
    };
    for unit in &module.units {
        match unit {
            Unit::Def(def) => {
                let kind = match &def.kind {
                    DefKind::Op { params, .. } => {
                        Kind::Op(params.iter().map(|p| p.name.name.to_string()).collect())
                    }
                    DefKind::Fcn { .. } => Kind::Op(Vec::new()),
                    DefKind::Instance { instance, .. } => {
                        Kind::Instance(instance.module.name.to_string())
                    }
                };
                out.defs.insert(
                    def.name.name.to_string(),
                    Def {
                        name: at(def.name.range),
                        head: at(def.head),
                        // a LOCAL is no part of the definition
                        whole: at(Range {
                            begin_line: def.name.range.begin_line,
                            begin_col: def.name.range.begin_col,
                            ..def.range
                        }),
                        kind,
                    },
                );
            }
            Unit::Instance { instance, .. } => out
                .instances
                .push((instance.module.name.to_string(), at(instance.range))),
            _ => {}
        }
    }
    out
}
