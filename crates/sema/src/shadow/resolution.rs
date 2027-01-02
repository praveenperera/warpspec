//! What each loaded file is to every engine, decided once: where its text came from, whether it
//! is the built-in text of its name, what TLC's Java binds in it and whether its definitions may
//! be evaluated

use std::collections::{HashMap, HashSet};
use std::fmt;
use std::rc::Rc;

use warpspec_syntax::ast::Unit;
use warpspec_syntax::{ModuleOrigin, SourceFile};

use super::{
    Ignored, Loaded, built_in_texts, defines_no_java_method, definitions_beside_built_in_text,
    holds_built_in_text, is_java_bundled, is_java_standard, is_proof_module, is_standard_module,
    source_only_copy,
};
use crate::hir::{BuiltinId, JavaNative};

/// The module TLC generates to track the cfg's `_POSSIBLE` predicates
pub const POSSIBLE_MODULE: &str = "_Possible";

/// How a file's text relates to the text built in under its module's name
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BuiltInText {
    /// No module of this name is built in
    Absent,
    /// It is the built-in text, apart from comments and layout that changes no junction list
    Same,
    /// It holds the whole built-in text and defines these operators beside it, which neither that
    /// text nor TLC's Java names. Every other definition means what the built-in one does
    Extended(Vec<Rc<str>>),
    /// It takes a built-in module's name and holds something else
    Changed,
}

/// What TLC's Java binds to a module's definitions by their names
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JavaBinding {
    /// TLC has no Java class for the module
    NoClass,
    /// TLC's class replaces the definitions it has methods for
    Methods,
    /// TLC has a class, but the file defines none of its methods
    Unused,
}

/// How an engine evaluates what a module defines. A module no engine may evaluate has a
/// [`ModuleRefusal`] instead
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Evaluation {
    /// From the file's own text
    Source,
    /// By the engine's own operators, which compute what the built-in text states
    Native,
    /// Not at all: the module holds only theorems, proofs and helpers no model evaluates
    Theorems,
}

/// Why no engine may evaluate a spec that loads a module
#[derive(Debug)]
pub enum ModuleRefusal {
    /// A local copy of a standard or proof module holds something the engines would ignore
    Copy(Box<Ignored>),
    /// TLC's Java computes the operators of `owner`, and `changed`, which is `owner` or a module
    /// it reaches, is not the built-in text
    JavaBacked {
        /// The module TLC has Java methods for
        owner: Rc<str>,
        /// The module whose text differs
        changed: Rc<str>,
    },
}

impl std::error::Error for ModuleRefusal {}

impl fmt::Display for ModuleRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Copy(why) => write!(
                f,
                "the local copy of the standard module {}: {why}",
                why.module
            ),
            Self::JavaBacked { owner, changed } if owner == changed => write!(
                f,
                "the local copy of the module {owner}, which differs from the built-in one whose operators TLC computes in Java"
            ),
            Self::JavaBacked { owner, changed } => write!(
                f,
                "the local copy of the module {changed}, which {owner} depends on and differs from the built-in one whose operators TLC computes in Java"
            ),
        }
    }
}

/// What one loaded file is to every engine, which each may evaluate as it says
#[derive(Clone, Debug)]
pub struct ModuleResolution {
    name: Rc<str>,
    origin: ModuleOrigin,
    text: BuiltInText,
    java: JavaBinding,
    evaluation: Evaluation,
}

impl ModuleResolution {
    /// The module's name
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Where its text was read
    pub fn origin(&self) -> &ModuleOrigin {
        &self.origin
    }

    /// Whether the text is the built-in one of the module's name
    pub fn text(&self) -> &BuiltInText {
        &self.text
    }

    /// The operators the file defines beside the built-in text of its name, which are the spec's
    /// own in a module that [`is_library`](Self::is_library)
    pub fn own_definitions(&self) -> &[Rc<str>] {
        match &self.text {
            BuiltInText::Extended(names) => names,
            BuiltInText::Absent | BuiltInText::Same | BuiltInText::Changed => &[],
        }
    }

    /// What TLC's Java binds in it
    pub fn java(&self) -> JavaBinding {
        self.java
    }

    /// How its definitions are evaluated
    pub fn evaluation(&self) -> Evaluation {
        self.evaluation
    }

    /// Whether the definitions are those of a module bundled beside the standard ones, which TLC
    /// reports and binds as its own rather than as the spec's
    pub fn is_library(&self) -> bool {
        let name = self.name();
        name == POSSIBLE_MODULE
            || !is_standard_module(name)
                && warpspec_modules::source(name).is_some()
                && (self.text == BuiltInText::Same || self.java == JavaBinding::Methods)
    }
}

/// The resolution of every file a check loaded, in load order. Only [`ModuleResolutions::of`]
/// makes one, and only where no file is refused, so holding one is the proof that every module
/// may be evaluated as it says
#[derive(Clone, Debug)]
pub struct ModuleResolutions(Vec<ModuleResolution>);

impl ModuleResolutions {
    /// Decides what each of `files`, every file one check loaded, is. The refusal is the one
    /// found first: a standard or proof module's copy before a module backed by Java, and each in
    /// load order
    pub fn of(files: &[SourceFile]) -> Result<Self, ModuleRefusal> {
        let java = JavaModules::new(files, warpspec_modules::source, JavaNative::overrides);
        let mut resolutions = Vec::with_capacity(files.len());
        let mut backed = None;
        for file in files {
            match java.resolve(file) {
                Ok(resolution) => resolutions.push(resolution),
                Err(why @ ModuleRefusal::Copy(_)) => return Err(why),
                Err(why @ ModuleRefusal::JavaBacked { .. }) => backed = backed.or(Some(why)),
            }
        }
        backed.map_or(Ok(Self(resolutions)), Err)
    }

    /// Each file's resolution, in load order
    pub fn iter(&self) -> impl Iterator<Item = &ModuleResolution> {
        self.0.iter()
    }

    /// The resolution of the module `name`, if the spec loads it
    pub fn get(&self, name: &str) -> Option<&ModuleResolution> {
        self.0.iter().find(|m| m.name() == name)
    }
}

/// Whether the engines compute an operator of this name themselves, whatever module defines it
pub fn is_native_op(op: &str) -> bool {
    op == "Range"
        || BuiltinId::named(op).is_some()
        || JavaNative::has_op_name(op)
        || crate::resolve::is_java_override_name(op)
}

/// The loaded files, judged by what TLC's Java classes bind in them
pub(super) struct JavaModules<'a, B, N> {
    by_name: HashMap<&'a str, &'a SourceFile>,
    /// The built-in text of a module beside the standard ones
    bundled: B,
    /// Whether the engines compute `module!op` in place of any written definition
    native: N,
}

impl<'a, B, N> JavaModules<'a, B, N>
where
    B: Fn(&str) -> Option<&'static str>,
    N: Fn(&str, &str) -> bool,
{
    pub(super) fn new(files: &'a [SourceFile], bundled: B, native: N) -> Self {
        Self {
            by_name: files.iter().map(|f| (&*f.name, f)).collect(),
            bundled,
            native,
        }
    }

    fn resolve(&self, file: &'a SourceFile) -> Result<ModuleResolution, ModuleRefusal> {
        let name = &*file.name;
        let text = if !self.is_built_in(name) {
            BuiltInText::Absent
        } else if holds_built_in_text(file, &self.bundled) {
            BuiltInText::Same
        } else if let Some(names) = definitions_beside_built_in_text(file, &self.bundled) {
            BuiltInText::Extended(names)
        } else {
            BuiltInText::Changed
        };
        let java = if is_java_standard(name) {
            JavaBinding::Methods
        } else if is_standard_module(name) || !is_java_bundled(name) {
            JavaBinding::NoClass
        } else if self.leaves_methods_unused(file) {
            JavaBinding::Unused
        } else {
            JavaBinding::Methods
        };
        let evaluation = match Loaded::of(file, is_native_op) {
            Loaded::Ignored(why) => return Err(ModuleRefusal::Copy(Box::new(why))),
            Loaded::Theorems => Evaluation::Theorems,
            Loaded::BuiltIn if is_proof_module(name) => Evaluation::Theorems,
            Loaded::BuiltIn => Evaluation::Native,
            Loaded::Lowered => match self.changed_dependency(file) {
                Some(changed) => {
                    return Err(ModuleRefusal::JavaBacked {
                        owner: file.name.clone(),
                        changed: Rc::from(changed),
                    });
                }
                None => Evaluation::Source,
            },
        };
        Ok(ModuleResolution {
            name: file.name.clone(),
            origin: file.origin.clone(),
            text,
            java,
            evaluation,
        })
    }

    fn is_built_in(&self, name: &str) -> bool {
        built_in_texts(name, &self.bundled)
            .iter()
            .any(Option::is_some)
    }

    /// Whether TLC has a Java class for `file`'s module with nothing in the file to bind. A class
    /// can exist without any bundled module
    fn leaves_methods_unused(&self, file: &SourceFile) -> bool {
        (!self.is_built_in(&file.name) || source_only_copy(file, &self.bundled))
            && defines_no_java_method(file)
    }

    /// The first module `owner` reaches, itself included, which does not hold the built-in text,
    /// where TLC's Java computes `owner`'s operators by their names. A module that reaches no
    /// other and defines only operators the engines compute needs no TLA+ text
    pub(super) fn changed_dependency(&self, owner: &'a SourceFile) -> Option<&'a str> {
        let name = &*owner.name;
        if is_standard_module(name) || !is_java_bundled(name) || self.leaves_methods_unused(owner) {
            return None;
        }
        let module = &owner.module;
        if module.extends.is_empty()
            && module.instantiated.is_empty()
            && (module.units.iter())
                .all(|unit| matches!(unit, Unit::Def(def) if (self.native)(name, &def.name.name)))
        {
            return None;
        }
        let mut visited = HashSet::new();
        let mut queue = vec![name];
        while let Some(reached) = queue.pop() {
            if !visited.insert(reached) || is_standard_module(reached) {
                continue;
            }
            let Some(&file) = self.by_name.get(reached) else {
                continue;
            };
            if !holds_built_in_text(file, &self.bundled)
                && definitions_beside_built_in_text(file, &self.bundled).is_none()
            {
                return Some(&file.name);
            }
            let module = &file.module;
            queue.extend(module.extends.iter().map(|m| &*m.name));
            queue.extend(module.instantiated.iter().map(|m| &*m.name));
        }
        None
    }
}

#[cfg(test)]
mod tests;
