//! What each name occurrence was bound to, by the occurrence's site, in the scope it was written in

use super::unqualified;
use crate::binding::{Meaning, TableId};
use crate::hir::{BuiltinId, ConstId, Entry, OpId, Reference, VarId};
use crate::overrides::JavaOverride as Id;
use std::collections::{HashMap, HashSet};
use warpspec_syntax::lower::{Name, Origin, SiteId};

/// The executable target of a reference after its declaration and body have been bound
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    /// A definition, including a replacement's written body
    Operator(OpId),
    /// An installed cfg value
    Value(ConstId),
    /// A standard method with value arguments
    Native(BuiltinId, usize),
    /// A cfg operator table `F(a) = v`, held as the function `value` from argument tuples,
    /// which an application of `arity` arguments reads
    Table {
        table: TableId,
        value: ConstId,
        arity: usize,
    },
}

/// A value TLC's lookup of an occurrence finds in place of a definition it could evaluate,
/// which a SPECIFICATION conjunct naming it reports as the value it is
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HeldValue {
    /// The method value of a Java method, which a `<-` installed or TLC binds to a standard
    /// module's operator body
    Java(Id),
    /// An operator table `F(a) = v` the cfg wrote, on the declaration or through a `<-`
    Table(TableId),
}

/// What the binding pass found for one occurrence: what the plan's lookup made it mean, the
/// loaded implementation that computes it, and whether the cfg put it in place of what the
/// declaration wrote. Every question about the occurrence reads this one record
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SiteBinding {
    /// What `InitialBindings::lookup` made the occurrence mean
    pub meaning: Meaning,
    /// The binding record, distinct for two bodies that use the same replacement
    pub source: crate::binding::Source,
    /// What computes it
    pub target: Target,
    /// Whether the cfg put a value, a table, a Java method or another definition in place of
    /// what the occurrence's declaration wrote, on the declaration or on the body it reads
    pub rebound: bool,
}

impl SiteBinding {
    /// The value TLC's lookup finds in place of a definition: a Java method's or a table
    pub fn held(&self) -> Option<HeldValue> {
        match self.meaning {
            Meaning::Native(java) => Some(HeldValue::Java(java)),
            Meaning::Table(t) => Some(HeldValue::Table(t)),
            Meaning::Own(_)
            | Meaning::Written(_)
            | Meaning::Value(_)
            | Meaning::Variable(_)
            | Meaning::Absent => None,
        }
    }

    /// The Java method a cfg binding put in the occurrence's place, which TLC applies to
    /// whatever number of arguments the occurrence passes
    pub fn java(&self) -> Option<Id> {
        match self.meaning {
            Meaning::Native(java) if self.rebound => Some(java),
            _ => None,
        }
    }
}

/// Single owner computing whether a reference crosses an `INSTANCE` `SubstInNode` boundary
pub const fn entry_for(target_wrapped: bool, rebound: bool, origin: Origin) -> Entry {
    if target_wrapped && (rebound || matches!(origin, Origin::Written)) {
        Entry::Substituted
    } else {
        Entry::Direct
    }
}

/// [`Reference`] metadata for a root-level (external, non-rebound, zero-synthetic-arg) reference
/// to a global operator whose definition has `target_wrapped`
pub const fn root_reference(target_wrapped: bool) -> Reference {
    Reference {
        entry: entry_for(target_wrapped, false, Origin::Written),
        synthetic_args: 0,
    }
}

/// What the binding pass recorded for one occurrence
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum SiteRef {
    Bound(SiteBinding),
    LocalOnly(ReferenceError),
    Undefined,
    Written,
}

/// What one occurrence of the lowered trees reads, beneath the lexical frames around it
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Occurrence {
    /// What the binding pass settled
    Bound(SiteBinding),
    /// A state variable of the root module
    Variable(VarId),
    /// A constant no cfg value reaches, whose every read is TLC's undefined identifier error,
    /// whatever else the loaded namespace names so
    Undefined,
    /// The declaration as its module wrote it, which the loaded namespace implements: no cfg
    /// binding or Java method changes it
    Global,
}

/// Why the resolver refuses a program whose references the binding pass did not settle
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReferenceError {
    /// A name the binding pass required its lexical frames to supply escaped them
    LocalEscaped { name: String, module: String },
    /// An occurrence the binding pass never saw of a name the cfg binds, whose global lookup
    /// could read the written definition in the cfg's place
    UnboundOverride { name: String },
    /// An occurrence the binding pass never saw of a name some module leaves undefined, whose
    /// global lookup could read another module's operator in its place
    UnseenUndefined { name: String },
    /// One occurrence the binding pass met twice, in places that give it different meanings
    Conflicting { name: String },
}

impl std::fmt::Display for ReferenceError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::LocalEscaped { name, module } => {
                write!(f, "unresolved reference to {name} in {module}")
            }
            Self::UnboundOverride { name } => write!(
                f,
                "a reference to {name}, which the cfg overrides, that the loader did not bind to its declaration"
            ),
            Self::UnseenUndefined { name } => write!(
                f,
                "a reference to {name}, a constant no cfg value reaches, that the loader did not bind to its declaration"
            ),
            Self::Conflicting { name } => write!(
                f,
                "an occurrence of {name} that two places of the loaded trees read differently"
            ),
        }
    }
}

/// The meaning of every name occurrence of the lowered trees, by its [`SiteId`]: the one
/// lookup the resolver, the level walker and the property splitter read
#[derive(Default)]
pub struct References {
    sites: HashMap<SiteId, SiteRef>,
    /// The names, by their unqualified spelling, the cfg binds, so that every occurrence must
    /// be one the binding pass saw
    required: HashSet<String>,
    /// The names, by their unqualified spelling, that some module declares a constant no cfg
    /// value reaches, so that every occurrence must be one the binding pass saw
    undefined: HashSet<String>,
    /// The root module's state variables, which an occurrence the binding pass did not settle
    /// reads before any definition
    vars: HashMap<String, VarId>,
}

impl References {
    /// The references of a program with these state variables, before the binding pass
    pub fn new(vars: HashMap<String, VarId>) -> Self {
        References {
            vars,
            ..Self::default()
        }
    }

    /// Require the resolver's lexical frames to supply the occurrence `name`
    pub fn require_local(&mut self, name: &Name, module: &str) -> Result<(), ReferenceError> {
        self.required.insert(unqualified(name).to_owned());
        self.record(
            name,
            SiteRef::LocalOnly(ReferenceError::LocalEscaped {
                name: name.to_string(),
                module: module.to_owned(),
            }),
        )
    }

    /// Require every occurrence of a name the cfg binds to be one the binding pass saw, so
    /// one in a tree it never saw refuses rather than read the written definition
    pub fn require_bound(&mut self, name: &str) {
        self.required.insert(unqualified(name).to_owned());
    }

    /// Whether all occurrences with this terminal name need an explicit binding
    pub fn requires_bound(&self, name: &str) -> bool {
        self.required.contains(unqualified(name))
    }

    /// Require every occurrence of `name`, which some module declares a constant no cfg value
    /// reaches, to be one the binding pass saw
    pub fn require_seen(&mut self, name: &str) {
        self.undefined.insert(unqualified(name).to_owned());
    }

    /// Whether some module leaves this terminal name undefined
    pub fn requires_seen(&self, name: &str) -> bool {
        self.undefined.contains(unqualified(name))
    }

    /// Record that the occurrence `name` reads a constant no cfg value reaches
    pub fn leave_undefined(&mut self, name: &Name) -> Result<(), ReferenceError> {
        self.record(name, SiteRef::Undefined)
    }

    /// Record that the occurrence `name`, of a spelling another module leaves undefined, reads
    /// its declaration as written
    pub fn read_as_written(&mut self, name: &Name) -> Result<(), ReferenceError> {
        self.record(name, SiteRef::Written)
    }

    /// Bind the occurrence `name`
    pub fn bind(&mut self, name: &Name, bound: SiteBinding) -> Result<(), ReferenceError> {
        self.record(name, SiteRef::Bound(bound))
    }

    /// Records what the occurrence `name` reads, refusing a second record that differs: a
    /// clone of a tree keeps its occurrences, so both places must read them alike
    fn record(&mut self, name: &Name, r: SiteRef) -> Result<(), ReferenceError> {
        match self.sites.get(&name.site()) {
            Some(was) if *was != r => Err(ReferenceError::Conflicting {
                name: name.to_string(),
            }),
            Some(_) => Ok(()),
            None => {
                self.sites.insert(name.site(), r);
                Ok(())
            }
        }
    }

    /// What the occurrence `name` of the lowered trees reads, beneath the lexical frames
    /// around it: the binding pass's record, else a state variable, else the refusal the
    /// binding pass recorded or, for a name the cfg binds, the refusal of an occurrence the
    /// pass never saw, else the declaration as written
    pub fn occurrence(&self, name: &Name) -> Result<Occurrence, ReferenceError> {
        self.find(name, Some(name.site()))
    }

    /// What the name `name`, which the loader made rather than any tree wrote, reads, as
    /// [`References::occurrence`] reads one the binding pass never saw
    pub fn made(&self, name: &str) -> Result<Occurrence, ReferenceError> {
        self.find(name, None)
    }

    fn find(&self, name: &str, site: Option<SiteId>) -> Result<Occurrence, ReferenceError> {
        let (local_only, seen) = match site.and_then(|s| self.sites.get(&s)) {
            Some(SiteRef::Bound(b)) => return Ok(Occurrence::Bound(*b)),
            Some(SiteRef::Undefined) => return Ok(Occurrence::Undefined),
            Some(SiteRef::LocalOnly(why)) => (Some(why), true),
            Some(SiteRef::Written) => (None, true),
            None => (None, false),
        };
        if let Some(&i) = self.vars.get(name) {
            return Ok(Occurrence::Variable(i));
        }
        if let Some(why) = local_only {
            return Err(why.clone());
        }
        if self.requires_bound(name) {
            return Err(ReferenceError::UnboundOverride {
                name: name.to_owned(),
            });
        }
        if !seen && self.requires_seen(name) {
            return Err(ReferenceError::UnseenUndefined {
                name: name.to_owned(),
            });
        }
        Ok(Occurrence::Global)
    }

    /// Whether an occurrence reads this exact binding
    pub fn reads(&self, source: crate::binding::Source) -> bool {
        self.sites
            .values()
            .any(|r| matches!(r, SiteRef::Bound(b) if b.rebound && b.source == source))
    }

    /// Whether `name` has the bare spelling of a root state variable (`opName.getVarLoc() >= 0`)
    pub fn is_root_var(&self, name: &str) -> bool {
        !name.contains('!') && self.vars.contains_key(name)
    }
}
