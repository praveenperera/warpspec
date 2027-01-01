//! The cfg's fields as TLC reads them: which definition each entry may name, what TLC says of an
//! entry it cannot take, and the behavior the cfg asks for
//!
//! The parsed cfg ([`warpspec_syntax::cfg::Config`]) keeps every entry as written. Everything an
//! entry means beyond its text is decided here, once its name is looked up

use crate::hir::OpId;
use crate::level::Level;
use warpspec_syntax::Range;
use warpspec_syntax::cfg::{Config, Name};

use super::StartupError;

/// A cfg field whose entries name what the spec defines
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ConfigField {
    Specification,
    Init,
    Next,
    Invariant,
    Property,
    Constraint,
    ActionConstraint,
    Reward,
    Periodic,
    Possible,
    View,
    Symmetry,
}

impl ConfigField {
    /// The field's keyword in the cfg
    pub const fn keyword(self) -> &'static str {
        match self {
            Self::Specification => "SPECIFICATION",
            Self::Init => "INIT",
            Self::Next => "NEXT",
            Self::Invariant => "INVARIANT",
            Self::Property => "PROPERTY",
            Self::Constraint => "CONSTRAINT",
            Self::ActionConstraint => "ACTION_CONSTRAINT",
            Self::Reward => "_RL_REWARD",
            Self::Periodic => "_PERIODIC",
            Self::Possible => "_POSSIBLE",
            Self::View => "VIEW",
            Self::Symmetry => "SYMMETRY",
        }
    }

    /// How TLC's messages name what the field holds
    pub const fn description(self) -> &'static str {
        match self {
            Self::Specification => "specification",
            Self::Init => "initial predicate",
            Self::Next => "next state action",
            Self::Invariant => "invariant",
            Self::Property => "property",
            Self::Constraint => "constraint",
            Self::ActionConstraint => "action constraint",
            Self::Reward => "rlreward",
            Self::Periodic => "periodic",
            Self::Possible => "possible",
            Self::View => "view function",
            Self::Symmetry => "symmetry function",
        }
    }

    /// The definition the entry `name` selects, where TLC's root table holds `found` for it.
    /// None for an entry TLC takes as TRUE without reading a definition, which only the fields
    /// it checks as predicates have
    fn read(self, name: &Name, found: RootTarget) -> Result<Option<(OpId, Level)>, StartupError> {
        let word = self.description();
        let error = |fault, message| StartupError::Config(ConfigError::new(fault, message));
        Err(match found {
            RootTarget::Definition { op, level } => return Ok(Some((op, level))),
            RootTarget::Parameterized => error(
                ConfigFault::TakesArguments,
                match self {
                    Self::Specification | Self::Property => {
                        format!("TLC requires {name} not to take any argument.")
                    }
                    _ => format!(
                        "TLC requires {word} not to take any argument, but one was given: {name}"
                    ),
                },
            ),
            RootTarget::Value { is_true, shown } => match self {
                Self::Invariant | Self::Property | Self::Constraint | Self::ActionConstraint => {
                    if is_true {
                        return Ok(None);
                    }
                    StartupError::ConstantCheck(format!("The {word} of {name} is equal to {shown}"))
                }
                Self::Specification => error(
                    ConfigFault::HasValue,
                    format!("The value of {name} is equal to {shown}"),
                ),
                Self::Symmetry => StartupError::Unsupported(format!(
                    "the SYMMETRY {name}, which names a value rather than a definition"
                )),
                Self::Init
                | Self::Next
                | Self::Reward
                | Self::Periodic
                | Self::Possible
                | Self::View => error(
                    ConfigFault::IsConstant,
                    format!("The {word} {name} cannot be a constant."),
                ),
            },
            RootTarget::Skipped => StartupError::Unsupported(format!(
                "the {} {name} named in the cfg, which a standard module the interpreter skips may define",
                self.keyword()
            )),
            RootTarget::Undefined => {
                let subject = match self {
                    Self::Specification => "name",
                    _ => word,
                };
                error(
                    ConfigFault::Undefined,
                    format!(
                        "The {subject} {name} specified in the configuration file\nis not defined in the specification."
                    ),
                )
            }
        })
    }

    /// The definition the entry `name` selects, where TLC's root table holds `found` for it
    pub(super) fn select(
        self,
        name: &Name,
        found: RootTarget,
    ) -> Result<Option<Selection>, StartupError> {
        let Some((op, level)) = self.read(name, found)? else {
            return Ok(None);
        };
        Ok(Some(Selection {
            source: ConfigSource {
                field: self,
                range: name.range,
            },
            reference: ConfigReference {
                name: name.name.clone(),
                level,
                op,
            },
        }))
    }
}

/// What a name in the cfg stands for in TLC's root table, before any constant is computed
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RootTarget {
    /// A definition without parameters
    Definition {
        /// The definition, through the cfg's replacements
        op: OpId,
        /// The level of the SANY declaration the name selects
        level: Level,
    },
    /// A definition that takes arguments
    Parameterized,
    /// A value the cfg, a table or a Java method put in the name's place
    Value {
        /// Whether it is TRUE
        is_true: bool,
        /// The value as TLC writes it
        shown: String,
    },
    /// Nothing the spec declares or defines
    Undefined,
    /// Nothing found, though a proof module whose definitions no engine reads may define it
    Skipped,
}

/// Where in the cfg a startup step comes from
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConfigSource {
    /// The field
    pub field: ConfigField,
    /// The entry's place in the cfg's text
    pub range: Range,
}

/// A cfg entry and the definition it selects, which only a field's own rule makes
/// ([`super::ConfigSteps::select`])
#[derive(Clone, Debug)]
pub struct Selection {
    source: ConfigSource,
    reference: ConfigReference,
}

impl Selection {
    /// The definition selected
    pub fn op(&self) -> OpId {
        self.reference.op
    }

    /// The level of the SANY declaration selected
    pub fn level(&self) -> Level {
        self.reference.level
    }

    /// The name the cfg writes
    pub fn name(&self) -> &str {
        &self.reference.name
    }

    pub(super) fn into_parts(self) -> (ConfigSource, ConfigReference) {
        (self.source, self.reference)
    }
}

/// The behavior a cfg asks for, decided from which fields it gives before any is looked up
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BehaviorRequest<'c> {
    /// `SPECIFICATION` alone
    Specification(&'c Name),
    /// `INIT`, `NEXT` or both. TLC reports a missing one only if the check needs it
    Predicates {
        init: Option<&'c Name>,
        next: Option<&'c Name>,
    },
    /// `SPECIFICATION` beside `INIT` or `NEXT`, where TLC takes one or the other
    Conflicting,
    /// None of the three, as a cfg that only checks constants has
    Absent,
}

impl<'c> BehaviorRequest<'c> {
    /// The behavior `cfg` asks for
    pub fn of(cfg: &'c Config) -> Self {
        match (&cfg.specification, &cfg.init, &cfg.next) {
            (None, None, None) => Self::Absent,
            (Some(spec), None, None) => Self::Specification(spec),
            (Some(_), _, _) => Self::Conflicting,
            (None, init, next) => Self::Predicates {
                init: init.as_ref(),
                next: next.as_ref(),
            },
        }
    }
}

/// A cfg name resolved to a definition in the initial root table
#[derive(Clone, Debug)]
pub struct ConfigReference {
    /// Raw cfg spelling
    pub name: String,
    /// Level of the selected SANY declaration before any override of its body
    pub level: Level,
    /// Definition to read if startup has not replaced the root entry
    pub op: OpId,
}

/// The behavior entry being processed, including an omitted behavior
#[derive(Clone, Debug)]
pub enum BehaviorSelection {
    /// Decompose the specification
    Specification(ConfigReference),
    /// Select the initial predicate
    Init(ConfigReference),
    /// Select the next-state relation
    Next(ConfigReference),
    /// No behavior supplied
    Absent,
}

/// Which of TLC's configuration errors a [`ConfigError`] is, each with its own message code
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConfigFault {
    /// A replacement takes a different number of arguments than what it replaces
    ReplacementArity,
    /// A constant's replacement does not evaluate to a constant
    NonConstantReplacement,
    /// A field names an operator that takes arguments
    TakesArguments,
    /// A field names what the specification does not define
    Undefined,
    /// A checked name already holds a value
    HasValue,
    /// Nothing gives the initial predicate
    MissingInit,
    /// A field names a constant where TLC reads a definition
    IsConstant,
    /// An operator equals a value that is neither a behavior nor a property
    NotBoolean,
    /// A conjunct of the SPECIFICATION or a PROPERTY is FALSE
    TriviallyFalse,
    /// An action-level conjunct of the SPECIFICATION is not `[][A]_v`
    ActionConjunct,
    /// Any other error, which TLC reports without a code of its own
    General,
}

/// A configuration error as TLC reports it (exit 151)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConfigError {
    /// Which error it is
    pub fault: ConfigFault,
    /// TLC's text for it
    pub message: String,
}

impl ConfigError {
    /// The error `fault` with the text `message`
    pub fn new(fault: ConfigFault, message: impl Into<String>) -> Self {
        Self {
            fault,
            message: message.into(),
        }
    }
}

impl From<&str> for ConfigError {
    fn from(message: &str) -> Self {
        Self::new(ConfigFault::General, message)
    }
}
