//! The cfg's entries as startup steps, in the order TLC processes the fields rather than the
//! order the cfg writes them

use std::collections::HashSet;

use super::{
    BehaviorRequest, BehaviorSelection, CfgOp, CheckIndex, ConfigError, ConfigFault, ConfigField,
    ConfigReference, ConfigSource, ModuleWalk, RootTarget, Selection, StartupError, StartupStep,
};
use warpspec_syntax::cfg::{Config, Name};

/// The steps of each cfg field, grouped by where TLC processes the field
#[derive(Default)]
pub struct ConfigSteps {
    /// Invariant lookups
    pub invariants: Vec<StartupStep>,
    /// Behavior selection and decomposition
    pub behavior: Vec<StartupStep>,
    /// Property lookups and decomposition
    pub properties: Vec<StartupStep>,
    /// State constraints
    pub constraints: Vec<StartupStep>,
    /// Action constraints
    pub action_constraints: Vec<StartupStep>,
    /// Pre-fold reward lookup
    pub reward: Vec<StartupStep>,
    /// Periodic operator lookup
    pub periodic: Vec<StartupStep>,
    /// Tracking module validation and installation
    pub possible: Vec<StartupStep>,
    /// State projection
    pub view: Vec<StartupStep>,
    /// Permutation group
    pub symmetry: Vec<StartupStep>,
    /// Whether `--skip-liveness` left out a PROPERTY conjunct TLC checks over steps, for which
    /// it requires a Next
    pub skipped_steps: bool,
    /// A search mode the valid configuration cannot start
    pub mode_error: Option<StartupError>,
    /// The cfg entry behind a step, by its group and its place in it
    sources: Vec<(Group, usize, ConfigSource)>,
}

/// A point of TLC's startup that processes one kind of entry
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Group {
    Invariants,
    Behavior,
    Properties,
    Constraints,
    ActionConstraints,
    Reward,
    Periodic,
    Possible,
    View,
    Symmetry,
}

impl Group {
    /// The groups in `SpecProcessor`'s order
    const ORDER: [Self; 10] = [
        Self::Invariants,
        Self::Behavior,
        Self::Properties,
        Self::Constraints,
        Self::ActionConstraints,
        Self::Reward,
        Self::Periodic,
        Self::Possible,
        Self::View,
        Self::Symmetry,
    ];

    fn of(field: ConfigField) -> Self {
        match field {
            ConfigField::Specification | ConfigField::Init | ConfigField::Next => Self::Behavior,
            ConfigField::Invariant => Self::Invariants,
            ConfigField::Property => Self::Properties,
            ConfigField::Constraint => Self::Constraints,
            ConfigField::ActionConstraint => Self::ActionConstraints,
            ConfigField::Reward => Self::Reward,
            ConfigField::Periodic => Self::Periodic,
            ConfigField::Possible => Self::Possible,
            ConfigField::View => Self::View,
            ConfigField::Symmetry => Self::Symmetry,
        }
    }
}

impl ConfigSteps {
    fn group(&mut self, group: Group) -> &mut Vec<StartupStep> {
        match group {
            Group::Invariants => &mut self.invariants,
            Group::Behavior => &mut self.behavior,
            Group::Properties => &mut self.properties,
            Group::Constraints => &mut self.constraints,
            Group::ActionConstraints => &mut self.action_constraints,
            Group::Reward => &mut self.reward,
            Group::Periodic => &mut self.periodic,
            Group::Possible => &mut self.possible,
            Group::View => &mut self.view,
            Group::Symmetry => &mut self.symmetry,
        }
    }

    fn push(&mut self, source: ConfigSource, step: StartupStep) {
        let group = Group::of(source.field);
        let steps = self.group(group);
        let at = steps.len();
        steps.push(step);
        self.sources.push((group, at, source));
    }

    /// The behavior `cfg` asks for, with the step of one that names nothing to look up: an
    /// omitted behavior, or a SPECIFICATION beside INIT or NEXT
    pub fn request_behavior<'c>(&mut self, cfg: &'c Config) -> BehaviorRequest<'c> {
        let request = BehaviorRequest::of(cfg);
        match request {
            BehaviorRequest::Absent => {
                self.behavior
                    .push(StartupStep::Behavior(BehaviorSelection::Absent));
            }
            BehaviorRequest::Conflicting => {
                let error = ConfigError::new(
                    ConfigFault::General,
                    "the cfg names SPECIFICATION and INIT or NEXT, where TLC takes one or the other",
                );
                self.behavior
                    .push(StartupStep::Fail(StartupError::Config(error)));
            }
            BehaviorRequest::Specification(_) | BehaviorRequest::Predicates { .. } => {}
        }
        request
    }

    /// The definition `field`'s entry `name` selects, where the name stands for `found`. An
    /// entry TLC cannot take leaves its error at the field's place in startup, and an INVARIANT
    /// the cfg makes TRUE leaves the step that reports it
    pub fn select(
        &mut self,
        field: ConfigField,
        name: &Name,
        found: Result<RootTarget, StartupError>,
    ) -> Option<Selection> {
        let source = ConfigSource {
            field,
            range: name.range,
        };
        match found.and_then(|found| field.select(name, found)) {
            Ok(Some(selection)) => return Some(selection),
            Ok(None) if field == ConfigField::Invariant => {
                self.push(source, StartupStep::ConstantInvariant(name.name.clone()));
            }
            Ok(None) => {}
            Err(error) => self.push(source, StartupStep::Fail(error)),
        }
        None
    }

    /// Schedules the step `step` makes of `selection` at its field's place
    pub fn schedule(
        &mut self,
        selection: Selection,
        step: impl FnOnce(ConfigReference) -> StartupStep,
    ) {
        let (source, reference) = selection.into_parts();
        self.push(source, step(reference));
    }

    /// Schedules the failure of the entry `selection`, found as its definition was read
    pub fn fail(&mut self, selection: Selection, error: StartupError) {
        let (source, _) = selection.into_parts();
        self.push(source, StartupStep::Fail(error));
    }

    /// Produce the program before selecting the definitions that must run eagerly
    pub fn ordered<'a>(
        mut self,
        operators: usize,
        finalizers: impl Iterator<Item = &'a CfgOp>,
    ) -> ModuleWalk {
        let sources = std::mem::take(&mut self.sources);
        let skipped_steps = self.skipped_steps;
        let mut steps = Vec::new();
        let mut placed = Vec::new();
        for group in Group::ORDER {
            if group == Group::Constraints {
                steps.push(StartupStep::RequireBehavior { skipped_steps });
            }
            let start = steps.len();
            steps.append(self.group(group));
            placed.extend(
                (sources.iter().filter(|(of, ..)| *of == group))
                    .map(|&(_, at, source)| (start + at, source)),
            );
        }
        steps.extend(self.mode_error.map(StartupStep::Fail));
        let checks = (steps.iter().enumerate())
            .filter(|(_, step)| matches!(step, StartupStep::Invariant(_)))
            .enumerate()
            .map(|(row, (at, _))| (at, CheckIndex::new(row)))
            .collect();
        let finalizers = finalizers.filter_map(CfgOp::op).collect();
        let mut readers = HashSet::new();
        for step in &steps {
            match step {
                StartupStep::Invariant(r)
                | StartupStep::Behavior(
                    BehaviorSelection::Specification(r)
                    | BehaviorSelection::Init(r)
                    | BehaviorSelection::Next(r),
                )
                | StartupStep::Property(r, _)
                | StartupStep::Constraint(r, _)
                | StartupStep::ActionConstraint(r, _)
                | StartupStep::View(r)
                | StartupStep::Symmetry(r) => {
                    readers.insert(r.op);
                }
                StartupStep::ValidatePossible(names) => readers.extend(names.iter().map(|r| r.op)),
                StartupStep::Behavior(BehaviorSelection::Absent)
                | StartupStep::ConstantInvariant(_)
                | StartupStep::Substitute(_)
                | StartupStep::Define(..)
                | StartupStep::RequireBehavior { .. }
                | StartupStep::Reward(_)
                | StartupStep::Periodic(_)
                | StartupStep::InstallPossible(_)
                | StartupStep::Fail(_) => {}
            }
        }
        ModuleWalk::new(steps, placed, checks, readers, finalizers, operators)
    }
}
