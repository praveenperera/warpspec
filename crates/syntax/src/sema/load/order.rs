//! SANY's circularity test and the order it analyzes files in

use super::Spec;
use crate::diag::{Diagnostic, Phase};
use std::collections::HashSet;

impl Spec<'_> {
    /// `nonCircularityTest`: no file may depend on itself; like SANY, it appends each visited
    /// file's instancees to its extendees, which the analysis order then follows
    pub(super) fn non_circularity(&mut self, unit: usize) -> Result<(), Diagnostic> {
        let mut visited = HashSet::new();
        let mut path = vec![unit];
        self.non_circularity_from(unit, unit, &mut visited, &mut path)
    }

    fn non_circularity_from(
        &mut self,
        target: usize,
        candidate: usize,
        visited: &mut HashSet<usize>,
        path: &mut Vec<usize>,
    ) -> Result<(), Diagnostic> {
        if !visited.insert(candidate) {
            return Ok(());
        }
        for instancee in self.units[candidate].instancees.clone() {
            if !self.units[candidate].extendees.contains(&instancee) {
                self.units[candidate].extendees.push(instancee);
            }
        }
        for referencee in self.units[candidate].extendees.clone() {
            if referencee == target {
                let cycle: Vec<&str> = path
                    .iter()
                    .map(|&unit| &*self.units[unit].file.name)
                    .collect();
                return Err(Diagnostic::new(
                    Phase::Load,
                    self.units[target].file.name.to_string(),
                    None,
                    format!(
                        "circular dependency among .tla files; dependency cycle is: {}",
                        cycle.join(", ")
                    ),
                )
                .in_file(self.units[target].file.path.clone()));
            }
            path.push(referencee);
            self.non_circularity_from(target, referencee, visited, path)?;
            path.pop();
        }
        Ok(())
    }

    /// `calculateDependencies`: the order SANY analyzes files in, each file after those it
    /// extends or instantiates
    pub(super) fn dependencies(&self, root: usize) -> Vec<usize> {
        fn visit(spec: &Spec, unit: usize, placed: &mut [bool], order: &mut Vec<usize>) {
            // a file is placed only after every file below it, and the dependencies have no
            // cycle, so a placed file's files are placed too: visiting it again adds nothing,
            // and on a diamond of EXTENDS would take exponentially many visits
            if placed[unit] {
                return;
            }
            let unit_ref = &spec.units[unit];
            for &next in unit_ref.extendees.iter().chain(&unit_ref.instancees) {
                visit(spec, next, placed, order);
            }
            placed[unit] = true;
            order.push(unit);
        }
        let mut placed = vec![false; self.units.len()];
        let mut order = Vec::new();
        visit(self, root, &mut placed, &mut order);
        order
    }
}
