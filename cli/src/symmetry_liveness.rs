//! Temporal PROPERTIES under a SYMMETRY. A cycle through the symmetry-reduced graph need not be
//! a cycle of any behavior, and fairness can hold on one that no behavior meets, so TLC's check
//! over that graph can miss a violation or report one no behavior has. `warpspec check` checks
//! them over every state by default, which is sound and can take up to N! times the states;
//! `--unsafe-symmetry-liveness` checks them over the orbits as TLC does, which is what `warpspec
//! tlc` does by default, with `--sound-symmetry-liveness` to check them over every state
//!
//! The generator says whether a model has such checks and which need a tableau
//! ([`UnderSymmetry`]); TLC checks those over the concrete states of each orbit in its own
//! search order, which a check over the orbits does not reproduce, so such a model is checked
//! over every state whatever was asked. [`SymmetryRun`] is what a check settles on

use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

/// How the liveness pass decides temporal PROPERTIES under a SYMMETRY
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SymmetryLiveness {
    /// Over every state, after a search by orbits that gives the counts and the safety
    /// verdicts: the verdict and counterexample of the spec without SYMMETRY
    #[default]
    Unreduced,
    /// Over the symmetry-reduced graph with TLC's edges between orbits, as TLC checks them:
    /// faster, and unsound
    Orbits,
}

impl SymmetryLiveness {
    /// The name the runner's `--symmetry-liveness` and the JSON report use
    pub fn name(self) -> &'static str {
        match self {
            SymmetryLiveness::Unreduced => "unreduced",
            SymmetryLiveness::Orbits => "orbits",
        }
    }
}

/// The command line a check came from, which names the flags its notes point to
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Surface {
    /// `warpspec check`
    #[default]
    Check,
    /// `warpspec tlc` and `warpspec java tlc2.TLC`, `-nowarning` silencing the note as it does
    /// TLC's warning
    Tlc { no_warning: bool },
}

/// The mode a check asks for, from the command line it came from
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SymmetryRequest {
    pub mode: SymmetryLiveness,
    pub surface: Surface,
}

impl SymmetryRequest {
    /// `warpspec check`'s: over every state unless `--unsafe-symmetry-liveness`
    pub fn check(unsafe_orbits: bool) -> Self {
        let mode = match unsafe_orbits {
            true => SymmetryLiveness::Orbits,
            false => SymmetryLiveness::Unreduced,
        };
        Self {
            mode,
            surface: Surface::Check,
        }
    }

    /// `warpspec tlc`'s: over the orbits, as TLC checks them, unless
    /// `--sound-symmetry-liveness`
    pub fn tlc(sound: bool, no_warning: bool) -> Self {
        let mode = match sound {
            true => SymmetryLiveness::Unreduced,
            false => SymmetryLiveness::Orbits,
        };
        Self {
            mode,
            surface: Surface::Tlc { no_warning },
        }
    }
}

/// The temporal checks of a model whose cfg has a SYMMETRY, as the generator reports them on
/// its `symmetry-liveness:` line
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnderSymmetry {
    /// The PROPERTIES with a check that needs a tableau, in the cfg's order
    pub tableau: Vec<String>,
}

impl UnderSymmetry {
    /// The generator's `symmetry-liveness: tableau-free` or `symmetry-liveness: tableau P Q`,
    /// or None for any other line
    pub fn parse(line: &str) -> Option<Self> {
        let rest = line.strip_prefix("symmetry-liveness: ")?.trim();
        if rest == "tableau-free" {
            return Some(Self {
                tableau: Vec::new(),
            });
        }
        let names = rest.strip_prefix("tableau ")?;
        let tableau: Vec<String> = names.split_whitespace().map(str::to_string).collect();
        (!tableau.is_empty()).then_some(Self { tableau })
    }
}

/// How a check whose liveness pass meets temporal PROPERTIES under a SYMMETRY decides them
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymmetryRun {
    pub requested: SymmetryRequest,
    /// The mode the pass runs in
    pub mode: SymmetryLiveness,
    /// The PROPERTIES that need a tableau, which keep a request for the orbits over every state
    pub tableau: Vec<String>,
}

impl SymmetryRun {
    /// What a check asking for `requested` runs for a model the generator reported `under`,
    /// None when the model has no temporal check under a SYMMETRY
    pub fn resolve(requested: SymmetryRequest, under: Option<&UnderSymmetry>) -> Option<Self> {
        let under = under?;
        let mode = match requested.mode {
            SymmetryLiveness::Orbits if under.tableau.is_empty() => SymmetryLiveness::Orbits,
            _ => SymmetryLiveness::Unreduced,
        };
        Some(Self {
            requested,
            mode,
            tableau: under.tableau.clone(),
        })
    }

    /// Whether the verdict is the spec's without SYMMETRY
    pub fn sound(&self) -> bool {
        self.mode == SymmetryLiveness::Unreduced
    }

    /// Whether `warpspec tlc` prints TLC's warning that symmetry during liveness checking may
    /// miss violations: only when the pass runs over the orbits, as a tableau that keeps the
    /// check over every state leaves nothing for the warning to be true of
    pub fn tlc_warns(&self) -> bool {
        self.mode == SymmetryLiveness::Orbits
    }

    /// Whether the note goes to stderr: `warpspec tlc` leaves it out under `-nowarning`, as it
    /// does TLC's warning
    pub fn announced(&self) -> bool {
        match self.requested.surface {
            Surface::Check => true,
            Surface::Tlc { no_warning } => !no_warning,
        }
    }

    /// Why the pass runs as it does, and the flags that change it, for stderr and the report
    pub fn note(&self) -> String {
        let props = |names: &[String]| {
            let s = if names.len() == 1 { "Y" } else { "IES" };
            format!("PROPERT{s} {}", names.join(", "))
        };
        match (self.mode, self.requested.mode, self.requested.surface) {
            (SymmetryLiveness::Orbits, _, Surface::Check) => {
                "--unsafe-symmetry-liveness: the temporal PROPERTIES are checked over the \
                 symmetry-reduced graph, as TLC checks them, which is unsound: it can miss a \
                 violation or report a behavior the spec does not have. Drop the flag to check \
                 them over every state"
                    .to_string()
            }
            (SymmetryLiveness::Orbits, _, Surface::Tlc { .. }) => {
                "SYMMETRY with temporal PROPERTIES: they are checked over the symmetry-reduced \
                 graph, as TLC checks them, which can miss a violation or report a behavior the \
                 spec does not have; --sound-symmetry-liveness checks them over every state"
                    .to_string()
            }
            (SymmetryLiveness::Unreduced, SymmetryLiveness::Orbits, surface) => {
                let skip = match surface {
                    Surface::Check => "; --skip-liveness checks safety only",
                    Surface::Tlc { .. } => "",
                };
                format!(
                    "SYMMETRY with temporal PROPERTIES: {} need{} a tableau, which TLC checks over \
                     the concrete states of each orbit in its own search order, so the liveness \
                     check searches every state instead, and its verdict and counterexample are \
                     those of the spec without SYMMETRY{skip}",
                    props(&self.tableau),
                    if self.tableau.len() == 1 { "s" } else { "" },
                )
            }
            (SymmetryLiveness::Unreduced, SymmetryLiveness::Unreduced, Surface::Check)
                if !self.tableau.is_empty() =>
            {
                format!(
                    "SYMMETRY with temporal PROPERTIES: the liveness check searches every state, \
                     not one per symmetry class, so its verdict and counterexample are those of \
                     the spec without SYMMETRY (the state counts are the reduced search's, as \
                     TLC's are). {} need{} a tableau, which TLC checks over the concrete states of \
                     each orbit in its own search order, so they are checked over every state \
                     whatever is asked; --skip-liveness checks safety only",
                    props(&self.tableau),
                    if self.tableau.len() == 1 { "s" } else { "" },
                )
            }
            (SymmetryLiveness::Unreduced, SymmetryLiveness::Unreduced, Surface::Check) => {
                "SYMMETRY with temporal PROPERTIES: the liveness check searches every state, not \
                 one per symmetry class, so its verdict and counterexample are those of the spec \
                 without SYMMETRY (the state counts are the reduced search's, as TLC's are). This \
                 is sound and can take up to N! times the states: --unsafe-symmetry-liveness \
                 checks the symmetry-reduced graph as TLC does, faster but able to miss a \
                 violation, and --skip-liveness checks safety only"
                    .to_string()
            }
            (SymmetryLiveness::Unreduced, SymmetryLiveness::Unreduced, Surface::Tlc { .. }) => {
                "--sound-symmetry-liveness: the temporal PROPERTIES are checked over every state, \
                 so the verdict and counterexample are those of the spec without SYMMETRY, which \
                 can differ from TLC's"
                    .to_string()
            }
        }
    }

    /// The report's `symmetry_liveness` object
    pub fn to_json(&self) -> Value {
        let skip = json!({
            "flag": "--skip-liveness",
            "effect": "check safety only, leaving the liveness PROPERTIES unchecked",
        });
        let alternatives = match (self.requested.surface, self.mode) {
            // the PROPERTIES that need a tableau keep the orbits' flag from changing anything
            (Surface::Check, SymmetryLiveness::Unreduced) if !self.tableau.is_empty() => {
                json!([skip])
            }
            (Surface::Check, SymmetryLiveness::Unreduced) => json!([
                {
                    "flag": "--unsafe-symmetry-liveness",
                    "effect": "check the temporal PROPERTIES over the symmetry-reduced graph, as TLC does: faster, but it can miss a violation or report a behavior the spec does not have",
                },
                skip,
            ]),
            (Surface::Check, SymmetryLiveness::Orbits) => json!([skip]),
            (Surface::Tlc { .. }, SymmetryLiveness::Orbits) => json!([
                {
                    "flag": "--sound-symmetry-liveness",
                    "effect": "check the temporal PROPERTIES over every state, as warpspec check does",
                },
            ]),
            (Surface::Tlc { .. }, SymmetryLiveness::Unreduced) => json!([]),
        };
        json!({
            "mode": self.mode.name(),
            "requested": self.requested.mode.name(),
            "sound": self.sound(),
            "tableau_properties": self.tableau,
            "reason": self.note(),
            "alternatives": alternatives,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn generator_lines_parse_and_settle_the_mode() {
        assert_eq!(
            UnderSymmetry::parse("symmetry-liveness: tableau-free"),
            Some(UnderSymmetry {
                tableau: Vec::new()
            })
        );
        let tableau = UnderSymmetry::parse("symmetry-liveness: tableau Live Done").unwrap();
        assert_eq!(tableau.tableau, ["Live", "Done"]);
        assert_eq!(UnderSymmetry::parse("symmetry-liveness: tableau"), None);
        assert_eq!(UnderSymmetry::parse("note: symmetry-liveness: x"), None);

        let free = UnderSymmetry {
            tableau: Vec::new(),
        };
        let run = |r, u| SymmetryRun::resolve(r, Some(u)).unwrap();
        assert_eq!(
            SymmetryRun::resolve(SymmetryRequest::tlc(false, false), None),
            None
        );
        // check's default stays sound, its flag goes to the orbits, and a tableau keeps it sound
        let sound = run(SymmetryRequest::check(false), &free);
        assert_eq!(
            (sound.mode, sound.sound()),
            (SymmetryLiveness::Unreduced, true)
        );
        assert!(sound.note().contains("--unsafe-symmetry-liveness"));
        assert!(sound.note().contains("--skip-liveness"));
        let orbits = run(SymmetryRequest::check(true), &free);
        assert_eq!(
            (orbits.mode, orbits.sound()),
            (SymmetryLiveness::Orbits, false)
        );
        assert_eq!(orbits.to_json()["mode"], "orbits");
        let kept = run(SymmetryRequest::check(true), &tableau);
        assert_eq!(kept.mode, SymmetryLiveness::Unreduced);
        assert!(
            kept.note().contains("PROPERTIES Live, Done need a tableau"),
            "{}",
            kept.note()
        );
        // a tableau model's default names only the flag that changes something
        let tableau_default = run(SymmetryRequest::check(false), &tableau);
        assert!(
            !tableau_default
                .note()
                .contains("--unsafe-symmetry-liveness")
        );
        assert!(
            tableau_default
                .note()
                .contains("PROPERTIES Live, Done need a tableau")
        );
        assert_eq!(
            tableau_default.to_json()["alternatives"],
            json!([{
                "flag": "--skip-liveness",
                "effect": "check safety only, leaving the liveness PROPERTIES unchecked",
            }])
        );
        // tlc's default is TLC's and warns as TLC does, but not when a tableau keeps it sound
        let tlc = run(SymmetryRequest::tlc(false, false), &free);
        assert_eq!(tlc.mode, SymmetryLiveness::Orbits);
        assert!(tlc.tlc_warns());
        let tlc_tableau = run(SymmetryRequest::tlc(false, false), &tableau);
        assert_eq!(tlc_tableau.mode, SymmetryLiveness::Unreduced);
        assert!(!tlc_tableau.tlc_warns());
        let tlc_sound = run(SymmetryRequest::tlc(true, false), &free);
        assert!(!tlc_sound.tlc_warns() && tlc_sound.sound());
        // -nowarning silences the note as it does TLC's warning
        assert!(tlc.announced() && tlc_sound.announced() && sound.announced());
        assert!(!run(SymmetryRequest::tlc(false, true), &free).announced());
        assert!(!run(SymmetryRequest::tlc(true, true), &free).announced());
        assert!(run(SymmetryRequest::tlc(false, false), &tableau).announced());
    }
}
