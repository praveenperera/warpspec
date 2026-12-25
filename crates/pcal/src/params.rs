//! The translator's options (pcal.trans's `PcalParams`), set from the command line and from a
//! `PlusCal options (...)` statement in the module

use crate::error::{ErrorKind, PcalError, PcalResult};

/// pcal.trans's version, which the port matches
pub const VERSION: &str = "1.12";
/// `PcalParams.versionWeight`: `VERSION` as `version_to_number` encodes it
pub const VERSION_WEIGHT: i32 = 1903;

/// The fairness every process gets unless it says otherwise (`PcalParams.FairnessOption`)
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum FairnessOption {
    /// No option given
    #[default]
    None,
    Wf,
    Sf,
    WfNext,
    /// `-nof`: explicitly no fairness
    Nof,
}

/// Every option that changes a translation
#[derive(Clone, Debug)]
pub struct Params {
    /// `-debug`: print positions in the AST
    pub debug: bool,
    /// `-label`: add missing labels instead of reporting them
    pub label_flag: bool,
    /// `-reportLabels`: add missing labels and list them
    pub report_labels_flag: bool,
    /// The prefix of added labels (`-labelRoot`)
    pub label_root: String,
    pub fairness_option: FairnessOption,
    /// The algorithm began with `--fair algorithm`
    pub fair_algorithm: bool,
    /// `-termination`: add the `Termination` property
    pub check_termination: bool,
    /// `-noold`: do not keep the input as `.old`
    pub no_old: bool,
    /// `-nocfg`: do not write the `.cfg`
    pub nocfg: bool,
    /// `-noDoneDisjunct`: no stuttering step once every process is done
    pub no_done_disjunct: bool,
    /// The options being applied come from the module's `PlusCal options` statement
    pub options_in_file: bool,
    /// The PlusCal version the algorithm is written for (`-version`)
    pub input_version_number: i32,
    /// The column translated lines wrap at (`-lineWidth`)
    pub wrap_column: i32,
    /// The column a single statement's translation wraps at
    pub ss_wrap_column: i32,
}

impl Default for Params {
    /// pcal.trans's `PcalParams.resetParams()`
    fn default() -> Self {
        Self {
            debug: false,
            label_flag: false,
            report_labels_flag: false,
            label_root: "Lbl_".to_string(),
            fairness_option: FairnessOption::None,
            fair_algorithm: false,
            check_termination: false,
            no_old: false,
            nocfg: false,
            no_done_disjunct: false,
            options_in_file: false,
            input_version_number: VERSION_WEIGHT,
            wrap_column: 78,
            ss_wrap_column: 45,
        }
    }
}

impl Params {
    /// `PcalParams.VersionToNumber`: "1.5" is 1500, "1.12" is 1012... read as digits with at
    /// most three after the point, padded to three; -1 if malformed
    pub fn version_to_number(s: &str) -> i32 {
        let mut result: i32 = 0;
        let mut digits_after = 0;
        let mut after_decimal = false;
        for c in s.chars() {
            if c.is_ascii_digit() {
                result = result.wrapping_mul(10).wrapping_add(c as i32 - '0' as i32);
                if after_decimal {
                    digits_after += 1;
                    if digits_after > 3 {
                        return -1;
                    }
                }
            } else if c == '.' {
                after_decimal = true;
            } else {
                return -1;
            }
        }
        for _ in 0..(3 - digits_after) {
            result = result.wrapping_mul(10);
        }
        result
    }

    /// `PcalParams.ProcessVersion`
    pub fn process_version(&mut self, ver: &str) -> PcalResult<()> {
        let vnum = Self::version_to_number(ver);
        if vnum < 0 {
            return Err(options_error(format!("Illegal version {ver} specified.")));
        }
        if vnum > VERSION_WEIGHT {
            return Err(options_error(format!(
                "Specified version {ver} later than current version {VERSION}"
            )));
        }
        self.input_version_number = vnum;
        Ok(())
    }

    /// Applies the options of a `PlusCal options (...)` statement, as pcal.trans's
    /// `parseAndProcessArguments` does with `optionsInFile` set: in-file names drop their dash,
    /// and the first fairness option replaces the command line's
    pub fn apply_file_options(&mut self, options: &[String]) -> PcalResult<()> {
        self.options_in_file = true;
        let mut first_fairness = true;
        let mut i = 0;
        while i < options.len() {
            let option = options[i].as_str();
            // a file may name these with or without the dash
            let dashless = option.strip_prefix('-').unwrap_or(option);
            match (option, dashless) {
                (_, "termination") => self.check_termination = true,
                ("-noold", _) => self.no_old = true,
                ("-nocfg", _) => self.nocfg = true,
                (_, "noDoneDisjunct") => self.no_done_disjunct = true,
                (_, "wf" | "sf" | "wfNext" | "nof") => {
                    if first_fairness {
                        self.fairness_option = FairnessOption::None;
                        first_fairness = false;
                    }
                    self.set_fairness(dashless)?;
                }
                (_, "label") => self.label_flag = true,
                (_, "labelRoot") => {
                    i += 1;
                    let Some(root) = options.get(i) else {
                        return Err(command_line_error(
                            "Label root must follow `-labelRoot' option",
                        ));
                    };
                    self.set_label_root(root)?;
                }
                (_, "version") => {
                    i += 1;
                    let Some(ver) = options.get(i) else {
                        return Err(command_line_error(
                            "Version number must follow `-version' option",
                        ));
                    };
                    self.process_version(ver)
                        .map_err(|_| command_line_error("Bad version number"))?;
                }
                ("-lineWidth", _) => {
                    i += 1;
                    let width = options
                        .get(i)
                        .and_then(|w| w.parse::<i32>().ok())
                        .unwrap_or(0);
                    self.set_line_width(width)?;
                }
                // `spec` and `myspec` ask pcal.trans to translate by running TLC, which the
                // port does not do
                (_, "spec" | "myspec") => {
                    return Err(PcalError::new(
                        ErrorKind::Unsupported,
                        format!(
                            "The `{dashless}' option, which translates by running TLC, is not supported"
                        ),
                    ));
                }
                _ => {
                    return Err(command_line_error(&format!(
                        "Unknown or illegal option in options statement: {option}"
                    )));
                }
            }
            i += 1;
        }
        self.finish_fairness();
        Ok(())
    }

    /// Sets the fairness option, which may be given only once (`-wf`, `-sf`, `-wfNext`, `-nof`)
    pub fn set_fairness(&mut self, name: &str) -> PcalResult<()> {
        if self.fairness_option != FairnessOption::None {
            return Err(command_line_error(
                "Can only have one of -wf, -sf, -wfNext, and -nof options",
            ));
        }
        self.fairness_option = match name {
            "wf" => FairnessOption::Wf,
            "sf" => FairnessOption::Sf,
            "wfNext" => FairnessOption::WfNext,
            "nof" => FairnessOption::Nof,
            other => {
                return Err(command_line_error(&format!(
                    "Unknown fairness option {other}"
                )));
            }
        };
        Ok(())
    }

    /// Sets the prefix of added labels, which must be a PlusCal identifier
    pub fn set_label_root(&mut self, root: &str) -> PcalResult<()> {
        let mut chars = root.chars();
        let valid = chars.next().is_some_and(|c| c.is_ascii_alphabetic())
            && chars.all(|c| c.is_ascii_alphanumeric() || c == '_');
        if !valid {
            return Err(command_line_error(
                "Label root must be a valid PlusCal identifier (must start with a letter and contain only letters, numbers, and underscores)",
            ));
        }
        self.label_root = root.to_string();
        Ok(())
    }

    /// Sets the line width, at least 60 (`-lineWidth`)
    pub fn set_line_width(&mut self, width: i32) -> PcalResult<()> {
        if width < 60 {
            return Err(command_line_error(
                "Integer value at least 60 must follow `-lineWidth' option",
            ));
        }
        self.wrap_column = width;
        self.ss_wrap_column = width - 33;
        Ok(())
    }

    /// What pcal.trans does after reading a set of options: `-termination` with no fairness
    /// option means weak fairness
    pub fn finish_fairness(&mut self) {
        if self.check_termination && self.fairness_option == FairnessOption::None {
            self.fairness_option = FairnessOption::Wf;
        }
    }
}

fn options_error(message: String) -> PcalError {
    PcalError::new(ErrorKind::Options, message)
}

fn command_line_error(msg: &str) -> PcalError {
    PcalError::new(ErrorKind::Options, format!("Command-line error: {msg}."))
}

/// Facts the parser finds that later stages read (pcal.trans keeps them in `ParseAlgorithm`'s
/// public statics)
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ParseFlags {
    /// The translation needs no `pc` variable (`ParseAlgorithm.omitPC`)
    pub omit_pc: bool,
    /// No stuttering disjunct once every process is done (`omitStutteringWhenDone`)
    pub omit_stuttering_when_done: bool,
    /// Some variable is declared without an initial value, so the translation uses the
    /// constant `defaultInitValue` (`hasDefaultInitialization`)
    pub has_default_initialization: bool,
}

#[cfg(test)]
mod tests {
    use super::*;

    fn opts(items: &[&str]) -> Vec<String> {
        items.iter().map(|s| (*s).to_string()).collect()
    }

    #[test]
    fn termination_and_fairness_combinations_match_pcal_trans() {
        // `-termination` alone defaults to weak fairness
        let mut p = Params::default();
        p.apply_file_options(&opts(&["termination"])).unwrap();
        assert_eq!(p.fairness_option, FairnessOption::Wf);

        // `-termination` with `-nof` keeps `FairnessOption::Nof` in either order
        for order in [&["termination", "nof"][..], &["-nof", "-termination"][..]] {
            let mut p = Params::default();
            p.apply_file_options(&opts(order)).unwrap();
            assert_eq!(p.fairness_option, FairnessOption::Nof);
        }

        // CLI `-nof` survives in-file `termination` when the file specifies no fairness option
        let mut p = Params {
            fairness_option: FairnessOption::Nof,
            ..Params::default()
        };
        p.apply_file_options(&opts(&["termination"])).unwrap();
        assert_eq!(p.fairness_option, FairnessOption::Nof);

        // in-file `nof` overrides CLI `-wf` even with `termination`
        let mut p = Params {
            fairness_option: FairnessOption::Wf,
            ..Params::default()
        };
        p.apply_file_options(&opts(&["termination", "nof"]))
            .unwrap();
        assert_eq!(p.fairness_option, FairnessOption::Nof);

        // combining `-nof` with `-wf` or `-sf` in the same option set is rejected
        for combo in [
            &["nof", "wf"][..],
            &["wf", "nof"][..],
            &["nof", "sf"][..],
            &["sf", "nof"][..],
            &["nof", "nof"][..],
        ] {
            let mut p = Params::default();
            let err = p.apply_file_options(&opts(combo)).unwrap_err();
            assert_eq!(err.kind, ErrorKind::Options);
            assert!(err.message.contains("Can only have one of"));
        }
    }
}
