//! The TLC config, delegating parsing, tables, and normalized override entries to
//! [`warpspec_sema::cfg`], mapped into `warpspec-gen`'s `color_eyre` error types.

use std::path::Path;

use color_eyre::eyre::{Result, eyre};
use warpspec_syntax::lower::Module;

use crate::config_error;

pub use warpspec_sema::cfg::{
    Cfg, CfgBase as Base, ScopedValue, Table, Value, def_value_name, install_builtin_subst,
    is_def_value_name, table_name, value_name,
};

/// A cfg as TLC reads it before it parses the spec, its entries not yet checked against what
/// the generator evaluates.
pub struct Parsed(warpspec_sema::cfg::ParsedCfg);

/// Reads and parses the cfg in `path`. A cfg that does not parse, or gives a table entries of
/// different arities, is rejected as TLC rejects it; with `tlc_ints`, so is a number outside
/// TLC's 32-bit integers, as TLC's general error.
pub fn parse(path: &Path, tlc_ints: bool) -> Result<Parsed> {
    warpspec_sema::cfg::parse_file(path, tlc_ints)
        .map(Parsed)
        .map_err(|e| match e {
            warpspec_sema::cfg::CfgError::TooBig(numeral) => crate::Rejected::TooBig {
                numeral,
                in_cfg: true,
            }
            .into(),
            warpspec_sema::cfg::CfgError::Config(msg) => config_error(msg),
            warpspec_sema::cfg::CfgError::Unsupported(msg) => eyre!(msg),
        })
}

impl Parsed {
    /// The cfg, refusing the entries the generator does not evaluate, which a spec that fails
    /// to parse is reported before, as TLC would report it.
    pub fn lower(self) -> Result<Cfg> {
        self.0.lower().map_err(|e| match e {
            warpspec_sema::cfg::CfgError::Config(msg) => config_error(msg),
            warpspec_sema::cfg::CfgError::Unsupported(msg) => eyre!(msg),
            warpspec_sema::cfg::CfgError::TooBig(numeral) => crate::Rejected::TooBig {
                numeral,
                in_cfg: true,
            }
            .into(),
        })
    }
}

/// Defines `[cfg]F(p1, ..., pn) == [cfg]F[<<p1, ..., pn>>]` beside the declaration of the
/// operator constant `F`, and gives its name, which replaces `F`.
pub fn install_table(modules: &mut [Module], t: &Table) -> Result<String> {
    warpspec_sema::cfg::install_table(modules, t).map_err(|e| match e {
        warpspec_sema::cfg::CfgError::Config(msg) => config_error(msg),
        warpspec_sema::cfg::CfgError::Unsupported(msg) => eyre!(msg),
        warpspec_sema::cfg::CfgError::TooBig(numeral) => crate::Rejected::TooBig {
            numeral,
            in_cfg: true,
        }
        .into(),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use warpspec_syntax::cfg as syntax;

    fn read(src: &str) -> Result<Cfg, String> {
        warpspec_sema::cfg::from_config(syntax::parse("Main.cfg", src).map_err(|e| e.to_string())?)
            .map_err(|e| e.to_string())
    }

    #[test]
    fn scoped_values_are_kept_apart_in_order() {
        let c = read(
            "CONSTANTS\n  A = 1\n  B = [M]b\n  F <- G\n  C = [N]{1, 2}\n  D = {x}\nCONSTANT E = [M]2\n  T = {NEXT, INIT}\n  N = NEXT\n  V = [M]3\nINIT Init\nNEXT Next\n",
        )
        .unwrap();
        let plain: Vec<String> = c
            .base
            .constants
            .iter()
            .map(|(n, v)| format!("{n}={v:?}"))
            .collect();
        assert_eq!(
            plain,
            vec![
                "A=Int(1)".to_string(),
                "D=Set([Model(\"x\")])".to_string(),
                "T=Set([Model(\"NEXT\"), Model(\"INIT\")])".to_string(),
                "N=Model(\"NEXT\")".to_string(),
            ]
        );
        let scoped: Vec<String> = c
            .scoped_values
            .iter()
            .map(|s| format!("{}.{}={:?}", s.module, s.name, s.value))
            .collect();
        assert_eq!(
            scoped,
            vec![
                "M.B=Model(\"b\")".to_string(),
                "N.C=Set([Int(1), Int(2)])".to_string(),
                "M.E=Int(2)".to_string(),
                "M.V=Int(3)".to_string(),
            ]
        );
        assert_eq!(c.base.substitutions, vec![("F".into(), "G".into())]);
        assert_eq!(c.base.init.as_deref(), Some("Init"));
        let err = read("CONSTANT Val = [M]{1 2}\nINIT Init\n").err().unwrap();
        assert!(err.contains("Main.cfg"), "{err}");
    }

    #[test]
    fn point_values_make_tables() {
        let src = "CONSTANTS\n  F(1, a) = 2\n  G(<<1>>) = -1\n  F(2, b) = {}\nINIT Init\n";
        let parsed = warpspec_sema::cfg::tables(&syntax::parse("Main.cfg", src).unwrap()).unwrap();
        let shown: Vec<String> = parsed
            .iter()
            .map(|t| {
                let rows: Vec<String> = t
                    .rows
                    .iter()
                    .map(|(args, v)| {
                        let args: Vec<String> = args.iter().map(ToString::to_string).collect();
                        format!("({}) = {v}", args.join(", "))
                    })
                    .collect();
                format!("{}/{}: {}", t.name, t.arity, rows.join("; "))
            })
            .collect();
        assert_eq!(shown, ["F/2: (1, a) = 2; (2, b) = {}", "G/1: (<<1>>) = -1"]);
        let mixed = syntax::parse("Main.cfg", "CONSTANTS\n  F(1) = 2\n  F(1, 2) = 3\n").unwrap();
        let err = warpspec_sema::cfg::tables(&mixed).expect_err("two arities");
        assert_eq!(
            err.to_string(),
            "the cfg gives the operator F 1 and 2 arguments"
        );
        assert!(matches!(err, warpspec_sema::cfg::CfgError::Config(_)));
    }

    #[test]
    fn postconditions_are_kept_in_order() {
        let c = syntax::parse(
            "Main.cfg",
            "INIT Init\nNEXT Next\nPOSTCONDITION Done\nPOSTCONDITIONS Checked Again\n_RL_REWARD Reward\n",
        )
        .unwrap();
        let cfg =
            warpspec_sema::cfg::from_config(c).expect("POSTCONDITION and _RL_REWARD are read");
        assert_eq!(cfg.base.postconditions, ["Done", "Checked", "Again"]);
        assert_eq!(cfg.base.rl_reward.as_deref(), Some("Reward"));
    }

    #[test]
    fn unsupported_entries_are_refused() {
        let cases = [
            ("INIT Init\nNEXT Next\n_PERIODIC Tick\n", "_PERIODIC Tick"),
            ("CONSTANT F(1) = [M] 2\nINIT Init\n", "F(..) = [M] v"),
            ("CONSTANT I!D = 2\nINIT Init\n", "I!D"),
            ("CONSTANT I!D <- E\nINIT Init\n", "I!D"),
            ("CONSTANT ++ = 3\nINIT Init\n", "++"),
            ("CONSTANT N <- 3\nINIT Init\n", "replacement by 3"),
        ];
        for (src, want) in cases {
            let err = read(src)
                .err()
                .unwrap_or_else(|| panic!("{src} must be refused"));
            assert!(err.contains(want), "{src}: {err}");
        }
    }
}
