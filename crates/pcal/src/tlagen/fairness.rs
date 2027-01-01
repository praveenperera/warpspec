//! The `Spec` formula and the fairness conjuncts of each process

use super::Gen;
use super::text::{java_split_lines, nspaces};
use crate::ast::ProcFairness;
use crate::error::{PcalError, PcalResult};
use crate::params::FairnessOption;
use crate::symtab::SymType;
use crate::token::jlen;

/// `WF_vars(...)` or `SF_vars(...)` of a process or procedure, excluding its `-` labels
fn fairness_formula(xf: &str, q_self: &str, minus_labels: &[String], name: &str) -> String {
    let mut sb = format!("{xf}_vars(");
    if !minus_labels.is_empty() {
        sb.push_str("(pc[");
        sb.push_str(q_self);
        if minus_labels.len() == 1 {
            sb.push_str(&format!("] # \"{}\"", minus_labels[0]));
        } else {
            sb.push_str("] \\notin {\"");
            sb.push_str(&minus_labels.join("\", \""));
            sb.push_str("\"}");
        }
        sb.push_str(") /\\ ");
    }
    sb.push_str(name);
    sb.push(')');
    sb
}

/// The `SF_vars(...)` conjuncts of a weakly fair process's or procedure's `+` labels
fn strong_fairness_conjuncts(plus_labels: &[String], arg: &str) -> String {
    plus_labels
        .iter()
        .map(|l| format!("SF_vars({l}{arg})"))
        .collect::<Vec<_>>()
        .join(" /\\ ")
}

/// `PcalTLAGen.FormulaPair`: a weak fairness formula and the strong fairness conjuncts that
/// go with it
pub(super) struct FormulaPair {
    wf: String,
    sf: Option<String>,
}

impl FormulaPair {
    /// `singleLine`
    fn single_line(&self) -> String {
        match &self.sf {
            None => self.wf.clone(),
            Some(sf) => format!("{} /\\ {sf}", self.wf),
        }
    }

    /// `singleLineWidth`
    fn single_line_width(&self) -> i32 {
        match &self.sf {
            None => jlen(&self.wf),
            Some(sf) => jlen(&self.wf) + jlen(" /\\ ") + jlen(sf),
        }
    }

    /// `multiLine`
    fn multi_line(&self, col: i32) -> String {
        let val = format!("/\\ {}", self.wf);
        match &self.sf {
            None => val,
            Some(sf) => format!("{val}\n{}/\\ {sf}", nspaces(col)),
        }
    }
}

/// `PcalTLAGen.ProcessFairness`: one process's fairness conjunct
pub(super) struct ProcessFairness {
    /// The lines of the `\A self \in S :` or `LET self == e IN` that bind `self`
    prefix: Vec<String>,
    /// The fairness of the process's own steps
    body_formulas: FormulaPair,
    /// The fairness of the procedures it calls
    prcd_formulas: Vec<FormulaPair>,
}

impl ProcessFairness {
    /// `singleLineWidth`. Like pcal.trans, a one-line prefix counts for nothing and the
    /// conjunctions' ` /\ ` separators are not counted
    fn single_line_width(&self) -> i32 {
        let mut max_prefix_width = 0;
        let mut width = 0;
        if !self.prefix.is_empty() {
            for line in &self.prefix[..self.prefix.len() - 1] {
                max_prefix_width = max_prefix_width.max(jlen(line));
                width = jlen(&self.prefix[self.prefix.len() - 1]);
            }
        }
        width += jlen(&self.body_formulas.wf);
        if let Some(sf) = &self.body_formulas.sf {
            width += jlen(sf);
        }
        for f in &self.prcd_formulas {
            width += f.single_line_width();
        }
        max_prefix_width.max(width)
    }

    /// `prefixAsStringBuffer`
    fn prefix_as_string(&self, col: i32) -> String {
        let mut val = String::new();
        for (i, line) in self.prefix.iter().enumerate() {
            if i != 0 {
                val.push_str(&nspaces(col));
            }
            val.push_str(line);
            if i + 1 != self.prefix.len() {
                val.push('\n');
            }
        }
        val
    }

    /// `singleLine`
    fn single_line(&self, col: i32) -> String {
        let mut val = self.prefix_as_string(col);
        val.push_str(&self.body_formulas.wf);
        if let Some(sf) = &self.body_formulas.sf {
            val.push_str(" /\\ ");
            val.push_str(sf);
        }
        for f in &self.prcd_formulas {
            val.push_str(" /\\ ");
            val.push_str(&f.single_line());
        }
        val
    }

    /// `fitsAsSingleLine`
    fn fits_as_single_line(&self, col: i32, wrap_column: i32) -> bool {
        col + self.single_line_width() <= wrap_column
            || (self.body_formulas.sf.is_none() && self.prcd_formulas.is_empty())
    }

    /// `format`: the conjunct, on one line if it fits, its lines separated by `\n`
    fn format(&self, col: i32, wrap_column: i32) -> String {
        if self.fits_as_single_line(col, wrap_column) {
            return self.single_line(col);
        }
        let mut val = self.prefix_as_string(col);
        let prefix_width = self.prefix.last().map_or(0, |l| jlen(l));
        let cur_col = col + prefix_width;
        let line = self.body_formulas.single_line();
        if cur_col + jlen(&line) + 3 <= wrap_column {
            val.push_str(&format!("/\\ {line}"));
        } else {
            val.push_str(&self.body_formulas.multi_line(cur_col));
        }
        for (i, form) in self.prcd_formulas.iter().enumerate() {
            let line = form.single_line();
            if i == 0 {
                val.push('\n');
            }
            val.push_str(&nspaces(cur_col));
            if cur_col + jlen(&line) + 3 <= wrap_column {
                val.push_str(&format!("/\\ {line}\n"));
            } else {
                val.push_str(&form.multi_line(cur_col));
            }
        }
        val
    }
}

impl<'a> Gen<'a> {
    /// `GenSpec`: `Spec` with its fairness conjuncts
    pub(super) fn gen_spec(&mut self) -> PcalResult<()> {
        let safety_formula = "Init /\\ [][Next]_vars";
        let fairness = self.params.fairness_option;
        if fairness == FairnessOption::Nof || (!self.mp && fairness == FairnessOption::None) {
            self.add_one_line(&format!("Spec == {safety_formula}"));
            self.add_one_line("");
            return Ok(());
        }
        let wf_next = fairness == FairnessOption::WfNext
            || self.params.fair_algorithm
            || (!self.mp && (fairness == FairnessOption::Wf || fairness == FairnessOption::Sf));
        let mut proc_fairness_formulas: Vec<ProcessFairness> = Vec::new();
        if self.mp {
            for p in &self.st.processes {
                if let Some(pf) = self.process_fairness(p)? {
                    proc_fairness_formulas.push(pf);
                }
            }
        }
        if !wf_next && proc_fairness_formulas.is_empty() {
            self.add_one_line(&format!("Spec == {safety_formula}"));
            self.add_one_line("");
            return Ok(());
        }
        self.add_one_line(&format!("Spec == /\\ {safety_formula}"));
        let indent = jlen("Spec == /\\ ");
        if wf_next {
            self.add_one_line("        /\\ WF_vars(Next)");
        }
        for pf in &proc_fairness_formulas {
            let s = format!("        /\\ {}", pf.format(indent, self.wrap_column));
            for line in java_split_lines(&s) {
                self.add_one_line(line);
            }
        }
        self.add_one_line("");
        Ok(())
    }

    /// The fairness conjunct `GenSpec` builds for one process, if it is fair
    fn process_fairness(
        &self,
        p: &crate::symtab::ProcessEntry,
    ) -> PcalResult<Option<ProcessFairness>> {
        let p_ast = &p.ast;
        let xf = match p_ast.fairness {
            ProcFairness::Unfair => return Ok(None),
            ProcFairness::Wf => "WF",
            ProcFairness::Sf => "SF",
        };
        let p_self = p.id.to_string_vector();
        let mut make_let_in = false;
        let mut q_self = "self".to_string();
        if p.is_eq {
            if p_self.len() > 1 {
                make_let_in = true;
            } else {
                q_self = p_self.first().cloned().ok_or_else(|| {
                    PcalError::bug("ArrayIndexOutOfBoundsException: empty process id in GenSpec")
                })?;
            }
        }
        let mut prefix: Vec<String> = Vec::new();
        if make_let_in || !p.is_eq {
            let (prefix_begin, prefix_end) = if p.is_eq {
                ("LET self == ", "")
            } else {
                ("\\A self \\in ", " : ")
            };
            let padding = nspaces(jlen(prefix_begin));
            let n = p_self.len();
            for (j, line) in p_self.iter().enumerate() {
                let mut line = if j == 0 {
                    format!("{prefix_begin}{line}")
                } else {
                    format!("{padding}{line}")
                };
                if j + 1 == n {
                    line.push_str(prefix_end);
                }
                prefix.push(line);
            }
            if make_let_in {
                prefix.push("IN ".to_string());
            }
        }
        let p_name = if p.is_eq {
            p.name.clone()
        } else {
            format!("{}(self)", p.name)
        };
        let wf = fairness_formula(xf, &q_self, &p_ast.minus_labels, &p_name);
        let sf = (xf == "WF" && !p_ast.plus_labels.is_empty()).then(|| {
            let arg = if p.is_eq { "" } else { "(self)" };
            strong_fairness_conjuncts(&p_ast.plus_labels, arg)
        });
        let mut prcd_formulas = Vec::new();
        for original_name in &p_ast.procedures_called {
            let name = self.st.use_this(SymType::Procedure, original_name, "");
            let procedure_index = self.st.find_proc(&name);
            let pe = self.st.procs.get(procedure_index).ok_or_else(|| {
                PcalError::bug(format!(
                    "ArrayIndexOutOfBoundsException: no procedure {name} in GenSpec"
                ))
            })?;
            let prc_ast = &pe.ast;
            let prc_name = format!("{}({q_self})", pe.name);
            let wf = fairness_formula(xf, &q_self, &prc_ast.minus_labels, &prc_name);
            let sf = (xf == "WF" && !prc_ast.plus_labels.is_empty())
                .then(|| strong_fairness_conjuncts(&prc_ast.plus_labels, &format!("({q_self})")));
            prcd_formulas.push(FormulaPair { wf, sf });
        }
        Ok(Some(ProcessFairness {
            prefix,
            body_formulas: FormulaPair { wf, sf },
            prcd_formulas,
        }))
    }

    /// `GenTermination`
    pub(super) fn gen_termination(&mut self) {
        if self.flags.omit_pc || self.flags.omit_stuttering_when_done {
            return;
        }
        let pc = if self.mp {
            "\\A self \\in ProcSet: pc[self]"
        } else {
            "pc"
        };
        self.add_one_line(&format!("Termination == <>({pc} = \"Done\")"));
        self.add_one_line("");
    }
}
