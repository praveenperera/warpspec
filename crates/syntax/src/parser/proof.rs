//! Theorems, ASSUME/PROVE, and the hierarchical proof language, with SANY's proof-level
//! bookkeeping for step numbers

use std::rc::Rc;

use crate::ast::{
    AssumeProve, AssumeProveOrExpr, Assumption, Decl, DeclKind, Fact, Ident, NewKind, NewSymb,
    Proof, Step, StepBody, TakeOrPick, Theorem, UseKind, UseOrHide,
};
use crate::lexer::{Kw, StepKind, Tk, Token};

use super::{PResult, Parser, span};

impl<'a> Parser<'a> {
    /// `UseOrHideOrBy`
    pub(super) fn use_or_hide_or_by(&mut self) -> PResult<UseOrHide> {
        let start = self.peek();
        let mut only = false;
        let kind = match start.kind {
            Tk::Kw(Kw::Proof) | Tk::Kw(Kw::By) => {
                self.eat(Tk::Kw(Kw::Proof));
                self.expect(Tk::Kw(Kw::By), "BY")?;
                only = self.eat(Tk::Kw(Kw::Only)).is_some();
                UseKind::By
            }
            Tk::Kw(Kw::Use) => {
                self.bump();
                only = self.eat(Tk::Kw(Kw::Only)).is_some();
                UseKind::Use
            }
            Tk::Kw(Kw::Hide) => {
                self.bump();
                UseKind::Hide
            }
            _ => return self.unexpected("USE, HIDE or BY"),
        };
        let mut end = self.toks[self.pos - 1].range();
        let mut facts = Vec::new();
        if self.kind() != Tk::Kw(Kw::Df) && self.starts_fact() {
            facts = self.comma_list(Self::fact)?;
        }
        let mut defs = Vec::new();
        if self.eat(Tk::Kw(Kw::Df)).is_some() {
            defs = self.comma_list(Self::fact)?;
        }
        if self.pos > 0 {
            end = span(end, self.toks[self.pos - 1].range());
        }
        Ok(UseOrHide {
            kind,
            only,
            facts,
            defs,
            range: span(start.range(), end),
        })
    }

    /// Whether the next token can begin a fact: `MODULE` or an expression
    fn starts_fact(&self) -> bool {
        self.kind() == Tk::Kw(Kw::Module) || self.starts_expression()
    }

    pub(super) fn fact(&mut self) -> PResult<Fact> {
        if self.eat(Tk::Kw(Kw::Module)).is_some() {
            // unlike EXTENDS and INSTANCE, SANY takes a plain identifier here
            Ok(Fact::Module(self.identifier()?))
        } else {
            Ok(Fact::Expr(self.expression()?))
        }
    }

    pub(super) fn theorem(&mut self) -> PResult<Theorem> {
        let start = self.bump();
        let mut name = None;
        if self.kind() == Tk::Ident && self.kind_at(1) == Tk::Def {
            name = Some(self.identifier()?);
            self.bump();
        }
        self.belch_def();
        let body = if matches!(self.kind(), Tk::Kw(Kw::Assume | Kw::BoxAssume)) {
            AssumeProveOrExpr::AssumeProve(self.assume_prove()?)
        } else {
            AssumeProveOrExpr::Expr(self.expression()?)
        };
        let mut proof = None;
        if self.begins_proof(self.peek()) {
            proof = Some(self.proof()?);
        }
        let end = self.toks[self.pos - 1].range();
        Ok(Theorem {
            name,
            body,
            proof,
            range: span(start.range(), end),
        })
    }

    fn assume_prove(&mut self) -> PResult<AssumeProve> {
        let start = self.peek();
        let mut label = None;
        if self.kind() == Tk::Ident {
            label = Some(self.identifier()?);
            self.expect(Tk::ColonColon, "::")?;
            let mut inner = self.assume_prove()?;
            inner.label = label;
            inner.range = span(start.range(), inner.range);
            return Ok(inner);
        }
        let boxed = match self.kind() {
            Tk::Kw(Kw::Assume) => false,
            Tk::Kw(Kw::BoxAssume) => true,
            _ => return self.unexpected("ASSUME"),
        };
        self.bump();
        let assumes = self.comma_list(Self::assumption_item)?;
        let box_prove = match self.kind() {
            Tk::Kw(Kw::Prove) => false,
            Tk::Kw(Kw::BoxProve) => true,
            _ => return self.unexpected("PROVE"),
        };
        self.bump();
        let prove = self.expression()?;
        Ok(AssumeProve {
            label,
            boxed,
            box_prove,
            assumes,
            range: span(start.range(), prove.range),
            prove,
        })
    }

    fn assumption_item(&mut self) -> PResult<Assumption> {
        let nested = matches!(self.kind(), Tk::Kw(Kw::Assume | Kw::BoxAssume))
            || (self.kind_at(1) == Tk::ColonColon
                && matches!(self.kind_at(2), Tk::Kw(Kw::Assume | Kw::BoxAssume)));
        if nested {
            return Ok(Assumption::AssumeProve(self.assume_prove()?));
        }
        if matches!(
            self.kind(),
            Tk::Kw(Kw::New | Kw::Constant | Kw::Variable | Kw::State | Kw::Action | Kw::Temporal)
        ) {
            return Ok(Assumption::New(self.new_symb()?));
        }
        Ok(Assumption::Expr(self.expression()?))
    }

    fn new_symb(&mut self) -> PResult<NewSymb> {
        let start = self.peek();
        let new = self.eat(Tk::Kw(Kw::New)).is_some();
        let kind = match self.kind() {
            Tk::Kw(Kw::Constant) => {
                self.bump();
                NewKind::Constant
            }
            Tk::Kw(Kw::Variable) => {
                self.bump();
                NewKind::Variable
            }
            Tk::Kw(Kw::State) => {
                self.bump();
                NewKind::State
            }
            Tk::Kw(Kw::Action) => {
                self.bump();
                NewKind::Action
            }
            Tk::Kw(Kw::Temporal) => {
                self.bump();
                NewKind::Temporal
            }
            _ if new => NewKind::Constant,
            _ => return self.unexpected("NEW, CONSTANT, VARIABLE, STATE, ACTION or TEMPORAL"),
        };
        if kind == NewKind::Variable {
            let name = self.identifier()?;
            return Ok(NewSymb {
                kind,
                range: span(start.range(), name.range),
                decl: Decl {
                    range: name.range,
                    raw_name: name.name.clone(),
                    kind: DeclKind::Ident,
                    name,
                    arity: 0,
                },
                set: None,
            });
        }
        let decl = if self.kind() == Tk::Ident {
            self.ident_decl()?
        } else {
            self.some_fix_decl()?
        };
        let mut set = None;
        if kind == NewKind::Constant && self.kind().is_op("\\in") && decl.arity == 0 {
            self.in_token();
            set = Some(self.expression()?);
        } else if kind == NewKind::Constant && self.kind().is_op("\\in") {
            return self.error_at(self.peek(), "declared symbol with arguments before \\in");
        }
        let end = set.as_ref().map_or(decl.range, |set| set.range);
        Ok(NewSymb {
            kind,
            range: span(start.range(), end),
            decl,
            set,
        })
    }

    /// The level a step token names: -1 for `<*>`, -2 for `<+>`
    fn step_token_level(&self, tok: Token) -> i32 {
        let text = self.text(tok);
        match text.as_bytes().get(1) {
            Some(b'*') => -1,
            Some(b'+') => -2,
            _ => {
                let close = text.find('>').unwrap_or(text.len());
                text[1..close].parse().unwrap_or(0)
            }
        }
    }

    /// SANY's `correctedStepNum`: the canonical spelling of a step number, with `<*>` and
    /// `<+>` replaced by the current proof level and leading zeros dropped from the level
    pub(super) fn corrected_step_num(&self, tok: Token) -> Rc<str> {
        let text = self.text(tok);
        if !matches!(
            tok.kind,
            Tk::Step(StepKind::Numbered | StepKind::Implicit | StepKind::Dot)
        ) {
            return Rc::from(text);
        }
        if matches!(text.as_bytes().get(1), Some(b'*' | b'+')) {
            let mut level = if self.proof_depth < 0 {
                self.proof_depth
            } else {
                self.proof_levels[self.proof_depth as usize]
            };
            // a step number in a BY of a proof whose level is not yet known names a step of
            // the enclosing proof
            if level < 0 && self.proof_depth > 0 {
                level = self.proof_levels[self.proof_depth as usize - 1];
            }
            return Rc::from(format!("<{level}{}", &text[2..]));
        }
        let close = text.find('>').unwrap_or(text.len());
        Rc::from(format!("<{}{}", self.step_token_level(tok), &text[close..]))
    }

    /// The name a step defines: its corrected number, without the dots of `<1>2.` (SANY's
    /// Generator drops them)
    fn step_name(&self, tok: Token) -> Rc<str> {
        let name = self.corrected_step_num(tok);
        match (tok.kind, name.find('.')) {
            (Tk::Step(StepKind::Dot), Some(dot)) => Rc::from(&name[..dot]),
            _ => name,
        }
    }

    /// SANY's `beginsProof`
    fn begins_proof(&self, tok: Token) -> bool {
        match tok.kind {
            Tk::Step(kind) => {
                match self.text(tok).as_bytes().get(1) {
                    Some(b'*') => return self.proof_depth < 0,
                    Some(b'+') => return true,
                    _ => {}
                }
                if !matches!(
                    kind,
                    StepKind::Numbered | StepKind::Bare | StepKind::Unnumbered | StepKind::Dot
                ) {
                    return false;
                }
                if self.proof_depth < 0 {
                    return true;
                }
                let current = self.proof_levels[self.proof_depth as usize];
                current >= 0 && self.step_token_level(tok) > current
            }
            Tk::Kw(Kw::By | Kw::Proof | Kw::Obvious | Kw::Omitted) => true,
            _ => false,
        }
    }

    /// SANY's `correctLevel`: checks a step's level and fixes the current proof's level
    fn correct_level(&mut self, tok: Token) -> bool {
        let level = self.step_token_level(tok);
        let depth = self.proof_depth as usize;
        let last = if self.proof_depth > 0 {
            self.proof_levels[depth - 1]
        } else {
            -1
        };
        let current = &mut self.proof_levels[depth];
        match level {
            -1 => {
                if *current < 0 {
                    *current = last + 1;
                }
                true
            }
            -2 => {
                if *current < 0 {
                    *current = last + 1;
                    true
                } else {
                    false
                }
            }
            _ => {
                if *current < 0 {
                    *current = level;
                    level > last
                } else {
                    *current == level
                }
            }
        }
    }

    fn proof(&mut self) -> PResult<Proof> {
        self.proof_depth += 1;
        if self.proof_depth >= 100 {
            return self.error_at(self.peek(), "proofs nested more than 100 deep");
        }
        let depth = self.proof_depth as usize;
        self.proof_levels.truncate(depth);
        self.proof_levels.push(-1);
        let result = self.proof_inner();
        self.proof_depth -= 1;
        result
    }

    fn proof_inner(&mut self) -> PResult<Proof> {
        let start = self.peek();
        if self.kind() == Tk::Kw(Kw::By) || self.kind_at(1) == Tk::Kw(Kw::By) {
            return Ok(Proof::By(self.use_or_hide_or_by()?));
        }
        let terminal = match (self.kind(), self.kind_at(1)) {
            (Tk::Kw(Kw::Proof), Tk::Kw(kw @ (Kw::Obvious | Kw::Omitted))) => {
                self.bump();
                Some(kw)
            }
            (Tk::Kw(kw @ (Kw::Obvious | Kw::Omitted)), _) => Some(kw),
            _ => None,
        };
        if let Some(kw) = terminal {
            let tok = self.bump();
            let range = span(start.range(), tok.range());
            return Ok(if kw == Kw::Obvious {
                Proof::Obvious(range)
            } else {
                Proof::Omitted(range)
            });
        }
        if self.kind() == Tk::Kw(Kw::Proof) && matches!(self.kind_at(1), Tk::Step(_)) {
            self.bump();
        }
        let mut steps = Vec::new();
        while self.kind_at(1) != Tk::Kw(Kw::Qed) {
            steps.push(self.step(false)?);
        }
        steps.push(self.step(true)?);
        let end = self.toks[self.pos - 1].range();
        Ok(Proof::Steps {
            steps,
            range: span(start.range(), end),
        })
    }

    fn step(&mut self, qed: bool) -> PResult<Step> {
        let tok = self.peek();
        if !matches!(tok.kind, Tk::Step(_)) {
            return self.unexpected("a proof step");
        }
        self.bump();
        if !self.correct_level(tok) {
            return self.error_at(
                tok,
                if qed {
                    "QED step's number has bad level"
                } else {
                    "step's number has bad level"
                },
            );
        }
        let label = Ident {
            name: self.step_name(tok),
            range: tok.range(),
        };
        let written = Rc::from(self.text(tok));
        let mut may_have_proof = false;
        let body = if qed {
            self.expect(Tk::Kw(Kw::Qed), "QED")?;
            may_have_proof = true;
            StepBody::Qed
        } else {
            match self.kind() {
                Tk::Kw(Kw::Use | Kw::Hide) => StepBody::UseOrHide(self.use_or_hide_or_by()?),
                Tk::Kw(Kw::Instance) => StepBody::Instance(self.instantiation()?),
                Tk::DefBreak | Tk::Kw(Kw::Define) => {
                    self.eat(Tk::Kw(Kw::Define));
                    let mut defs = Vec::new();
                    loop {
                        let starts = self.kind() == Tk::DefBreak
                            || (self.kind() == Tk::Kw(Kw::Local)
                                && self.kind_at(1) == Tk::DefBreak);
                        if !starts {
                            break;
                        }
                        defs.push(self.definition()?);
                    }
                    if defs.is_empty() {
                        return self.unexpected("a definition");
                    }
                    StepBody::Define(defs)
                }
                Tk::Kw(Kw::Have) => {
                    self.bump();
                    StepBody::Have(self.expression()?)
                }
                Tk::Kw(Kw::Take) => {
                    self.bump();
                    StepBody::Take(self.take_or_pick(Tk::Kw(Kw::In))?)
                }
                Tk::Kw(Kw::Witness) => {
                    self.bump();
                    let exprs = self.comma_list(Self::expression)?;
                    StepBody::Witness(exprs)
                }
                Tk::Kw(Kw::Pick) => {
                    self.bump();
                    let bound = self.take_or_pick(Tk::Colon)?;
                    self.expect(Tk::Colon, ":")?;
                    may_have_proof = true;
                    StepBody::Pick(bound, self.expression()?)
                }
                Tk::Kw(Kw::Case) => {
                    self.bump();
                    may_have_proof = true;
                    StepBody::Case(self.expression()?)
                }
                _ => {
                    let suffices = self.eat(Tk::Kw(Kw::Suffices)).is_some();
                    may_have_proof = true;
                    let body = if matches!(self.kind(), Tk::Kw(Kw::Assume | Kw::BoxAssume)) {
                        AssumeProveOrExpr::AssumeProve(self.assume_prove()?)
                    } else {
                        AssumeProveOrExpr::Expr(self.expression()?)
                    };
                    StepBody::Assert { suffices, body }
                }
            }
        };
        let mut proof = None;
        if self.begins_proof(self.peek()) {
            if !may_have_proof {
                return self.error_at(self.peek(), "proof of step that does not take a proof");
            }
            proof = Some(self.proof()?);
        }
        let end = self.toks[self.pos - 1].range();
        Ok(Step {
            label,
            written,
            body,
            proof,
            range: span(tok.range(), end),
        })
    }

    /// The bound identifiers of TAKE (`follow` = `\in`) or PICK (`follow` = `:`): unbounded
    /// names when `id, ..., id` is followed by `follow` for PICK (or anything but `\in` for
    /// TAKE), otherwise quantifier bounds
    fn take_or_pick(&mut self, follow: Tk) -> PResult<TakeOrPick> {
        let mut k = 0;
        let ids_then = |this: &Self, k: &mut usize| loop {
            if this.kind_at(*k) != Tk::Ident {
                return None;
            }
            match this.kind_at(*k + 1) {
                Tk::Comma => *k += 2,
                other => return Some(other),
            }
        };
        let after = ids_then(self, &mut k);
        let bounded = if follow == Tk::Colon {
            after != Some(Tk::Colon)
        } else {
            self.kind() == Tk::Lab || after.is_some_and(|tk| tk.is_op("\\in"))
        };
        if bounded {
            Ok(TakeOrPick::Bounded(self.quant_bounds()?))
        } else {
            let names = self.comma_list(Self::identifier)?;
            Ok(TakeOrPick::Unbounded(names))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    #[test]
    fn begins_proof_ignores_non_step_tokens_with_star_or_plus() {
        let src = "---- MODULE M ----\n++ ** \"+\" \"*\" <*>1 <+>1 <1>a\n====";
        let lexed = crate::lexer::lex(src);
        assert!(lexed.error.is_none(), "{:?}", lexed.error);
        let parser = Parser {
            src,
            cut: false,
            reached_cut: Cell::new(false),
            deferred: None,
            instantiated: Vec::new(),
            toks: lexed.tokens,
            pos: 0,
            junctions: Vec::new(),
            indent_frames: Vec::new(),
            stack: crate::parser::OpStack::default(),
            last_op: None,
            proof_depth: -1,
            proof_levels: Vec::new(),
        };
        let results: Vec<(&str, bool)> = parser.toks[3..10]
            .iter()
            .map(|&t| (parser.text(t), parser.begins_proof(t)))
            .collect();
        assert_eq!(
            results,
            vec![
                ("++", false),
                ("**", false),
                ("\"+\"", false),
                ("\"*\"", false),
                ("<*>1", true),
                ("<+>1", true),
                ("<1>a", true),
            ]
        );
    }
}
