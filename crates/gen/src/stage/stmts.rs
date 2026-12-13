//! A context's staged statements, with the statement that defines each temp
//!
//! Staging asks what a guard or a check reads, through the statements that define its temps,
//! once per guard against every value staged past its encoding (`Cx::raise_cuts_read_by`). A
//! liveness step stages tens of thousands of statements, so the index that finds a temp's
//! statement lives beside the list, which only these methods change, rather than being built
//! again for each question

use super::Stmt;
use super::temp::Temp;
use crate::emit::Reads;
use std::cell::RefCell;
use std::collections::HashMap;
use std::ops::Deref;

/// A context's statements in staging order, with the index of the statement defining each temp
/// kept in step with them
#[derive(Clone, Default)]
pub struct Stmts {
    list: Vec<Stmt>,
    def: RefCell<DefIx>,
}

/// The first statement defining each temp among the first `upto` statements, extended to the
/// rest when asked
#[derive(Clone, Default)]
struct DefIx {
    upto: usize,
    at: HashMap<Temp, usize>,
}

impl Stmts {
    /// Appends `s`
    pub fn push(&mut self, s: Stmt) {
        self.list.push(s);
    }

    /// Keeps the first `n` statements
    pub fn truncate(&mut self, n: usize) {
        if n >= self.list.len() {
            return;
        }
        let def = self.def.get_mut();
        if def.upto > n {
            for (i, s) in self.list[n..def.upto].iter().enumerate() {
                if def.at.get(&s.name()) == Some(&(n + i)) {
                    def.at.remove(&s.name());
                }
            }
            def.upto = n;
        }
        self.list.truncate(n);
    }

    /// The statements, in order
    pub fn into_vec(self) -> Vec<Stmt> {
        self.list
    }

    /// What the code of `roots` reads, through the statements that define its temps
    pub fn reads<'c>(&self, roots: impl IntoIterator<Item = &'c str>) -> Reads {
        let mut def = self.def.borrow_mut();
        let from = def.upto;
        for (i, s) in self.list.iter().enumerate().skip(from) {
            def.at.entry(s.name()).or_insert(i);
        }
        def.upto = self.list.len();
        Reads::through(&self.list, |t| def.at.get(&t).copied(), roots)
    }
}

impl Deref for Stmts {
    type Target = [Stmt];

    fn deref(&self) -> &[Stmt] {
        &self.list
    }
}

impl From<Vec<Stmt>> for Stmts {
    fn from(list: Vec<Stmt>) -> Self {
        Self {
            list,
            def: RefCell::default(),
        }
    }
}

impl<'s> IntoIterator for &'s Stmts {
    type Item = &'s Stmt;
    type IntoIter = std::slice::Iter<'s, Stmt>;

    fn into_iter(self) -> Self::IntoIter {
        self.list.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::Stmts;
    use crate::stage::BindTy;
    use crate::stage::temp::Temp;
    use crate::stage::{StageExpr, Stmt};

    /// `v0`, `v1 = v0 + 1`, `v2 = v1 + 1`, ...: each statement reads the one before it
    fn chain(n: usize) -> Vec<Stmt> {
        (0..n)
            .map(|i| {
                let expr = match i {
                    0 => crate::stage::Root::from(1),
                    _ => crate::stage::Root::from(Temp(i - 1))
                        .binary(warpspec_lir::ir::BinOp::Add, 1),
                };
                Stmt::pure(Temp(i), BindTy::I64, StageExpr::from(expr))
            })
            .collect()
    }

    fn read(s: &Stmts, root: usize) -> Vec<usize> {
        let r = s.reads([Temp(root).to_string().as_str()]);
        (0..8).filter(|&i| r.temp(&Temp(i).to_string())).collect()
    }

    #[test]
    fn index_follows_pushes_and_truncation() {
        let all = chain(6);
        let mut s = Stmts::default();
        for st in &all[..3] {
            s.push(st.clone());
        }
        assert_eq!(read(&s, 2), [0, 1, 2]);
        // v4 is not defined yet, so it reads only itself
        assert_eq!(read(&s, 4), [4]);
        for st in &all[3..] {
            s.push(st.clone());
        }
        assert_eq!(read(&s, 4), [0, 1, 2, 3, 4]);
        // dropping v2.. leaves v4 and v3 undefined, so v4 no longer reaches v1
        s.truncate(2);
        assert_eq!(read(&s, 4), [4]);
        assert_eq!(read(&s, 1), [0, 1]);
        // a temp defined again after a truncation is found at its new statement
        s.push(Stmt::pure(Temp(4), BindTy::I64, StageExpr::temp(Temp(0))));
        assert_eq!(read(&s, 4), [0, 4]);
        // a clone carries the index along with the statements
        let c = s.clone();
        assert_eq!(read(&c, 4), [0, 4]);
        assert_eq!(read(&Stmts::from(all), 5), [0, 1, 2, 3, 4, 5]);
    }

    #[test]
    fn first_definition_wins() {
        let mut s = Stmts::default();
        s.push(Stmt::pure(
            Temp(0),
            BindTy::I64,
            StageExpr::from(crate::stage::Root::from(1)),
        ));
        s.push(Stmt::pure(Temp(1), BindTy::I64, StageExpr::temp(Temp(0))));
        s.push(Stmt::pure(
            Temp(1),
            BindTy::I64,
            StageExpr::from(crate::stage::Root::from(2)),
        ));
        assert_eq!(read(&s, 1), [0, 1]);
        // the statements `emit::needed` keeps for it, which index the slice afresh
        let kept = crate::emit::needed(&s, &[&Temp(1).to_string()]);
        assert_eq!(kept, s[..2]);
        // dropping the second definition keeps the first
        s.truncate(2);
        assert_eq!(read(&s, 1), [0, 1]);
    }
}
