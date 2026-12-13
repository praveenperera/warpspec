//! The conditions a check states
//!
//! A check carries a constant or an expression that the model evaluates.

use std::fmt;

/// A Boolean condition a check states: decided while staging, or code the model evaluates
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Cond {
    /// Decided while staging: the check always holds or always fails
    Const(bool),
    /// Rust code of type `bool` the model evaluates, never `true` or `false` itself
    Rt(super::Root),
}

impl Cond {
    /// Whether it always holds
    pub fn is_true(&self) -> bool {
        matches!(self, Cond::Const(true))
    }

    /// Whether it always fails
    pub fn is_false(&self) -> bool {
        matches!(self, Cond::Const(false))
    }

    /// The Rust code that evaluates it
    pub fn code(&self) -> &str {
        match self {
            Cond::Const(true) => "true",
            Cond::Const(false) => "false",
            Cond::Rt(c) => c,
        }
    }
}

impl From<super::Root> for Cond {
    fn from(code: super::Root) -> Self {
        match code.boolean() {
            Some(b) => Cond::Const(b),
            None => Cond::Rt(code),
        }
    }
}

impl From<bool> for Cond {
    fn from(b: bool) -> Self {
        Cond::Const(b)
    }
}

/// Compares its code with `code`, for readers that still tell a decided condition apart by
/// its text; prefer [`Cond::is_true`] and [`Cond::is_false`]
impl PartialEq<str> for Cond {
    fn eq(&self, code: &str) -> bool {
        self.code() == code
    }
}

impl fmt::Display for Cond {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.code())
    }
}
impl From<&Cond> for super::Root {
    fn from(c: &Cond) -> Self {
        match c {
            Cond::Const(b) => (*b).into(),
            Cond::Rt(r) => r.clone(),
        }
    }
}
impl From<&&Cond> for super::Root {
    fn from(c: &&Cond) -> Self {
        (*c).into()
    }
}

#[cfg(test)]
mod tests {
    use super::Cond;

    #[test]
    fn conditions_keep_their_typed_operands() {
        use crate::stage::{Root, temp::Temp};
        use warpspec_lir::ir::BinOp;
        assert_eq!(Cond::from(Root::from(true)), Cond::Const(true));
        assert_eq!(Cond::from(false), Cond::Const(false));
        let value = Root::from(Temp(1)).binary(BinOp::And, Root::from(Temp(2)));
        let rt = Cond::from(value.clone());
        assert_eq!(rt, Cond::Rt(value));
        assert!(!rt.is_true() && !rt.is_false());
        assert_eq!(format!("!{}", Cond::Const(false)), "!false");
        assert_eq!(crate::stage::temp::spell(rt.code()), "(v1 && v2)");
        assert!(Cond::Const(false) == *"false" && rt != *"true");
    }
}
