//! The conditions a check states
//!
//! A check's condition is either one the generator decided while staging or Rust code the
//! model evaluates. It is parsed once, where code becomes a condition, so no reader tells a
//! decided condition apart by comparing code text.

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

impl From<String> for Cond {
    fn from(code: String) -> Self {
        match code.as_str() {
            "true" => Cond::Const(true),
            "false" => Cond::Const(false),
            _ => Cond::Rt(code.into()),
        }
    }
}

impl From<&str> for Cond {
    fn from(code: &str) -> Self {
        Cond::from(code.to_string())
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

#[cfg(test)]
mod tests {
    use super::Cond;

    #[test]
    fn code_parses_once_and_renders_back() {
        assert_eq!(Cond::from("true"), Cond::Const(true));
        assert_eq!(Cond::from("false".to_string()), Cond::Const(false));
        let rt = Cond::from("(v1 && v2)");
        assert_eq!(rt, Cond::Rt("(v1 && v2)".into()));
        assert!(!rt.is_true() && !rt.is_false());
        assert_eq!(format!("!{}", Cond::Const(false)), "!false");
        assert_eq!(rt.code(), "(v1 && v2)");
        assert!(Cond::Const(false) == *"false" && rt != *"true");
    }
}
