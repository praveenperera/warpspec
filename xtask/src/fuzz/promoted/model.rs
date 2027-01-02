//! A generated model: one expression evaluated at one place of a bounded counter, and the
//! smaller models the minimizer tries

use std::collections::BTreeSet;

use super::super::minimize::Shrink;

/// What a node is meant to compute, so the minimizer swaps like for like
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Bool,
    Int,
    Set,
    Fun,
    Seq,
    Other,
}

/// An expression: text with `$0`, `$1`, ... standing for its children
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    pub kind: Kind,
    pub text: String,
    pub kids: Vec<Node>,
    /// The name this node binds and the first child in its scope
    pub binds: Option<(String, usize)>,
    /// Whether the children are members of a list the minimizer may shorten
    pub list: Option<(&'static str, &'static str)>,
}

impl Node {
    pub fn leaf(kind: Kind, text: impl Into<String>) -> Self {
        Self::new(kind, text, Vec::new())
    }

    pub fn new(kind: Kind, text: impl Into<String>, kids: Vec<Node>) -> Self {
        Self {
            kind,
            text: text.into(),
            kids,
            binds: None,
            list: None,
        }
    }

    pub fn bind(kind: Kind, name: &str, from: usize, text: &str, kids: Vec<Node>) -> Self {
        Self {
            binds: Some((name.to_owned(), from)),
            ..Self::new(kind, text, kids)
        }
    }

    pub fn list(kind: Kind, open: &'static str, close: &'static str, kids: Vec<Node>) -> Self {
        Self {
            list: Some((open, close)),
            ..Self::new(kind, "", kids)
        }
    }

    pub fn render(&self) -> String {
        if let Some((open, close)) = self.list {
            let items: Vec<String> = self.kids.iter().map(Node::render).collect();
            return format!("{open}{}{close}", items.join(", "));
        }
        let mut out = String::new();
        let mut chars = self.text.chars();
        while let Some(c) = chars.next() {
            if c == '$' {
                let i = chars.next().and_then(|d| d.to_digit(10)).unwrap_or(0);
                out.push_str(&self.kids[i as usize].render());
            } else {
                out.push(c);
            }
        }
        out
    }

    fn reads(&self, name: &str) -> bool {
        self.text
            .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
            .any(|w| w == name)
            || self.kids.iter().any(|k| k.reads(name))
    }

    fn plain(&self) -> Vec<Node> {
        let texts: &[&str] = match self.kind {
            Kind::Bool => &["TRUE", "FALSE"],
            Kind::Int => &["0", "1"],
            Kind::Set => &["{}", "{1}"],
            Kind::Fun => &["<<>>"],
            Kind::Seq => &["<<>>", "<<1>>"],
            Kind::Other => &[],
        };
        texts.iter().map(|t| Node::leaf(self.kind, *t)).collect()
    }

    fn alternatives(&self) -> Vec<Node> {
        let mut out = Vec::new();
        if !self.kids.is_empty() {
            out.extend(self.plain());
        }
        for (i, kid) in self.kids.iter().enumerate() {
            let bound = self
                .binds
                .as_ref()
                .is_some_and(|(name, from)| i >= *from && kid.reads(name));
            if kid.kind == self.kind && !bound {
                out.push(kid.clone());
            }
            if self.list.is_some() && self.kids.len() > 1 {
                let mut n = self.clone();
                n.kids.remove(i);
                out.push(n);
            }
            for alt in kid.alternatives() {
                let mut n = self.clone();
                n.kids[i] = alt;
                out.push(n);
            }
        }
        out
    }
}

/// Where the model evaluates its expression
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    /// An invariant on the first state
    First,
    /// An invariant from the `steps`th successor on
    Later,
    /// A guard of the action taken from the `steps`th successor
    Guard,
    /// The condition choosing the value that action assigns
    Assign,
    /// The set an `\E` of that action walks
    Walk,
    /// A conjunct of `Init`
    Init,
    /// A state-level PROPERTY, which TLC checks on initial states only
    Property,
}

impl Place {
    pub const ALL: [Place; 7] = [
        Place::First,
        Place::Later,
        Place::Guard,
        Place::Assign,
        Place::Walk,
        Place::Init,
        Place::Property,
    ];

    pub fn label(self) -> &'static str {
        match self {
            Place::First => "first-state",
            Place::Later => "later-state",
            Place::Guard => "action-guard",
            Place::Assign => "action-assign",
            Place::Walk => "action-walk",
            Place::Init => "init",
            Place::Property => "initial-property",
        }
    }

    /// Whether the expression is evaluated after the first state
    pub fn delayed(self) -> bool {
        matches!(
            self,
            Place::Later | Place::Guard | Place::Assign | Place::Walk
        )
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Through {
    Inline,
    /// A definition of the module, which TLC computes at startup when it is constant
    Named,
    /// An argument of an operator of the module
    Argument,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Model {
    pub place: Place,
    /// The value of `x` where the expression is evaluated
    pub at: i64,
    /// Steps from the first state to that one
    pub steps: i64,
    /// Steps the counter may take after that state
    pub after: i64,
    /// Whether the expression is negated where it is used
    pub negate: bool,
    /// How the model reaches its expression
    pub through: Through,
    pub expr: Node,
    pub features: BTreeSet<&'static str>,
}

const MODULES: [(&str, &[&str]); 5] = [
    ("Integers", &[]),
    ("Sequences", &["Seq(", "Len(", "Append(", "Head("]),
    ("FiniteSets", &["IsFiniteSet(", "Cardinality("]),
    (
        "TLC",
        &["TLCEval(", "ToString(", "Permutations(", "Assert("],
    ),
    ("Bags", &["Bag", "(+)", "(-)", "\\sqsubseteq", "CopiesIn("]),
];

impl Model {
    fn body(&self) -> String {
        let e = match self.through {
            Through::Inline => self.expr.render(),
            Through::Named => "Held".into(),
            Through::Argument => format!("Pass({})", self.expr.render()),
        };
        if self.negate { format!("~({e})") } else { e }
    }

    pub fn module(&self, name: &str, comment: Option<&str>) -> String {
        let e = self.body();
        let at = self.at;
        let start = at - self.steps;
        let end = at + self.after;
        let text = self.expr.render();
        let used: Vec<&str> = MODULES
            .iter()
            .filter(|(_, ops)| ops.is_empty() || ops.iter().any(|o| text.contains(o)))
            .map(|(m, _)| *m)
            .collect();
        let mut out = format!("---- MODULE {name} ----\n");
        if let Some(c) = comment {
            out.push_str(&format!("\\* {c}\n"));
        }
        out.push_str(&format!("EXTENDS {}\nVARIABLE x\n", used.join(", ")));
        match self.through {
            Through::Inline => {}
            Through::Named => out.push_str(&format!("Held == {text}\n")),
            Through::Argument => out.push_str("Pass(p) == p\n"),
        }
        let step = format!("x < {end} /\\ x' = x + 1");
        let (init, next, check) = match self.place {
            // TLC rejects a constant FALSE check at startup
            Place::First | Place::Later | Place::Property
                if self.steps == 0 && self.expr.reads("x") =>
            {
                (format!("x = {start}"), step, Some(e))
            }
            Place::First | Place::Later | Place::Property => (
                format!("x = {start}"),
                step,
                Some(format!("x < {at} \\/ ({e})")),
            ),
            Place::Guard => {
                let guard = if self.steps == 0 {
                    format!("({e})")
                } else {
                    format!("(x < {at} \\/ ({e}))")
                };
                (
                    format!("x = {start}"),
                    format!("x < {end} /\\ {guard} /\\ x' = x + 1"),
                    None,
                )
            }
            Place::Assign => {
                let pick = format!("IF ({e}) THEN x + 1 ELSE x + 2");
                let value = if self.steps == 0 {
                    pick
                } else {
                    format!("IF x < {at} THEN x + 1 ELSE {pick}")
                };
                (
                    format!("x = {start}"),
                    format!("x < {end} /\\ x' = {value}"),
                    None,
                )
            }
            Place::Walk => {
                let walk = format!("\\E w \\in ({e}) : x' = x + 1");
                let next = if self.steps == 0 {
                    format!("x < {end} /\\ {walk}")
                } else {
                    format!("x < {end} /\\ IF x < {at} THEN x' = x + 1 ELSE {walk}")
                };
                (format!("x = {start}"), next, None)
            }
            Place::Init => (format!("x = {start} /\\ ({e})"), step, None),
        };
        out.push_str(&format!("Init == {init}\nNext == {next}\n"));
        if let Some(c) = check {
            out.push_str(&format!("Inv == {c}\n"));
        }
        out.push_str("====\n");
        out
    }

    pub fn cfg(&self) -> String {
        let check = match self.place {
            Place::First | Place::Later => "INVARIANT Inv\n",
            Place::Property => "PROPERTY Inv\n",
            Place::Guard | Place::Assign | Place::Walk | Place::Init => "",
        };
        format!("INIT Init\nNEXT Next\n{check}CHECK_DEADLOCK FALSE\n")
    }
}

impl Shrink for Model {
    type Size = (usize, i64);

    fn size(&self) -> (usize, i64) {
        (
            self.module("M", None).len(),
            self.at + self.steps + self.after,
        )
    }

    fn key(&self) -> String {
        self.module("M", None)
    }

    fn candidates(&self) -> Vec<Self> {
        let mut out = Vec::new();
        let least = i64::from(matches!(
            self.place,
            Place::Guard | Place::Assign | Place::Walk
        ));
        for steps in [0, 1] {
            if steps < self.steps {
                out.push(Model {
                    steps,
                    ..self.clone()
                });
            }
        }
        if self.after > least {
            out.push(Model {
                after: least,
                ..self.clone()
            });
        }
        if self.through != Through::Inline {
            out.push(Model {
                through: Through::Inline,
                ..self.clone()
            });
        }
        if self.negate {
            out.push(Model {
                negate: false,
                ..self.clone()
            });
        }
        for expr in self.expr.alternatives() {
            out.push(Model {
                expr,
                ..self.clone()
            });
        }
        out
    }
}
