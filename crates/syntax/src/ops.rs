//! SANY's operator table: each built-in operator symbol's precedence range, associativity and
//! fixity, and the spellings that are synonyms of one canonical name

/// How an operator groups with itself
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Assoc {
    None,
    Left,
}

/// Where an operator's arguments go
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fix {
    Prefix,
    Postfix,
    Infix,
    /// `\X`, which collects all its operands into one Cartesian product
    Nfix,
}

/// One operator: its canonical name and SANY's precedence range
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Operator {
    pub name: &'static str,
    pub low: u8,
    pub high: u8,
    pub assoc: Assoc,
    pub fix: Fix,
}

impl Operator {
    pub fn is_prefix(&self) -> bool {
        self.fix == Fix::Prefix
    }

    pub fn is_infix(&self) -> bool {
        matches!(self.fix, Fix::Infix | Fix::Nfix)
    }

    pub fn is_postfix(&self) -> bool {
        self.fix == Fix::Postfix
    }

    pub fn is_nfix(&self) -> bool {
        self.fix == Fix::Nfix
    }

    pub fn assoc_left(&self) -> bool {
        self.assoc == Assoc::Left
    }

    /// `left` binds tighter than `right` everywhere in their ranges
    pub fn succ(left: &Operator, right: &Operator) -> bool {
        left.low > right.high
    }

    /// `right` binds tighter than `left` everywhere in their ranges
    pub fn prec(left: &Operator, right: &Operator) -> bool {
        left.high < right.low
    }
}

const fn op(name: &'static str, low: u8, high: u8, assoc: Assoc, fix: Fix) -> Operator {
    Operator {
        name,
        low,
        high,
        assoc,
        fix,
    }
}

use Assoc::{Left as L, None as N};
use Fix::{Infix as I, Nfix as X, Postfix as Po, Prefix as Pr};

/// SANY's `Operators.CanonicalOperators`, in its order
pub static OPERATORS: &[Operator] = &[
    op("[", 160, 160, L, Po),
    op(".", 170, 170, L, I),
    op("'", 150, 150, N, Po),
    op("^", 140, 140, N, I),
    op("/", 130, 130, N, I),
    op("*", 130, 130, L, I),
    op("-", 110, 110, L, I),
    op("-.", 120, 120, N, Pr),
    op("+", 100, 100, L, I),
    op("=", 50, 50, N, I),
    op("\\lnot", 40, 40, L, Pr),
    op("\\land", 30, 30, L, I),
    op("\\lor", 30, 30, L, I),
    op("~>", 20, 20, N, I),
    op("=>", 10, 10, N, I),
    op("[]", 40, 150, N, Pr),
    op("<>", 40, 150, N, Pr),
    op("ENABLED", 40, 150, N, Pr),
    op("UNCHANGED", 40, 150, N, Pr),
    op("SUBSET", 80, 80, N, Pr),
    op("UNION", 80, 80, N, Pr),
    op("DOMAIN", 90, 90, N, Pr),
    op("^+", 150, 150, N, Po),
    op("^*", 150, 150, N, Po),
    op("^#", 150, 150, N, Po),
    op("\\cdot", 50, 140, L, I),
    op("\\equiv", 20, 20, N, I),
    op("-+->", 20, 20, N, I),
    op("/=", 50, 50, N, I),
    op("\\subseteq", 50, 50, N, I),
    op("\\in", 50, 50, N, I),
    op("\\notin", 50, 50, N, I),
    op("<", 50, 50, N, I),
    op("\\leq", 50, 50, N, I),
    op(">", 50, 50, N, I),
    op("\\geq", 50, 50, N, I),
    op("\\times", 100, 130, L, X),
    op("\\", 80, 80, N, I),
    op("\\intersect", 80, 80, L, I),
    op("\\union", 80, 80, L, I),
    op("...", 90, 90, N, I),
    op("..", 90, 90, N, I),
    op("|", 100, 110, L, I),
    op("||", 100, 110, L, I),
    op("&&", 130, 130, L, I),
    op("&", 130, 130, L, I),
    op("$$", 90, 130, L, I),
    op("$", 90, 130, L, I),
    op("??", 90, 130, L, I),
    op("%%", 100, 110, L, I),
    op("%", 100, 110, N, I),
    op("##", 90, 130, L, I),
    op("++", 100, 100, L, I),
    op("--", 110, 110, L, I),
    op("**", 130, 130, L, I),
    op("//", 130, 130, N, I),
    op("^^", 140, 140, N, I),
    op("@@", 60, 60, L, I),
    op("!!", 90, 130, N, I),
    op("|-", 50, 50, N, I),
    op("|=", 50, 50, N, I),
    op("-|", 50, 50, N, I),
    op("=|", 50, 50, N, I),
    op("<:", 70, 70, N, I),
    op(":>", 70, 70, N, I),
    op(":=", 50, 50, N, I),
    op("::=", 50, 50, N, I),
    op("\\oplus", 100, 100, L, I),
    op("\\ominus", 110, 110, L, I),
    op("\\odot", 130, 130, L, I),
    op("\\oslash", 130, 130, N, I),
    op("\\otimes", 130, 130, L, I),
    op("\\uplus", 90, 130, L, I),
    op("\\sqcap", 90, 130, L, I),
    op("\\sqcup", 90, 130, L, I),
    op("\\div", 130, 130, N, I),
    op("\\wr", 90, 140, N, I),
    op("\\star", 130, 130, L, I),
    op("\\o", 130, 130, L, I),
    op("\\bigcirc", 130, 130, L, I),
    op("\\bullet", 130, 130, L, I),
    op("\\prec", 50, 50, N, I),
    op("\\succ", 50, 50, N, I),
    op("\\preceq", 50, 50, N, I),
    op("\\succeq", 50, 50, N, I),
    op("\\sim", 50, 50, N, I),
    op("\\simeq", 50, 50, N, I),
    op("\\ll", 50, 50, N, I),
    op("\\gg", 50, 50, N, I),
    op("\\asymp", 50, 50, N, I),
    op("\\subset", 50, 50, N, I),
    op("\\supset", 50, 50, N, I),
    op("\\supseteq", 50, 50, N, I),
    op("\\approx", 50, 50, N, I),
    op("\\cong", 50, 50, N, I),
    op("\\sqsubset", 50, 50, N, I),
    op("\\sqsubseteq", 50, 50, N, I),
    op("\\sqsupset", 50, 50, N, I),
    op("\\sqsupseteq", 50, 50, N, I),
    op("\\doteq", 50, 50, N, I),
    op("\\propto", 50, 50, N, I),
];

/// SANY's `Operators.OperatorSynonyms`: canonical name first
static SYNONYMS: &[&[&str]] = &[
    &["\\lnot", "~", "\\neg", "¬"],
    &["[]", "□"],
    &["<>", "◇"],
    &["\\land", "/\\", "∧"],
    &["\\lor", "\\/", "∨"],
    &["\\equiv", "<=>", "≡", "⇔"],
    &["/=", "#", "≠"],
    &["\\leq", "<=", "=<", "≤"],
    &["\\geq", ">=", "≥"],
    &["\\times", "\\X", "×"],
    &["\\intersect", "\\cap", "∩"],
    &["\\union", "\\cup", "∪"],
    &["\\o", "\\circ", "∘"],
    &["\\oplus", "(+)", "⊕"],
    &["\\ominus", "(-)", "⊖"],
    &["\\odot", "(.)", "⊙"],
    &["\\oslash", "(/)", "⊘"],
    &["\\otimes", "(\\X)", "⊗"],
    &["\\approx", "≈"],
    &[":=", "≔"],
    &["\\asymp", "≍"],
    &["\\bigcirc", "◯"],
    &["::=", "⩴"],
    &["\\bullet", "●"],
    &["\\cdot", "⋅"],
    &["\\cong", "≅"],
    &["\\div", "÷"],
    &["\\doteq", "≐"],
    &["..", "‥"],
    &["...", "…"],
    &["!!", "‼"],
    &["\\gg", "≫"],
    &["=>", "⇒"],
    &["\\in", "∈"],
    &["=|", "⫤"],
    &["~>", "↝"],
    &["\\ll", "≪"],
    &["-|", "⊣"],
    &["\\notin", "∉"],
    &["-+->", "⇸"],
    &["\\prec", "≺"],
    &["\\preceq", "⪯"],
    &["\\propto", "∝"],
    &["??", "⁇"],
    &["|=", "⊨"],
    &["|-", "⊢"],
    &["\\sim", "∼"],
    &["\\simeq", "≃"],
    &["\\sqcap", "⊓"],
    &["\\sqcup", "⊔"],
    &["\\sqsubset", "⊏"],
    &["\\sqsubseteq", "⊑"],
    &["\\sqsupset", "⊐"],
    &["\\sqsupseteq", "⊒"],
    &["\\star", "⋆"],
    &["\\subset", "⊂"],
    &["\\subseteq", "⊆"],
    &["\\succ", "≻"],
    &["\\succeq", "⪰"],
    &["\\supset", "⊃"],
    &["\\supseteq", "⊇"],
    &["\\uplus", "⊎"],
    &["||", "‖"],
    &["\\wr", "≀"],
    &["^+", "⁺"],
];

/// The canonical name of an operator spelling, or the spelling itself when it is canonical
/// or not an operator (SANY's `Operators.resolveSynonym`)
pub fn canonical(spelling: &str) -> &str {
    for group in SYNONYMS {
        if group[1..].contains(&spelling) {
            return group[0];
        }
    }
    spelling
}

/// Every spelling of every operator: the canonical names and their synonyms
pub fn spellings() -> impl Iterator<Item = &'static str> {
    OPERATORS
        .iter()
        .map(|op| op.name)
        .chain(SYNONYMS.iter().flat_map(|group| group[1..].iter().copied()))
}

/// The operator a spelling names, after resolving synonyms
pub fn get(spelling: &str) -> Option<&'static Operator> {
    let name = canonical(spelling);
    OPERATORS.iter().find(|op| op.name == name)
}

/// SANY's `Operators.getMixfix`: a prefix operator itself, otherwise the prefix form of an
/// infix symbol (only `-` has one, `-.`)
pub fn mixfix(op: &'static Operator) -> Option<&'static Operator> {
    if op.is_prefix() {
        Some(op)
    } else {
        let dotted = format!("{}.", op.name);
        OPERATORS.iter().find(|candidate| candidate.name == dotted)
    }
}

/// The pseudo-operator SANY pushes to force the final reduction of an expression
pub static VOID: Operator = op("$$_void", 0, 0, N, I);

/// The pseudo-operator for function application `f[...]`, postfix with precedence 160
pub fn fcn_op() -> &'static Operator {
    &OPERATORS[0]
}
