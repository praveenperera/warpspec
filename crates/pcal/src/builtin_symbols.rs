//! The TLA+ operator and punctuation symbols the tokenizer recognizes (pcal.trans's
//! `PcalBuiltInSymbols`, with the parts of tla2tex's `Symbol` and `Misc` it uses)
//!
//! pcal.trans keeps each symbol's TeX string and alignment type too, but only tla2tex reads
//! those, so the table here keeps just the symbol type the tokenizer tests

use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

/// A built-in symbol's classification (tla2tex's `Symbol.symbolType`)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymbolType {
    Infix,
    Prefix,
    Postfix,
    LeftParen,
    RightParen,
    Subscripted,
    Keyword,
    Punctuation,
    Misc,
}

use SymbolType::{
    Infix, Keyword, LeftParen, Misc, Postfix, Prefix, Punctuation, RightParen, Subscripted,
};

/// Every built-in symbol, in `PcalBuiltInSymbols.buildHashTable`'s order
const SYMBOLS: &[(&str, SymbolType)] = &[
    ("_", Keyword),
    ("ASSUME", Keyword),
    ("ASSUMPTION", Keyword),
    ("AXIOM", Keyword),
    ("BOOLEAN", Keyword),
    ("CASE", Keyword),
    ("CONSTANT", Keyword),
    ("CONSTANTS", Keyword),
    ("EXCEPT", Keyword),
    ("EXTENDS", Keyword),
    ("FALSE", Keyword),
    ("IF", Keyword),
    ("INSTANCE", Keyword),
    ("LOCAL", Keyword),
    ("MODULE", Keyword),
    ("OTHER", Keyword),
    ("STRING", Keyword),
    ("THEOREM", Keyword),
    ("TRUE", Keyword),
    ("VARIABLE", Keyword),
    ("VARIABLES", Keyword),
    ("WITH", Keyword),
    ("WF_", Subscripted),
    ("SF_", Subscripted),
    (">>_", RightParen),
    ("⟩_", RightParen),
    ("]_", RightParen),
    ("(", LeftParen),
    ("[", LeftParen),
    ("{", LeftParen),
    ("<<", LeftParen),
    ("⟨", LeftParen),
    (")", RightParen),
    ("}", RightParen),
    ("]", RightParen),
    (">>", RightParen),
    ("⟩", RightParen),
    ("\\A", Prefix),
    ("∀", Prefix),
    ("\\forall", Prefix),
    ("\\E", Prefix),
    ("∃", Prefix),
    ("\\exists", Prefix),
    ("\\AA", Prefix),
    ("\\EE", Prefix),
    ("~", Prefix),
    ("¬", Prefix),
    ("\\lnot", Prefix),
    ("\\neg", Prefix),
    ("<>", Prefix),
    ("◇", Prefix),
    ("CHOOSE", Prefix),
    ("ENABLED", Prefix),
    ("UNCHANGED", Prefix),
    ("SUBSET", Prefix),
    ("UNION", Prefix),
    ("DOMAIN", Prefix),
    ("'", Postfix),
    ("^+", Postfix),
    ("⁺", Postfix),
    ("^*", Postfix),
    ("^#", Postfix),
    ("=>", Infix),
    ("⇒", Infix),
    ("\\cdot", Infix),
    ("⋅", Infix),
    ("<=>", Infix),
    ("⇔", Infix),
    ("\\equiv", Infix),
    ("≡", Infix),
    ("~>", Infix),
    ("↝", Infix),
    ("-+->", Infix),
    ("⇸", Infix),
    ("\\subseteq", Infix),
    ("⊆", Infix),
    ("\\subset", Infix),
    ("⊂", Infix),
    ("\\supset", Infix),
    ("⊃", Infix),
    ("\\supseteq", Infix),
    ("⊇", Infix),
    ("\\ll", Infix),
    ("≪", Infix),
    ("\\gg", Infix),
    ("≫", Infix),
    ("\\", Infix),
    ("\\cap", Infix),
    ("\\intersect", Infix),
    ("∩", Infix),
    ("\\cup", Infix),
    ("\\union", Infix),
    ("∪", Infix),
    ("/\\", Infix),
    ("∧", Infix),
    ("\\/", Infix),
    ("∨", Infix),
    ("\\land", Infix),
    ("\\lor", Infix),
    ("\\X", Infix),
    ("×", Infix),
    ("-", Infix),
    ("+", Infix),
    ("*", Infix),
    ("/", Infix),
    ("^", Infix),
    ("|", Infix),
    ("||", Infix),
    ("‖", Infix),
    ("&", Infix),
    ("&&", Infix),
    ("++", Infix),
    ("--", Infix),
    ("**", Infix),
    ("//", Infix),
    ("^^", Infix),
    ("|-", Infix),
    ("⊢", Infix),
    ("|=", Infix),
    ("⊨", Infix),
    ("-|", Infix),
    ("⊣", Infix),
    ("=|", Infix),
    ("⫤", Infix),
    ("<:", Infix),
    (":>", Infix),
    (":=", Infix),
    ("≔", Infix),
    ("::=", Infix),
    ("⩴", Infix),
    ("(+)", Infix),
    ("⊕", Infix),
    ("(-)", Infix),
    ("⊖", Infix),
    ("\\oplus", Infix),
    ("\\ominus", Infix),
    ("(.)", Infix),
    ("⊙", Infix),
    ("\\odot", Infix),
    ("(/)", Infix),
    ("⊘", Infix),
    ("\\oslash", Infix),
    ("(\\X)", Infix),
    ("⊗", Infix),
    ("\\otimes", Infix),
    ("\\uplus", Infix),
    ("⊎", Infix),
    ("\\sqcap", Infix),
    ("⊓", Infix),
    ("\\sqcup", Infix),
    ("⊔", Infix),
    ("\\div", Infix),
    ("÷", Infix),
    ("\\star", Infix),
    ("⋆", Infix),
    ("\\o", Infix),
    ("∘", Infix),
    ("\\circ", Infix),
    ("\\bigcirc", Infix),
    ("◯", Infix),
    ("\\bullet", Infix),
    ("●", Infix),
    ("\\in", Infix),
    ("∈", Infix),
    ("\\notin", Infix),
    ("∉", Infix),
    ("=", Infix),
    ("#", Infix),
    ("/=", Infix),
    ("≠", Infix),
    ("<", Infix),
    (">", Infix),
    ("=<", Infix),
    ("<=", Infix),
    ("≤", Infix),
    (">=", Infix),
    ("≥", Infix),
    ("\\prec", Infix),
    ("≺", Infix),
    ("\\succ", Infix),
    ("≻", Infix),
    ("\\preceq", Infix),
    ("⪯", Infix),
    ("\\succeq", Infix),
    ("⪰", Infix),
    ("\\sim", Infix),
    ("∼", Infix),
    ("\\simeq", Infix),
    ("≃", Infix),
    ("\\approx", Infix),
    ("≈", Infix),
    ("\\doteq", Infix),
    ("≐", Infix),
    ("\\asymp", Infix),
    ("≍", Infix),
    ("\\sqsubset", Infix),
    ("⊏", Infix),
    ("\\sqsupset", Infix),
    ("⊐", Infix),
    ("\\sqsubseteq", Infix),
    ("⊑", Infix),
    ("\\sqsupseteq", Infix),
    ("⊒", Infix),
    ("\\propto", Infix),
    ("∝", Infix),
    (":", Punctuation),
    ("->", Infix),
    ("→", Infix),
    ("|->", Infix),
    ("↦", Infix),
    ("<-", Infix),
    ("←", Infix),
    ("==", Infix),
    ("≜", Infix),
    ("ELSE", Prefix),
    ("THEN", Prefix),
    ("LET", Prefix),
    ("IN", Prefix),
    ("[]", Prefix),
    ("□", Prefix),
    ("..", Infix),
    ("‥", Infix),
    ("...", Infix),
    ("…", Infix),
    ("$", Infix),
    ("$$", Infix),
    ("?", Infix),
    ("??", Infix),
    ("⁇", Infix),
    ("%", Infix),
    ("%%", Infix),
    ("##", Infix),
    ("@@", Infix),
    ("!!", Infix),
    ("‼", Infix),
    ("\\times", Infix),
    ("\\leq", Infix),
    ("\\geq", Infix),
    ("\\mod", Infix),
    ("\\wr", Infix),
    ("≀", Infix),
    ("≅", Infix),
    ("!", Infix),
    (";", Punctuation),
    (",", Punctuation),
    (".", Punctuation),
    ("-.", Misc),
    ("@", Misc),
];

/// The characters a string literal may contain unescaped (`buildStringCharTable`)
const STRING_CHARS: &str = concat!(
    "abcdefghijklmnopqrstuvwxyz",
    "ABCDEFGHIJKLMNOPQRSTUVWXYZ",
    " ~!@#$%^&*()_-+={}[]|:;<,>.?/`'",
    "0123456789",
);

struct Tables {
    symbols: HashMap<&'static str, SymbolType>,
    prefixes: HashSet<String>,
}

fn tables() -> &'static Tables {
    static TABLES: OnceLock<Tables> = OnceLock::new();
    TABLES.get_or_init(|| {
        let symbols: HashMap<&'static str, SymbolType> = SYMBOLS.iter().copied().collect();
        Tables {
            prefixes: build_prefixes(&symbols),
            symbols,
        }
    })
}

/// `buildPrefixHashTable`: every nonempty prefix of each symbol, except symbols that start with
/// a letter or with a backslash and a letter, which the tokenizer reads as words instead
fn build_prefixes(symbols: &HashMap<&'static str, SymbolType>) -> HashSet<String> {
    let mut prefixes = HashSet::new();
    for &symbol in symbols.keys() {
        let chars: Vec<char> = symbol.chars().collect();
        let word =
            is_letter(chars[0]) || (chars.len() > 1 && chars[0] == '\\' && is_letter(chars[1]));
        if word {
            continue;
        }
        for len in (1..=chars.len()).rev() {
            prefixes.insert(chars[..len].iter().collect());
        }
    }
    prefixes
}

/// `PcalBuiltInSymbols.IsBuiltInSymbol`
pub fn is_builtin_symbol(s: &str) -> bool {
    tables().symbols.contains_key(s)
}

/// `PcalBuiltInSymbols.GetBuiltInSymbol`, reduced to the symbol's type
pub fn builtin_symbol_type(s: &str) -> Option<SymbolType> {
    tables().symbols.get(s).copied()
}

/// `PcalBuiltInSymbols.IsBuiltInPrefix`
pub fn is_builtin_prefix(s: &str) -> bool {
    tables().prefixes.contains(s)
}

/// `PcalBuiltInSymbols.IsStringChar`
pub fn is_string_char(c: char) -> bool {
    STRING_CHARS.contains(c)
}

/// tla2tex's `Misc.IsLetter`: an ASCII letter or `_`
pub fn is_letter(c: char) -> bool {
    c.is_ascii_alphabetic() || c == '_'
}

/// tla2tex's `Misc.IsDigit`: an ASCII digit
pub fn is_digit(c: char) -> bool {
    c.is_ascii_digit()
}

/// tla2tex's `Misc.IsSpace`: a space, form feed or carriage return, but not a line end
pub fn is_space(c: char) -> bool {
    c == ' ' || c == '\u{c}' || c == '\r'
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prefixes_cover_operator_symbols_but_not_words() {
        for p in [
            "(", "(\\", "(\\X", "(\\X)", "-+", "-+-", "\\", "\\/", ">>_", "]_", "⟩_",
        ] {
            assert!(is_builtin_prefix(p), "{p}");
        }
        for p in ["\\i", "\\in", "W", "WF_", "_", "a", ""] {
            assert!(!is_builtin_prefix(p), "{p}");
        }
        assert_eq!(builtin_symbol_type("<<"), Some(SymbolType::LeftParen));
        assert_eq!(builtin_symbol_type("]_"), Some(SymbolType::RightParen));
        assert_eq!(builtin_symbol_type("-+"), None);
        assert!(is_string_char('`') && !is_string_char('"') && !is_string_char('\\'));
    }
}
