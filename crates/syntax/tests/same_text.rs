//! `same_module_text`: two module texts read as one module only when they differ in
//! comments, blank lines, trailing whitespace or line endings

use warpspec_syntax::same_module_text;

const BASE: &str = concat!(
    "---- MODULE M ----\n",
    "EXTENDS Naturals\n",
    "\n",
    "(* a header comment *)\n",
    "Op(a, b) == /\\ a > 0\n",
    "            /\\ b > 0 \\* why\n",
    "Two == 2\n",
    "====\n",
);

#[test]
fn comments_blank_lines_and_line_endings_are_not_compared() {
    let no_comments = concat!(
        "---- MODULE M ----\n",
        "EXTENDS Naturals\n",
        "Op(a, b) == /\\ a > 0\n",
        "            /\\ b > 0\n",
        "\n",
        "\n",
        "Two == 2   \n",
        "====\n",
    );
    let more_comments = format!(
        "text before the module\n{}\n(* a longer\n   block comment *)\n\\* and a line one\nafter the end",
        BASE.replace("Two == 2", "\\* a note\nTwo == 2")
    );
    let crlf = BASE.replace('\n', "\r\n");
    assert!(same_module_text(BASE, BASE));
    assert!(same_module_text(BASE, no_comments));
    assert!(same_module_text(no_comments, &more_comments));
    assert!(same_module_text(BASE, &crlf));
}

#[test]
fn tokens_their_columns_and_line_starts_are_compared() {
    // a changed token
    assert!(!same_module_text(
        BASE,
        &BASE.replace("Two == 2", "Two == 3")
    ));
    // a junction bullet moved one column, which may change what the list holds
    assert!(!same_module_text(
        BASE,
        &BASE.replace("            /\\ b", "             /\\ b")
    ));
    // an inline comment that shifts the tokens after it
    assert!(!same_module_text(
        BASE,
        &BASE.replace("Two == 2", "Two == (* x *) 2")
    ));
    // a token moved onto the line before it, at the same column
    assert!(!same_module_text(
        "---- MODULE M ----\nA == 1\n       + 2\n====\n",
        "---- MODULE M ----\nA == 1 + 2\n====\n",
    ));
    // a text that does not lex matches only itself, line by line
    let bad = "---- MODULE M ----\nA == 1 ` \n====\n";
    assert!(same_module_text(bad, bad));
    assert!(!same_module_text(
        bad,
        "---- MODULE M ----\nA == 1 `\n====\n"
    ));
}
