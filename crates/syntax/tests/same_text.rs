//! `same_module_text`: two module texts read as one module only when they differ in
//! comments, blank lines, line endings or spacing that leaves each junction list as it is

use warpspec_syntax::{definitions_added, parse, same_module_text};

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
fn spacing_is_compared_only_where_a_junction_list_reads_it() {
    let same = [
        BASE.replace("Two == 2", "Two  ==  2"),
        BASE.replace("Two == 2", "Two == (* x *) 2"),
        BASE.replace("a > 0", "a  >  0"),
        BASE.replace("== /\\ a", "==  /\\ a")
            .replace("            /\\ b", "             /\\ b"),
    ];
    for text in &same {
        assert!(same_module_text(BASE, text), "{text}");
        assert!(same_module_text(text, BASE), "{text}");
    }
    let nested = "---- MODULE M ----\nA == /\\ TRUE\n     /\\ \\/ FALSE\n        \\/ TRUE\n====\n";
    let moved = [
        // the second disjunct is no longer in the inner list
        nested.replace("        \\/ TRUE", "       \\/ TRUE"),
        // the inner list starts right of its second bullet
        nested.replace("/\\ \\/", "/\\  \\/"),
        // the second conjunct is part of the first
        nested.replace("     /\\ \\/", "      /\\ \\/"),
    ];
    for text in &moved {
        assert_ne!(text, nested);
        assert!(!same_module_text(nested, text), "{text}");
        assert!(!same_module_text(text, nested), "{text}");
    }
    // the second arm is read only while it is right of the bullet
    let case = "---- MODULE M ----\nA == /\\ CASE TRUE -> TRUE\n       [] FALSE -> FALSE\n====\n";
    let outside = case.replace("       []", "     []");
    assert!(same_module_text(
        case,
        &case.replace("       []", "      []")
    ));
    assert!(!same_module_text(case, &outside));
}

#[test]
fn tokens_and_line_starts_are_compared() {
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

#[test]
fn added_definitions_leave_the_original_tokens_in_place() {
    let added = |text: &str| {
        definitions_added(BASE, text, &parse("M", text).unwrap())
            .map(|names| names.iter().map(|n| n.to_string()).collect::<Vec<_>>())
    };
    assert_eq!(added(BASE), Some(vec![]));
    let own = "Mine(n) == n + 2\nTwo == 2";
    assert_eq!(
        added(&BASE.replace("Two == 2", own)),
        Some(vec!["Mine".to_owned()])
    );
    let spaced = own.replace("Two ==", "Two  ==");
    assert_eq!(
        added(&BASE.replace("Two == 2", &spaced)),
        Some(vec!["Mine".to_owned()])
    );
    assert_eq!(
        added(
            &BASE
                .replace("Two == 2", own)
                .replace("            /\\ b", "             /\\ b")
        ),
        None
    );
    // a name the original text spells, a changed definition beside an added one, and a token
    // the added definition moves off the start of its line
    assert_eq!(added(&BASE.replace("Two == 2", "b == 1\nTwo == 2")), None);
    assert_eq!(
        added(&BASE.replace("Two == 2", "Mine == 1\nTwo == 3")),
        None
    );
    assert_eq!(added(&BASE.replace("Two == 2", "Mine == 1 Two == 2")), None);
}
