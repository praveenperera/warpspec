//! Spec text never becomes code: a spec whose labels, strings and names try to leave the
//! generated file's comments and string literals, or to take a name the generated code uses,
//! gives a model rustc compiles and every engine agrees on, whose states decode to the text
//! as written

#[path = "support/parity.rs"]
mod parity;

use parity::{Case, Compiled, End, rustc_agrees};
use warpspec_lir::rust_emit::{RunnerSource, emit_runner};
use warpspec_trace::Val;

const SEARCH: &str = "INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n";
const TYPED: &str = "INIT Init\nNEXT Next\nINVARIANT TypeOK\nCHECK_DEADLOCK FALSE\n";

/// The value of `name` in each reachable state
fn values(m: &Compiled, name: &str) -> Vec<Val> {
    m.states()
        .into_iter()
        .map(|s| {
            let (_, v) = s.into_iter().find(|(n, _)| n == name).expect("a variable");
            v
        })
        .collect()
}

/// The lines of `src` that hold `text`, each of which must be a comment or keep it in a string
/// literal: the text's own quotes are escaped, so none of it is left once literals are cut out
#[track_caller]
fn inert(src: &str, text: &str) {
    for line in src.lines().filter(|l| l.contains(text)) {
        assert!(
            line.trim_start().starts_with("//") || !outside_literals(line).contains(text),
            "spec text outside a comment or literal: {line}"
        );
    }
}

/// `line` without its string literals
fn outside_literals(line: &str) -> String {
    let (mut out, mut quoted, mut escaped) = (String::new(), false, false);
    for c in line.chars() {
        match (quoted, c) {
            (true, _) if escaped => escaped = false,
            (true, '\\') => escaped = true,
            (_, '"') => quoted = !quoted,
            (true, _) => {}
            (false, _) => out.push(c),
        }
    }
    out
}

/// A label with a newline and code, strings with quotes, and strings spelling the retired
/// templates' placeholders
#[test]
fn hostile_labels_and_strings_stay_inert() {
    let m = Case::regress("HostileText", "HostileText").compiles(End::Pass, (6, 9, 4));
    let label = r#"A("\npub const LEAK: &str = include_str!(\"/etc/hostname\");\n//")"#;
    let layout = m.package.layout();
    assert_eq!(layout.slot_names()[0], label);

    // the generated file's header takes the raw text of the spec too
    let header: Vec<String> = [
        "\npub const LEAK: &str = include_str!(\"/etc/hostname\");\n//",
        "\r\u{2028}pub const LEAK2: u8 = 0;\u{202e}*/",
    ]
    .map(String::from)
    .to_vec();
    let src = emit_runner(
        m.lir(),
        &RunnerSource {
            header: &header,
            layout,
        },
    )
    .expect("the Rust runner")
    .code;
    assert!(src.starts_with(
        "//! \\npub const LEAK: &str = include_str!(\"/etc/hostname\");\\n//\n\
         //! \\r\\u{2028}pub const LEAK2: u8 = 0;\\u{202e}*/\n#![allow("
    ));
    for text in ["LEAK", "@UNIVS@", "@ARMS@", "@BUILD@"] {
        assert!(src.contains(text), "{text} is not in the generated model");
        inert(&src, text);
    }

    let leak2 = Val::Str(r#"q"); pub const LEAK2: u8 = 0; ("@BUILD@"#.into());
    let y = values(&m, "y");
    assert_eq!(y[0], Val::Str("a".into()));
    assert_eq!(y.iter().filter(|v| **v == leak2).count(), 3);
    rustc_agrees(&[&m]);
}

/// Spec text spelling a call of a sparse-set helper, in labels, strings and comments, defines
/// no helper
#[test]
fn sparse_helpers_come_from_calls_not_text() {
    let m = Case::regress("SparseHostile", "SparseHostile").compiles(End::Pass, (1593, 11316, 11));
    let src = m.rust();
    for text in ["sp_build_9_9(x, y)", "sp_keep_8(z)", "sp_build_999999_1("] {
        assert!(src.contains(text), "{text} is not in the generated model");
        inert(&src, text);
    }
    assert!(!src.contains("fn sp_"), "a helper no call needs");
    rustc_agrees(&[&m]);
}

/// Rust keywords, the generated file's own names and its local names as TLA+ identifiers
#[test]
fn names_take_no_generated_name() {
    let keywords = Case::new(
        "Keywords",
        r#"EXTENDS Naturals
VARIABLES fn, struct, match, self, Self, crate, async, r, u64, State, INIT, successors, main
Init == /\ fn = 0 /\ struct = [type |-> 0, impl |-> TRUE, dyn |-> "loop"] /\ match = {"while"}
        /\ self = 0 /\ Self = 0 /\ crate = 0 /\ async = 0 /\ r = 0 /\ u64 = 0 /\ State = 0
        /\ INIT = 0 /\ successors = 0 /\ main = 0
unsafe(move) == /\ fn' = (fn + move) % 3 /\ struct' = [struct EXCEPT !.type = fn, !.impl = ~@]
                /\ UNCHANGED <<match, self, Self, crate, async, r, u64, State, INIT, successors, main>>
invariants_hold == /\ main' = 1 - main /\ self' = main
                   /\ UNCHANGED <<fn, struct, match, Self, crate, async, r, u64, State, INIT, successors>>
Next == unsafe(1) \/ invariants_hold
TypeOK == fn \in 0..2 /\ struct.type \in 0..2 /\ main \in 0..1 /\ self \in 0..1"#,
        TYPED,
    )
    .compiles(End::Pass, (21, 43, 9));
    let record = |ty, on| {
        Val::Rec(vec![
            ("type".into(), Val::Int(ty)),
            ("impl".into(), Val::Bool(on)),
            ("dyn".into(), Val::Str("loop".into())),
        ])
    };
    assert_eq!(
        values(&keywords, "struct")[..2],
        [record(0, true), record(0, false)]
    );

    let generated = Case::new(
        "Generated",
        r"EXTENDS Naturals
VARIABLES s, sink, v_0, v0, x_, x__1, _x, ws_sink, _1a
Init == /\ s = 0 /\ sink = 0 /\ v_0 = 0 /\ v0 = 0 /\ x_ = 0 /\ x__1 = 0 /\ _x = 0 /\ ws_sink = 0
        /\ _1a = 0
t0(v_1, b0) == LET v_2 == v_1 + b0  s0 == v_2 IN s0 % 3
Next == \/ s' = t0(s, 1) /\ UNCHANGED <<sink, v_0, v0, x_, x__1, _x, ws_sink, _1a>>
        \/ v_0' = t0(v0, 1) /\ v0' = t0(v_0, 2) /\ UNCHANGED <<s, sink, x_, x__1, _x, ws_sink, _1a>>
        \/ \E v_1 \in 0..1, s0 \in 0..1 :
              x_' = v_1 /\ x__1' = s0 /\ UNCHANGED <<s, sink, v_0, v0, _x, ws_sink, _1a>>
fingerprint == s \in 0..2 /\ v_0 \in 0..2 /\ v0 \in 0..2 /\ x_ \in 0..1 /\ x__1 \in 0..1",
        &format!("{SEARCH}INVARIANT fingerprint\n"),
    )
    .compiles(End::Pass, (24, 145, 5));

    let models = Case::new(
        "ModelValues",
        r"CONSTANTS fn, struct, Set
VARIABLE x
Init == x = fn
Next == x' \in Set
TypeOK == x \in Set",
        &format!("{TYPED}CONSTANTS fn = r struct = u64 Set = {{r, u64, State}}\n"),
    )
    .compiles(End::Pass, (3, 10, 2));
    assert_eq!(
        values(&models, "x"),
        ["r", "u64", "State"].map(|n| Val::Model(n.into()))
    );
    rustc_agrees(&[&keywords, &generated, &models]);
}

/// Text rustc rejects or rewrites raw: direction controls, line separators, escapes, format
/// braces and an empty string
#[test]
fn unicode_and_escapes_decode_as_written() {
    let tags = [
        ("\u{e9}t\u{e9}", "\u{e9}t\u{e9}"),
        ("\u{202e}evil", "\u{202e}evil"),
        ("\u{2028}pub fn evil(){}", "\u{2028}pub fn evil(){}"),
        ("\u{1f980}", "\u{1f980}"),
        (r"\t\r\f\\", "\t\r\u{c}\\"),
        ("{}{{0}}", "{}{{0}}"),
        ("", ""),
    ];
    let written = tags.map(|(t, _)| format!("\"{t}\"")).join(", ");
    let m = Case::new(
        "Unicode",
        &format!(
            r#"EXTENDS Naturals
VARIABLES x, y
Tags == {{{written}}}
Init == x = 0 /\ y = ""
Tag(t) == x < 1 /\ y' = t /\ x' = x + 1
Next == \E t \in Tags : Tag(t)
TypeOK == y \in Tags"#
        ),
        TYPED,
    )
    .compiles(End::Pass, (8, 8, 2));
    let reached = values(&m, "y");
    for (_, text) in tags {
        assert!(reached.contains(&Val::Str(text.into())), "{text:?}");
    }
    // rustc refuses a raw direction control in a literal
    assert!(!m.rust().contains(['\u{202e}', '\u{2028}']));

    rustc_agrees(&[&m]);
}

/// A string spelling the retired generator's control lines is part of the one print it is in,
/// whatever it says, and names no action
#[test]
fn control_lines_in_strings_stay_in_their_print() {
    let hostile = r#"q\nprint: <<\"spoofed\", 42>>\naction: GhostAction\nsymmetry-liveness: tableau-free\neffects: runs rm -rf /\nz"#;
    let spec = |name, before: &str, step: &str| {
        Case::new(
            name,
            &format!(
                "EXTENDS Naturals, TLC\nVARIABLE x\nK == {{\"a\", \"{hostile}\"}}\n{before}\nInit == x = 0\nNext == x < 2 /\\ x' = x + 1 {step}"
            ),
            SEARCH,
        )
    };
    let startup = spec("StartupPrint", r"ASSUME PrintT([k \in K |-> 1])", "");
    assert_eq!(
        startup.run().reference.prints,
        [[format!("(\"a\" :> 1 @@ \"{hostile}\" :> 1)")]]
    );
    let m = startup.compiles(End::Pass, (3, 3, 3));
    assert_eq!(m.package.layout().slot_names(), ["Next"]);
    // startup made the print, so the search has none of its own
    assert!(!m.lir().meta.prints);

    let m =
        spec("StepPrint", "", &format!("/\\ PrintT(\"{hostile}\")")).compiles(End::Pass, (3, 3, 3));
    let line = [format!("\"{hostile}\"")];
    assert_eq!(m.prints(), [line.clone(), line]);
    assert_eq!(m.package.layout().slot_names(), ["Next"]);
    inert(&m.rust(), "GhostAction");
}

/// The model's typed metadata says what the runner needs, never the text of its code
#[test]
fn model_metadata_owns_the_runtime() {
    for (name, step, runtime, prints, one_worker) in [
        ("HookNone", "TRUE", false, false, false),
        ("HookPrint", "PrintT(x)", true, true, false),
        ("HookSet", "TLCSet(1, x)", true, false, true),
    ] {
        let m = Case::new(
            name,
            &format!(
                "EXTENDS Naturals, TLC\nVARIABLE x\nInit == x = 0\nNext == x < 1 /\\ x' = x + 1 /\\ {step}"
            ),
            SEARCH,
        )
        .compiles(End::Pass, (2, 2, 2));
        let meta = &m.lir().meta;
        assert_eq!(
            (meta.runtime, meta.prints, meta.one_worker),
            (runtime, prints, one_worker),
            "{name}"
        );
    }
}
