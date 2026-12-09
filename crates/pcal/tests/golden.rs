//! Each module in `fixtures/` translated as `pcal.trans` does with no options: the rewritten
//! module and `.cfg` must equal `fixtures/expected/<Name>.tla` and `.cfg`, which pcal.trans
//! 1.12 (tla2tools.jar rev 40a7882) wrote, or the error must be `expected/<Name>.err`'s

use std::fs;
use std::path::Path;

use warpspec_pcal::{Params, build_cfg, join_lines, split_lines, translate_source};

fn fixtures() -> std::path::PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures")
}

fn check(name: &str) {
    let dir = fixtures();
    let input = fs::read_to_string(dir.join(format!("{name}.tla"))).unwrap();
    let expected = dir.join("expected");
    let mut params = Params::default();
    match translate_source(&input, &mut params) {
        Ok(t) => {
            let want =
                fs::read_to_string(expected.join(format!("{name}.tla"))).unwrap_or_else(|_| {
                    panic!("{name}: pcal.trans refused it, the port translated it")
                });
            assert_eq!(
                join_lines(&t.lines),
                want,
                "{name}: translated module differs"
            );
            let cfg = build_cfg(None, &params, &t.flags);
            let want_cfg = fs::read_to_string(expected.join(format!("{name}.cfg"))).unwrap();
            assert_eq!(join_lines(&cfg.lines), want_cfg, "{name}: .cfg differs");
        }
        Err(e) => {
            let want = fs::read_to_string(expected.join(format!("{name}.err")))
                .unwrap_or_else(|_| panic!("{name}: the port refused it: {e}"));
            assert_eq!(e.message, want.trim_end(), "{name}: error differs");
        }
    }
}

#[test]
fn uniprocess_statements() {
    check("UniFeatures");
}

#[test]
fn c_syntax_processes_procedures_and_macros() {
    check("CMultiProc");
}

#[test]
fn options_statement_and_stale_translation() {
    check("OptionsInFile");
}

#[test]
fn fair_algorithm_keeps_ignored_checksums() {
    check("FairAlgorithm");
}

#[test]
fn added_labels_use_label_root() {
    check("AddedLabels");
}

#[test]
fn renamed_symbols_are_reported() {
    check("Renamed");
}

#[test]
fn emoji_in_comment_keeps_utf16_columns() {
    // pcal.trans blanks comments one UTF-16 unit at a time, so the bullets after an emoji
    // must stay aligned with the lines below them
    check("EmojiComment");
}

#[test]
fn missing_label_is_an_error() {
    check("MissingLabel");
    let input = fs::read_to_string(fixtures().join("MissingLabel.tla")).unwrap();
    let err = translate_source(&input, &mut Params::default()).unwrap_err();
    assert_eq!(err.kind, warpspec_pcal::ErrorKind::Parse);
}

#[test]
fn translating_twice_is_stable() {
    // a translated module translates to itself, which `warpspec pcal --check` relies on
    for name in ["UniFeatures", "CMultiProc", "OptionsInFile", "Renamed"] {
        let once =
            fs::read_to_string(fixtures().join("expected").join(format!("{name}.tla"))).unwrap();
        let twice = translate_source(&once, &mut Params::default()).unwrap();
        assert_eq!(join_lines(&twice.lines), once, "{name}");
        assert_eq!(split_lines(&once), twice.lines);
    }
}
