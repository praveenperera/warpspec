//! Each module in `fixtures/` translated as `pcal.trans` does with no options: the rewritten
//! module and `.cfg` must equal `fixtures/expected/<Name>.tla` and `.cfg`, which pcal.trans
//! 1.12 (tla2tools.jar rev 40a7882) wrote, or the error must be `expected/<Name>.err`'s

use std::fs;
use std::path::Path;

use warpspec_pcal::{LineOrigin, Params, build_cfg, join_lines, split_lines, translate_source};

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

/// Every line of a translated module is either a line of the source, each given once and in
/// order, or the translator's, which stands for the algorithm
#[test]
fn a_translated_line_maps_to_its_source() {
    let (mut marked, mut unmarked) = (0, 0);
    for name in [
        "AddedLabels",
        "CMultiProc",
        "FairAlgorithm",
        "OptionsInFile",
        "Renamed",
        "UniFeatures",
    ] {
        let input = fs::read_to_string(fixtures().join(format!("{name}.tla"))).unwrap();
        let expected = fixtures().join(format!("expected/{name}.tla"));
        let retranslated = fs::read_to_string(expected).unwrap();
        for text in [input, retranslated] {
            let source = split_lines(&text);
            let translation = translate_source(&text, &mut Params::default()).unwrap();
            let marker = |line: &&String| {
                let line = line.trim_start();
                line.starts_with("\\* BEGIN TRANSLATION") || line.starts_with("\\* END TRANSLATION")
            };
            let markers = source.iter().filter(marker).count();
            if markers == 0 {
                unmarked += 1;
            } else {
                marked += 1;
            }
            let algorithm = source
                .iter()
                .position(|line| line.contains("--algorithm") || line.contains("--fair"))
                .unwrap()
                + 1;

            let mut kept = Vec::new();
            for (i, line) in translation.lines.iter().enumerate() {
                match translation.source_map.origin(i + 1) {
                    LineOrigin::Algorithm(at) => assert_eq!(at, algorithm, "{name}: {line}"),
                    LineOrigin::Source(at) => {
                        if !marker(&line) {
                            assert_eq!(line, &source[at - 1], "{name}: line {}", i + 1);
                        }
                        kept.push(at);
                    }
                }
            }
            // the only lines of the source with no place are those the new translation replaced
            let begin = source.iter().position(|line| marker(&line));
            let end = source.iter().rposition(|line| marker(&line));
            let want: Vec<usize> = (1..=source.len())
                .filter(|&at| match (begin, end) {
                    (Some(begin), Some(end)) => at <= begin + 1 || at > end,
                    _ => true,
                })
                .collect();
            assert_eq!(kept, want, "{name}");
        }
    }
    assert!(marked > 0 && unmarked > 0, "{marked} {unmarked}");
}
