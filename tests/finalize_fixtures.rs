//! TLC's finalization fixtures (`tests/fixtures/finalize`, each with TLC's output and exit code
//! at 1, 2 and 4 workers, and the files TLC wrote) through `warpspec tlc` on the interpreter
//! backend: the ALIAS on the printed trace, the worker's counterexample and the POSTCONDITIONs.
//! Each run prints TLC's whole output, exits as TLC does and writes the files TLC writes, or
//! refuses where the interpreter cannot match TLC

#[path = "../crates/interp/tests/support/tlc_out.rs"]
mod tlc_out;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Output;

/// What a run left in its directory beside the spec and cfg: each file's name and contents
type Written = BTreeMap<String, Vec<u8>>;

/// The fixture `name` checked by `warpspec tlc` with `workers` workers on the interpreter, in
/// a copy of its directory, and the files the run wrote there
fn run(name: &str, workers: u32) -> (Output, Written) {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-finalize-{}-{name}-{workers}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a run directory");
    for file in ["R.tla", "R.cfg"] {
        std::fs::copy(tlc_out::fixture(name).join(file), dir.join(file)).expect("copy fixture");
    }
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "tlc",
            "-workers",
            &workers.to_string(),
            "-config",
            "R.cfg",
            "R.tla",
        ])
        .env("WARPSPEC_CPU_BACKEND", "interp")
        .current_dir(&dir)
        .output()
        .expect("run warpspec tlc");
    let written = files_in(&dir, &["R.tla", "R.cfg"]);
    let _ = std::fs::remove_dir_all(Path::new(&dir));
    (out, written)
}

/// The files in `dir` but `skip`, by name, with their contents
fn files_in(dir: &Path, skip: &[&str]) -> Written {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return Written::new();
    };
    entries
        .map(|e| e.expect("an entry").path())
        .filter_map(|p: PathBuf| {
            let name = p.file_name()?.to_string_lossy().into_owned();
            (!skip.contains(&name.as_str()))
                .then(|| (name, std::fs::read(&p).expect("a written file")))
        })
        .collect()
}

/// How `warpspec tlc` answered a fixture beside TLC
#[derive(Debug, PartialEq, Eq)]
enum Answer {
    /// TLC's whole output, exit code and written files
    Same,
    /// A refusal: exit 1, naming what the interpreter does not reproduce
    Refused,
    /// Anything else, with what differed
    Differs(String),
}

/// The fixtures whose evaluation error `warpspec tlc` words otherwise than TLC, with its own
/// message and hint and without the positions of the nested expressions TLC lists. They
/// compare by their prints, printed states, the order of both and the counts, not whole
const ERROR_WORDED: &[&str] = &["boom", "err", "nexterrdeadpost"];

/// How `warpspec tlc` answers the fixture `name` with `workers` workers
fn answer(name: &str, workers: u32) -> Answer {
    let (tlc, exit) = tlc_out::tlc_whole(name, workers);
    let (out, written) = run(name, workers);
    let stdout = String::from_utf8_lossy(&out.stdout);
    let text = format!("{stdout}{}", String::from_utf8_lossy(&out.stderr));
    if out.status.code() == Some(1)
        && (text.contains("unsupported by the interpreter")
            || (text.contains("Error: POSTCONDITION ") && text.contains("check it with TLC")))
    {
        return Answer::Refused;
    }
    let same_output = match ERROR_WORDED.contains(&name) {
        false => {
            let (ours, theirs) = (tlc_out::whole(&stdout), tlc_out::whole(&tlc));
            (ours == theirs)
                .then_some(())
                .ok_or(format!("{ours:#?}\nTLC's\n{theirs:#?}"))
        }
        true => {
            let (ours, theirs) = (tlc_out::read(&stdout), tlc_out::read(&tlc));
            let same = (&ours.prints, &ours.states, &ours.order, ours.counts)
                == (&theirs.prints, &theirs.states, &theirs.order, theirs.counts);
            same.then_some(())
                .ok_or(format!("{ours:#?}\nTLC's\n{theirs:#?}"))
        }
    };
    let files = files_in(&tlc_out::fixture(name).join("files"), &[]);
    if out.status.code() != Some(exit) {
        Answer::Differs(format!(
            "exit {:?}, TLC's {exit}: {text}",
            out.status.code()
        ))
    } else if let Err(why) = same_output {
        Answer::Differs(format!("stdout\n{why}"))
    } else if written != files {
        let names = |w: &Written| w.keys().cloned().collect::<Vec<_>>();
        Answer::Differs(format!(
            "wrote {:?}, TLC wrote {:?}",
            names(&written),
            names(&files)
        ))
    } else {
        Answer::Same
    }
}

/// Every finalization fixture
fn fixtures() -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(tlc_out::fixture(""))
        .expect("the fixtures")
        .map(|e| {
            e.expect("an entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    names.sort();
    names
}

/// The fixtures the interpreter finalizes as TLC does with one worker. It refuses the rest
const MATCHED: &[&str] = &[
    "aliasappend",
    "aliasappendpass",
    "aliasenabledlevel",
    "aliasprint",
    "aliasprintnopost",
    "boom",
    "dead",
    "default",
    "dp",
    "empty",
    "emptyCx",
    "err",
    "exit",
    "fail",
    "failingconstpostw",
    "failprint",
    "first",
    "framesone",
    "init",
    "lateconstant",
    "live",
    "long2",
    "never",
    "nexterrdeadpost",
    "noninitdead",
    "ok",
    "once",
    "order2",
    "order3",
    "ordering",
    "pair",
    "passmissingalias",
    "passmissingpost",
    "pick",
    "picked",
    "postmultiline",
    "postnamedassume",
    "recover",
    "repeated",
    "storedorder",
    "storedview",
    "totals",
    "twopost",
    "viol",
];

/// The fixtures it finalizes as TLC does with 2 and with 4 workers, where a worker's failure
/// leaves TLC's totals to the race between its workers. It refuses the rest
const MATCHED_PARALLEL: &[&str] = &[
    "aliasappend",
    "aliasappendpass",
    "aliasenabledlevel",
    "aliasprint",
    "aliasprintnopost",
    "boom",
    "dp",
    "empty",
    "emptyCx",
    "err",
    "exit",
    "fail",
    "failingconstpostw",
    "failprint",
    "first",
    "framesone",
    "init",
    "lateconstant",
    "live",
    "never",
    "noninitdead",
    "ok",
    "order3",
    "pair",
    "passmissingalias",
    "passmissingpost",
    "storedorder",
    "storedview",
    "twopost",
    "viol",
];

#[test]
fn each_fixture_prints_tlcs_whole_output_or_refuses() {
    for (workers, matched) in [(1, MATCHED), (2, MATCHED_PARALLEL), (4, MATCHED_PARALLEL)] {
        let (mut same, mut wrong) = (Vec::new(), Vec::new());
        for name in fixtures() {
            match answer(&name, workers) {
                Answer::Same => same.push(name),
                Answer::Refused => {}
                Answer::Differs(why) => wrong.push(format!("{name}: {why}")),
            }
        }
        assert!(wrong.is_empty(), "{workers} workers: {wrong:#?}");
        assert_eq!(same, matched, "{workers} workers");
    }
}

/// A finalizer that stops the check once the search is done leaves no part of the answer on
/// disk: the state dump the search wrote stays staged and goes with the stop. TLC ends this
/// check, a POSTCONDITION it refuses as a constant after an initial state's failure, with exit
/// 151, which the interpreter does not reproduce
#[test]
fn a_finalizer_that_stops_the_check_leaves_no_dump() {
    let dir = std::env::temp_dir().join(format!("warpspec-finalize-dump-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a run directory");
    std::fs::write(
        dir.join("R.tla"),
        "---- MODULE R ----\nVARIABLE x\nInit == x = 0\nNext == x' = x\nInv == x # 0\n\
         Post == TRUE\n====\n",
    )
    .expect("write the spec");
    std::fs::write(
        dir.join("R.cfg"),
        "INIT Init\nNEXT Next\nINVARIANT Inv\nPOSTCONDITION Post\n",
    )
    .expect("write the cfg");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args([
            "tlc", "-workers", "1", "-dump", "states", "-config", "R.cfg", "R.tla",
        ])
        .env("WARPSPEC_CPU_BACKEND", "interp")
        .current_dir(&dir)
        .output()
        .expect("run warpspec tlc");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let left: Vec<String> = std::fs::read_dir(&dir)
        .expect("the run directory")
        .map(|e| {
            e.expect("an entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .filter(|n| n != "R.tla" && n != "R.cfg")
        .collect();
    let _ = std::fs::remove_dir_all(&dir);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(
        text.contains("a POSTCONDITION Post TLC cannot resolve"),
        "{text}"
    );
    // no violation or trace beside the stop
    assert!(!text.contains("is violated"), "{text}");
    assert_eq!(left, Vec::<String>::new(), "{text}");
}

/// Runs `warpspec tlc` on an inline spec and cfg on the interpreter backend
fn run_inline(tag: &str, spec: &str, cfg: &str) -> Output {
    let dir = std::env::temp_dir().join(format!(
        "warpspec-finalize-inline-{}-{tag}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a run directory");
    std::fs::write(dir.join("R.tla"), spec).expect("write the spec");
    std::fs::write(dir.join("R.cfg"), cfg).expect("write the cfg");
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_warpspec"))
        .args(["tlc", "-workers", "1", "-config", "R.cfg", "R.tla"])
        .env("WARPSPEC_CPU_BACKEND", "interp")
        .current_dir(&dir)
        .output()
        .expect("run warpspec tlc");
    let _ = std::fs::remove_dir_all(&dir);
    out
}

/// In TLC, prefix recovery prints land between `Error: Deadlock reached.` and
/// `Error: The behavior up to this point is:`, State 1's ALIAS prints land after
/// `Error: The behavior up to this point is:`, and this layout holds whether or not
/// the cfg names an ALIAS or POSTCONDITION
#[test]
fn tlc_cli_places_recovery_and_alias_prints_around_behavior_header() {
    let spec = "\
---- MODULE R ----
EXTENDS Naturals, TLC
VARIABLES x
Init == x = 0
Next == x < 2 /\\ PrintT(<<\"next\", x>>) /\\ x' = x + 1
P == TRUE
Al == [x |-> x, t |-> PrintT(<<\"alias\", x>>)]
====
";
    let key_lines = |stdout: &str| -> Vec<String> {
        stdout
            .lines()
            .filter(|l| {
                l.starts_with("Error: Deadlock reached.")
                    || l.starts_with("Error: The behavior up to this point is:")
                    || l.starts_with("State ")
                    || l.starts_with("<<\"next\"")
                    || l.starts_with("<<\"alias\"")
            })
            .map(|l| {
                if let Some(rest) = l.strip_prefix("State ") {
                    format!("State {}", rest.split(':').next().unwrap_or(""))
                } else {
                    l.to_string()
                }
            })
            .collect()
    };

    // no ALIAS, no POSTCONDITION
    let plain = run_inline("plain_order", spec, "INIT Init\nNEXT Next\n");
    assert_eq!(plain.status.code(), Some(11));
    assert_eq!(
        key_lines(&String::from_utf8_lossy(&plain.stdout)),
        [
            "<<\"next\", 0>>",
            "<<\"next\", 1>>",
            "Error: Deadlock reached.",
            "<<\"next\", 0>>",
            "Error: The behavior up to this point is:",
            "State 1",
            "State 2",
            "<<\"next\", 1>>",
            "State 3",
            "<<\"next\", 0>>",
            "<<\"next\", 1>>",
        ]
    );

    // POSTCONDITION (worker swallows constant POSTCONDITION on deadlock -> exit 11)
    let post = run_inline(
        "post_order",
        spec,
        "INIT Init\nNEXT Next\nPOSTCONDITION P\n",
    );
    assert_eq!(post.status.code(), Some(11));
    assert_eq!(
        key_lines(&String::from_utf8_lossy(&post.stdout)),
        [
            "<<\"next\", 0>>",
            "<<\"next\", 1>>",
            "Error: Deadlock reached.",
            "<<\"next\", 0>>",
            "Error: The behavior up to this point is:",
            "State 1",
            "State 2",
            "<<\"next\", 1>>",
            "State 3",
            "<<\"next\", 0>>",
            "<<\"next\", 1>>",
        ]
    );

    // printing ALIAS: prefix recovery before 2121, State 1 ALIAS after 2121
    let aliased = run_inline("alias_order", spec, "INIT Init\nNEXT Next\nALIAS Al\n");
    assert_eq!(aliased.status.code(), Some(11));
    assert_eq!(
        key_lines(&String::from_utf8_lossy(&aliased.stdout)),
        [
            "<<\"next\", 0>>",
            "<<\"next\", 1>>",
            "Error: Deadlock reached.",
            "<<\"next\", 0>>",
            "Error: The behavior up to this point is:",
            "<<\"alias\", 0>>",
            "State 1",
            "<<\"alias\", 1>>",
            "State 2",
            "<<\"next\", 1>>",
            "<<\"alias\", 2>>",
            "State 3",
            "<<\"next\", 0>>",
            "<<\"next\", 1>>",
            "<<\"alias\", 0>>",
            "<<\"alias\", 1>>",
            "<<\"alias\", 2>>",
        ]
    );
}

/// Bare numeral and string definitions stay unfolded (`POSTCONDITION` exits 10 with TLC's
/// non-boolean error, `SPECIFICATION` conjunct exits 151), while folded expressions (`-3`,
/// `1 + 2`, `TRUE`, `K_ref == K_num`) reject POSTCONDITION with TLC 2233 (exit 255)
#[test]
fn tlc_cli_bare_literal_postconditions_match_tlc_exit_codes() {
    let spec = "\
---- MODULE R ----
EXTENDS Integers, TLC
VARIABLES x
Init == x = 0
Next == UNCHANGED x
K_num == 3
K_str == \"s\"
K_neg == -3
K_add == 1 + 2
K_ref == K_num
SpecNum == K_num /\\ Init /\\ [][Next]_x
====
";
    for name in ["K_num", "K_str"] {
        let out = run_inline(
            &format!("lit_post_{name}"),
            spec,
            &format!("INIT Init\nNEXT Next\nPOSTCONDITION {name}\n"),
        );
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.status.code(), Some(10), "{name}: {text}");
        assert!(text.contains("expected a boolean"), "{name}: {text}");
    }
    for name in ["K_neg", "K_add", "K_ref"] {
        let out = run_inline(
            &format!("folded_post_{name}"),
            spec,
            &format!("INIT Init\nNEXT Next\nPOSTCONDITION {name}\n"),
        );
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(out.status.code(), Some(255), "{name}: {text}");
        assert!(
            text.contains(&format!("The post condition {name} cannot be a constant.")),
            "{name}: {text}"
        );
    }
    let spec_num = run_inline("spec_num", spec, "SPECIFICATION SpecNum\n");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&spec_num.stdout),
        String::from_utf8_lossy(&spec_num.stderr)
    );
    assert_eq!(spec_num.status.code(), Some(151), "{text}");
    assert!(
        text.contains("The operator K_num, which equals 3,")
            && text.contains("cannot be used as a spec"),
        "{text}"
    );
}
