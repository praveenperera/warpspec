//! TLC orders strings, model values and record fields by when it interned each name
//! (`UniqueString.compareTo`): the cfg's model values in their cfg order, then the spec's
//! names as they appear, not by their text. That order decides which member of a SYMMETRY
//! orbit TLC keeps, the state a search meets first, `CHOOSE`, and how TLC prints sets and
//! records in a trace, `ToString` and `ToJson`. Strings TLC's startup makes rank after the
//! names it read, in the order it made them, and a record TLC has not yet normalized prints
//! its fields in the order the spec wrote them. Each case holds TLC 2026.11.28's answer
//! (`-workers 1`) on both CPU backends under exact, `--compact` and `--spill` storage

use std::path::Path;

use serde_json::Value;

use crate::gen_error_class::{
    Answer, Decline, EVERY_BACKEND, check_every_mode, forced, forced_run,
};
use crate::harness::{AUTO_COLD, counts, json, warpspec};
use crate::support::{arg, check, check_all_modes, write_spec};

/// The cfg lists `zb, ya, xc`, an order neither their text nor the spec's `{xc, zb, ya}`
/// follows
const SYM: &str = "---- MODULE SymCfgOrder ----
EXTENDS TLC
CONSTANTS zb, ya, xc, None
Procs == {xc, zb, ya}
VARIABLE x
Init == x = None
Next == x = None /\\ \\E p \\in Procs : x' = p
Perms == Permutations(Procs)
NotYa == x # ya
NotXc == x # xc
NotZb == x # zb
====
";

fn sym_cfg(inv: &str) -> String {
    format!(
        "CONSTANTS zb = zb ya = ya xc = xc None = None\nINIT Init\nNEXT Next\nINVARIANT {inv}\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n"
    )
}

/// The values variable `var` takes along the trace, as TLC prints them
fn trace_of(v: &Value, var: &str) -> Vec<String> {
    v["trace"]
        .as_array()
        .unwrap_or_else(|| panic!("a trace: {v}"))
        .iter()
        .map(|s| {
            s["tla"][var]
                .as_str()
                .unwrap_or_else(|| panic!("{var} in {s}"))
                .to_string()
        })
        .collect()
}

/// TLC ranges over `Procs` in the cfg's order, so `x = zb` is the orbit's member it keeps:
/// NotYa and NotXc hold (2 distinct of 4 generated states, depth 2), and NotZb fails on
/// `<<None, zb>>` (2 generated). Ordered by text, `x = xc` came first and NotXc failed
#[test]
fn symmetry_keeps_the_orbit_member_the_cfg_order_reaches_first() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for inv in ["NotYa", "NotXc"] {
        check_all_modes(
            dir.path(),
            "SymCfgOrder",
            SYM,
            &sym_cfg(inv),
            |at, code, v| {
                assert_eq!(code, Some(0), "{inv} {at}: {v}");
                assert_eq!(counts(v), (2, 4, 2), "{inv} {at}: {v}");
            },
        );
    }
    check_all_modes(
        dir.path(),
        "SymCfgOrder",
        SYM,
        &sym_cfg("NotZb"),
        |at, code, v| {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "NotZb", "{at}: {v}");
            assert_eq!(trace_of(v, "x"), ["None", "zb"], "{at}: {v}");
        },
    );
}

/// A record's fields, a set's strings and `CHOOSE` all follow when TLC interned each name:
/// `zed` before `abc` and `"zz1"` before `"aa1"`, as the spec first writes them. Each ASSUME
/// holds in TLC (`ToString` and `ToJson` of a constant definition, which TLC normalizes, and
/// `SetToSeq`), and Inv fails on the second state, which TLC prints as
/// `r = [zed |-> 2, abc |-> 0]`, `s = {"zz1", "aa1"}` and `m = zb` (3 states generated)
const NAMES: &str = "---- MODULE NameOrder ----
EXTENDS TLC, Json, SequencesExt
CONSTANTS zb, ya
VARIABLES r, s, m
R == [zed |-> 1, abc |-> 2]
ASSUME ToString(R) = \"[zed |-> 1, abc |-> 2]\"
ASSUME ToJson(R) = \"{\\\"zed\\\":1,\\\"abc\\\":2}\"
ASSUME ToJson({\"zz1\", \"aa1\"}) = \"[\\\"zz1\\\",\\\"aa1\\\"]\"
ASSUME (CHOOSE p \\in {\"aa1\", \"zz1\"} : TRUE) = \"zz1\"
ASSUME (CHOOSE p \\in {ya, zb} : TRUE) = zb
ASSUME SetToSeq({\"aa1\", \"zz1\"}) = <<\"zz1\", \"aa1\">>
Init == r = [zed |-> 0, abc |-> 0] /\\ s = {\"aa1\"} /\\ m = ya
Next == /\\ r.zed = 0
        /\\ \\E z \\in {0, 1}, a \\in {0, 1} : r' = [abc |-> a, zed |-> z + 1]
        /\\ s' = s \\cup {\"zz1\"}
        /\\ m' = CHOOSE p \\in {ya, zb} : TRUE
Inv == r.zed < 2
====
";

#[test]
fn strings_fields_and_choose_follow_tlcs_intern_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg =
        "CONSTANTS zb = zb ya = ya\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    check_all_modes(dir.path(), "NameOrder", NAMES, cfg, |at, code, v| {
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
        assert_eq!(
            trace_of(v, "r"),
            ["[zed |-> 0, abc |-> 0]", "[zed |-> 2, abc |-> 0]"],
            "{at}: {v}"
        );
        assert_eq!(
            trace_of(v, "s"),
            ["{\"aa1\"}", "{\"zz1\", \"aa1\"}"],
            "{at}: {v}"
        );
        assert_eq!(trace_of(v, "m"), ["ya", "zb"], "{at}: {v}");
    });
}

/// TLC lists `[zed : {1, 2}, abc : {1, 2}]` comparing `zed` first, as it interned it first,
/// so the second record it ranges over is `[zed |-> 1, abc |-> 2]` and NoAbc2 is the
/// invariant it names (3 states generated); comparing `abc` first reaches `zed |-> 2` and
/// names NoZed2
#[test]
fn record_fields_decide_which_invariant_breaks_first() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = "---- MODULE RecFieldOrder ----
VARIABLES x, y
Init == x = 0 /\\ y = [zed |-> 1, abc |-> 1]
Next == x = 0 /\\ x' = 1 /\\ \\E r \\in [zed : {1, 2}, abc : {1, 2}] : y' = r
NoAbc2 == y.abc # 2
NoZed2 == y.zed # 2
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT NoZed2 NoAbc2\nCHECK_DEADLOCK FALSE\n";
    check_all_modes(dir.path(), "RecFieldOrder", tla, cfg, |at, code, v| {
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "NoAbc2", "{at}: {v}");
        assert_eq!(
            trace_of(v, "y"),
            ["[zed |-> 1, abc |-> 1]", "[zed |-> 1, abc |-> 2]"],
            "{at}: {v}"
        );
    });
}

/// TLC holds a record with its fields in the order its constructor writes them until it
/// normalizes the record, so `ToString`, `ToJson` and `ToJsonObject` of a record built right
/// there, also as an operator's body or inside a tuple or record built there, list `alpha`
/// first though `Seed` interned `zeta` first; a constant definition TLC computed at startup
/// is normalized, and lists `zeta` first, as `PrintT` lists any record. TLC 2026.11.28
const FRESH_HEAD: &str = "EXTENDS TLC, Json
Seed == [zeta |-> 0, alpha |-> 0]
Mk(a) == [alpha |-> a, zeta |-> 2]
R == [alpha |-> 1, zeta |-> 2]
";

fn prints(v: &Value) -> Vec<String> {
    v["prints"]
        .as_array()
        .unwrap_or_else(|| panic!("prints: {v}"))
        .iter()
        .map(|p| p.as_str().expect("a print").to_string())
        .collect()
}

fn fresh_spec(name: &str, body: &str) -> String {
    format!("---- MODULE {name} ----\n{FRESH_HEAD}{body}====\n")
}

#[test]
fn fresh_records_print_as_built_until_tlc_normalizes_them() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    // `#` against the order written: TLC finds the initial state violates it
    let miss = fresh_spec(
        "FreshJsonMiss",
        "VARIABLE x
Init == x = ToJson([alpha |-> 1, zeta |-> 2])
Next == UNCHANGED x
Inv == x # \"{\\\"alpha\\\":1,\\\"zeta\\\":2}\"
",
    );
    check_every_mode(dir.path(), "FreshJsonMiss", &miss, cfg, |at, code, v| {
        if forced_run(at) {
            Decline::JavaMethod("Json!ToJson").assert(at, code, v);
            return;
        }
        Answer::initial(12, &["x = \"{\\\"alpha\\\":1,\\\"zeta\\\":2}\""]).assert(at, code, v);
        assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
    });
    // each holds in TLC: 2 states generated, 1 distinct, depth 1
    let json = Decline::JavaMethod("Json!ToJson");
    for (name, why, init, expect) in [
        (
            "FreshJson",
            json,
            "ToJson([alpha |-> 1, zeta |-> 2])",
            "\"{\\\"alpha\\\":1,\\\"zeta\\\":2}\"",
        ),
        (
            "FreshString",
            Decline::ToString,
            "ToString([alpha |-> 1, zeta |-> 2])",
            "\"[alpha |-> 1, zeta |-> 2]\"",
        ),
        (
            "FreshObject",
            Decline::JavaMethod("Json!ToJsonObject"),
            "ToJsonObject([alpha |-> 1, zeta |-> 2])",
            "\"{\\\"alpha\\\":1,\\\"zeta\\\":2}\"",
        ),
        (
            "NormalizedJson",
            json,
            "ToJson(R)",
            "\"{\\\"zeta\\\":2,\\\"alpha\\\":1}\"",
        ),
        (
            "FreshOperator",
            Decline::ToString,
            "ToString(Mk(1))",
            "\"[alpha |-> 1, zeta |-> 2]\"",
        ),
        (
            "FreshNested",
            json,
            "ToJson(<<[alpha |-> 1, zeta |-> 2], R, [n |-> [alpha |-> 1, zeta |-> 2]]>>)",
            "\"[{\\\"alpha\\\":1,\\\"zeta\\\":2},{\\\"zeta\\\":2,\\\"alpha\\\":1},{\\\"n\\\":{\\\"alpha\\\":1,\\\"zeta\\\":2}}]\"",
        ),
    ] {
        let tla = fresh_spec(
            name,
            &format!("VARIABLE x\nInit == x = {init}\nNext == UNCHANGED x\nInv == x = {expect}\n"),
        );
        check_every_mode(dir.path(), name, &tla, cfg, |at, code, v| {
            if forced_run(at) {
                why.assert(at, code, v);
                return;
            }
            Answer::new(0, (1, 2, 1)).assert(at, code, v);
        });
    }
    // `PrintT` deep-normalizes a copy before it prints, as TLC prints
    // `[zeta |-> 2, alpha |-> 1]`
    let printed = fresh_spec(
        "FreshPrintT",
        "ASSUME PrintT([alpha |-> 1, zeta |-> 2])
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == TRUE
",
    );
    check_all_modes(dir.path(), "FreshPrintT", &printed, cfg, |at, code, v| {
        assert_eq!(code, Some(0), "{at}: {v}");
        assert_eq!(prints(v), ["[zeta |-> 2, alpha |-> 1]"], "{at}: {v}");
    });
}

/// A LET name TLC holds lazily may be normalized before `ToString` reads it, so where a
/// record with its fields is built out of TLC's order the compiled search declines rather than
/// guess. TLC prints `[alpha |-> 1, zeta |-> 2]` here, its LET value never compared
#[test]
fn a_record_held_either_way_stops_the_check() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let tla = fresh_spec(
        "FreshLet",
        "VARIABLE x
Init == x = LET r == [alpha |-> 1, zeta |-> 2] IN ToString(r)
Next == UNCHANGED x
Inv == x = \"[alpha |-> 1, zeta |-> 2]\"
",
    );
    check_every_mode(dir.path(), "FreshLet", &tla, cfg, |at, code, v| {
        if !forced_run(at) {
            // tier-0 interpreter preserves TLC's written record order and matches TLC directly
            Answer::new(0, (1, 2, 1)).assert(at, code, v);
        } else {
            Decline::ToString.assert(at, code, v);
        }
    });
}

/// TLC interns a string its startup makes as it makes it, after the names it read and in
/// the order it computes the constant definitions (module order), whatever order Init uses
/// them in, or if it uses none: `"zz"` before `"aa"` in a set's trace, a function's fields
/// and a sparse set's members. TLC 2026.11.28
const MADE_HEAD: &str = "EXTENDS Naturals, FiniteSets, Sequences, TLC
ZZ == \"z\" \\o \"z\"
AA == \"a\" \\o \"a\"
";

#[test]
fn strings_the_startup_makes_take_tlcs_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    for (name, init, inv, var, shown) in [
        (
            "MadeTrace",
            "x = {ZZ, AA}",
            "x = {}",
            "x",
            "{\"zz\", \"aa\"}",
        ),
        (
            "MadeFields",
            "x = [k \\in {ZZ, AA} |-> 1]",
            "DOMAIN x = {}",
            "x",
            "[zz |-> 1, aa |-> 1]",
        ),
        (
            "MadeUseOrder",
            "y = AA /\\ x = {AA, ZZ}",
            "x = {}",
            "x",
            "{\"zz\", \"aa\"}",
        ),
        // TLC computes ZZ and AA at startup though Init never uses them, so the strings Init
        // makes take the ranks they took there
        (
            "MadeUnused",
            "x = {\"a\" \\o \"a\", \"z\" \\o \"z\"}",
            "x = {}",
            "x",
            "{\"zz\", \"aa\"}",
        ),
    ] {
        let vars = if name == "MadeUseOrder" { "y, x" } else { "x" };
        let tla = format!(
            "---- MODULE {name} ----\n{MADE_HEAD}VARIABLES {vars}\nInit == {init}\nNext == UNCHANGED <<{vars}>>\nInv == {inv}\n====\n"
        );
        check_all_modes(dir.path(), name, &tla, cfg, |at, code, v| {
            assert_eq!(code, Some(12), "{at}: {v}");
            assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
            assert_eq!(trace_of(v, var), [shown], "{at}: {v}");
        });
    }
    // TLC lists `<<"zz", 0>>` first in the sparse set `s`, so Pick takes it as `x` and both
    // states print `s` in that order
    let sparse = "---- MODULE SparseMade ----
EXTENDS Naturals, FiniteSets, Sequences
ZZ == \"z\" \\o \"z\"
AA == \"a\" \\o \"a\"
VARIABLES phase, x, s
Init == /\\ phase = 0
        /\\ x = <<ZZ, 0>>
        /\\ s = {<<ZZ, 0>>, <<AA, 0>>}
Pick == phase = 0 /\\ phase' = 1 /\\ x' \\in s /\\ UNCHANGED s
Hold == phase = 1 /\\ UNCHANGED <<phase, x, s>>
Next == Pick \\/ Hold
TypeOK == /\\ phase \\in 0..1
          /\\ x \\in ({ZZ, AA} \\X (0..3000))
          /\\ s \\subseteq ({ZZ, AA} \\X (0..3000))
          /\\ Cardinality(s) <= 4
PhaseZero == phase = 0
====
";
    let cfg = "INIT Init\nNEXT Next\nINVARIANTS TypeOK PhaseZero\n";
    check_all_modes(dir.path(), "SparseMade", sparse, cfg, |at, code, v| {
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "PhaseZero", "{at}: {v}");
        assert_eq!(
            trace_of(v, "x"),
            ["<<\"zz\", 0>>", "<<\"zz\", 0>>"],
            "{at}: {v}"
        );
        let s = "{<<\"zz\", 0>>, <<\"aa\", 0>>}";
        assert_eq!(trace_of(v, "s"), [s, s], "{at}: {v}");
        let stopped = crate::support::stop_totals(v);
        let at_stop = ["generated", "distinct", "depth"].map(|k| stopped[k].as_u64());
        assert_eq!(at_stop, [Some(2), Some(2), Some(2)], "{at}: {v}");
    });
}

/// The files a CSV case writes, beside its spec
const CSV_FILES: [&str; 3] = ["a.csv", "b.csv", "c.csv"];

/// Runs spec `name` in `dir`, its I/O directory, on both CPU backends under exact,
/// `--compact` and `--spill` storage, each run from no CSV file, and asserts `assert_case`
/// on its exit code, JSON report and the files it wrote (`""` for one it did not)
fn check_all_modes_writing(
    dir: &Path,
    name: &str,
    tla: &str,
    cfg: &str,
    mut assert_case: impl FnMut(&str, bool, Option<i32>, &Value, [String; 3]),
) {
    let (spec, conf) = write_spec(dir, name, tla, cfg);
    let spill = dir.join(format!("spill-{name}"));
    let spill_s = arg(&spill).to_string();
    let modes: [(&str, &[&str]); 3] = [
        ("exact", &[]),
        ("compact", &["--compact", "16"]),
        (
            "spill",
            &["--compact", "16", "--spill", &spill_s, "--spill-ram", "0"],
        ),
    ];
    for backend in EVERY_BACKEND {
        for (label, extra) in modes {
            if backend == "interp" && !extra.is_empty() {
                continue;
            }
            let _ = std::fs::remove_dir_all(&spill);
            // the writers append, so each run starts from no file
            for f in CSV_FILES {
                let _ = std::fs::remove_file(dir.join(f));
            }
            let mut args = vec![
                "check",
                arg(&spec),
                arg(&conf),
                "--cpu",
                "--cpu-backend",
                backend,
                "--json",
            ];
            args.extend_from_slice(extra);
            let out = warpspec(&args)
                .current_dir(dir)
                .output()
                .expect("run warpspec");
            let files = CSV_FILES.map(|f| std::fs::read_to_string(dir.join(f)).unwrap_or_default());
            let at = format!("{name} {backend} {label}");
            assert_case(
                &at,
                forced(backend) || !extra.is_empty(),
                out.status.code(),
                &json(&out),
                files,
            );
        }
    }
}

/// Unlike `ToString` and the Json writers, `CSVWrite` and `CSVWriteRecord` deep-normalize
/// their argument before they write it (`CSV.java`), so even a record built right there, and
/// every record nested in it, lists its fields in TLC's order of names: `zeta` first, as
/// `Seed` interned it first. TLC 2026.11.28 (`-workers 1`)
#[test]
fn csv_writers_list_fields_in_tlcs_order() {
    let nl = if cfg!(windows) { "\r\n" } else { "\n" };
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    // the row written without headers is read back: TLC wrote `2,1`, so `first` is "2"
    // and Inv holds (2 states generated, 1 distinct, depth 1)
    let verdict = "---- MODULE CsvVerdict ----
EXTENDS TLC, CSV
Seed == [zeta |-> 0, alpha |-> 0]
ASSUME CSVWriteRecord([alpha |-> 1, zeta |-> 2], \",\", FALSE, \"a.csv\")
VARIABLE x
Init == x = CSVRead(<<\"first\", \"second\">>, \",\", \"a.csv\")[1].first
Next == UNCHANGED x
Inv == x = \"2\"
====
";
    check_all_modes_writing(
        dir.path(),
        "CsvVerdict",
        verdict,
        cfg,
        |at, compiled, code, v, [a, b, c]| {
            if compiled {
                Decline::JavaMethod("CSV!CSVRead").assert(at, code, v);
            } else {
                assert_eq!(code, Some(0), "{at}: {v}");
                assert_eq!(counts(v), (1, 2, 1), "{at}: {v}");
            }
            assert_eq!(
                [a, b, c],
                [format!("2,1{nl}"), String::new(), String::new()]
            );
        },
    );
    // a fresh record, one nested in it, in a tuple and in a record, with and without headers
    let nested = "---- MODULE CsvNested ----
EXTENDS TLC, CSV
Seed == [zeta |-> 0, alpha |-> 0]
ASSUME CSVWrite(\"%s|%s|%s\", <<[alpha |-> 1, zeta |-> [alpha |-> 3, zeta |-> 4]], <<[alpha |-> 5, zeta |-> 6]>>, [n |-> [alpha |-> 7, zeta |-> 8]]>>, \"a.csv\")
ASSUME CSVWriteRecord([alpha |-> <<[alpha |-> 1, zeta |-> 2]>>, zeta |-> [alpha |-> 3, zeta |-> 4]], \";\", TRUE, \"b.csv\")
ASSUME CSVWriteRecord([alpha |-> 1, zeta |-> 2], \",\", TRUE, \"c.csv\")
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == TRUE
====
";
    check_all_modes_writing(
        dir.path(),
        "CsvNested",
        nested,
        cfg,
        |at, _, code, v, files| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(counts(v), (1, 2, 1), "{at}: {v}");
            assert_eq!(
                files,
                [
                    format!(
                        "[zeta |-> [zeta |-> 4, alpha |-> 3], alpha |-> 1]|<<[zeta |-> 6, alpha |-> 5]>>|[n |-> [zeta |-> 8, alpha |-> 7]]{nl}"
                    ),
                    format!(
                        "zeta;alpha{nl}[zeta |-> 4, alpha |-> 3];<<[zeta |-> 2, alpha |-> 1]>>{nl}"
                    ),
                    format!("zeta,alpha{nl}2,1{nl}"),
                ],
                "{at}"
            );
        },
    );
}

/// `SVGElemToString` lists an element's attributes, and the children of a record of them,
/// as TLC holds the record: as written for a record built right there, in TLC's order for a
/// constant definition. TLC 2026.11.28
#[test]
fn svg_attributes_print_as_tlc_holds_them() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let tla = "---- MODULE FreshSvg ----
EXTENDS TLC, SVG
Seed == [zeta |-> 0, alpha |-> 0]
A == [alpha |-> \"1\", zeta |-> \"2\"]
ASSUME PrintT(SVGElemToString([name |-> \"g\", attrs |-> [alpha |-> \"1\", zeta |-> \"2\"], children |-> <<>>, innerText |-> \"\"]))
ASSUME PrintT(SVGElemToString([name |-> \"g\", attrs |-> A, children |-> <<>>, innerText |-> \"\"]))
ASSUME PrintT(SVGElemToString([name |-> \"g\", attrs |-> <<>>, innerText |-> \"\", children |-> [alpha |-> [name |-> \"g\", attrs |-> [alpha |-> \"1\", zeta |-> \"2\"], children |-> <<>>, innerText |-> \"\"], zeta |-> [name |-> \"h\", attrs |-> <<>>, children |-> <<>>, innerText |-> \"\"]]]))
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == TRUE
====
";
    check_all_modes(dir.path(), "FreshSvg", tla, cfg, |at, code, v| {
        assert_eq!(code, Some(0), "{at}: {v}");
        assert_eq!(
            prints(v),
            [
                "\"<g alpha='1' zeta='2'></g>\"",
                "\"<g zeta='2' alpha='1'></g>\"",
                "\"<g><g alpha='1' zeta='2'></g><h></h></g>\"",
            ],
            "{at}: {v}"
        );
    });
}

/// A record TLC holds lazily, as a LET name, an operator's parameter or an IF's value, may
/// reach `SVGElemToString` as built or normalized, so where the spec builds a record with
/// its fields out of TLC's order the generator stops rather than guess. TLC 2026.11.28 lists
/// each as built here (`<g alpha='1' zeta='2'></g>`, `<g><a></a><z></z></g>`): a normalized
/// guess passed `SvgFalsePass`, which TLC finds violated, and broke the others, which hold
const SVG_HEAD: &str = "EXTENDS TLC, CSV, SVG, Naturals
Seed == [zeta |-> 0, alpha |-> 0]
Attrs == [alpha |-> \"1\", zeta |-> \"2\"]
Draw(a) == SVGElemToString([name |-> \"g\", attrs |-> a, children |-> <<>>, innerText |-> \"\"])
";

/// An SVG element named `name` with attributes `attrs` and children `kids`
fn svg_elem(name: &str, attrs: &str, kids: &str) -> String {
    format!("[name |-> \"{name}\", attrs |-> {attrs}, children |-> {kids}, innerText |-> \"\"]")
}

#[test]
fn svg_records_held_either_way_stop_the_check() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let attrs = "[alpha |-> \"1\", zeta |-> \"2\"]";
    let fresh = "\"<g alpha='1' zeta='2'></g>\"";
    let normalized = "\"<g zeta='2' alpha='1'></g>\"";
    let kids = format!(
        "[alpha |-> {}, zeta |-> {}]",
        svg_elem("a", "<<>>", "<<>>"),
        svg_elem("z", "<<>>", "<<>>")
    );
    let state = |init: &str, inv: &str| {
        format!("VARIABLE x\nInit == x = {init}\nNext == UNCHANGED x\nInv == x = {inv}\n")
    };
    let cases = [
        (
            "SvgFalsePass",
            state(
                &format!(
                    "LET a == {attrs} IN SVGElemToString({})",
                    svg_elem("g", "a", "<<>>")
                ),
                normalized,
            ),
        ),
        (
            "SvgLetAttr",
            state(
                &format!(
                    "LET a == {attrs} IN SVGElemToString({})",
                    svg_elem("g", "a", "<<>>")
                ),
                fresh,
            ),
        ),
        (
            "SvgParamAttr",
            format!(
                "Render(a) == SVGElemToString({})\n{}",
                svg_elem("g", "a", "<<>>"),
                state(&format!("Render({attrs})"), fresh)
            ),
        ),
        (
            "SvgIfAttr",
            state(
                &format!(
                    "SVGElemToString({})",
                    svg_elem("g", &format!("IF TRUE THEN {attrs} ELSE <<>>"), "<<>>")
                ),
                fresh,
            ),
        ),
        (
            "SvgLetChildren",
            state(
                &format!(
                    "LET cs == {kids} IN SVGElemToString({})",
                    svg_elem("g", "<<>>", "cs")
                ),
                "\"<g><a></a><z></z></g>\"",
            ),
        ),
        ("CsvSvgLetNested", {
            let csv = dir.path().join("nested.csv");
            let csv = csv.display().to_string().replace('\\', "/");
            format!(
                "ASSUME LET a == {attrs} IN CSVWrite(\"%s\", <<SVGElemToString({})>>, \"{csv}\")\n{}",
                svg_elem("g", "a", "<<>>"),
                state(
                    &format!("CSVRead(<<\"value\">>, \"#\", \"{csv}\")[1].value"),
                    "\"\\\"<g alpha='1' zeta='2'></g>\\\"\"",
                )
            )
        }),
    ];
    for (name, body) in &cases {
        let tla = format!("---- MODULE {name} ----\n{SVG_HEAD}{body}====\n");
        check_every_mode(dir.path(), name, &tla, cfg, |at, code, v| {
            if !forced_run(at) {
                // tier-0 interpreter preserves TLC's record order and matches TLC directly
                if *name == "SvgFalsePass" {
                    Answer::initial(12, &["x = \"<g alpha='1' zeta='2'></g>\""])
                        .assert(at, code, v);
                    assert_eq!(v["violation"]["property"], "Inv", "{name} {at}: {v}");
                } else {
                    Answer::new(0, (1, 2, 1)).assert(at, code, v);
                }
            } else {
                let method = match *name {
                    "CsvSvgLetNested" => "CSV!CSVRead",
                    _ => "SVG!SVGElemToString",
                };
                Decline::JavaMethod(method).assert(&format!("{name} {at}"), code, v);
                assert_eq!(v["error"]["kind"], "generation", "{name} {at}: {v}");
            }
        });
    }
    // the Java's `toRcd` normalizes a function before it lists its attributes, also one an
    // operator's parameter passes on, and TLC normalizes a constant definition at startup:
    // each holds, 2 states generated, 1 distinct
    let combined = "(\"alpha\" :> \"1\") @@ (\"zeta\" :> \"2\")";
    for (name, init) in [
        (
            "SvgConstAttr",
            format!("SVGElemToString({})", svg_elem("g", "Attrs", "<<>>")),
        ),
        (
            "SvgFunctionAttr",
            format!("SVGElemToString({})", svg_elem("g", combined, "<<>>")),
        ),
        (
            "SvgLetFnAttr",
            format!(
                "LET f == {combined} IN SVGElemToString({})",
                svg_elem("g", "f", "<<>>")
            ),
        ),
        ("SvgParamFnAttr", format!("Draw({combined})")),
        (
            "SvgElemFnAttr",
            format!("SVGElemToString(SVGElem(\"g\", {combined}, <<>>, \"\"))"),
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\n{SVG_HEAD}{}====\n",
            state(&init, normalized)
        );
        check_every_mode(dir.path(), name, &tla, cfg, |at, code, v| {
            if forced_run(at) {
                let draws = Decline::JavaMethod("SVG!SVGElemToString");
                draws.assert(&format!("{name} {at}"), code, v);
                return;
            }
            Answer::new(0, (1, 2, 1)).assert(at, code, v);
        });
    }
}

/// An operator's parameter, and a LET name, shadow a module-level function of the same name
/// defined later, so a record passed in, out of TLC's order, is held either way, not as the
/// function the later `a` builds: reading `a` there as that function took the attributes as
/// normalized and passed what TLC finds violated. TLC 2026.11.28 prints each as built
/// (`<g alpha='1' zeta='2'></g>`), so `Inv` is violated (exit 12), except where a literal
/// IF passes the function itself, which `toRcd` normalizes: there `Inv` holds
#[test]
fn bound_names_shadow_later_module_functions() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    let attrs = "[alpha |-> \"1\", zeta |-> \"2\"]";
    let combined = "(\"alpha\" :> \"1\") @@ (\"zeta\" :> \"2\")";
    let spec = |name: &str, before: &str, init: &str| {
        format!(
            "---- MODULE {name} ----
EXTENDS TLC, SVG, Naturals
Seed == [zeta |-> 0, alpha |-> 0]
{before}
a == {combined}
VARIABLE x
Init == x = {init}
Next == UNCHANGED x
Inv == x = \"<g zeta='2' alpha='1'></g>\"
====
"
        )
    };
    let build = format!("Build(a) == {}", svg_elem("g", "a", "<<>>"));
    let refused = [
        (
            "LaterGlobalShadowFalsePass",
            build.clone(),
            format!("SVGElemToString(Build({attrs}))"),
        ),
        (
            "SvgIfFalseShadow",
            build.clone(),
            format!("SVGElemToString(Build(IF FALSE THEN {combined} ELSE {attrs}))"),
        ),
        (
            "SvgWrapShadow",
            format!("{build}\nWrap(a) == Build(a)"),
            format!("SVGElemToString(Wrap({attrs}))"),
        ),
        (
            "SvgExceptShadow",
            format!(
                "Build(a) == {}",
                svg_elem("g", "[a EXCEPT !.alpha = \"1\"]", "<<>>")
            ),
            format!("SVGElemToString(Build({attrs}))"),
        ),
        (
            "SvgLetShadow",
            format!(
                "Draw == LET a == {attrs} IN SVGElemToString({})",
                svg_elem("g", "a", "<<>>")
            ),
            "Draw".to_string(),
        ),
    ];
    for (name, before, init) in &refused {
        let tla = spec(name, before, init);
        check_every_mode(dir.path(), name, &tla, cfg, |at, code, v| {
            // startup computes the constant Draw as TLC does, so every search has its text
            if !forced_run(at) || *name == "SvgLetShadow" {
                // tier-0 interpreter preserves TLC's record order and matches TLC directly
                Answer::initial(12, &["x = \"<g alpha='1' zeta='2'></g>\""]).assert(at, code, v);
                assert_eq!(v["violation"]["property"], "Inv", "{name} {at}: {v}");
            } else {
                let draws = Decline::JavaMethod("SVG!SVGElemToString");
                draws.assert(&format!("{name} {at}"), code, v);
                assert_eq!(v["error"]["kind"], "generation", "{name} {at}: {v}");
            }
        });
    }
    let name = "SvgIfTrueShadow";
    let tla = spec(
        name,
        &build,
        &format!("SVGElemToString(Build(IF TRUE THEN {combined} ELSE {attrs}))"),
    );
    check_every_mode(dir.path(), name, &tla, cfg, |at, code, v| {
        if !forced_run(at) {
            Answer::new(0, (1, 2, 1)).assert(at, code, v);
        } else {
            Decline::JavaMethod("SVG!SVGElemToString").assert(at, code, v);
        }
    });
}

/// The cfg's overrides of the specs below, each with whether TLC's startup keeps Init's
/// CHOOSE on `"aa"`: TLC computes the definition the cfg substitutes for a constant
/// (`C <- AA`) before the module's own definitions, computes a definition's replacement in
/// its place (`ZZ <- AA`), and computes nothing for one the cfg gives a value (`ZZ = 0`), so
/// `"aa"` is interned first and the CHOOSE over strings takes it
/// (`SpecProcessor.processConstantDefns`)
const CFG_STARTUP: [(&str, &str, &str, &str); 6] = [
    (
        "SubRank",
        "CONSTANT C\nZZ == \"z\" \\o \"z\"\nAA == \"a\" \\o \"a\"\n",
        "CONSTANT C <- AA\n",
        "{AA, ZZ}",
    ),
    // `A` reaches `"aa"` through `B`, which the substitution computes before `ZZ`
    (
        "SubChain",
        "CONSTANT C\nZZ == \"z\" \\o \"z\"\nB == \"a\" \\o \"a\"\nA == B\nAA == A\n",
        "CONSTANT C <- A\n",
        "{AA, ZZ}",
    ),
    (
        "DefMade",
        "ZZ == \"z\" \\o \"z\"\nAA == \"a\" \\o \"a\"\nYY == \"z\" \\o \"z\"\n",
        "CONSTANT ZZ <- AA\n",
        "{AA, YY}",
    ),
    (
        "DefMadeVal",
        "ZZ == \"z\" \\o \"z\"\nAA == \"a\" \\o \"a\"\nYY == \"z\" \\o \"z\"\n",
        "CONSTANT ZZ = 0\n",
        "{AA, YY}",
    ),
    // Init makes `"zz"` after startup has already ranked `"aa"`
    (
        "DefReplace",
        "ZZ == \"z\" \\o \"z\"\nAA == \"a\" \\o \"a\"\n",
        "CONSTANT ZZ <- AA\n",
        "{AA, \"z\" \\o \"z\"}",
    ),
    (
        "DefValue",
        "ZZ == \"z\" \\o \"z\"\nAA == \"a\" \\o \"a\"\n",
        "CONSTANT ZZ = 0\n",
        "{AA, \"z\" \\o \"z\"}",
    ),
];

/// Each of `CFG_STARTUP` holds TLC 2026.11.28's answer (`-workers 1`): `Inv == x # AA` is
/// violated by the initial state `x = "aa"`, and `Inv == x = AA` holds (2 generated, 1
/// distinct, depth 1). Even when Init makes `"zz"`, the one new string follows
/// every string startup already interned
#[test]
fn cfg_overrides_take_their_place_in_startup_order() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let cfg =
        |over: &str| format!("{over}INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n");
    for (name, defs, over, set) in CFG_STARTUP {
        for (miss, inv) in [(true, "x # AA"), (false, "x = AA")] {
            let name = format!("{name}{}", if miss { "Miss" } else { "" });
            let tla = format!(
                "---- MODULE {name} ----\nEXTENDS Sequences, TLC\n{defs}VARIABLE x\nInit == x = CHOOSE s \\in {set} : TRUE\nNext == UNCHANGED x\nInv == {inv}\n====\n"
            );
            check_every_mode(dir.path(), &name, &tla, &cfg(over), |at, code, v| {
                assert_eq!(v["prints"], serde_json::json!([]), "{at}: {v}");
                if miss {
                    assert_eq!(code, Some(12), "{at}: {v}");
                    assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
                    assert_eq!(trace_of(v, "x"), ["\"aa\""], "{at}: {v}");
                } else {
                    assert_eq!(code, Some(0), "{at}: {v}");
                    assert_eq!(counts(v), (1, 2, 1), "{at}: {v}");
                }
            });
        }
    }
}

/// What startup prints follows TLC's walk too: the substitution `C <- BB` prints before the
/// module's definitions and keeps BB's value, so BB does not print again; `ZZ <- AA` prints
/// AA in ZZ's place; and a chained substitution `C <- A` with `A == BB` computes BB without
/// keeping it, so BB prints again in its own place. TLC 2026.11.28 prints `B A`, `A B` and
/// `B B D`
#[test]
fn startup_prints_follow_tlcs_walk() {
    let dir = tempfile::tempdir().expect("a temp dir");
    for (name, defs, over, printed) in [
        (
            "SubPrint",
            "CONSTANT C\nAA == PrintT(\"A\")\nBB == PrintT(\"B\")\n",
            "CONSTANT C <- BB\n",
            &["\"B\"", "\"A\""][..],
        ),
        (
            "DefPrint",
            "ZZ == PrintT(\"Z\")\nBB == PrintT(\"B\")\nAA == PrintT(\"A\")\n",
            "CONSTANT ZZ <- AA\n",
            &["\"A\"", "\"B\""][..],
        ),
        (
            "ReplacementAfter",
            "G == PrintT(\"G\")\nF == 1\n",
            "CONSTANT F <- G\n",
            &["\"G\"", "\"G\""][..],
        ),
        (
            "ChainPrint",
            "CONSTANT C\nBB == PrintT(\"B\")\nA == BB\nDD == PrintT(\"D\")\n",
            "CONSTANT C <- A\n",
            &["\"B\"", "\"B\"", "\"D\""][..],
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS TLC\n{defs}VARIABLE x\nInit == x = 0\nNext == UNCHANGED x\n====\n"
        );
        let cfg = format!("{over}INIT Init\nNEXT Next\nCHECK_DEADLOCK FALSE\n");
        check_all_modes(dir.path(), name, &tla, &cfg, |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(prints(v), printed, "{at}: {v}");
            assert_eq!(counts(v), (1, 2, 1), "{at}: {v}");
        });
    }
}

/// TLC computes a module's substitutions in the order of SANY's table of names, neither the
/// spec's nor the cfg's (`CONSTANTS Zeta, Alpha, Mid, Q1, Bx` print `Zeta Alpha Bx Q1 Mid`),
/// so two that make strings are refused rather than ranked in a guessed order. TLC interns
/// `"aa"` first here and finds `x = "aa"` violating Inv
#[test]
fn two_substitutions_making_strings_are_refused() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = "---- MODULE TwoSubs ----
EXTENDS Sequences, TLC
CONSTANTS C, D
ZZ == \"z\" \\o \"z\"
AA == \"a\" \\o \"a\"
VARIABLE x
Init == x = CHOOSE s \\in {AA, ZZ} : TRUE
Next == UNCHANGED x
Inv == x # AA
====
";
    let cfg =
        "CONSTANTS C <- AA\nD <- ZZ\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    check_all_modes(dir.path(), "TwoSubs", tla, cfg, |at, code, v| {
        assert_eq!(code, Some(1), "{at}: {v}");
        let why = v["error"]["message"].as_str().unwrap_or_default();
        assert!(why.contains("SANY's table of names"), "{at}: {v}");
    });
}

/// TLC computes a substitution for a constant at its startup step whatever its level, so
/// `AA == IF TRUE THEN "a" \o "a" ELSE x`, whose untaken branch reads a variable, interns
/// `"aa"` before ZZ's `"zz"`, and the CHOOSE takes `"aa"`. TLC 2026.11.28 finds
/// `x = "aa"` violating Inv; skipping the substitution as above constant level interned
/// `"zz"` first and passed
#[test]
fn a_guarded_substitution_takes_its_startup_place() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = "---- MODULE GuardedRank ----
EXTENDS Sequences, TLC
CONSTANT C
VARIABLE x
ZZ == \"z\" \\o \"z\"
AA == IF TRUE THEN \"a\" \\o \"a\" ELSE x
BB == \"a\" \\o \"a\"
Init == x = CHOOSE s \\in {C, ZZ} : TRUE
Next == UNCHANGED x
Inv == x # BB
====
";
    let cfg = "CONSTANT C <- AA\nINIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n";
    check_all_modes(dir.path(), "GuardedRank", tla, cfg, |at, code, v| {
        assert_eq!(code, Some(12), "{at}: {v}");
        assert_eq!(v["violation"]["property"], "Inv", "{at}: {v}");
        assert_eq!(trace_of(v, "x"), ["\"aa\""], "{at}: {v}");
    });
}

/// TLC points a definition the cfg replaces (`F <- G`) at G's definition and keeps the value
/// it computes at startup on G alone, so each use of F computes G's body again, whatever
/// F's own level: TLC 2026.11.28 prints `G H G` for one use and `G H G G G` for three, and
/// evaluates `INVARIANT F` on each of two states (`G H G G`). Tier 0 computes G at each use;
/// the compiled search, which may print nothing, refuses once startup has printed
#[test]
fn a_replaced_definition_computes_its_replacement_at_each_use() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let head = "EXTENDS TLC\nVARIABLE x\n";
    let prints_of = "H == PrintT(\"H\")\nG == PrintT(\"G\")\n";
    for (name, defs, cfg, printed, (distinct, generated)) in [
        (
            "StateUsePrint",
            "F == x\nInit == x = 0 /\\ F\nNext == UNCHANGED x\n",
            "",
            &["\"G\"", "\"H\"", "\"G\""][..],
            (1, 2),
        ),
        (
            "ConstUsePrint",
            "F == 0\nInit == x = 0 /\\ F /\\ F\nNext == UNCHANGED x /\\ F\n",
            "",
            &["\"G\"", "\"H\"", "\"G\"", "\"G\"", "\"G\""][..],
            (1, 2),
        ),
        (
            "InvUsePrint",
            "F == TRUE\nInit == x \\in {0, 1}\nNext == UNCHANGED x\n",
            "INVARIANT F\n",
            &["\"G\"", "\"H\"", "\"G\"", "\"G\""][..],
            (2, 4),
        ),
    ] {
        let (f, rest) = defs.split_once('\n').expect("F's line");
        let tla = format!("---- MODULE {name} ----\n{head}{f}\n{prints_of}{rest}====\n");
        let cfg = format!("CONSTANT F <- G\nINIT Init\nNEXT Next\n{cfg}CHECK_DEADLOCK FALSE\n");
        check_every_mode(dir.path(), name, &tla, &cfg, |at, code, v| {
            if !forced_run(at) {
                Answer::new(0, (distinct, generated, 1))
                    .prints(printed)
                    .assert(at, code, v);
            } else {
                // startup prints as it computes the definitions, before the search is compiled
                Decline::Effects.assert_after(at, code, v, &["\"G\"", "\"H\""]);
            }
        });
    }
}

/// The file reads TLC makes anew at each use, as Json!JsonDeserialize is reached through the
/// cfg: `StateUse` replaces F by a read (`F <- G`), and `OverrideRead` substitutes `C <- A`
/// where `A == H(file)` and the cfg replaces `H <- Read`, a read. TLC 2026.11.28 and
/// 2026.12.07 read the file again as Init uses F or C, after Write's `<<2>>` at startup, and
/// find `x = 2` violating Inv (exit 12). Tier 0 follows TLC's startup and each use, so a cold
/// check gives that verdict. A forced compiled backend, which would keep the first read's
/// `<<1>>`, declines the read with no part of an answer. Startup's own write, which every
/// engine makes once as TLC does, stays
#[test]
fn cfg_replacements_that_read_files_are_refused_where_used() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let data = dir.path().join("data.json");
    let file = arg(&data).to_string();
    let reset = || std::fs::write(&data, "[1]").expect("write data.json");
    for (name, defs, over) in [
        (
            "StateUse",
            format!(
                "F == x\nWrite == JsonSerialize(\"{file}\", <<2>>)\nG == JsonDeserialize(\"{file}\")\nInit == x = F[1]\n"
            ),
            "CONSTANT F <- G\n",
        ),
        (
            "OverrideRead",
            format!(
                "CONSTANT C\nH(p) == <<0>>\nRead(p) == JsonDeserialize(p)\nA == H(\"{file}\")\nWrite == JsonSerialize(\"{file}\", <<2>>)\nInit == x = C[1]\n"
            ),
            "CONSTANTS C <- A\nH <- Read\n",
        ),
    ] {
        let tla = format!(
            "---- MODULE {name} ----\nEXTENDS Naturals, Json\nVARIABLE x\n{defs}Next == UNCHANGED x\nInv == x # 2\n====\n"
        );
        let cfg = format!("{over}INIT Init\nNEXT Next\nINVARIANT Inv\nCHECK_DEADLOCK FALSE\n");
        reset();
        check_all_modes(dir.path(), name, &tla, &cfg, |at, code, v| {
            let left = std::fs::read_to_string(&data).expect("read data.json");
            assert_eq!(left, "[2]", "{at}: TLC's startup writes <<2>>");
            if at.contains(AUTO_COLD) {
                assert_eq!(code, Some(12), "{at}: {v}");
                assert_eq!(trace_of(v, "x"), ["2"], "{at}: {v}");
            } else {
                Decline::JavaMethod("Json!JsonDeserialize").assert(at, code, v);
            }
            reset();
        });
    }
}

/// A set's `deepCopy` is the set itself in TLC, and a function's shares its keys, so `PrintT`
/// sorts the fields of a record it reaches there for good, where it copies a record or a tuple.
/// The prints are TLC's (2026.12.07)
#[test]
fn a_print_leaves_the_members_of_a_set_sorted() {
    let sorted = r#""[a |-> 1, b |-> 1]""#;
    let written = r#""[b |-> 1, a |-> 1]""#;
    let cases = [
        ("r", "[a |-> 1, b |-> 1]", written),
        ("<<r>>", "<<[a |-> 1, b |-> 1]>>", written),
        ("{r}", "{[a |-> 1, b |-> 1]}", sorted),
        ("<<{r}>>", "<<{[a |-> 1, b |-> 1]}>>", sorted),
        ("{r} \\cup {}", "{[a |-> 1, b |-> 1]}", sorted),
        (
            "(r :> 1) @@ ([b |-> 3, a |-> 4] :> 2)",
            "([a |-> 1, b |-> 1] :> 1 @@ [a |-> 4, b |-> 3] :> 2)",
            sorted,
        ),
    ];
    let dir = tempfile::tempdir().expect("a temp dir");
    for (printed, shown, after) in cases {
        let tla = format!(
            "---- MODULE Printed ----\nEXTENDS Naturals, FiniteSets, TLC\nVARIABLE x\nSeed == [a |-> 0, b |-> 0]\nASSUME LET r == [b |-> 1, a |-> Cardinality({{1}})] IN PrintT({printed}) /\\ PrintT(ToString(r))\nInit == x = 0\nNext == UNCHANGED x\n====\n"
        );
        let (tla, cfg) = write_spec(dir.path(), "Printed", &tla, "INIT Init\nNEXT Next\n");
        for backend in ["interp", "auto"] {
            let (code, v) = check(&tla, &cfg, backend, &[]);
            assert_eq!(code, Some(0), "{backend} {printed}: {v}");
            assert_eq!(v["prints"], serde_json::json!([shown, after]), "{printed}");
        }
    }
}

/// TLC's Java builds the rows of one `CSVRead`, and the result of every IOUtils process, on one
/// shared array of field names. Its `normalize()` sorts that array in place under every other
/// record, whose values then sit under the wrong names, while a print, `EXCEPT`, `DOMAIN` and a
/// field read take a copy or leave it alone. A record whose names TLC would sort stops the check
/// where it is compared, listed in a set or kept in a state, and answers everywhere else. A
/// process's result that no other is left beside sorts rightly, but TLC gives a later one its
/// values under the wrong names. The prints are TLC's (2026.12.07)
#[test]
fn records_sharing_their_names_stop_only_where_tlc_sorts_them() {
    let read = "LET r == CSVRead(<<\"b\", \"a\">>, \"#\", \"o.csv\") IN";
    let exec = "LET r == IOExec(<<\"sh\", \"-c\", \"printf z; exit 4\">>) IN";
    let stop = "the array of names it shares with other records";
    let misread = "which sorted the names away from this record's values";
    // `Seed` ranks `a` before `b`, and `stderr` before `stdout` before `exitValue`
    let record = "[stderr |-> \"\", stdout |-> \"z\", exitValue |-> 4]";
    let run_again = "IOExec(<<\"sh\", \"-c\", \"printf z; exit 4\">>)";
    let cases: [(String, Result<&[&str], &str>); 25] = [
        (
            format!("{read} PrintT(r) /\\ PrintT(r[2].a \\o r[3].b)"),
            Ok(&[
                r#"<<[a |-> "2", b |-> "1"], [a |-> "4", b |-> "3"], [a |-> "6", b |-> "5"]>>"#,
                r#""45""#,
            ]),
        ),
        (
            format!("{read} PrintT(ToString(r[2])) /\\ PrintT(DOMAIN r[2])"),
            Ok(&[r#""[b |-> \"3\", a |-> \"4\"]""#, r#"{"a", "b"}"#]),
        ),
        (
            format!(
                "{read} [r[2] EXCEPT !.a = \"9\"] = [b |-> \"3\", a |-> \"9\"] /\\ PrintT(r[1].a)"
            ),
            Ok(&[r#""2""#]),
        ),
        (
            format!(
                "{read} PrintT({{r[i].b : i \\in 1..3}}) /\\ PrintT(SelectSeq(r, LAMBDA q : q.a = \"4\"))"
            ),
            Ok(&[r#"{"1", "3", "5"}"#, r#"<<[a |-> "4", b |-> "3"]>>"#]),
        ),
        (
            "CSVRead(<<\"a\", \"b\">>, \"#\", \"o.csv\")[2] = [b |-> \"4\", a |-> \"3\"]".into(),
            Ok(&[]),
        ),
        (
            "CSVRead(<<\"b\", \"a\">>, \"#\", \"one.csv\")[1] = [b |-> \"1\", a |-> \"2\"]".into(),
            Ok(&[]),
        ),
        (
            format!("{read} r[2] = [b |-> \"3\", a |-> \"4\"]"),
            Err(stop),
        ),
        (format!("{read} r[2] = r[2]"), Err(stop)),
        (format!("{read} PrintT({{r[1], r[2], r[3]}})"), Err(stop)),
        (format!("{read} PrintT({{r[2]}})"), Err(stop)),
        (format!("{read} PrintT(r[2] @@ [c |-> 1])"), Err(stop)),
        (
            format!("{read} CSVWrite(\"%1$s\", <<r[2]>>, \"p.csv\")"),
            Err(stop),
        ),
        (
            format!("{read} \\E i \\in 1..3 : r[i] \\in [a : {{\"4\"}}, b : {{\"3\"}}]"),
            Err(stop),
        ),
        (
            format!("{exec} PrintT(r) /\\ PrintT(ToString(r))"),
            Ok(&[
                r#"[stderr |-> "", stdout |-> "z", exitValue |-> 4]"#,
                r#""[exitValue |-> 4, stdout |-> \"z\", stderr |-> \"\"]""#,
            ]),
        ),
        (
            format!("{exec} PrintT([r EXCEPT !.stdout = \"k\"]) /\\ PrintT(r.stdout)"),
            Ok(&[
                r#"[stderr |-> "", stdout |-> "k", exitValue |-> 4]"#,
                r#""z""#,
            ]),
        ),
        (format!("{exec} r = r"), Ok(&[])),
        (format!("{run_again} = {record}"), Ok(&[])),
        (format!("{record} = {run_again}"), Ok(&[])),
        (
            format!("{exec} r = {record} /\\ r.exitValue = 4 /\\ PrintT(ToString(r))"),
            Ok(&[r#""[stderr |-> \"\", stdout |-> \"z\", exitValue |-> 4]""#]),
        ),
        (
            format!("{exec} PrintT({{r}}) /\\ PrintT(ToString(r))"),
            Ok(&[
                r#"{[stderr |-> "", stdout |-> "z", exitValue |-> 4]}"#,
                r#""[stderr |-> \"\", stdout |-> \"z\", exitValue |-> 4]""#,
            ]),
        ),
        // nothing holds the first result any more
        (
            format!("{run_again}.exitValue = 4 /\\ {run_again} = {record}"),
            Ok(&[]),
        ),
        // TLC gives FALSE, a failed comparison or the wrong field in each of these (exit 10)
        (format!("{run_again} = {run_again}"), Err(misread)),
        (
            format!("{run_again} = {record} /\\ {run_again}.exitValue = 4"),
            Err(misread),
        ),
        (
            format!("{exec} r.exitValue = 4 /\\ {run_again} = {record} /\\ r.exitValue = 4"),
            Err(misread),
        ),
        (
            format!("PrintT({{{run_again}, {run_again}}})"),
            Err(misread),
        ),
    ];
    let modules = "EXTENDS Naturals, Sequences, TLC, CSV, IOUtils\nVARIABLE x\nSeed == <<[a |-> 0, b |-> 0], [stderr |-> 0, stdout |-> 0, exitValue |-> 0]>>\n";
    let run = |tla: &str, backend: &str| {
        let dir = tempfile::tempdir().expect("a temp dir");
        write_spec(dir.path(), "Shared", tla, "INIT Init\nNEXT Next\n");
        std::fs::write(dir.path().join("o.csv"), "1#2\n3#4\n5#6\n").expect("write o.csv");
        std::fs::write(dir.path().join("one.csv"), "1#2\n").expect("write one.csv");
        let out = warpspec(&["check", "Shared.tla", "--cpu", "--json"])
            .args(["--cpu-backend", backend])
            .current_dir(dir.path())
            .output()
            .expect("run warpspec");
        (out.status.code(), json(&out))
    };
    for backend in ["interp", "auto"] {
        for (assumed, want) in &cases {
            let tla = format!(
                "---- MODULE Shared ----\n{modules}ASSUME {assumed}\nInit == x = 0\nNext == UNCHANGED x\n====\n"
            );
            let (code, v) = run(&tla, backend);
            let at = format!("{backend}: {assumed}: {v}");
            match want {
                Ok(prints) => {
                    assert_eq!(code, Some(0), "{at}");
                    assert_eq!(counts(&v), (1, 2, 1), "{at}");
                    assert_eq!(v["prints"], serde_json::json!(prints), "{at}");
                }
                Err(why) => {
                    assert_eq!(code, Some(1), "{at}");
                    assert_eq!(v["error"]["reason"], "unsupported", "{at}");
                    let message = v["error"]["message"].as_str().unwrap_or("");
                    assert!(message.contains(why), "{at}");
                }
            }
        }
        // a state holds its value sorted, and so does a definition computed at startup
        for body in [
            "Init == x = CSVRead(<<\"b\", \"a\">>, \"#\", \"o.csv\")",
            "Rows == CSVRead(<<\"b\", \"a\">>, \"#\", \"o.csv\")\nASSUME PrintT(Rows[2].a)\nInit == x = 0",
        ] {
            let tla =
                format!("---- MODULE Shared ----\n{modules}{body}\nNext == UNCHANGED x\n====\n");
            let (code, v) = run(&tla, backend);
            assert_eq!(code, Some(1), "{backend}: {body}: {v}");
            let message = v["error"]["message"].as_str().unwrap_or("");
            assert!(message.contains(stop), "{backend}: {body}: {v}");
        }
    }
}

/// Checks a spec with `assumes` after a record that interns `stderr` before the names
/// IOUtils' result record lists first, in every mode
fn result_records(
    name: &str,
    assumes: &str,
    mut assert_case: impl FnMut(&str, Option<i32>, &Value),
) {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = format!(
        "---- MODULE {name} ----
EXTENDS Integers, Sequences, TLC, IOUtils, Json
Seed == [stderr |-> \"\", exitValue |-> 1, stdout |-> \"\"]
Echo(s) == IOExec(<<\"echo\", \"-n\", s>>)
A == [exitValue |-> 0, stdout |-> \"a\", stderr |-> \"\"]
{assumes}
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x = 0
====
"
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    check_every_mode(dir.path(), name, &tla, cfg, |at, code, v| {
        assert_case(at, code, v)
    });
}

/// IOUtils builds its result record in the Java's order of the fields, which `ToString`, `ToJson`
/// and `DOMAIN` read as built, and a comparison, a set or `TLCEval` sorts it into TLC's order
/// of their names for every later use. TLC 2026.11.28 (`-workers 1`)
#[test]
#[cfg(unix)]
fn a_result_record_prints_as_java_built_it_until_tlc_sorts_it() {
    let built = r#""[exitValue |-> 0, stdout |-> \"a\", stderr |-> \"\"]""#;
    let sorted = r#""[stderr |-> \"\", exitValue |-> 0, stdout |-> \"a\"]""#;
    let plain = r#"[stderr |-> "", exitValue |-> 0, stdout |-> "a"]"#;
    let members = format!("{{{plain}}}");
    let cases: [(&str, &str, &[&str]); 9] = [
        (
            "ResultPrinted",
            "ASSUME PrintT(ToString(Echo(\"a\"))) /\\ PrintT(Echo(\"a\")) /\\ PrintT(ToString(Echo(\"a\")))",
            &[built, plain, built],
        ),
        (
            "ResultCompared",
            "ASSUME LET r == Echo(\"a\") IN PrintT(ToString(r)) /\\ r = A /\\ PrintT(ToString(r)) /\\ PrintT(r.stdout)",
            &[built, sorted, "\"a\""],
        ),
        ("ResultInSet", "ASSUME PrintT({Echo(\"a\")})", &[&members]),
        (
            "ResultMember",
            "ASSUME Echo(\"a\") \\in {A} /\\ PrintT(\"in\")",
            &["\"in\""],
        ),
        (
            "ResultForced",
            "ASSUME LET r == TLCEval(Echo(\"a\")) IN PrintT(ToString(r))",
            &[sorted],
        ),
        (
            "ResultChanged",
            "ASSUME PrintT(ToString([Echo(\"b\") EXCEPT !.stdout = \"a\"])) /\\ PrintT(ToString(Echo(\"a\")))",
            &[built, built],
        ),
        (
            "ResultWritten",
            "ASSUME PrintT(ToJson(Echo(\"a\"))) /\\ PrintT(ToString(DOMAIN Echo(\"a\")))",
            &[
                r#""{\"exitValue\":0,\"stdout\":\"a\",\"stderr\":\"\"}""#,
                r#""{\"stderr\", \"exitValue\", \"stdout\"}""#,
            ],
        ),
        (
            "ResultsBeside",
            "ASSUME LET a == Echo(\"a\") b == Echo(\"b\") IN PrintT(a.stdout) /\\ PrintT(b.stdout) /\\ PrintT(ToString(a))",
            &["\"a\"", "\"b\"", built],
        ),
        (
            "ResultRegister",
            "ASSUME TLCSet(1, Echo(\"a\")) /\\ PrintT(ToString(TLCGet(1))) /\\ PrintT(TLCGet(1).stdout)",
            &[built, "\"a\""],
        ),
    ];
    for (name, assumes, want) in cases {
        result_records(name, assumes, |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(counts(v), (1, 2, 1), "{at}: {v}");
            assert_eq!(v["prints"], serde_json::json!(want), "{at}: {v}");
        });
    }
}

/// Every result record holds its names in one array of the IOUtils class. Normalizing the first
/// of them sorts that array and the values of that record alone, so each of the others has the
/// name `stderr` beside its exit value, `exitValue` beside its output and `stdout` beside what
/// it wrote to its error stream from then on. TLC prints `""` for the second `stdout` here and
/// finds the equal records unequal. The check stops at such a read
#[test]
#[cfg(unix)]
fn a_result_record_read_beside_a_sorted_one_is_refused() {
    for (name, assumes) in [
        (
            "ResultAfterSort",
            "ASSUME Echo(\"a\") = A\nASSUME PrintT(Echo(\"b\").stdout)",
        ),
        (
            "ResultsCompared",
            "ASSUME LET a == Echo(\"a\") b == Echo(\"a\") IN a = b",
        ),
        (
            "ResultHeld",
            "ASSUME LET a == Echo(\"a\") b == Echo(\"b\") IN PrintT(b.stdout) /\\ a = A /\\ PrintT(b.stdout)",
        ),
        (
            "ResultAfterForced",
            "ASSUME \\A s \\in {\"a\"} : PrintT(TLCEval(Echo(s)).stdout) /\\ PrintT(Echo(\"b\").stdout)",
        ),
        // the print of a set sorts what it holds
        (
            "ResultAfterSet",
            "ASSUME LET a == Echo(\"a\") IN PrintT({a}) /\\ PrintT(Echo(\"b\").stdout)",
        ),
        // the new `stdout` leaves the exit value where it was
        (
            "ResultChangedElsewhere",
            "ASSUME Echo(\"a\") = A\nASSUME LET b == [Echo(\"b\") EXCEPT !.stdout = \"c\"] IN PrintT(b.exitValue)",
        ),
        (
            "ResultRegisterRead",
            "ASSUME TLCSet(1, Echo(\"b\")) /\\ Echo(\"a\") = A\nASSUME PrintT(TLCGet(1).stdout)",
        ),
    ] {
        result_records(name, assumes, |at, code, v| {
            assert_eq!(code, Some(1), "{at}: {v}");
            assert_eq!(v["result"], "stopped", "{at}: {v}");
            assert_eq!(v["error"]["reason"], "unsupported", "{at}: {v}");
            let message = v["error"]["message"].as_str().unwrap_or("");
            assert!(
                message.contains("which sorted the names away from this record's values"),
                "{at}: {v}"
            );
        });
    }
}

/// A result record whose names TLC sorted under it still answers what the sort cannot change:
/// its field names, a field whose value is the one that moved there, a field given a new value,
/// and nothing at all. The record the array was sorted for reads as it should, whatever others
/// are held. TLC 2026.11.28 (`-workers 1`)
#[test]
#[cfg(unix)]
fn a_result_record_beside_a_sorted_one_answers_what_the_sort_left() {
    let names = r#"{"stderr", "exitValue", "stdout"}"#;
    let plain = r#"{[stderr |-> "", exitValue |-> 0, stdout |-> "a"]}"#;
    let sorted = r#""[stderr |-> \"\", exitValue |-> 0, stdout |-> \"a\"]""#;
    let cases: [(&str, &str, &[&str]); 7] = [
        (
            "ResultNames",
            "ASSUME Echo(\"a\") = A\nASSUME LET b == Echo(\"b\") IN PrintT(DOMAIN b)",
            &[names],
        ),
        (
            "ResultSameValue",
            "ASSUME Echo(\"a\") = A\nASSUME LET b == IOExec(<<\"false\">>) IN PrintT(b.stdout)",
            &["\"\""],
        ),
        (
            "ResultChangedThere",
            "ASSUME Echo(\"a\") = A\nASSUME LET b == [Echo(\"b\") EXCEPT !.stdout = \"c\"] IN PrintT(b.stdout)",
            &["\"c\""],
        ),
        (
            "ResultFirstSorted",
            "ASSUME LET a == Echo(\"a\") b == Echo(\"b\") IN PrintT(b.stdout) /\\ a = A /\\ PrintT(a.stdout) /\\ PrintT(ToString(a))",
            &["\"b\"", "\"a\"", sorted],
        ),
        (
            "ResultUnread",
            "ASSUME TLCSet(1, Echo(\"b\")) /\\ Echo(\"a\") = A /\\ PrintT(\"ran\")",
            &["\"ran\""],
        ),
        (
            "ResultCounted",
            "ASSUME Echo(\"a\") = A\nASSUME LET b == <<Echo(\"b\"), 1>> IN PrintT(b[2])",
            &["1"],
        ),
        (
            "ResultSetPrinted",
            "ASSUME LET r == Echo(\"a\") IN PrintT({r}) /\\ PrintT(ToString(r)) /\\ PrintT(r.stdout)",
            &[plain, sorted, "\"a\""],
        ),
    ];
    for (name, assumes, want) in cases {
        result_records(name, assumes, |at, code, v| {
            assert_eq!(code, Some(0), "{at}: {v}");
            assert_eq!(counts(v), (1, 2, 1), "{at}: {v}");
            assert_eq!(v["prints"], serde_json::json!(want), "{at}: {v}");
        });
    }
}

/// A misread field stops the check only where the answer shows which value TLC read. Each
/// expression here over the record `b`, whose names TLC sorted away from its values, gives one
/// value whichever it is. TLC 2026.11.28 (`-workers 1`)
#[test]
#[cfg(unix)]
fn a_misread_field_no_result_shows_stops_nothing() {
    let names = r#"{"stderr", "exitValue", "stdout"}"#;
    for (at, (expression, want)) in [
        ("DOMAIN [b EXCEPT !.stdout = @]", names),
        ("DOMAIN [b EXCEPT !.stdout = <<@, 1>>]", names),
        ("<<b.stdout, 1>>[2]", "1"),
        ("LET v == b.stdout IN v = v", "TRUE"),
        ("b = b", "TRUE"),
        ("LET r == <<b.stdout, 1>> IN r = r", "TRUE"),
        ("b.stdout \\in STRING", "TRUE"),
        // the comparison sorts the record, which the change then copies
        (
            "LET s == [stdout |-> b.stdout, stderr |-> 1] IN <<s = s, ToString([s EXCEPT !.stdout = 1])>>",
            r#"<<TRUE, "[stderr |-> 1, stdout |-> 1]">>"#,
        ),
        (r#"b.stdout = "b" \/ b.stdout = """#, "TRUE"),
        (r#"IF b.stdout = "b" THEN 1 ELSE 1"#, "1"),
        (r#"(IF b.stdout = "b" THEN <<1>> ELSE <<1, 2>>)[1]"#, "1"),
        (
            r#"CASE b.stdout = "b" -> "x" [] b.stdout = "" -> "x" [] OTHER -> "y""#,
            r#""x""#,
        ),
        (r#"\E z \in {"", "b"} : z = b.stdout"#, "TRUE"),
        (r#"{b.stdout, "", "b"}"#, r#"{"b", ""}"#),
        (
            r#"LET f[i \in 0..2] == IF i = 0 THEN b.stdout ELSE f[i - 1] IN f[2] # "q""#,
            "TRUE",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let assumes =
            format!("ASSUME Echo(\"a\") = A\nASSUME LET b == Echo(\"b\") IN PrintT({expression})");
        result_records(&format!("MisreadHidden{at}"), &assumes, |at, code, v| {
            assert_eq!(code, Some(0), "{expression} {at}: {v}");
            assert_eq!(counts(v), (1, 2, 1), "{expression} {at}: {v}");
            assert_eq!(
                v["prints"],
                serde_json::json!([want]),
                "{expression} {at}: {v}"
            );
        });
    }
}

/// The neighbours of [`a_misread_field_no_result_shows_stops_nothing`] whose answer is another
/// one for the value TLC reads, which the check refuses without a print made for either
#[test]
#[cfg(unix)]
fn a_misread_field_a_result_shows_is_refused() {
    for (at, expression) in [
        "[b EXCEPT !.stdout = @].stdout",
        "<<b.stdout, 1>>[1]",
        r#"b.stdout = "b""#,
        r#"LET r == [f |-> b.stdout] IN r.f = "b""#,
        r#"b.stdout = "b" \/ b.stdout = "q""#,
        r#"IF b.stdout = "b" THEN 1 ELSE 2"#,
        r#"DOMAIN (IF b.stdout = "b" THEN <<1>> ELSE <<1, 2>>)"#,
        r#"\E z \in {"b"} : z = b.stdout"#,
        r#"{z \in {"", "b"} : z = b.stdout}"#,
        r#"CHOOSE z \in {"", "b"} : z = b.stdout"#,
        r#"{b.stdout, "b"}"#,
        r#"LET f[i \in 0..2] == IF i = 0 THEN b.stdout ELSE f[i - 1] IN f[2] = "b""#,
        // both readings give TRUE, and TLC prints what one of them alone does
        r#"IF b.stdout = "b" THEN PrintT("own") ELSE TRUE"#,
        // equal records, which TLC writes as it built them
        r#"ToString(IF b.stdout = "b" THEN [stderr |-> 1, stdout |-> 2] ELSE [stdout |-> 2, stderr |-> 1])"#,
        // one branch alone sorts the record the next element writes
        r#"LET s == [stdout |-> 2, stderr |-> 1] IN <<IF b.stdout = "b" THEN s = [stderr |-> 1, stdout |-> 2] ELSE TRUE, ToString(s)>>"#,
    ]
    .into_iter()
    .enumerate()
    {
        let assumes =
            format!("ASSUME Echo(\"a\") = A\nASSUME LET b == Echo(\"b\") IN PrintT({expression})");
        result_records(&format!("MisreadShown{at}"), &assumes, |at, code, v| {
            assert_eq!(code, Some(1), "{expression} {at}: {v}");
            assert_eq!(v["result"], "stopped", "{expression} {at}: {v}");
            assert_eq!(
                v["error"]["reason"], "unsupported",
                "{expression} {at}: {v}"
            );
            let prints = v["prints"].as_array();
            assert!(prints.is_none_or(Vec::is_empty), "{expression} {at}: {v}");
        });
    }
}

/// A register holding a record TLC has yet to sort stops no search that reads another one:
/// here one that is unset, where TLC's `TLCGet` raises. TLC 2026.11.28 (`-workers 1`)
#[test]
fn an_unsorted_record_in_another_register_stops_no_search() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let name = "OtherRegister";
    let tla = format!(
        "---- MODULE {name} ----
EXTENDS Integers, TLC, Json
Seed == [zed |-> 0, abc |-> 0]
ASSUME \\A i \\in {{1}} : TLCSet(1, [abc |-> i, zed |-> 2])
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == TLCGet(3) = 5
====
"
    );
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    check_every_mode(dir.path(), name, &tla, cfg, |at, code, v| {
        assert_eq!(code, Some(75), "{at}: {v}");
        assert_eq!(counts(v), (1, 1, 1), "{at}: {v}");
    });
}

/// `Print` and `PrintT` print `deepCopy()` of the value after `deepNormalize()`.
/// `SetEnumValue.deepCopy` gives the set itself, so the print sorts the records it holds for
/// good, while a tuple's record is copied first. TLC 2026.11.28 (`-workers 1`)
#[test]
fn a_printed_set_leaves_its_records_sorted() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let show = "PrintT(ToString(r))";
    let cfg = "INIT Init\nNEXT Next\nINVARIANT Inv\n";
    let written = r#""[aa |-> 1, cc |-> 2]""#;
    let sorted = r#""[cc |-> 2, aa |-> 1]""#;
    let plain = "[cc |-> 2, aa |-> 1]";
    let (tuple, set) = (format!("<<{plain}>>"), format!("{{{plain}}}"));
    let body = format!(
        "LET r == [aa |-> i, cc |-> 2] IN PrintT(<<r>>) /\\ {show} /\\ PrintT({{r}}) /\\ {show}"
    );
    for (name, assume, inv) in [
        ("PrintsSetAtStart", body.as_str(), "TRUE"),
        ("PrintsSetInState", "TRUE", body.as_str()),
    ] {
        let tla = format!(
            "---- MODULE {name} ----
EXTENDS Integers, TLC
Seed == [cc |-> 0, aa |-> 0]
ASSUME \\A i \\in {{1}} : {assume}
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == \\A i \\in {{x + 1}} : {inv}
====
"
        );
        check_every_mode(dir.path(), name, &tla, cfg, |at, code, v| {
            if forced_run(at) && name == "PrintsSetInState" {
                Decline::Effects.assert(at, code, v);
                return;
            }
            assert_eq!(code, Some(0), "{at}: {v}");
            let want = [tuple.as_str(), written, &set, sorted];
            assert_eq!(v["prints"], serde_json::json!(want), "{at}: {v}");
        });
    }
}

/// `TLCEval` converts a record with `toFcnRcd()`, which sorts the record itself, so one whose
/// argument reads a bound name prints in TLC's order of the fields from then on, as one that
/// TLC computes once does. TLC 2026.11.28 (`-workers 1`)
#[test]
fn tlc_eval_sorts_the_record_it_is_given() {
    let dir = tempfile::tempdir().expect("a temp dir");
    let tla = "---- MODULE EvalSorts ----
EXTENDS Integers, TLC
Seed == [cc |-> 0, aa |-> 0]
ASSUME \\A i \\in {1} : LET r == [aa |-> i, cc |-> 2] IN
  PrintT(ToString(r)) /\\ PrintT(TLCEval(r).aa) /\\ PrintT(ToString(r))
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
";
    let cfg = "INIT Init\nNEXT Next\n";
    check_every_mode(dir.path(), "EvalSorts", tla, cfg, |at, code, v| {
        assert_eq!(code, Some(0), "{at}: {v}");
        let want = ["\"[aa |-> 1, cc |-> 2]\"", "1", "\"[cc |-> 2, aa |-> 1]\""];
        assert_eq!(v["prints"], serde_json::json!(want), "{at}: {v}");
    });
}
