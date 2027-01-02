use super::*;
use crate::{Budget, Dom, Interner, Value};
use warpspec_value::error::{Fault, R};

#[test]
fn malformed_utf8_lengths_match_java() {
    assert_eq!(java_malformed_len(b"ok\xff"), 1);
    assert_eq!(java_malformed_len(b"\xe2\x28\xa1"), 3);
    assert_eq!(java_malformed_len(b"\xe0\x80"), 2);
    assert_eq!(java_malformed_len(b"\xe2\x82"), 1);
    assert_eq!(java_malformed_len(b"\xf4\x90\x80\x80"), 4);
    assert_eq!(java_malformed_len(b"\xed\xa0\x80"), 3);
}

#[test]
fn txt_options_read_the_charset_and_open_options() {
    let i = Interner::default();
    let opts = rec(
        &i,
        vec![
            ("format", s(&i, "TXT")),
            ("charset", s(&i, "us-ascii")),
            ("openOptions", seq(vec![s(&i, "APPEND"), s(&i, "CREATE")])),
        ],
    );
    let t = txt_options(&opts, "Serialize", Budget::TLC32_TEST)
        .unwrap()
        .unwrap();
    assert!(t.ascii);
    assert_eq!(
        t.open,
        Some(vec!["APPEND".to_string(), "CREATE".to_string()])
    );
    assert!(t.charset_holds("abc"));
    assert!(!t.charset_holds("é"));
    assert!(OPEN_OPTIONS.contains(&"APPEND"));

    let mixed = rec(
        &i,
        vec![
            ("format", s(&i, "TXT")),
            ("charset", s(&i, "UTF-8")),
            ("openOptions", seq(vec![Value::Int(1)])),
        ],
    );
    let t = txt_options(&mixed, "Serialize", Budget::TLC32_TEST)
        .unwrap()
        .unwrap();
    assert!(!t.ascii && t.open.is_none() && t.charset_holds("é"));

    let latin = rec(
        &i,
        vec![("format", s(&i, "TXT")), ("charset", s(&i, "ISO-8859-1"))],
    );
    assert!(
        txt_options(&latin, "Serialize", Budget::TLC32_TEST)
            .unwrap()
            .is_none()
    );
    assert!(
        txt_options(&Value::empty_seq(), "Serialize", Budget::TLC32_TEST)
            .unwrap()
            .is_none()
    );
    let bin = rec(&i, vec![("format", s(&i, "BIN"))]);
    assert_eq!(
        eval_msg(txt_options(&bin, "Deserialize", Budget::TLC32_TEST)),
        "Deserialize in the BIN format, which TLC evaluates as its definition's CHOOSE over an infinite set"
    );
}

fn s(i: &Interner, x: &str) -> Value {
    Value::Str(i.atom(x))
}

fn seq(xs: Vec<Value>) -> Value {
    Value::seq(xs, Budget::TLC32_TEST).unwrap()
}

fn rec(i: &Interner, fs: Vec<(&str, Value)>) -> Value {
    Value::rec(
        fs.into_iter().map(|(n, v)| (i.atom(n), v)).collect(),
        Budget::TLC32_TEST,
    )
    .unwrap()
}

fn eval_msg(r: R<impl std::fmt::Debug>) -> String {
    match r {
        Err(Fault::Eval(m)) => m,
        other => panic!("expected an evaluation error, got {other:?}"),
    }
}

/// A record is written in its fields' intern order, which is TLC's, and reads back with
/// sets as sequences and functions as records
#[test]
fn json_round_trips_as_the_json_module_does() {
    let i = Interner::default();
    let v = rec(
        &i,
        vec![
            ("n", Value::Int(3)),
            (
                "s",
                Value::set(vec![Value::Int(2), Value::Int(1)], Budget::TLC32_TEST, true).unwrap(),
            ),
            ("t", seq(vec![s(&i, "a\nb"), Value::FALSE])),
            (
                "f",
                Value::fun(
                    vec![(Value::Int(2), Value::Int(0))],
                    Dom::Listed,
                    Budget::TLC32_TEST,
                )
                .unwrap(),
            ),
        ],
    );
    let j = to_json(&v, Budget::TLC32_TEST).unwrap();
    assert_eq!(j, r#"{"n":3,"s":[1,2],"t":["a\nb",false],"f":{"2":0}}"#);
    let back = json_file_value(&j, "d.json", &i, Budget::TLC32_TEST).unwrap();
    let get = |f: &str| back.apply(&s(&i, f), Budget::TLC32_TEST).unwrap().unwrap();
    assert_eq!(get("n"), Value::Int(3));
    assert_eq!(get("s"), seq(vec![Value::Int(1), Value::Int(2)]));
    assert_eq!(get("f"), rec(&i, vec![("2", Value::Int(0))]));
    assert_eq!(get("t"), seq(vec![s(&i, "a\nb"), Value::FALSE]));
}

#[test]
fn json_writes_arrays_objects_and_escapes() {
    let i = Interner::default();
    let tup = seq(vec![Value::Int(7), Value::Model(i.atom("m"))]);
    assert_eq!(to_json(&tup, Budget::TLC32_TEST).unwrap(), r#"[7,"m"]"#);
    assert_eq!(
        to_json_array(&tup, Budget::TLC32_TEST).unwrap(),
        r#"[7,"m"]"#
    );
    // a tuple as an object is keyed by its 0-based positions
    assert_eq!(
        to_json_object(&tup, Budget::TLC32_TEST).unwrap(),
        r#"{"0":7,"1":"m"}"#
    );
    let f = Value::fun(
        vec![
            (Value::Int(3), s(&i, "q\"\u{1}\u{2028}")),
            (Value::Int(5), Value::TRUE),
        ],
        Dom::Listed,
        Budget::TLC32_TEST,
    )
    .unwrap();
    assert_eq!(
        to_json_array(&f, Budget::TLC32_TEST).unwrap(),
        r#"{"3":"q\"\u0001\u2028","5":true}"#
    );
    let r = rec(&i, vec![("a", Value::Int(1))]);
    assert_eq!(
        eval_msg(to_json_array(&r, Budget::TLC32_TEST)),
        "ToJsonArray of [a |-> 1]"
    );
    assert_eq!(
        eval_msg(to_json_object(&Value::Int(1), Budget::TLC32_TEST)),
        "1 as a JSON object"
    );
}

#[test]
fn json_files_write_and_read_as_the_json_module_does() {
    let i = Interner::default();
    let xs = seq(vec![
        rec(&i, vec![("k", Value::Int(1))]),
        seq(vec![Value::Int(2)]),
    ]);
    assert_eq!(
        nd_json_file_text(&xs, Budget::TLC32_TEST).unwrap(),
        "{\"k\":1}\n[2]\n"
    );
    assert_eq!(
        json_file_text(&xs, Budget::TLC32_TEST).unwrap(),
        r#"[{"k":1},[2]]"#
    );
    let set = Value::set(vec![Value::Int(1)], Budget::TLC32_TEST, true).unwrap();
    assert!(matches!(
        json_file_text(&set, Budget::TLC32_TEST),
        Err(Fault::Module(_))
    ));
    assert!(matches!(
        nd_json_file_text(&set, Budget::TLC32_TEST),
        Err(Fault::Module(_))
    ));

    let back = nd_json_file_value(
        "{\"k\":1}\n\n  [2, 4294967297]  \r\n",
        "p",
        &i,
        Budget::TLC32_TEST,
    )
    .unwrap();
    assert_eq!(
        back,
        seq(vec![
            rec(&i, vec![("k", Value::Int(1))]),
            seq(vec![Value::Int(2), Value::Int(1)]),
        ])
    );
    // lenient Gson reads `nope` as the string "nope", so tier 0 refuses it
    match nd_json_file_value("1\nnope\n", "p", &i, Budget::TLC32_TEST) {
        Err(Fault::Unsupported(m)) => assert!(m.starts_with("reading p at line 2, "), "{m}"),
        other => panic!("expected a refusal, got {other:?}"),
    }
    assert_eq!(
        eval_msg(json_file_value("null", "p", &i, Budget::TLC32_TEST)),
        "JSON null has no TLA+ value"
    );
    for text in ["{}", r#"{"nested":[{}]}"#] {
        assert!(matches!(
            json_file_value(text, "p", &i, Budget::TLC32_TEST),
            Err(Fault::Unsupported(_))
        ));
    }
    assert!(matches!(
        nd_json_file_value("1\n{}\n", "p", &i, Budget::TLC32_TEST),
        Err(Fault::Unsupported(_))
    ));
}

#[test]
fn java_format_takes_positional_and_sequential_strings() {
    let ps = vec!["{1, 2}".to_string(), "10".to_string()];
    assert_eq!(java_format("%1$s#%2$s", &ps).unwrap(), "{1, 2}#10");
    assert_eq!(java_format("%s,%s 100%%", &ps).unwrap(), "{1, 2},10 100%");
    assert_eq!(
        eval_msg(java_format("%d", &ps)),
        "CSVWrite: d != java.lang.String"
    );
    assert_eq!(
        java_format("[%-4s|%3S|%<s]", &ps).unwrap(),
        "[{1, 2}| 10|10]"
    );
    assert_eq!(
        java_format("%2$h %h %B %1$.2s", &ps).unwrap(),
        "61f d4ab1315 TRUE {1"
    );
    assert_eq!(eval_msg(java_format("%-s", &ps)), "CSVWrite: %-s");
    assert_eq!(
        eval_msg(java_format("%3$s", &ps)),
        "CSVWrite: Format specifier '%3$s'"
    );
    assert!(matches!(
        java_format("%9999999s", &ps),
        Err(Fault::Unsupported(_))
    ));
}

#[test]
fn java_format_handles_alias_specifiers_and_refuses_bad_ones() {
    let ps = vec!["a".to_string(), "1".to_string()];
    let ab = vec!["ab".to_string(), "1".to_string()];
    let x1 = vec!["x".to_string(), "1".to_string()];
    assert_eq!(java_format("%s := %s\n", &ps).unwrap(), "a := 1\n");
    assert_eq!(java_format("%-4s|%3s%%", &ps).unwrap(), "a   |  1%");
    assert_eq!(java_format("%S=%1$s", &ab).unwrap(), "AB=ab");
    assert_eq!(java_format("%.1s%2$10s", &ab).unwrap(), "a         1");
    assert_eq!(java_format("%-3.1S|", &ab).unwrap(), "A  |");
    assert_eq!(
        java_format("%1$s=%2$s (%<s)%n", &x1).unwrap(),
        format!("x=1 (1){}", super::java_text::LINE_END)
    );
    assert_eq!(java_format("%s %<S", &ab).unwrap(), "ab AB");

    for bad in [
        "%d",
        "%s %s %s",
        "50%",
        "%0s",
        "%05s",
        "%-s",
        "%+s",
        "%#s",
        "%0$s",
        "%3$s",
        "%<s",
        "%5n",
        "%18446744073709551615s",
        "%.99999999999s",
        "%99999999999$s",
    ] {
        assert!(
            matches!(java_format(bad, &ps), Err(Fault::Eval(_))),
            "{bad}: {:?}",
            java_format(bad, &ps)
        );
    }
    assert_eq!(
        java_format("%70000s", &ps).unwrap(),
        format!("{}a", " ".repeat(69_999))
    );
    assert!(matches!(
        java_format("%1048577s", &ps),
        Err(Fault::Unsupported(_))
    ));
}

#[test]
fn csv_lines_and_fields_split_as_java_does() {
    assert_eq!(java_lines("a\r\nb\rc\n\nd\n"), vec!["a", "b", "c", "", "d"]);
    assert!(java_lines("").is_empty());
    assert_eq!(java_split("a#b##", "#").unwrap(), vec!["a", "b"]);
    assert_eq!(java_split("#a", "#").unwrap(), vec!["", "a"]);
    assert_eq!(java_split("", "#").unwrap(), vec![""]);
    assert!(java_split("##", "#").unwrap().is_empty());
    assert!(matches!(java_split("a|b", "|"), Err(Fault::Unsupported(_))));
}

#[test]
fn doubles_parse_as_java_does() {
    let p = |s: &str| java_parse_double(s).map(|r| r.unwrap());
    assert_eq!(p(" 0.05 "), Some(0.05));
    assert_eq!(p("-1e2d"), Some(-100.0));
    assert_eq!(p("0x1.8p1"), Some(3.0));
    assert_eq!(p("0x1p2147483648"), Some(f64::INFINITY));
    assert_eq!(p("0x1p-2147483649"), Some(0.0));
    assert_eq!(p("0x1p99999999999"), Some(f64::INFINITY));
    assert_eq!(p("0x1p-99999999999"), Some(0.0));
    assert_eq!(p("-0x1p+999999999999"), Some(f64::NEG_INFINITY));
    assert_eq!(p("0x0p999999999999"), Some(0.0));
    assert_eq!(p("0x1p999999999999x"), None);
    assert_eq!(p("-Infinity"), Some(f64::NEG_INFINITY));
    assert!(p("NaN").unwrap().is_nan());
    assert_eq!(p("inf"), None);
    assert_eq!(p("1,5"), None);
    assert!(matches!(
        java_parse_double("0x1.00000000000001p0"),
        Some(Err(Fault::Unsupported(_)))
    ));
}
#[test]
fn chi_square_decides_as_commons_math() {
    let i = Interner::default();
    let ints = |xs: &[i64]| seq(xs.iter().map(|&x| Value::Int(x)).collect());
    let even = ints(&[10, 10]);
    assert_eq!(
        chi_square(&even, &even, "0.05", Budget::TLC32_TEST).unwrap(),
        Value::TRUE
    );
    // a statistic of 20 on one degree of freedom has a p-value near 7.7e-6
    assert_eq!(
        chi_square(&even, &ints(&[20, 0]), "0.05", Budget::TLC32_TEST).unwrap(),
        Value::FALSE
    );
    // the expected counts are rescaled to the observed total
    assert_eq!(
        chi_square(&ints(&[1, 1]), &ints(&[50, 52]), "0.05", Budget::TLC32_TEST).unwrap(),
        Value::TRUE
    );
    // every observed count 0 gives a NaN p-value, which never rejects
    assert_eq!(
        chi_square(&even, &ints(&[0, 0]), "0.05", Budget::TLC32_TEST).unwrap(),
        Value::TRUE
    );
    // records pair in their stored order
    let r = rec(&i, vec![("a", Value::Int(20)), ("b", Value::Int(0))]);
    assert_eq!(
        chi_square(&even, &r, "0.05", Budget::TLC32_TEST).unwrap(),
        Value::FALSE
    );
    assert_eq!(
        eval_msg(chi_square(&even, &even, "0.6", Budget::TLC32_TEST)),
        "ChiSquare: the significance 0.6 is outside (0, 0.5]"
    );
    assert_eq!(
        eval_msg(chi_square(&even, &even, "x", Budget::TLC32_TEST)),
        "Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.Value tlc2.overrides.Statistics.chiSquare(tlc2.value.impl.Value,tlc2.value.impl.Value,tlc2.value.impl.Value),\nbut it produced the following error:\nFor input string: \"x\""
    );
    assert_eq!(
        eval_msg(chi_square(
            &ints(&[1]),
            &ints(&[1]),
            "0.05",
            Budget::TLC32_TEST
        )),
        "ChiSquare: 1 expected counts, fewer than 2"
    );
    assert!(matches!(
        chi_square(&Value::Int(1), &even, "0.05", Budget::TLC32_TEST),
        Err(Fault::Module(_))
    ));
}

#[test]
fn svg_elements_print_with_their_children() {
    let i = Interner::default();
    let elem = |name: &str, attrs: Value, text: &str, children: Value| {
        rec(
            &i,
            vec![
                ("name", s(&i, name)),
                ("attrs", attrs),
                ("innerText", s(&i, text)),
                ("children", children),
            ],
        )
    };
    let circle = elem(
        "circle",
        rec(&i, vec![("cx", s(&i, "1")), ("stroke_width", s(&i, "2"))]),
        "a<<b>>",
        Value::empty_seq(),
    );
    let g = elem("g", Value::empty_seq(), "", seq(vec![circle.clone()]));
    assert_eq!(
        svg_elem_made(&g, Budget::TLC32_TEST, &|_| ()).unwrap(),
        "<g><circle cx='1' stroke-width='2'>a&lt;&lt;b&gt;&gt;</circle></g>"
    );
    let bad = elem(
        "g",
        rec(&i, vec![("cx", Value::Int(1))]),
        "",
        Value::empty_seq(),
    );
    assert_eq!(
        eval_msg(svg_elem_made(&bad, Budget::TLC32_TEST, &|_| ())),
        "SVGElemToString: the attribute cx is 1, not a string"
    );
    assert_eq!(
        eval_msg(svg_elem_made(&Value::Int(3), Budget::TLC32_TEST, &|_| ())),
        "SVGElemToString: an SVG element must be a record, not 3"
    );
}

#[test]
fn svg_points_follow_java_int_arithmetic() {
    let i = Interner::default();
    let n = Value::Int;
    assert_eq!(
        ring_node([&n(0), &n(0), &n(10), &n(1), &n(4)], &i, Budget::TLC32_TEST).unwrap(),
        rec(&i, vec![("x", n(0)), ("y", n(10))])
    );
    assert_eq!(
        ring_node([&n(5), &n(5), &n(10), &n(2), &n(4)], &i, Budget::TLC32_TEST).unwrap(),
        rec(&i, vec![("x", n(-5)), ("y", n(5))])
    );
    let from = rec(&i, vec![("x", n(0)), ("y", n(0))]);
    let to = rec(&i, vec![("x", n(10)), ("y", n(-21))]);
    assert_eq!(
        point_on_line(&from, &to, &n(2), &i, Budget::TLC32_TEST).unwrap(),
        rec(&i, vec![("x", n(5)), ("y", n(-10))])
    );
    assert_eq!(
        eval_msg(point_on_line(&n(1), &to, &n(2), &i, Budget::TLC32_TEST)),
        "Attempted to apply the operator overridden by the Java method\npublic static tlc2.value.impl.Value tlc2.overrides.SVG.pointOnLine(tlc2.value.impl.RecordValue,tlc2.value.impl.RecordValue,tlc2.value.impl.IntValue) throws java.lang.Exception,\nbut it produced the following error:\nCannot cast tlc2.value.impl.IntValue to tlc2.value.impl.RecordValue"
    );
    assert_eq!(
        eval_msg(ring_node(
            [&n(1 << 40), &n(0), &n(1), &n(1), &n(1)],
            &i,
            Budget::TLC32_TEST
        )),
        "NodeOfRingNetwork of 1099511627776, past TLC's integers"
    );
}
/// Each template beside the exception Java 21 throws formatting `ab` and `1` with it
#[test]
fn a_rejected_format_throws_javas_exception() {
    let params = ["ab".to_string(), "1".to_string()];
    for (template, class, message) in [
        (
            "%d",
            "IllegalFormatConversionException",
            "d != java.lang.String",
        ),
        (
            "%0s",
            "FormatFlagsConversionMismatchException",
            "Conversion = s, Flags = 0",
        ),
        (
            "%#s",
            "FormatFlagsConversionMismatchException",
            "Conversion = s, Flags = #",
        ),
        (
            "% S",
            "FormatFlagsConversionMismatchException",
            "Conversion = s, Flags =  ",
        ),
        ("%y", "UnknownFormatConversionException", "Conversion = 'y'"),
        ("%-s", "MissingFormatWidthException", "%-s"),
        ("%2$-%", "MissingFormatWidthException", "%-%"),
        (
            "%0$s",
            "IllegalFormatArgumentIndexException",
            "Illegal format argument index = 0",
        ),
        (
            "%99999999999$s",
            "IllegalFormatArgumentIndexException",
            "Format argument index: (not representable as int)",
        ),
        (
            "%99999999999s",
            "IllegalFormatWidthException",
            "-2147483648",
        ),
        (
            "%.99999999999s",
            "IllegalFormatPrecisionException",
            "-2147483648",
        ),
        ("%-n", "IllegalFormatFlagsException", "Flags = '-'"),
        ("%#%", "IllegalFormatFlagsException", "Flags = '#'"),
        (
            "%tY",
            "IllegalFormatConversionException",
            "Y != java.lang.String",
        ),
        (
            "%Tx",
            "UnknownFormatConversionException",
            "Conversion = 'tx'",
        ),
        (
            "%<s",
            "MissingFormatArgumentException",
            "Format specifier '%<s'",
        ),
        (
            "%<Tb",
            "MissingFormatArgumentException",
            "Format specifier '%<TB'",
        ),
        (
            "%3$s",
            "MissingFormatArgumentException",
            "Format specifier '%3$s'",
        ),
        (
            "%1$<s",
            "MissingFormatArgumentException",
            "Format specifier '%<s'",
        ),
        ("%  s", "DuplicateFormatFlagsException", "Flags = ' '"),
        ("%5n", "IllegalFormatWidthException", "5"),
        ("%.2%", "IllegalFormatPrecisionException", "2"),
        // a template is read whole before it is formatted
        (
            "%3$s%y",
            "UnknownFormatConversionException",
            "Conversion = 'y'",
        ),
        ("%", "UnknownFormatConversionException", "Conversion = '%'"),
    ] {
        let Err(FormatFailure::Thrown(e)) = format_strings(template, &params) else {
            panic!("{template} gave a text");
        };
        assert_eq!(
            (e.class, e.message.as_str()),
            (format!("java.util.{class}").as_str(), message),
            "{template}"
        );
    }
    // a width Java pads to is no exception
    assert!(matches!(
        format_strings("%2000000s", &params),
        Err(FormatFailure::Unwritten(_))
    ));
}
