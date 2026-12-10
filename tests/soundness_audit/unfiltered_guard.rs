//! The harness refuses a `soundness_audit` run with no test filter, since the whole suite
//! takes 40 minutes or more and belongs to the release gate; options that take a value
//! (`--skip foo`, `--test-threads 4`) must not pass for a filter

use crate::harness::{audit_run_allowed, has_test_filter};

const AUDIT: &str = "/work/target/debug/deps/soundness_audit-0123456789abcdef";

#[test]
fn only_a_filtered_or_opted_in_audit_run_is_allowed() {
    let cases: [(&[&str], Option<&str>, bool); 18] = [
        (&[], None, false),
        (&["--test-threads", "4"], None, false),
        (&["--skip", "foo"], None, false),
        (&["--skip=foo", "--nocapture"], None, false),
        (
            &[
                "--color",
                "never",
                "--format",
                "pretty",
                "-Z",
                "unstable-options",
            ],
            None,
            false,
        ),
        (
            &["--shuffle-seed", "7", "--logfile", "out.txt"],
            None,
            false,
        ),
        (&["--"], None, false),
        (&["lazy_union"], None, true),
        (&["--exact", "foo"], None, true),
        (&["--test-threads", "4", "lazy_union"], None, true),
        (&["--skip", "foo", "--", "--odd-name"], None, true),
        // an empty filter matches every test, even beside a real one
        (&[""], None, false),
        (&["--", ""], None, false),
        (&["lazy_union", ""], None, false),
        (&["--", "lazy_union", ""], None, false),
        (&[], Some("1"), true),
        (&["--test-threads", "4"], Some("1"), true),
        (&[], Some("0"), false),
    ];
    for (args, full, allowed) in cases {
        assert_eq!(
            audit_run_allowed(AUDIT, args, full),
            allowed,
            "args {args:?} with {full:?}"
        );
    }
    assert!(!has_test_filter(&["--test-threads", "4"]));
    assert!(has_test_filter(&["lazy_union"]));
}

#[test]
fn other_suites_run_unfiltered() {
    for argv0 in [
        "/work/target/debug/deps/check-0123456789abcdef",
        "/work/target/debug/deps/cross_product-0123456789abcdef",
        "/work/target/debug/deps/soundness_audits-0123456789abcdef",
    ] {
        assert!(audit_run_allowed::<&str>(argv0, &[], None), "{argv0}");
    }
    assert!(audit_run_allowed::<&str>("soundness_audit", &["x"], None));
    assert!(!audit_run_allowed::<&str>("soundness_audit", &[], None));
}
