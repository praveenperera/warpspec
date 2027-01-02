//! No entry point launches a model's kernels without the admission of its own mode

#[test]
fn no_launch_without_admission() {
    trybuild::TestCases::new().compile_fail("tests/compile_fail/*.rs");
}
