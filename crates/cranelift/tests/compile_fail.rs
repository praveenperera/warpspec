//! What the probe and verdict types rule out at compile time: a probe, compiled or loaded back
//! from its `.wscode` file, never enters the verdict search, never becomes a verdict model, and
//! a probe image never fills a verdict file

#[test]
fn a_probe_cannot_reach_a_verdict() {
    let t = trybuild::TestCases::new();
    t.compile_fail("tests/compile_fail/*.rs");
}
