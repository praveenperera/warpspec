//! What the probe and verdict types rule out at compile time: a probe, compiled or loaded back
//! from its `.wscode` file, never enters the verdict search, never becomes a verdict model, a probe
//! image never fills a verdict file, and a probe module never becomes a runner's model file

#[test]
fn a_probe_cannot_reach_a_verdict() {
    let t = trybuild::TestCases::new();
    t.compile_fail("tests/compile_fail/*.rs");
}
