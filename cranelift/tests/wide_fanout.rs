//! A state with more successors than a fresh buffer has room for makes the compiled code grow
//! the buffer mid-call, which must keep every state and, with every successor kept, record no
//! event stream

use warpspec_cranelift::{CompiledModel, StateBuf};

/// More than the 64 states a fresh buffer holds, so the code grows it twice
const FANOUT: u64 = 200;

/// A model whose state 0 generates `0, 1, ..., FANOUT - 1`, each a successor of its own
fn src() -> String {
    let emits: String = (0..FANOUT)
        .map(|k| format!("        sink.generated();\n        sink.emit(&[s[0] + {k}]);\n"))
        .collect();
    format!(
        r#"
pub const W: usize = 1;
pub const CHECK_DEADLOCK: bool = false;
pub const INIT_GENERATED: u64 = 0;
pub const INV_EVAL_ERROR: u32 = 1 << 30;
pub const INV_OVERFLOW: u32 = 1 << 29;
pub type State = [u64; W];
pub trait Sink {{
    fn generated(&mut self);
    fn emit(&mut self, s: &State);
    fn overflow(&mut self);
}}
pub fn successors<S: Sink>(s: &State, sink: &mut S) -> u32 {{
    if s[0] == 0 {{
{emits}        return {FANOUT};
    }}
    0
}}
pub fn invariants_hold(s: &State) -> u32 {{
    0
}}
pub fn fingerprint(s: &State) -> u64 {{
    s[0]
}}
"#
    )
}

/// The states in `buf`, as their one word
fn states(buf: &StateBuf) -> Vec<u64> {
    buf.states().map(|s| s[0]).collect()
}

#[test]
fn a_wide_fanout_grows_the_buffer() {
    let m = warpspec_lir::lower(&src()).expect("lowers");
    let want: Vec<u64> = (0..FANOUT).collect();
    let model = CompiledModel::compile(&m).unwrap_or_else(|e| panic!("{e}"));
    let mut buf = StateBuf::new(1);
    // twice, so the second call starts from the buffer the first grew
    for _ in 0..2 {
        buf.clear();
        assert_eq!(model.successors(&[0], &mut buf), FANOUT as u32);
        assert_eq!(states(&buf), want);
        assert_eq!(buf.generated_count(), FANOUT);
        assert!(buf.events().is_empty());
    }
}
