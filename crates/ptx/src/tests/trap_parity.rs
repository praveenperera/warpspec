//! The PTX simulator runs the catalog of `crates/lir/tests/trap_parity.rs`

use super::*;

#[path = "../../../lir/tests/support/trap_cases.rs"]
mod trap_cases;

/// PTX traps on an index out of range, a zero divisor and `MIN / -1` of every integer type, and
/// gives Rust's value for every other call
#[test]
fn ptx_traps_where_rust_does() {
    for (tag, p) in programs() {
        let mut mc = Machine::new(&p);
        for c in &trap_cases::calls() {
            let got = mc.call(&c.func, &[c.a, c.b]);
            match c.want {
                Some(v) => assert_eq!(got, Ok(Some(v)), "{tag}: {c:?}"),
                None => assert!(matches!(got, Err(Stop::Trap)), "{tag}: {c:?}: {got:?}"),
            }
        }
    }
}

/// The catalog's PTX, as written and optimized
pub(super) fn programs() -> [(&'static str, Ptx); 2] {
    let raw = trap_cases::module();
    warpspec_lir::verify_probe(raw.clone()).expect("a well-typed module");
    let calls = trap_cases::calls();
    let optimized = warpspec_lir::opt::optimize(&raw);
    [("traps", raw), ("traps-optimized", optimized)].map(|(tag, m)| {
        let cx = ModuleCx::new(&m).expect("a context");
        let mut data = DataSet::default();
        let cases: Vec<Function> = trap_cases::names(&calls)
            .iter()
            .map(|name| {
                let c = case::Case {
                    name: name.to_string(),
                    src: String::new(),
                    program: case::Program::Chain(vec![]),
                    params: vec![Int::U64; 2],
                    ret: case::Ret::Int(Int::U64),
                    rows: Vec::new(),
                };
                case_function(&cx, &mut data, &c).unwrap_or_else(|e| panic!("{name}: {e}"))
            })
            .collect();
        let mut funcs = data.functions(&cx).expect("the division helpers");
        funcs.extend(cases);
        let target = Target::new(89).expect("sm_89");
        let p = Ptx {
            version: target.ptx_version(),
            sm: target.sm(),
            data: data.data,
            funcs,
        };
        (tag, p)
    })
}
