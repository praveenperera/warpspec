use super::*;
use std::fmt::Write;
use std::process::Command;
use warpspec_abi::{BuildOutcome, MULT_MAX};
use warpspec_gen::pipeline::{CompileRequest, CompileTarget, compile};
use warpspec_interp::{Limits, Options, RunConfig, StartupOutcome, startup};
use warpspec_lir::CheckCoverage;
use warpspec_lir::{
    RustOptions, VerifiedModule, emit_rust_with,
    ir::Int,
    traced::{Event, TraceWalk},
};

fn fixture(name: &str) -> VerifiedModule {
    let path = root().join("crates/ptx/fixtures").join(name);
    startup(
        &path.with_extension("tla"),
        &path.with_extension("cfg"),
        RunConfig::recorded(Options::default(), Limits::default()),
        |outcome| {
            let StartupOutcome::Ready(ready) = outcome else {
                panic!("{name}")
            };
            let snap = ready.snapshot().unwrap();
            let input = snap
                .compiler_input(CompileRequest::verdict(CompileTarget::Gpu))
                .unwrap();
            Ok(compile(&input, Default::default())
                .unwrap()
                .lir()
                .unwrap()
                .clone())
        },
    )
    .unwrap()
}

fn packed_counts() -> VerifiedModule {
    use warpspec_lir::{
        build::{ModuleBuilder, StagedVal as V, TypedVal, abi},
        ir::{Pass, Ty},
    };
    let counts = [0, 1, MULT_MAX, MULT_MAX + 1, u32::MAX];
    let mut m = warpspec_gen::fixtures::width(counts.len() as u64).into_module();
    let mut b = ModuleBuilder::new(CheckCoverage::UNPRUNED);
    let ty = Ty::Array(Box::new(Ty::Int(Int::U64)), m.meta.words);
    let u = Ty::Int(Int::U32);
    b.func("build", u.clone(), false, |f| {
        f.param("s", ty.clone(), Pass::Ref)?;
        let t = f.param("t", ty, Pass::RefMut)?;
        let k = f.param("k", u.clone(), Pass::Value)?.get().cast(Int::U64)?;
        let mut b = f.body();
        b.assign(t.place().index(k.clone())?, V::u64(1))?;
        let n = V::array(u, counts.map(V::u32).to_vec())?.index(k)?;
        let tag = V::select(
            n.clone().eq(V::u32(0))?,
            V::u32(BuildOutcome::Disabled.to_bits()),
            V::u32(BuildOutcome::Built.to_bits()),
        )?;
        let raw = abi::pack_build(&mut b, TypedVal::from_val(tag)?, TypedVal::from_val(n)?)?;
        b.ret(raw)
    })
    .unwrap();
    m.funcs.retain(|f| f.name != "build");
    m.funcs.extend(b.finish().unwrap().funcs);
    warpspec_lir::verify(m).unwrap()
}

struct Log {
    lines: String,
    left: usize,
    table: Option<(HashSet<Vec<u64>>, usize)>,
}

impl Sink for Log {
    fn generated(&mut self) {
        unreachable!()
    }
    fn emit(&mut self, _: Value) {
        unreachable!()
    }
    fn overflow(&mut self) {
        unreachable!()
    }
    fn pruned(&mut self, _: u32) {
        unreachable!()
    }
    fn trace(&mut self, ev: Event<'_>) -> Result<bool, Error> {
        let out = &mut self.lines;
        match ev {
            Event::Kept {
                slot,
                copies,
                state,
            } => writeln!(out, "K {slot} {copies} {state:?}"),
            Event::Overflow {
                slot,
                site,
                check,
                cursor,
            } => writeln!(out, "O {slot} {site} {} {cursor:?}", u8::from(check)),
            Event::Pruned { slot, code, cursor } => writeln!(out, "P {slot} {code} {cursor:?}"),
            Event::Build {
                slot,
                copies,
                outcome,
                cursor,
                state,
            } => {
                let (tag, code, site) = outcome.operands();
                writeln!(
                    out,
                    "B {slot} {copies} {tag} {code} {site} {cursor:?} {state:?}"
                )
            }
        }
        .unwrap();
        if let (Some((seen, capacity)), Event::Kept { state, .. }) = (&mut self.table, ev)
            && !seen.contains(state)
        {
            if seen.len() == *capacity {
                return Ok(true);
            }
            seen.insert(state.to_vec());
        }
        self.left -= 1;
        Ok(self.left == 0)
    }
}

fn walk(it: &Interp, s: &[u64], which: TraceWalk, limit: usize) -> (String, u64) {
    let mut log = Log {
        lines: String::new(),
        left: limit,
        table: None,
    };
    let state = Value::Array(
        s.iter()
            .map(|&v| Value::int(Int::U64, i128::from(v)))
            .collect(),
    );
    let n = it.call(which.name(), &mut [state], Some(&mut log)).unwrap();
    (log.lines, u64_of(&n))
}

const RUST: &str = r#"
struct Log(usize);
impl Log { fn stop(&mut self)->bool {self.0-=1; self.0==0} }
impl TraceSink for Log {
 fn trace_kept(&mut self,k:u32,n:u32,s:&State)->bool {println!("K {k} {n} {s:?}");self.stop()}
 fn trace_overflow(&mut self,k:u32,a:u64,b:bool,c:&[u64])->bool {println!("O {k} {a} {} {c:?}",b as u8);self.stop()}
 fn trace_pruned(&mut self,k:u32,v:u32,c:&[u64])->bool {println!("P {k} {v} {c:?}");self.stop()}
 fn trace_build(&mut self,k:u32,n:u32,o:u32,v:u32,a:u64,c:&[u64],s:&State)->bool {
    println!("B {k} {n} {o} {v} {a} {c:?} {s:?}");self.stop()
 }
}
fn main(){
"#;

const CPP: &str = r#"
struct Log {
 unsigned left;
 void state(const State& s) {
    printf("[");
    for(unsigned i=0;i<WS_W;i++) printf("%s%llu",i?", ":"",(unsigned long long)s[i]);
    puts("]");
 }
 bool trace_kept(unsigned k,unsigned n,const State& s){
    printf("K %u %u ",k,n); state(s); return !--left;
 }
 template<class C> bool trace_overflow(unsigned k,unsigned long long a,bool b,const C& c){
    printf("O %u %llu %d [%llu]\n",k,a,b,(unsigned long long)c[0]); return !--left;
 }
 template<class C> bool trace_pruned(unsigned k,unsigned v,const C& c){
    printf("P %u %u [%llu]\n",k,v,(unsigned long long)c[0]); return !--left;
 }
 template<class C> bool trace_build(unsigned k,unsigned n,unsigned o,unsigned v,unsigned long long a,const C& c,const State& s){
    printf("B %u %u %u %u %llu [%llu] ",k,n,o,v,a,(unsigned long long)c[0]); state(s); return !--left;
 }
};
int main(){
"#;

fn compare(m: &VerifiedModule, inputs: &[(&[u64], usize, u64)]) {
    assert_eq!(m.shape().unwrap().famw, 1);
    let dir = tempfile::tempdir().unwrap();
    let it = Interp::new(m).unwrap().with_fuel(1_000_000);
    let optimized = warpspec_lir::opt::optimize(m);
    let opt = Interp::new(&optimized).unwrap();
    let mut expected = String::new();
    let mut rust = emit_rust_with(
        m,
        &RustOptions {
            emit_pruned_trace: false,
            ..Default::default()
        },
    )
    .unwrap()
    .code;
    rust.push_str(RUST);
    let mut cpp = CPP.to_owned();
    for &(s, limit, count) in inputs {
        for which in [TraceWalk::Full, TraceWalk::Ordered] {
            let (lines, n) = walk(&it, s, which, limit);
            assert_eq!(n, count, "{which:?} {s:?}");
            assert_eq!(walk(&opt, s, which, limit), (lines.clone(), n));
            writeln!(expected, "{lines}{n}").unwrap();
            let name = which.name();
            writeln!(
                rust,
                "println!(\"{{}}\", {name}(&{s:?}, &mut Log({limit})));"
            )
            .unwrap();
            let init = s
                .iter()
                .map(|v| format!("{v}ull"))
                .collect::<Vec<_>>()
                .join(",");
            writeln!(
                cpp,
                "{{State s={{{init}}}; Log sink{{{limit}}}; printf(\"%u\\n\",{name}(s,sink));}}"
            )
            .unwrap();
        }
    }
    let src = dir.path().join("trace.rs");
    let exe = dir.path().join("trace");
    std::fs::write(&src, rust + "}").unwrap();
    let output = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
        .args(["--edition=2024", "-O", "-o"])
        .arg(&exe)
        .arg(src)
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let output = Command::new(exe).output().unwrap();
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(String::from_utf8(output.stdout).unwrap(), expected);
    let gpu = GpuModule::try_from(m.clone()).unwrap();
    for d in [Dialect::Msl, Dialect::Cuda] {
        let code = c_head(d, m.meta.words) + &emit(&gpu, d).unwrap() + &cpp + "}";
        assert_eq!(
            sanitized(&code, dir.path(), "walk").unwrap(),
            expected,
            "{d:?}"
        );
    }
}

#[test]
fn packed_copy_boundaries() {
    let m = packed_counts();
    let s = &m.meta.init;
    let (full, n) = walk(&Interp::new(&m).unwrap(), s, TraceWalk::Full, 10);
    let fork = warpspec_abi::FORK_SITE;
    assert_eq!(n, u64::from(MULT_MAX) + 3);
    assert_eq!(
        full,
        format!(
            "K 1 1 [0, 1, 0, 0, 0]\nK 2 {MULT_MAX} [0, 0, 1, 0, 0]\nK 3 1 [0, 0, 0, 1, 0]\nO 3 {fork} 0 [0]\nK 4 1 [0, 0, 0, 0, 1]\nO 4 {fork} 0 [0]\n"
        )
    );
    compare(&m, &[(s, 10, n)]);
}

#[test]
fn ordered_arms_and_pruned_prefixes() {
    let m = fixture("OrderedMultiArm");
    let s = &m.meta.init;
    assert_eq!(
        walk(&Interp::new(&m).unwrap(), s, TraceWalk::Full, 10).0,
        "K 1 1 [32]\nK 2 1 [32]\nK 3 1 [32]\nP 4 1 [0]\nK 5 1 [34]\nO 6 0 1 [0]\n"
    );
    compare(&m, &[(s, 10, 6), (s, 4, 4)]);
    let m = fixture("PrunedShortBuffer");
    let s = &m.meta.init;
    assert_eq!(
        walk(&Interp::new(&m).unwrap(), s, TraceWalk::Full, 10).0,
        "K 1 1 [1824]\nP 1 1 [1]\nP 1 1 [3]\n"
    );
    compare(&m, &[(s, 1, 1), (s, 2, 2), (s, 10, 4)]);
}

#[test]
fn fault_before_wide_guard() {
    let m = fixture("CopyCountBoundary");
    let s = &m.meta.init;
    assert_eq!(
        walk(&Interp::new(&m).unwrap(), &s[5..], TraceWalk::Full, 10).0,
        format!(
            "O 2 0 1 [0]\nK 3 1 [31]\nO 3 {} 0 [0]\n",
            warpspec_abi::FORK_SITE
        )
    );
    compare(
        &m,
        &[
            (&s[..1], 10, 0),
            (&s[1..2], 10, 1),
            (&s[2..3], 2, 2),
            (&s[3..4], 10, 1),
            (&s[4..5], 10, 1),
            (&s[5..], 1, 1),
            (&s[5..], 10, 2),
        ],
    );
}

/// Every emitter's walk leaves the number of the value that did not fit and the limit it was past
#[test]
fn numbered_misfits() {
    use warpspec_lir::ir::MisfitKind;

    let m = fixture("NumberedMisfit");
    let it = Interp::new(&m).unwrap();
    let mut stops = Vec::new();
    let values = [
        ("0", "x", MisfitKind::Int),
        ("1", "y", MisfitKind::Int),
        ("2", "z", MisfitKind::Int),
        ("3", "z", MisfitKind::SeqLen),
        ("4", "w", MisfitKind::Int),
    ];
    for (slot, at, kind) in values {
        let mut s = m.meta.init.clone();
        let (lines, n) = loop {
            let (lines, n) = walk(&it, &s, TraceWalk::Full, 10);
            if lines.contains("O ") {
                break (lines, n);
            }
            let kept = lines.lines().find(|l| l.starts_with(&format!("K {slot} ")));
            let state = kept
                .expect("the slot has a successor")
                .split_once('[')
                .unwrap()
                .1;
            s = state
                .trim_end_matches(']')
                .split(", ")
                .map(|w| w.parse().unwrap())
                .collect();
        };
        let stop = lines.lines().find(|l| l.starts_with("O ")).unwrap();
        let mut fields = stop.split(' ').skip(1);
        assert_eq!(fields.next(), Some(slot), "{stop}");
        let site = warpspec_abi::classify_site(fields.next().unwrap().parse().unwrap());
        let misfit = m.meta.misfit(site);
        let named = misfit.map(|v| (v.at.as_str(), v.kind));
        assert_eq!(named, Some((at, kind)), "{stop}");
        stops.push((s, n));
    }
    let inputs: Vec<_> = stops.iter().map(|(s, n)| (s.as_slice(), 10, *n)).collect();
    compare(&m, &inputs);
}

#[test]
fn mask_widths() {
    let m = fixture("MaskWidths");
    compare(&m, &[(&m.meta.init, 10, 1)]);
}

#[test]
fn table_exhaustion_after_duplicates() {
    let m = fixture("OrderedMultiArm");
    let mut sink = Log {
        lines: String::new(),
        left: 10,
        table: Some((HashSet::new(), 1)),
    };
    let s = Value::Array(vec![Value::int(Int::U64, i128::from(m.meta.init[0]))]);
    let n = Interp::new(&m)
        .unwrap()
        .call(TraceWalk::Full.name(), &mut [s], Some(&mut sink))
        .unwrap();
    assert_eq!(u64_of(&n), 5);
    assert_eq!(
        sink.lines,
        "K 1 1 [32]\nK 2 1 [32]\nK 3 1 [32]\nP 4 1 [0]\nK 5 1 [34]\n"
    );
    assert_eq!(sink.table.unwrap().0, HashSet::from([vec![32]]));
}

#[test]
fn fault_before_pruned_truncation() {
    use warpspec_lir::{build::StagedVal, ir::Stmt};
    let mut m = fixture("PrunedShortBuffer").into_module();
    let code = warpspec_abi::PRUNED_TRUNCATED;
    let f = m.funcs.iter_mut().find(|f| f.name == "pruned").unwrap();
    f.body.stmts = vec![Stmt::Return(Some(StagedVal::u32(code).into_expr()))];
    let m = warpspec_lir::verify(m).unwrap();
    let s = [1824];
    assert_eq!(
        walk(&Interp::new(&m).unwrap(), &s, TraceWalk::Full, 10).0,
        format!("O 0 0 1 [0]\nP 1 {code} [0]\nP 1 {code} [1]\nP 1 {code} [2]\n")
    );
    compare(&m, &[(&s, 1, 1), (&s, 10, 4)]);
}
