//! Functions whose domain changes at run time generate as maps: a domain bitset over a
//! universe of keys and a value per key. The fixtures' counts against TLC are checked by
//! `cargo xtask verify sweep-check`; these tests pin the types the generator picks, that the
//! models compile, and that what it cannot lower is refused rather than approximated

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{Duration, Instant};

/// The stack rustc gets, as the runner gives it: rustc reads `RUST_MIN_STACK` too, so a small
/// one set for the test threads would otherwise overflow it on deeply nested generated code
const RUSTC_STACK: &str = "268435456";

fn regress(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../specs/regress")
        .join(name)
}

fn generate(spec: &Path, cfg: &Path, out: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_warpspec-gen"))
        .arg(spec)
        .arg(cfg)
        .arg(out)
        .output()
        .unwrap()
}

/// Generates a fixture and compiles the model on its own; returns its source
fn generate_and_build(name: &str, cfg: &str) -> String {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("maps");
    std::fs::create_dir_all(&dir).unwrap();
    let crate_name = cfg.trim_end_matches(".cfg").to_lowercase();
    let out = dir.join(format!("{crate_name}.rs"));
    let g = generate(&regress(name), &regress(cfg), &out);
    assert!(g.status.success(), "{}", String::from_utf8_lossy(&g.stderr));
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
    let built = Command::new(rustc)
        .env("RUST_MIN_STACK", RUSTC_STACK)
        .args(["--edition", "2024", "--crate-type", "lib", "--crate-name"])
        .arg(&crate_name)
        .arg("--out-dir")
        .arg(&dir)
        .arg(&out)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "generated model does not compile:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    std::fs::read_to_string(&out).unwrap()
}

#[test]
fn zero_based_sequences_and_init_domains_pack_as_maps() {
    let src = generate_and_build("MapZSeq.tla", "MapZSeq.cfg");
    // 121 zero-based sequences of up to 4 elements from TypeOK: keys 0..3, values 0..2
    assert!(src.contains("//! - s: function over a subset of 4 keys -> 0..2"));
    // Init's functions on 0..n for n = 0..4, typed from Init: keys 0..4 and nothing more,
    // as `DOMAIN f \ {i}` asks for no key i can be outside the domain
    assert!(src.contains("//! - f: function over a subset of 5 keys -> -1..30"));
    assert!(src.contains("pub const INIT: [State; 121]"));
}

#[test]
fn empty_bags_have_a_listed_domain_even_from_empty_intervals() {
    let dir = inline_model(
        "EmptyBags",
        r"EXTENDS Integers, Bags
VARIABLE net
Init == net = [i \in 0..1 |-> IF i = 0 THEN EmptyBag ELSE SetToBag(2..1)]
Next == net' = net
Inv == DOMAIN net[0] = {} /\ DOMAIN net[1] = {}
",
        "INIT Init\nNEXT Next\nINVARIANT Inv\n",
    );
    let result = run_model(
        &dir,
        r#"mod model;
use model::*;
fn main() {
    assert_eq!(INIT.len(), 1);
    println!("{}", invariants_hold(&INIT[0], &Params));
}
"#,
    );
    assert_eq!(result.trim(), "0");
}

#[test]
fn bags_widen_their_keys_from_next() {
    let src = generate_and_build("MapBag.tla", "MapBag.cfg");
    // Init gives keys "a" and "b"; Send stores "c"
    assert!(src.contains("//! - net: function over a subset of 3 keys -> 0..31"));
}

/// Generates `spec` with `cfg`, under `--int-bits bits` where given, asserting it succeeds
/// within `limit`; returns the model's source
fn generate_within(spec: &Path, cfg: &Path, bits: Option<u32>, limit: Duration) -> String {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("maps_room");
    std::fs::create_dir_all(&dir).unwrap();
    let name = cfg.file_stem().unwrap().to_string_lossy().to_lowercase();
    let out = dir.join(format!("{name}-{bits:?}.rs"));
    let start = Instant::now();
    let g = Command::new(env!("CARGO_BIN_EXE_warpspec-gen"))
        .arg(spec)
        .arg(cfg)
        .arg(&out)
        .args(
            bits.iter()
                .flat_map(|b| ["--int-bits".to_string(), b.to_string()]),
        )
        .current_dir(spec.parent().unwrap())
        .output()
        .unwrap();
    assert!(g.status.success(), "{}", String::from_utf8_lossy(&g.stderr));
    assert!(start.elapsed() < limit, "took {:?}", start.elapsed());
    std::fs::read_to_string(&out).unwrap()
}

#[test]
fn bag_keys_built_by_arithmetic_settle_at_the_integer_room() {
    // Init gives the token q = 0, and node 1 passes on q + c for c up to the 2-bit encoding's
    // 3: the keys widen past 3 of Init's once, and creeping on by at most 3 a round after
    // that are held to it, rather than widening 3 further each round until the round limit
    let src = generate_within(
        &regress("MapBagArith.tla"),
        &regress("MapBagArith.cfg"),
        Some(2),
        Duration::from_secs(30),
    );
    assert!(src.contains("//! - net: [2 keys -> function over a subset of 4 keys -> -3..4]"));
}

/// Each of three bags has a payload and two token colors for each q in -7..7
#[test]
fn ewd998_pcal_bag_keys_settle() {
    let dir =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../corpus/examples/specifications/ewd998");
    if !dir.is_dir() {
        eprintln!("skipped: corpus/examples is not checked out");
        return;
    }
    let start = Instant::now();
    let (model, _) = warpspec_gen::direct_lir::stage_model([
        PathBuf::from("gen"),
        dir.join("EWD998PCal.tla"),
        dir.join("EWD998PCal.cfg"),
        PathBuf::from("model.rs"),
    ])
    .unwrap();
    let (_, network) = model
        .layout
        .vars
        .iter()
        .find(|(name, _)| name == "network")
        .unwrap();
    assert_eq!(network.set_bits(), 3 * (1 + 2 * 15));
    assert!(start.elapsed() < Duration::from_secs(600));
}

#[test]
fn counterexample_fixture_builds() {
    let src = generate_and_build("MapZSeq.tla", "MapZSeqTrace.cfg");
    assert!(src.contains("pub const INVARIANT_NAMES"));
    assert!(src.contains("Bad"));
}

#[test]
fn choose_over_runtime_function_images_is_refused() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("maps_refuse");
    std::fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("MapChoose.tla");
    let cfg = dir.join("MapChoose.cfg");
    std::fs::write(
        &spec,
        r"---- MODULE MapChoose ----
EXTENDS Integers
VARIABLE d
Init == d \in {{0}, {0, 1}}
Next == d' = d
Inv == (CHOOSE g \in {[x \in d |-> k] : k \in d} : TRUE) /= <<>>
====
",
    )
    .unwrap();
    std::fs::write(&cfg, "INIT Init\nNEXT Next\nINVARIANT Inv\n").unwrap();
    let g = generate(&spec, &cfg, &dir.join("out.rs"));
    assert!(
        !g.status.success(),
        "a CHOOSE it cannot order was generated"
    );
    let err = String::from_utf8_lossy(&g.stderr);
    assert!(
        err.contains("ranging over a set of runtime values"),
        "unexpected refusal: {err}"
    );
}

#[test]
fn symmetry_over_map_values_stored_differently_is_refused() {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("maps_sym_refuse");
    std::fs::create_dir_all(&dir).unwrap();
    let spec = dir.join("SymVals.tla");
    let cfg = dir.join("SymVals.cfg");
    // f[a]'s values range over 0..64 and f[b]'s over 1..65, so swapping a and b cannot move
    // a value's bits as they are
    std::fs::write(
        &spec,
        r"---- MODULE SymVals ----
EXTENDS Integers, TLC
CONSTANTS a, b
VARIABLE f
P(x, y) == [k \in {a, b} |-> IF k = a THEN x ELSE y]
Init == f \in {P([i \in {0} |-> 1], [i \in {0} |-> 2]), P([i \in {0} |-> 2], [i \in {0} |-> 1]),
               P([i \in {0, 1} |-> 0], [i \in {0, 1} |-> 65]), P([i \in {1} |-> 64], [i \in {1} |-> 1])}
Next == UNCHANGED f
Sym == Permutations({a, b})
====
",
    )
    .unwrap();
    std::fs::write(
        &cfg,
        "CONSTANTS a = a\n b = b\nINIT Init\nNEXT Next\nSYMMETRY Sym\n",
    )
    .unwrap();
    let g = generate(&spec, &cfg, &dir.join("out.rs"));
    assert!(
        !g.status.success(),
        "a symmetry it cannot apply was generated"
    );
    let err = String::from_utf8_lossy(&g.stderr);
    assert!(
        err.contains("f[a]: its values' type differs from its symmetric image's"),
        "unexpected refusal: {err}"
    );
}

/// Generates a fixture and runs its invariants on each initial state, one line per state:
/// its value, then `holds` or the failure `invariants_hold` returns, and whether computing
/// its successors stops the run
fn init_invariants(name: &str, cfg: &str) -> String {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("maps")
        .join(cfg.trim_end_matches(".cfg").to_lowercase());
    std::fs::create_dir_all(&dir).unwrap();
    let g = generate(&regress(name), &regress(cfg), &dir.join("model.rs"));
    assert!(g.status.success(), "{}", String::from_utf8_lossy(&g.stderr));
    let main = r#"mod model;
use model::*;
struct Over(bool);
impl Sink for Over {
    fn generated(&mut self) {}
    fn emit(&mut self, _: &State) {}
    fn overflow(&mut self) { self.0 = true; }
    const PRUNED: bool = false;
    fn pruned(&mut self, _: u32) {}
}
fn main() {
    for s in INIT {
        let mut text = String::new();
        let n = VAR_NAMES.len();
        for i in 0..n {
            if i > 0 {
                text.push('\n');
            }
            if n > 1 {
                text.push_str("/\\ ");
            }
            text.push_str(VAR_NAMES[i]);
            text.push_str(" = ");
            trace::fmt_var(&s, i, &mut text).unwrap();
        }
        let code = invariants_hold(&s, &Params);
        let name = (code & !(INV_EVAL_ERROR | INV_OVERFLOW))
            .checked_sub(1)
            .map(|i| INVARIANT_NAMES[i as usize]);
        let verdict = match name {
            None => "holds".to_string(),
            Some(n) if code & INV_OVERFLOW != 0 => format!("encoding overflow in {n}"),
            Some(n) if code & INV_EVAL_ERROR != 0 => format!("error evaluating {n}"),
            Some(n) => format!("violated {n}"),
        };
        let mut next = Over(false);
        successors(&s, &Params, &mut next);
        let stop = if next.0 { ", next stops" } else { "" };
        println!("{text}: {verdict}{stop}");
    }
}
"#;
    run_model(&dir, main)
}

fn run_model(dir: &Path, main: &str) -> String {
    std::fs::write(dir.join("main.rs"), main).unwrap();
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
    let built = Command::new(rustc)
        .env("RUST_MIN_STACK", RUSTC_STACK)
        .args(["--edition", "2024", "-o"])
        .arg(dir.join("run"))
        .arg(dir.join("main.rs"))
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "generated model does not compile:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let ran = Command::new(dir.join("run")).output().unwrap();
    assert!(
        ran.status.success(),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    String::from_utf8(ran.stdout).unwrap()
}

#[test]
fn quantifier_errors_over_runtime_members_are_staged_apart() {
    // with d = {1, 2} one member of S errors on g[99]; in Order the other member decides
    // the \E, and TLC's value order, unknown when generating, picks which comes first, so
    // the run stops as an overflow. In Err no member decides, so it is TLC's error
    assert_eq!(
        init_invariants("MapQuant.tla", "MapQuantOrder.cfg"),
        "d = {1}: holds\nd = {1, 2}: encoding overflow in Order\n"
    );
    assert_eq!(
        init_invariants("MapQuant.tla", "MapQuantErr.cfg"),
        "d = {1}: error evaluating Err\nd = {1, 2}: error evaluating Err\n"
    );
    assert_eq!(
        init_invariants("MapQuant.tla", "MapQuantSome.cfg"),
        "d = {1}: holds\nd = {1, 2}: holds\n"
    );
}

#[test]
fn errors_whose_order_the_run_cannot_follow_stop_it() {
    // TLC tests a lazy union's parts as written: a part that holds (0 :> 4) decides it
    // before `Nat`, which TLC stops on, and `Nat` written first stops it, as TLC 2026.11.28
    // does (exit 0 and exit 75); `<<>>` may be the tuple TLC stops on for a string EXCEPT
    // key, or a function built empty
    assert_eq!(
        init_invariants("MapStop.tla", "MapStopUnion.cfg"),
        "f = <<>>: holds\nf = (0 :> 4): holds\nf = <<5>>: holds\n"
    );
    assert_eq!(
        init_invariants("MapStop.tla", "MapStopUnionStop.cfg"),
        "f = <<>>: holds\nf = (0 :> 4): error evaluating UnionStop\nf = <<5>>: holds\n"
    );
    assert_eq!(
        init_invariants("MapStop.tla", "MapStopExceptEmpty.cfg"),
        "f = <<>>: encoding overflow in ExceptEmpty\nf = (0 :> 4): holds\nf = <<5>>: holds\n"
    );
    // with f = (0 :> 4) the record has fields a and b: TLC tests the set's fields as the
    // spec writes them, a first, which decides it, while the run keeps them sorted
    assert_eq!(
        init_invariants("MapStop.tla", "MapStopFieldOrder.cfg"),
        "f = <<>>: holds\nf = (0 :> 4): encoding overflow in FieldOrder\nf = <<5>>: holds\n"
    );
    // TLC orders untyped model values first, so the domains {m, 0} and {n, "a"} compare m
    // with n, which ends it as unequal before 0 meets "a"; the run follows that order
    assert_eq!(
        init_invariants("MapStop.tla", "MapStopKeyOrder.cfg"),
        "f = <<>>: holds\nf = (0 :> 4): holds\nf = <<5>>: holds\n"
    );
}

#[test]
fn comparisons_whose_order_tlc_keeps_apart_stop_the_run() {
    // TLC orders model values in an order the run does not know: {A_a, z} against
    // {B_b, y} may compare A_a with B_b, TLC's error, or z with y first, so the run stops;
    // sets of one size only differ in size for {A_a}
    assert_eq!(
        init_invariants("MapTypedKeys.tla", "MapTypedKeysOther.cfg"),
        "d = {A_a}: holds\nd = {A_a, z}: encoding overflow in Other\n"
    );
    // a constant <<0>> may be TLC's tuple, which stops on the model value key m, or a
    // function on the set {1}, which finds it unequal
    assert_eq!(
        init_invariants("MapTupleModel.tla", "MapTupleModelConst.cfg"),
        "/\\ d = {m}\n/\\ x = 0: encoding overflow in Const\n/\\ d = {m, 0}\n/\\ x = 0: holds\n"
    );
    // so may [i \in {1} |-> x], which TLC builds on the set {1}, while the run holds it as
    // it holds a function on the interval 1..1
    assert_eq!(
        init_invariants("MapTupleSource.tla", "MapTupleSourceSet.cfg"),
        "/\\ d = {m}\n/\\ x = 0: encoding overflow in OnSet\n/\\ d = {m, 0}\n/\\ x = 0: holds\n"
    );
    // storing a domain that holds [a |-> 0] and <<1, 2>> stops TLC only where its sort
    // takes the record first
    assert_eq!(
        init_invariants("MapSortShapes.tla", "MapSortShapesMixed.cfg"),
        "f = ([a |-> 0] :> 0): holds, next stops\nf = (<<1>> :> 0): holds\n"
    );
    // a function on the interval 2..2 tests the key m of one as large an integer when a
    // sort orders them, which their equality never reaches
    assert_eq!(
        init_invariants("MapSortInterval.tla", "MapSortIntervalModel.cfg"),
        "f = ((2 :> 0) :> 0): holds\nf = ((m :> 0) :> 0): holds, next stops\n"
    );
}

fn inline_model(name: &str, tla: &str, cfg: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join("maps_src")
        .join(name.to_lowercase());
    std::fs::create_dir_all(&dir).unwrap();
    let (spec, conf) = (
        dir.join(format!("{name}.tla")),
        dir.join(format!("{name}.cfg")),
    );
    std::fs::write(&spec, format!("---- MODULE {name} ----\n{tla}====\n")).unwrap();
    std::fs::write(&conf, cfg).unwrap();
    let out = dir.join("model.rs");
    let g = generate(&spec, &conf, &out);
    assert!(g.status.success(), "{}", String::from_utf8_lossy(&g.stderr));
    dir
}

fn invariants_src(name: &str, tla: &str, cfg: &str) -> String {
    let dir = inline_model(name, tla, cfg);
    let out = dir.join("model.rs");
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
    let built = Command::new(rustc)
        .env("RUST_MIN_STACK", RUSTC_STACK)
        .args(["--edition", "2024", "--crate-type", "lib", "--out-dir"])
        .arg(&dir)
        .arg(&out)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "generated model does not compile:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let src = std::fs::read_to_string(&out).unwrap();
    let start = src
        .find("pub fn invariants_hold(")
        .expect("invariants_hold");
    let len = src[start..].find("\n}\n").expect("its end");
    src[start..start + len].to_string()
}

const MERGE_VARS: &str = r"EXTENDS Integers, Sequences, TLC
CONSTANT P
VARIABLES s, m, k, n, b
Init == s = <<>> /\ m = <<>> /\ k \in P /\ n \in 0..99 /\ b \in BOOLEAN
Next == /\ s' = IF Len(s) < 2 THEN Append(s, 1) ELSE <<>>
        /\ m' = (k :> 2) @@ m
        /\ k' \in P
        /\ n' = (n + 1) % 100
        /\ b' = ~b
";

const MERGE_CFG: &str = "CONSTANT P = {p1, p2, p3}\nINIT Init\nNEXT Next\nINVARIANT Inv\n";

#[test]
fn runtime_singleton_keys_set_their_bit_by_index() {
    // all enum and Boolean keys, and integer indices on both sides of a word boundary
    check_initial_invariants(
        "OneHot",
        r"/\ DOMAIN (k :> 4) = {k} /\ (k :> 4)[k] = 4
          /\ DOMAIN (b :> 1) = {b} /\ (b :> 1)[b] = 1
          /\ DOMAIN (n :> 4) = {n} /\ (n :> 4)[n] = 4",
        "0",
    );
}

fn check_initial_invariants(name: &str, invariant: &str, expected: &str) {
    let dir = inline_model(
        name,
        &format!("{MERGE_VARS}Inv == {invariant}\n"),
        MERGE_CFG,
    );
    let result = run_model(
        &dir,
        &format!(
            r#"mod model;
use model::*;
fn main() {{
    for state in INIT {{
        assert_eq!(invariants_hold(&state, &Params), {expected});
    }}
    println!("{{}}", INIT.len());
}}
"#
        ),
    );
    assert_eq!(result.trim(), "600");
}

#[test]
fn merging_with_an_empty_function_adds_no_code() {
    let merged = invariants_src(
        "EmptyMerge",
        &format!(
            "{MERGE_VARS}Inv == /\\ Len(<<>> @@ s) = Len(s) /\\ Len(s @@ <<>>) = Len(s)\n       /\\ (<<>> @@ m) = (m @@ <<>>)\n"
        ),
        MERGE_CFG,
    );
    let plain = invariants_src(
        "EmptyMergePlain",
        &format!("{MERGE_VARS}Inv == /\\ Len(s) = Len(s) /\\ Len(s) = Len(s)\n       /\\ m = m\n"),
        MERGE_CFG,
    );
    assert_eq!(merged, plain);
}

#[test]
fn merges_check_only_key_classes_that_clash() {
    check_initial_invariants("MergeInts", r"((n :> 1) @@ (7 :> 2))[7] \in {1, 2}", "0");
    // TLC's CombineFcn compares 7 with the Boolean key before the lookup
    check_initial_invariants(
        "MergeMixed",
        r"((b :> 1) @@ (7 :> 2))[7] \in {1, 2}",
        "INV_EVAL_ERROR | 1",
    );
}
