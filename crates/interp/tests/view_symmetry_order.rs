//! TLC compares a state with its SYMMETRY images one variable after another in the order of
//! SANY's symbol table, and leaves an image at the first greater value. A function a later
//! variable holds stays unbuilt there, unless the VIEW fingerprints it. Every answer here is
//! TLC's (tla2tools.jar, one worker)

use std::path::PathBuf;

use warpspec_interp::{Limits, Options, Report, Stop, Verdict, check};

/// The names of the variable the SYMMETRY permutes and of the one that holds the function.
/// SANY's table lists the permuted one first
const PERMUTED_FIRST: [&str; 2] = ["a", "f"];
/// SANY's table lists the function first
const FUNCTION_FIRST: [&str; 2] = ["z", "b"];

const TWO_PATHS: &str = r"TRUE \/ TRUE";
const FAILING: &str = r"IF S = {} THEN TRUE ELSE Head(<<>>)";

struct Model<'a> {
    name: &'a str,
    variables: [&'a str; 2],
    /// What `a`, the variable the SYMMETRY permutes, starts as
    a: &'a str,
    body: &'a str,
    guard: &'a str,
    view: &'a str,
}

impl Model<'_> {
    fn run(&self) -> Result<Report, Stop> {
        let dir: PathBuf = std::env::temp_dir().join(format!(
            "warpspec_view_symmetry_{}_{}_{}",
            std::process::id(),
            self.name,
            self.variables[0]
        ));
        std::fs::create_dir_all(&dir).expect("a spec directory");
        let Self {
            a,
            body,
            guard,
            view,
            variables: [permuted, function],
            ..
        } = self;
        let named = |text: &str| text.replace("f[", &format!("{function}["));
        let (guard, view) = (
            named(guard),
            view.replace('a', permuted).replace('f', function),
        );
        std::fs::write(
            dir.join("M.tla"),
            format!(
                "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nCONSTANTS p1, p2\n\
                 VARIABLES {permuted}, {function}, x\nPerms == Permutations({{p1, p2}})\n\
                 Init == {permuted} \\in {a} /\\ x = 0\n\
                 \x20 /\\ {function} = [S \\in SUBSET {{1}} |-> {body}]\n\
                 Next == x < 3 /\\ {guard} /\\ x' = x + 1\n\
                 \x20 /\\ UNCHANGED <<{permuted}, {function}>>\n\
                 View == {view}\n====\n"
            ),
        )
        .expect("a spec");
        std::fs::write(
            dir.join("M.cfg"),
            "CONSTANTS p1 = p1 p2 = p2\nINIT Init\nNEXT Next\nVIEW View\nSYMMETRY Perms\n",
        )
        .expect("a cfg");
        let options = Options {
            no_deadlock: true,
            ..Options::default()
        };
        let report = check(
            &dir.join("M.tla"),
            &dir.join("M.cfg"),
            &options,
            Limits::default(),
        );
        std::fs::remove_dir_all(&dir).expect("a spec directory");
        report
    }

    #[track_caller]
    fn finds(&self, generated: u64, distinct: u64) {
        let report = self.run().expect("an answer");
        assert_eq!(report.verdict, Verdict::Passed, "{}", self.name);
        let found = (report.stats.generated, report.stats.distinct);
        assert_eq!(found, (generated, distinct), "{}", self.name);
    }

    /// The search fails to evaluate the entry `Head(<<>>)`
    #[track_caller]
    fn fails(&self) {
        let report = self.run().expect("an answer");
        assert!(
            matches!(report.verdict, Verdict::InitError { .. }),
            "{}: {:?}",
            self.name,
            report.verdict
        );
    }

    fn over(self, variables: [&'static str; 2]) -> Self {
        Self { variables, ..self }
    }
}

const fn model<'a>(
    name: &'a str,
    a: &'a str,
    body: &'a str,
    guard: &'a str,
    view: &'a str,
) -> Model<'a> {
    Model {
        name,
        variables: PERMUTED_FIRST,
        a,
        body,
        guard,
        view,
    }
}

#[test]
fn the_order_of_sanys_table_decides_whether_an_action_walks_the_function() {
    let hidden = || model("hidden", "{p1, p2}", TWO_PATHS, "f[{}]", "x");
    let partial = || model("partial", "{p1, p2}", TWO_PATHS, "f[{}]", "<<a, x>>");
    let least = || model("least", "{p1}", TWO_PATHS, "f[{}]", "x");
    hidden().finds(8, 4);
    partial().finds(8, 4);
    least().finds(7, 4);
    hidden().over(FUNCTION_FIRST).finds(5, 4);
    partial().over(FUNCTION_FIRST).finds(5, 4);
    least().over(FUNCTION_FIRST).finds(4, 4);
}

#[test]
fn a_function_every_order_treats_alike_keeps_its_answer() {
    // the value of an entry has no paths
    model("value", "{p1, p2}", TWO_PATHS, "f[{}] = TRUE", "x").finds(5, 4);
    model("one_path", "{p1, p2}", "TRUE", "f[{}]", "x").finds(5, 4);
    model("own_bound", "{p1, p2}", "S = {}", "f[{}]", "x").finds(5, 4);
    // the VIEW fingerprints the function
    model("full_key", "{p1, p2}", TWO_PATHS, "f[{}]", "<<x, f>>").finds(5, 4);
    // no variable moves before it
    model("fixed", "{{p1, p2}}", TWO_PATHS, "f[{}]", "x").finds(4, 4);
    // the lesser image permutes every variable
    model("greatest", "{p2}", TWO_PATHS, "f[{}]", "x").finds(4, 4);
}

#[test]
fn a_failing_entry_stops_the_search_only_where_tlc_builds_it() {
    let least = || model("least_fails", "{p1}", FAILING, "TRUE", "x");
    let guard = || model("least_fails_guard", "{p1}", FAILING, "f[{}]", "x");
    least().finds(4, 4);
    guard().finds(4, 4);
    least().over(FUNCTION_FIRST).fails();
    guard().over(FUNCTION_FIRST).fails();
    model("greatest_fails", "{p2}", FAILING, "TRUE", "x").fails();
    model("fixed_fails", "{{p1, p2}}", FAILING, "TRUE", "x").fails();
    model("key_fails", "{p1}", FAILING, "TRUE", "<<x, f>>").fails();
}
