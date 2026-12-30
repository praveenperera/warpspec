//! TLC compares a state with its SYMMETRY images one variable after another in the order of
//! SANY's symbol table, and leaves an image at the first greater value. A function a later
//! variable holds stays unbuilt there, unless the VIEW fingerprints it. Every answer here is
//! TLC's (tla2tools.jar, one worker)

use std::path::PathBuf;

use warpspec_interp::{Limits, Options, Report, Stop, Verdict, check};

const TWO_PATHS: &str = r"TRUE \/ TRUE";
const FAILING: &str = r"IF S = {} THEN TRUE ELSE Head(<<>>)";

struct Model<'a> {
    name: &'a str,
    /// What `a`, the variable the SYMMETRY permutes, starts as
    a: &'a str,
    body: &'a str,
    guard: &'a str,
    view: &'a str,
}

impl Model<'_> {
    fn run(&self) -> Result<Report, Stop> {
        let dir: PathBuf = std::env::temp_dir().join(format!(
            "warpspec_view_symmetry_{}_{}",
            std::process::id(),
            self.name
        ));
        std::fs::create_dir_all(&dir).expect("a spec directory");
        let Self {
            a,
            body,
            guard,
            view,
            ..
        } = self;
        std::fs::write(
            dir.join("M.tla"),
            format!(
                "---- MODULE M ----\nEXTENDS Integers, Sequences, TLC\nCONSTANTS p1, p2\n\
                 VARIABLES a, f, x\nPerms == Permutations({{p1, p2}})\n\
                 Init == a \\in {a} /\\ x = 0 /\\ f = [S \\in SUBSET {{1}} |-> {body}]\n\
                 Next == x < 3 /\\ {guard} /\\ x' = x + 1 /\\ UNCHANGED <<a, f>>\n\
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

    #[track_caller]
    fn refuses(&self) {
        let stop = match self.run().expect_err("a refusal") {
            Stop::Startup { stop, .. } => *stop,
            stop => stop,
        };
        assert!(
            matches!(&stop, Stop::Unsupported(why) if why.contains("internal variable order")),
            "{}: {stop:?}",
            self.name
        );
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
        a,
        body,
        guard,
        view,
    }
}

/// TLC generates 8 states for these names and 5 once `a` and `f` are named `z` and `b`
#[test]
fn an_action_through_a_function_only_some_orders_build_is_refused() {
    model("hidden", "{p1, p2}", TWO_PATHS, "f[{}]", "x").refuses();
    model("partial", "{p1, p2}", TWO_PATHS, "f[{}]", "<<a, x>>").refuses();
    model("least", "{p1}", TWO_PATHS, "f[{}]", "x").refuses();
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

/// TLC never builds the failing entry of `least` for these names, and does once they change
#[test]
fn a_failing_entry_only_some_orders_build_is_refused() {
    model("least_fails", "{p1}", FAILING, "TRUE", "x").refuses();
    model("least_fails_guard", "{p1}", FAILING, "f[{}]", "x").refuses();
    model("greatest_fails", "{p2}", FAILING, "TRUE", "x").fails();
    model("fixed_fails", "{{p1, p2}}", FAILING, "TRUE", "x").fails();
    model("key_fails", "{p1}", FAILING, "TRUE", "<<x, f>>").fails();
}
