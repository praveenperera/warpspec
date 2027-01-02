# warpspec-tableau

TLC's property and liveness front end. It turns temporal properties and fairness into the
automata TLC checks and the order TLC evaluates their atoms in. The interpreter
(`warpspec-interp`) builds the plan and hands it to a compiled search, whose host
(`warpspec-host`) shares the acceptance rules. An engine stores the states and walks the graph.

| Rule | Owner |
| --- | --- |
| Translate a property or fairness into a formula over atoms (`Translator`) | `src/frontend.rs` |
| Choose the checks, number their atoms and order them (`assemble`) | `src/frontend.rs` |
| Simplify formulas as TLC does | `src/tf.rs` |
| Build a check's automaton | `src/gba.rs` |
| Put the formula in TLC's normal form and group its disjuncts | `src/tlc_schedule/dnf.rs` |
| Order and group the evaluation of atoms (`build_solutions`) | `src/tlc_schedule.rs` |
| Follow TLC's own graph of states and particles | `src/tlc_graph.rs` |
| Decide acceptance over what an engine observed | `src/product.rs` |

`PropertyPlan`, which `assemble` returns, is the one schedule every engine follows. Its checks keep
the order in which TLC searches its solutions and their disjuncts. All `[]<>` disjuncts of one
disjunction are one check, the last, whose disjunction of bodies is read in order. Its state
atoms start with the properties' initial predicates and go on in the order the translation met
them. An engine implements `PropertyHost` over its own tree and keeps to that numbering.

`src/frontend.rs` needs the `frontend` feature, which `warpspec-host` leaves off.

## Tests

Each file's tests are at its end. `tests/gba_oracle.rs` compares automata and the acceptance rules
with a direct evaluation of random formulas on lassos. Run the Kani proofs in `src/product.rs` with
`cargo kani -p warpspec-tableau --no-default-features`.
