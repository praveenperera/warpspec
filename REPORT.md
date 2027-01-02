WORKING

Code at `3fcf7b14cbd828db87fcdcc25522b3db94cc8a11`. Suites so far:

| Suite | Result |
| --- | --- |
| `warpspec-interp` | 26 of 26 test binaries pass, performance tests 4 of 4 |
| `warpspec-tlc-value` | 8 of 8 pass |
| `warpspec-gen` | 42 of 42 pass |
| `soundness_audit`, filtered (383 tests) | 356 pass. 27 have not run: 2 `stored_sets`, 1 `tier0_values`, 3 `tlc_module_errors`, 21 `value_order` |
| Root suites | not run on this commit, running now |
| `xtask` suite | not run on this commit, running now |

Now:

<!-- suites -->
| Suite | Ran | Passed tests | Failed tests | Ignored | Not run |
| --- | --- | --- | --- | --- | --- |
| `soundness_audit`, filtered (383 tests) | | 383 | 0 | 0 | 0 tests |
| Root suites nearest the change | 0 of 24 binaries | 0 | 0 | 0 | 24 binaries |
| `xtask` | 0 of 16 binaries | 0 | 0 | 0 | 16 binaries |
| Other root suites | 0 of 73 binaries | 0 | 0 | 0 | 73 binaries |
| Root performance tests | 0 of 3 binaries | 0 | 0 | 0 | 3 binaries |

Binaries that failed or hit the 18 minute limit: none.
<!-- suites -->

One audit test failed and is fixed: `init_error_totals::a_function_held_unbuilt_sorts_no_keys`, "left: (3, 6, 1), right: (3, 6, 0)". It is a new test of this branch and expected depth 0. TLC and the check both report 3 distinct, 6 generated, depth 1, so the expectation was wrong, not the check. All 7 tests of that module pass now.

355 of the audit passes come from one long run that was stopped near its end to split the rest into parts. Their results were read from its captured output, and that run had no summary line. The commit after it changes one test expectation only.

The text below is older.

Interim, code at `4b4ba6f28`: more errors answered since (sets compared member by member, `\cup` and `\subseteq` with a scalar, arithmetic casts, `EXCEPT` results). `warpspec-interp` 26 of 26 test binaries, its performance tests 4 of 4, `warpspec-tlc-value` 8 of 8 and `warpspec-gen` 42 of 42 pass on that commit. The filtered `soundness_audit`, root and `xtask` suites are running. The text below is older.

The four wrong answers a review found are fixed in 42610553161f932850914f12c0ca487f01fa48b5, with tests. The full suites are running on it. Final report follows.
