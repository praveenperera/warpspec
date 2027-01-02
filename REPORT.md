WORKING

Interim, code at `4b4ba6f28`: more errors answered since (sets compared member by member, `\cup` and `\subseteq` with a scalar, arithmetic casts, `EXCEPT` results). `warpspec-interp` 26 of 26 test binaries, its performance tests 4 of 4, `warpspec-tlc-value` 8 of 8 and `warpspec-gen` 42 of 42 pass on that commit. The filtered `soundness_audit`, root and `xtask` suites are running. The text below is older.

The four wrong answers a review found are fixed in 42610553161f932850914f12c0ca487f01fa48b5, with tests. The full suites are running on it. Final report follows.
