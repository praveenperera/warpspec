---- MODULE ToStringAsWritten ----
EXTENDS Integers, Sequences, TLC
VARIABLE x

Init == x = 0
Next == UNCHANGED x
\* TLC lists a set it holds described only below its enumBound (2000 members) or, for
\* SUBSET S, below 7 members of S, and writes it as an expression otherwise
Inv == /\ ToString([1..11 -> {0, 1}]) = "[1..11 -> {0, 1}]"
       /\ ToString([a : 1..2000, b : {TRUE}]) = "[a: 1..2000, b: {TRUE}]"
       /\ ToString((1..50) \X (1..50)) = "(1..50 \\X 1..50)"
       /\ ToString(SUBSET (1..7)) = "SUBSET (1..7)"
       /\ ToString(SUBSET (1..2)) = "{{}, {1}, {2}, {1, 2}}"
       /\ ToString([1..2 -> {0, 1}]) = "{<<0, 0>>, <<0, 1>>, <<1, 0>>, <<1, 1>>}"
       /\ ToString(Seq({1})) = "Seq({1})"
====
