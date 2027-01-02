---- MODULE PrintComputedValue ----
\* Values TLC writes that only the running search knows, or that have no end
EXTENDS Integers, Sequences, TLC
VARIABLES x, text

Init == x = 0 /\ text = ""

Next ==
  /\ x < 3
  /\ x' = x + 1
  /\ text' = "x=" \o ToString(x')
  /\ PrintT(ToString(<<x, {x, 7}>>))
  /\ PrintT(IF x = 1 THEN <<1>> ELSE {2})
  /\ PrintT(<<Nat, x>>)
  /\ PrintT([{1} -> {x, 9}])
  /\ PrintT(Permutations({1, 2}))
  /\ PrintT(SortSeq(<<3, x, 2>>, LAMBDA a, b : a < b))
  /\ PrintT(TLCEval({i \in 0..3 : i < x}))

Inv == PrintT(text)
====
