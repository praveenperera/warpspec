---- MODULE MapLazy ----
\* MapThenFoldSet has no Java method in TLC: its definition passes op, base, f and choose
\* by name, so TLC evaluates f(x) before the recursion when op reads its first argument
\* first, an argument op ignores never, base once, and each choose before the f it feeds
EXTENDS Naturals, Sequences, TLC, Folds
VARIABLE x
Log(v) == IF TLCSet(9, Append(TLCGet(9), v)) THEN v ELSE v
Base == IF TLCSet(3, TLCGet(3) + 1) THEN 0 ELSE 0
Reset == TLCSet(3, 0) /\ TLCSet(9, <<>>)
Pick(s) == Log(CHOOSE e \in s : TRUE)
Init == x = 0
Next == UNCHANGED x
Inv ==
  /\ Reset
  /\ MapThenFoldSet(LAMBDA a, b : a, Base, LAMBDA e : Log(10 * e), Pick, {1, 2, 3}) = 10
  \* f(x) reads register 9 before choose(s), which x names, appends to it
  /\ TLCGet(9) = <<10>> /\ TLCGet(3) = 0
  /\ Reset
  /\ MapThenFoldSet(LAMBDA a, b : b, Base, LAMBDA e : Log(10 * e), Pick, {1, 2, 3}) = 0
  /\ TLCGet(9) = <<1, 2, 3>> /\ TLCGet(3) = 1
  /\ Reset
  /\ MapThenFoldSet(LAMBDA a, b : b + a, Base, LAMBDA e : Log(10 * e), Pick, {1, 2, 3}) = 60
  /\ TLCGet(9) = <<1, 2, 3, 30, 20, 10>> /\ TLCGet(3) = 1
====
