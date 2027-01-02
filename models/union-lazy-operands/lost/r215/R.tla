---- MODULE R ----
EXTENDS Naturals, FiniteSets, Sequences, TLC
CONSTANTS a, b, V
VARIABLE x
S == {a, b}
W == {1, a}
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ (x = 0 \/ TLCEval({e \in {a,1} : e # 1}) # {})
Inv == x \notin ((SUBSET {a,b}) \ {e \in V : e \in S})
====
