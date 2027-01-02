---- MODULE u_e_pow_choose ----
EXTENDS Integers, Sequences, FiniteSets
CONSTANT None
VARIABLES x, k, w
C == {2}
W == CASE x = 0 -> None [] x = 1 -> {1, 2} [] OTHER -> {3}
V == (SUBSET C) \cup W
Id(S) == S
Mem(S) == 2 \in S
T == (CHOOSE e \in V : TRUE) \in {1,2,3}
Init == x \in 0..2 /\ k = 0 /\ w = CASE x = 0 -> None [] x = 1 -> {1, 2} [] OTHER -> {3}
Next == k < 2 /\ k' = k + 1 /\ x' \in 0..2 /\ w' = CASE x' = 0 -> None [] x' = 1 -> {1, 2} [] OTHER -> {3}
Inv == T => k # 1
====
