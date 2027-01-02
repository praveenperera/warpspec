---- MODULE u_e_ecup_iff ----
EXTENDS Integers, Sequences, FiniteSets
CONSTANT None
VARIABLES x, k, w
C == {2}
W == CASE x = 0 -> None [] x = 1 -> {1, 2} [] OTHER -> {3}
V == (C \ C) \cup W
Id(S) == S
Mem(S) == 2 \in S
T == 2 \in (IF k = 5 THEN {2} ELSE V)
Init == x \in 0..2 /\ k = 0 /\ w = CASE x = 0 -> None [] x = 1 -> {1, 2} [] OTHER -> {3}
Next == k < 2 /\ k' = k + 1 /\ x' \in 0..2 /\ w' = CASE x' = 0 -> None [] x' = 1 -> {1, 2} [] OTHER -> {3}
Inv == T => k # 1
====
