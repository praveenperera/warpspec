---- MODULE ListedRuntimeEffect ----
EXTENDS Naturals, TLC
VARIABLE x, f
Init == x = 0 /\ f = {<<1, 2>>}
Next == x' = (x + 1) % 6 /\ f' = IF x = 5 THEN {} ELSE f
TypeOK == x \in 0..5 /\ f \in SUBSET {<<1, 2>>}
Mixed ==
    /\ Assert(x # 1, "first")
    /\ (x # 2 \/ TLCSet("exit", TRUE))
    /\ (x # 3 \/ <<1, 2>> \in f)
    /\ x # 4
====
