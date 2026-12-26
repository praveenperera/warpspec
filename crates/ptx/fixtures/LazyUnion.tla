---- MODULE LazyUnion ----
\* Init repeats <<0,0>> (3 generated, 2 distinct); Next from <<0,0>> puts built {<<1,1>>, <<5,5>>}
\* before lazy (5..5) \X (5..5), so slot 0 fails Inv at <<1,1>> and <<5,5>> repeats; Next from
\* <<2,2>> repeats <<2,2>> twice. In TLC, Inv also exercises a lazy-filter ENABLED witness that
\* stops at <<0,0>> without evaluating <<TRUE>>[5]; in the compiled GPU version, states passing
\* x # <<1,1>> reach ENABLED (...) in Inv and trap with Trap(Unsupported) for interpreter handoff.
EXTENDS Naturals
VARIABLE x
Init == x \in {<<0, 0>>, <<2, 2>>} \cup ((0..0) \X (0..0))
Next == \/ (x = <<0, 0>> /\ x' \in ((5..5) \X (5..5)) \cup {<<1, 1>>, <<5, 5>>})
        \/ (x = <<2, 2>> /\ x' \in {<<2, 2>>} \cup ((2..2) \X (2..2)))
Inv == /\ x # <<1, 1>>
       /\ ENABLED (x' \in {t \in {<<0, 0>>} \cup ((1..1) \X (1..1)) :
                             IF t = <<0, 0>> THEN TRUE ELSE <<TRUE>>[5]})
====
