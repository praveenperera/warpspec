---- MODULE TlcfpValues ----
\* TLCFP's values under -fp 3 (TLC 2026.11.28): the low half of each value's fingerprint, its
\* sets, domains and fields in TLC's order, which interns "zeta" before "alpha"
EXTENDS Integers, TLC, TLCExt
VARIABLE x
ASSUME TLCFP({"zeta", "alpha"}) = -1513802782
ASSUME TLCFP([zeta |-> 1, alpha |-> 2]) = 237457325
ASSUME TLCFP([i \in {"alpha", "zeta"} |-> 0]) = -240215558
ASSUME TLCFP(1..3) = -606207455
ASSUME TLCFP([i \in 2..1 |-> i]) = -1747993664
ASSUME TLCFP({<<1, "zeta">>, <<1, "alpha">>}) = 2083187189
ASSUME TLCFP([{"zeta", "alpha"} -> {TRUE}]) = -1499971630
ASSUME TLCFP(SUBSET {"zeta", "alpha"}) = -660455260
ASSUME TLCFP(-5) = -389910166
ASSUME TLCFP({{2}, {1, 3}, {}}) = -1281910619
Init == x = 0
Next == UNCHANGED x
====
