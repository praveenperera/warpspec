---- MODULE GpuReportCap ----
EXTENDS Naturals
VARIABLES s, n
Init == s = {1,2} /\ n = 1
Next == n' = 3 - n /\ s' = {((x + n) % 800) + 1 : x \in s}
TypeOK == s \subseteq 1..800
====
