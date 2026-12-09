---- MODULE PostNamedHelper ----
\* named registers the ASSUMEs set through a helper and an INSTANCE, and one a constant
\* definition sets as TLC computes it at startup, before any worker holds it
EXTENDS Naturals
LOCAL T == INSTANCE TLC
VARIABLE x
Seed(r, v) == T!TLCSet(r, v)
Startup == T!TLCSet("s:startup", 1)
ASSUME Seed("s:helper", 17)
ASSUME T!TLCSet("s:instance", 2)
ASSUME Startup
Init == x = 0
Next == x < 2 /\ x' = x + 1
Show == T!PrintT(T!TLCGet("all:named"))
====
