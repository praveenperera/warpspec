---- MODULE EnvDomain ----
\* `name \in DOMAIN IOEnv` asks whether one variable is set, as TestGraphs reads its K
EXTENDS Naturals, IOUtils
Workers == IF "WARPSPEC_ENV_K" \in DOMAIN IOEnv THEN atoi(IOEnv.WARPSPEC_ENV_K) ELSE 1
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % Workers
Inv == "WARPSPEC_ENV_UNSET" \notin DOMAIN IOEnv
====
