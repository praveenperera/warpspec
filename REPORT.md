WORKING

# Default checks that must answer again

Takes over `cloud/default-checks` at `85cc471a`, which has gained no commit since.

## State

| Item | State |
| --- | --- |
| 1 `PostLasso`, `PostLassoUnfair` | checked against TLC and v0.4.0 on all modes; action names and simulated `ALIAS` rows fixed (`a64bf0e0`) |
| 2 `TLCGet("stats")` | `SimWalkStats` and `SimWorkerActual` match TLC and v0.4.0; the matrix over every field and place still has to run |
| 3 `SubsetFingerprint` | `interp` and `auto` match TLC; forced `jit` raises TLC's error now. Sizes 31, 32, 62, 63, 64 and 65 checked. Unit tests and the affected suites still have to run |
| 4 `InvInit`, `PropInit` | diff read, not checked yet |
| 5, 6, 7 | reported done by the earlier session; to be run again here |

No final check has run yet.
