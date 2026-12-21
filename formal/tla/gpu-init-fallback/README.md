# GPU initial-state evidence

The model scans seven small initial streams in automatic and forced GPU modes.
It checks the dispatch decision, the number of generated states, the number
of distinct kept keys and the first failure in generation order. It includes
an empty stream, duplicate keys, partial and complete pruning, and a device
that reports fewer generated states than it kept. The model ends at dispatch.
It does not model successor search or device execution.

| Configuration | Expected result | Generated | Distinct | Depth |
| --- | --- | ---: | ---: | ---: |
| GpuInitEvidenceFallback | Pass | 62 | 48 | 5 |
| BlockFallback | Dispatch fails | 3 | 3 | 3 |
| KeptAsGenerated | Counts fails | 5 | 5 | 5 |
| MinimumCode | FirstFailure fails | 4 | 4 | 4 |

Run both commands from the repository root. Replace the configuration name
to check each fault. Each fault must give exit code 12.

```sh
dir=formal/tla/gpu-init-fallback
cfg=GpuInitEvidenceFallback
warpspec check "$dir/GpuInitEvidenceFallback.tla" "$dir/$cfg.cfg" --cpu --cpu-backend interp --json
java -cp tools/tla2tools.jar tlc2.TLC -workers 1 -config "$dir/$cfg.cfg" "$dir/GpuInitEvidenceFallback.tla"
```
