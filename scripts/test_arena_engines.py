"""Arena telemetry must class every model once, from typed fields and never from prose."""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent / "arena_benchmark"))

import engines


def answered(backend, tier0=None, **fields):
    return {"result": "ok", "backend": "cpu", "cpu_backend": backend, "tier0": tier0, **fields}


def takeover(**fields):
    return {"outcome": "fallback", "reason": "encoding limit unsupported", **fields}


def stopped(kind, reason=None):
    return {"result": "stopped", "cpu_backend": "jit", "error": {"kind": kind, "reason": reason}}


CASES = [
    ("compiled", "", answered("jit")),
    ("compiled", "", answered("rustc")),
    ("compiled", "", answered("jit", {"outcome": "promoted", "reason": "slow"})),
    ("compiled", "", {"result": "ok", "backend": "gpu", "cpu_backend": None}),
    ("interp", "", answered("interp", {"outcome": "checked"})),
    ("race_winner", "", answered("interp", {"outcome": "checked"}, speculative="tier0")),
    ("fallback:encoding", "", answered("interp", takeover(fallback_kind="encoding"))),
    ("fallback:declined", "", answered("interp", takeover(fallback_kind="declined"), speculative="tier0")),
    ("fallback:unreported", "", answered("interp", takeover())),
    ("settled", "", {"result": "error", "backend": None, "cpu_backend": None}),
    ("refused", "", stopped("generation", "unsupported")),
    ("refused", "", stopped("runner", "unsettled")),
    ("stopped", "", stopped("runner", "fault")),
    ("stopped", "", stopped("capacity")),
    ("timed_out", "timeout", {}),
    ("killed", "out of memory", {}),
    ("faulted", "", {}),
]


class Engines(unittest.TestCase):
    def test_each_report_has_one_class(self):
        for expected, killed, report in CASES:
            with self.subTest(expected=expected, report=report):
                self.assertEqual(engines.classify(killed, report), expected)


if __name__ == "__main__":
    unittest.main()
