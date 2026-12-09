----------------------------- MODULE CMultiProc -----------------------------
EXTENDS Naturals, Sequences

CONSTANTS Procs, Max

(* --algorithm CMultiProc {
  variables queue = <<>>, count = 0, lock = FALSE;

  macro Acquire(l) { await ~l; l := TRUE }
  macro Release(l) { l := FALSE }

  procedure Push(v = 0)
    variable tmp = 0;
  {
    p1: tmp := v + 1;
    p2: queue := Append(queue, tmp);
        return
  }

  fair process (Worker \in Procs)
    variable mine = 0;
  {
    w1: while (count < Max) {
          Acquire(lock);
    w2:   call Push(self);
    w3:   count := count + 1;
          Release(lock)
        };
    w4: either { mine := 1 } or { mine := 2 }
  }

  fair+ process (Watcher = "w")
  {
    s1: await count >= Max;
        if (queue # <<>>) { queue := Tail(queue) } else { skip }
  }
} *)
\* BEGIN TRANSLATION
\* END TRANSLATION
=============================================================================
