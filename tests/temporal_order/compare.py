#!/usr/bin/env python3
"""Compare WarpSpec with TLC on generated combinations of temporal PROPERTIES.

Usage: compare.py --jar tla2tools.jar --warpspec BIN [--before BIN] --out DIR [--count N]

Generates the specs from a fixed seed, runs TLC and each engine on them, and writes
results.jsonl and summary.txt to DIR. Where a counterexample differs from TLC's, TLC runs
again under other fingerprint polynomials, since the one it picks among several depends on
them. Exits 1 when an answer differs from TLC's or an engine stops where the binary given by
--before answered. Messages of a violation are compared one by one, those of an evaluation
error by the error they name. The stuttering warning is recorded and not compared.

Verdicts:
  same           every compared field agrees with TLC
  tlc-tie        every field agrees with what TLC prints under another -fp
  stopped        no answer, as before
  new-stop       no answer where the earlier binary answered
  known          the same difference from TLC that the earlier binary had
  differ         any other difference
"""

import argparse
import concurrent.futures
import itertools
import json
import os
import random
import re
import shutil
import subprocess
import sys
import tempfile

SEED = 20270102

# The engines without flags choose their own and start from an empty cache
ENGINES = {
    "interp": (["--cpu", "--cpu-backend", "interp"], {}),
    "default": ([], {}),
    "jit": (["--cpu", "--cpu-backend", "jit"], {}),
    "handoff": ([], {"WARPSPEC_TIER0_MAX_STATES": "1"}),
}

# (name, Init, Next, whether every state has one successor)
MODELS = [
    ("ring", "x = 0", "x' = (x + 1) % 3", True),
    ("ring4", "x = 0", "x' = (x + 1) % 4", True),
    ("tail", "x = 0", "x' = IF x = 3 THEN 2 ELSE x + 1", True),
    ("end", "x = 0", "x' = IF x = 2 THEN 2 ELSE x + 1", True),
    ("fork", "x = 0", "x' \\in {(x + 1) % 3, (x + 2) % 3}", False),
]

FORMS = ["always_eventually", "eventually_always", "eventually", "always", "leads_to",
         "angle", "square", "and", "or", "not"]


class Gen:
    def __init__(self, rng, errors):
        self.rng = rng
        self.errors = errors

    def atom(self, v="x"):
        r = self.rng
        k = r.randrange(4)
        if r.random() < self.errors:
            op = r.choice(["=", "#", "<", ">="])
            c = r.randrange(3)
            kind = r.randrange(3)
            if kind == 0:
                return f"(1 \\div {v} {op} {c})"
            if kind == 1:
                return f"(6 \\div ({v} - {k % 3}) {op} {c * 3})"
            return f"(<<1, 2, 3>>[{v}] {op} {c + 1})"
        op = r.choice(["=", "#", "=", "#", "<", ">=", ">"])
        if r.random() < 0.08:
            k = 5
        return f"({v} {op} {k})"

    def action(self):
        r = self.rng
        if r.random() < 0.4:
            return f"({self.atom()} /\\ {self.atom('x' + chr(39))})"
        return self.atom("x'")

    def simple(self, form=None):
        form = form or self.rng.choice(FORMS[:7])
        if form == "always_eventually":
            return f"[]<>{self.atom()}"
        if form == "eventually_always":
            return f"<>[]{self.atom()}"
        if form == "eventually":
            return f"<>{self.atom()}"
        if form == "always":
            return f"[]{self.atom()}"
        if form == "leads_to":
            return f"({self.atom()} ~> {self.atom()})"
        if form == "angle":
            return f"[]<><<{self.action()}>>_x"
        return f"<>[][{self.action()}]_x"

    def formula(self, form=None):
        form = form or self.rng.choice(FORMS)
        if form == "and":
            return f"({self.simple()} /\\ {self.simple()})"
        if form == "or":
            return f"({self.simple()} \\/ {self.simple()})"
        if form == "not":
            inner = self.rng.choice([
                lambda: f"[]<>{self.atom()} \\/ []<>{self.atom()}",
                lambda: f"[]<>{self.atom()}",
                lambda: f"<>{self.atom()}",
                lambda: f"<>[]{self.atom()}",
                lambda: f"[]<>{self.atom()} \\/ []<><<{self.action()}>>_x",
                lambda: f"{self.simple()} \\/ {self.simple()}",
            ])()
            return f"~({inner})"
        return self.simple(form)


def fairness(rng, kind):
    if kind == "none":
        return ""
    if kind == "wf":
        return " /\\ WF_x(Next)"
    if kind == "sf":
        return " /\\ SF_x(Next)"
    if kind == "both":
        return " /\\ WF_x(Next) /\\ SF_x(x < 2 /\\ Next)"
    return " /\\ WF_x(x > 0 /\\ Next)"


def spec(index, model, fair, props, order):
    _, init, nxt, _ = model
    name = f"G{index:03d}"
    body = [f"---- MODULE {name} ----", "EXTENDS Integers", "VARIABLE x", f"Init == {init}",
            f"Next == {nxt}", f"Spec == Init /\\ [][Next]_x{fair}"]
    body += [f"P{i + 1} == {p}" for i, p in enumerate(props)]
    body.append("====")
    cfg = f"SPECIFICATION Spec\nPROPERTIES {' '.join(f'P{i + 1}' for i in order)}\n"
    return {"name": name, "model": model[0], "linear": model[3], "tla": "\n".join(body) + "\n",
            "cfg": cfg, "props": [props[i] for i in order]}


def generate(count):
    rng = random.Random(SEED)
    out = []
    kinds = ["none", "none", "wf", "wf", "sf", "both", "part"]

    def model():
        return rng.choice(MODELS[:4] * 3 + MODELS[4:])

    def add(m, fair, props, orders):
        for order in orders:
            if len(out) < count:
                out.append(spec(len(out), m, fair, props, order))

    # every form alone
    for form in FORMS:
        for errors in (0.0, 0.5):
            g = Gen(rng, errors)
            add(model(), fairness(rng, rng.choice(kinds)), [g.formula(form)], [(0,)])
    # every ordered pair of forms
    for a, b in itertools.permutations(FORMS, 2):
        g = Gen(rng, rng.choice([0.0, 0.3, 0.5]))
        add(model(), fairness(rng, rng.choice(kinds)), [g.formula(a), g.formula(b)], [(0, 1)])
    # the parts TLC joins, in every order
    joined = ["eventually_always", "square", "not"]
    for _ in range(12):
        g = Gen(rng, 0.5)
        props = [g.formula(rng.choice(joined)) for _ in range(3)]
        add(model(), fairness(rng, rng.choice(kinds)), props, itertools.permutations(range(3)))
    for _ in range(2):
        g = Gen(rng, 0.4)
        props = [g.formula(rng.choice(joined)), g.formula("eventually_always"),
                 g.formula(), g.formula()]
        add(model(), fairness(rng, rng.choice(kinds)), props, itertools.permutations(range(4)))
    for _ in range(6):
        g = Gen(rng, rng.choice([0.0, 0.4]))
        props = [g.formula() for _ in range(3)]
        add(model(), fairness(rng, rng.choice(kinds)), props, itertools.permutations(range(3)))
    while len(out) < count:
        n = rng.choice([1, 2, 2, 3, 3, 4])
        g = Gen(rng, rng.choice([0.0, 0.0, 0.25, 0.5]))
        props = [g.formula(rng.choice(joined) if rng.random() < 0.4 else None) for _ in range(n)]
        orders = [tuple(range(n))]
        if n > 1:
            orders.append(tuple(reversed(range(n))))
        add(model(), fairness(rng, rng.choice(kinds)), props, orders)
    return out


def generate_hidden(count, start):
    """Specs in which a true operand can hide an error in a later one."""
    rng = random.Random(SEED + 1)
    out = []
    while len(out) < count:
        k = rng.randrange(3)
        g = Gen(rng, 0.0)
        fault = rng.choice([f"(1 \\div (x - {k}) # 1)", f"(1 \\div (x - {k}) = 1)",
                            f"(<<1, 2, 3>>[IF x = {k} THEN 0 ELSE 1] # 2)"])
        stepped = f"(1 \\div (x' - {k}) # 1)"
        guard = rng.choice([f"<>[](x # {k})", f"<>[](x < {k})", f"~[]<>(x = {k})",
                            f"<>[][x' # {k}]_x", f"(<>[](x # {k}) /\\ <>[](x < 5))"])
        hidden = rng.choice([f"<>[]{fault}", f"<>[]{fault}", f"<>[][~{stepped}]_x",
                             f"~[]<>{fault}", f"(<>[]{fault} \\/ <>(x = 5))"])
        props = [guard, hidden]
        if rng.random() < 0.5:
            props.append(g.formula())
        orders = [(0, 1), (1, 0)] if len(props) == 2 else [(0, 1, 2), (2, 0, 1), (1, 2, 0)]
        m, fair = rng.choice(MODELS[:4]), fairness(rng, rng.choice(["none", "wf", "sf", "part"]))
        for order in orders[:count - len(out)]:
            out.append(spec(start + len(out), m, fair, props, order))
    return out


def names_of(line):
    m = re.match(r"Invariant (.+) is violated", line)
    if m:
        return [m.group(1)]
    m = re.match(r"Temporal property (.+) was violated\.", line)
    if m:
        return [m.group(1)]
    if line.startswith("Temporal properties were violated."):
        return []
    m = re.match(r"Temporal properties (.+) were violated\.", line)
    if m:
        return re.split(r", and | and |, ", m.group(1))
    return None


def parse_text(text):
    """The messages, violated names, trace and closing line of a text report."""
    lines = text.splitlines()
    errors, names, trace, back, counts, warning = [], None, [], None, None, False
    i = 0
    while i < len(lines):
        line = lines[i]
        if line.startswith("Error: "):
            msg = line[len("Error: "):]
            found = names_of(msg)
            if found is not None:
                names = found
                errors.append(msg)
            elif msg.startswith("TLC threw an unexpected exception."):
                cls, detail = "", ""
                j = i + 1
                while j < len(lines) and not lines[j].startswith("Error: "):
                    if lines[j].startswith("The exception was a "):
                        cls = lines[j][len("The exception was a "):].strip()
                        if j + 1 < len(lines):
                            detail = lines[j + 1].lstrip(": ").strip()
                        break
                    j += 1
                errors.append(f"unexpected {cls}: {detail}")
                i = j
            elif msg.startswith("The error occurred when TLC was evaluating the nested"):
                errors.append("nested")
            elif msg.startswith("The following behavior") or msg.startswith("The behavior up to"):
                pass
            else:
                errors.append(msg)
        elif line.startswith("Warning: The stuttering"):
            warning = True
        if (line.endswith("violated by the initial state:")
                or line == "While working on the initial state:") and i + 1 < len(lines):
            v = re.match(r"(/\\ )?x = (-?\d+)", lines[i + 1])
            if v:
                trace.append(["Initial predicate", int(v.group(2))])
        m = re.match(r"State (\d+): (.*)", line)
        if m:
            if m.group(2) == "Stuttering":
                back = "Stuttering"
            else:
                act = m.group(2).strip("<>").split(" line ")[0]
                val = None
                for nxt in lines[i + 1:i + 3]:
                    v = re.match(r"(/\\ )?x = (-?\d+)", nxt)
                    if v:
                        val = int(v.group(2))
                        break
                trace.append([act, val])
        m = re.match(r"Back to state (\d+): <(.*)>", line)
        if m:
            back = f"{m.group(1)} {m.group(2).split(' line ')[0]}"
        m = re.match(r"(\d+) states generated, (\d+) distinct states found, (\d+) states left", line)
        if m:
            counts = [int(m.group(1)), int(m.group(2))]
        i += 1
    return {"errors": errors, "names": names, "trace": trace, "back": back, "counts": counts,
            "warning": warning}


def run(cmd, cwd, env=None, timeout=120):
    try:
        p = subprocess.run(cmd, cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout)
        return p.returncode, p.stdout, p.stderr
    except subprocess.TimeoutExpired:
        return -1, "", "timeout"


def run_tlc(jar, d, name, fp=0):
    meta = tempfile.mkdtemp(prefix="tlc-meta-")
    try:
        code, out, err = run(["java", "-XX:+UseSerialGC", "-XX:TieredStopAtLevel=1", "-Xmx256m",
                              "-cp", jar, "tlc2.TLC", "-workers", "1", "-noGenerateSpecTE",
                              "-fp", str(fp), "-metadir", meta, name], d)
    finally:
        shutil.rmtree(meta, ignore_errors=True)
    r = parse_text(out)
    r["exit"] = code
    r["raw"] = out[out.find("Starting"):] + err
    return r


def run_ws(binary, engine, d, name, cache, text=True):
    flags, extra = ENGINES[engine]
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="", WARPSPEC_NO_GPU="1")
    for k in [k for k in env if k.startswith("WARPSPEC_TIER0")]:
        del env[k]
    env.update(extra)
    if flags:
        return run_check(binary, flags, env, d, name, cache, text)
    with tempfile.TemporaryDirectory() as cold:
        return run_check(binary, flags, env, d, name, cold, text)


def run_check(binary, flags, env, d, name, cache, text):
    base = [binary, "check", f"{name}.tla", "--threads", "1", "--cache-dir", cache] + flags
    code, out, err = run(base + ["--json"], d, env)
    try:
        v = json.loads(out)
    except ValueError:
        return {"exit": code, "result": "crash", "message": (out + err)[-500:]}
    r = {"exit": code, "result": v.get("result"), "backend": v.get("cpu_backend")}
    e = v.get("error") or {}
    r["message"] = e.get("message")
    if r["result"] == "stopped":
        return r
    s = v.get("stopped_bfs") or v.get("compiled_bfs") or v.get("stats") or {}
    r["counts"] = [s["generated"], s["distinct"]] if s else None
    viol = v.get("violation") or {}
    named = v.get("violated_properties")
    r["names"] = named["names"] if named else ([viol["property"]] if viol else None)
    r["naming_errors"] = named["errors"] if named else []
    lasso = v.get("lasso_trace")
    rows = (lasso["stem"] + lasso["cycle"]) if lasso else (v.get("trace") or [])
    r["trace"] = [[row["action"], row["vars"]["x"]] for row in rows]
    r["back"] = None
    if lasso:
        b = lasso["back_to"]
        r["back"] = "Stuttering" if b["action"] == "Stuttering" else f"{b['state']} {b['action']}"
    if text and code != 0:
        _, out, _ = run(base, d, env)
        t = parse_text(out)
        r["errors"] = t["errors"]
        r["text_names"] = t["names"]
        r["warning"] = t["warning"]
    return r


def kind(msg):
    """The class of a message, without JVM wording."""
    if msg.startswith("unexpected "):
        cls, _, detail = msg[len("unexpected "):].partition(": ")
        return f"unexpected {cls}: {kind(detail)}"
    if "\\div is 0" in msg:
        return "division by zero"
    if "Temporal propert" in msg or msg.startswith("Invariant "):
        return msg
    if "cannot handle the temporal formula" in msg:
        return "cannot handle"
    if "tautology" in msg:
        return "tautology"
    if "tuple" in msg or "function" in msg or "domain" in msg:
        return "index"
    return msg


def cause(text):
    """The evaluation error a text names, if it names one of the generated ones."""
    found = [(text.find(s), k) for s, k in (("\\div is 0", "division by zero"),
                                             ("Attempted to access index", "index"))
             if s in text]
    return min(found)[1] if found else None


def differences(t, w):
    diff = []
    if t["exit"] != w["exit"]:
        return ["exit"]
    if t["exit"] == 0:
        return [] if t["counts"] == w["counts"] else ["counts"]
    if t["counts"] and w.get("counts") and t["counts"] != w["counts"]:
        diff.append("counts")
    if t["names"] != w.get("names") or ("text_names" in w and t["names"] != w["text_names"]):
        diff.append("names")
    if t["trace"] != w.get("trace"):
        diff.append("trace")
    if t["back"] != w.get("back"):
        diff.append("back")
    if t["exit"] in (12, 13) and "errors" in w:
        if [kind(m) for m in t["errors"]] != [kind(m) for m in w["errors"]]:
            diff.append("messages")
    elif t["exit"] not in (12, 13):
        ours = cause(w.get("message") or "")
        theirs = cause(t["raw"])
        # TLC prints no message for some tuple index errors in its liveness step
        silent = theirs is None and ours == "index" and t["exit"] == 255
        inv = [m for m in t["errors"] if m.startswith("Evaluating invariant")]
        if (theirs != ours and not silent) or (
                inv and "errors" in w and inv != [m for m in w["errors"] if m.startswith("Evaluating invariant")]):
            diff.append("messages")
    return diff


FAILS = ("differ", "new-stop", "known")
WITNESS = {"trace", "back", "names", "messages"}


def is_tie(t, diff):
    return t["exit"] == 13 and bool(diff) and set(diff) <= WITNESS


def verdict(t, w, before, others=()):
    if w["result"] == "stopped":
        if before is None or before["result"] == "stopped":
            return "stopped", []
        return "new-stop", []
    diff = differences(t, w)
    if not diff:
        return "same", []
    if is_tie(t, diff):
        if any(not differences(o, w) for o in others):
            return "tlc-tie", diff
    if (before is not None and before["result"] != "stopped" and differences(t, before) == diff
            and all(before.get(k) == w.get(k) for k in ("exit", "counts", "names", "trace", "back"))
            and cause(before.get("message") or "") == cause(w.get("message") or "")):
        return "known", diff
    return "differ", diff


def short(r):
    if r is None:
        return "-"
    if r.get("result") == "stopped":
        return "stop"
    s = str(r["exit"])
    if r.get("names") is not None:
        s += " " + ("+".join(r["names"]) or "(none)")
    if r.get("trace"):
        s += " [" + ",".join(str(v) for _, v in r["trace"]) + "]"
    if r.get("back"):
        s += " ->" + ("S" if r["back"] == "Stuttering" else r["back"].split()[0])
    errs = r.get("naming_errors")
    if errs is None and r["exit"] in (12, 13):
        errs = [m for m in r.get("errors", []) if names_of(m) is None]
    if errs:
        s += f" !{len(errs)}"
    return s


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--jar", required=True)
    ap.add_argument("--warpspec", required=True)
    ap.add_argument("--before")
    ap.add_argument("--out", required=True)
    ap.add_argument("--count", type=int, default=600)
    ap.add_argument("--hidden", type=int, default=100,
                    help="further specs where an operand can hide an error")
    ap.add_argument("--jobs", type=int, default=os.cpu_count())
    ap.add_argument("--engines", default=",".join(ENGINES))
    ap.add_argument("--ties", type=int, default=12, help="other -fp values tried for a tie")
    ap.add_argument("--only", help="comma-separated spec names")
    a = ap.parse_args()
    out = os.path.abspath(a.out)
    os.makedirs(out, exist_ok=True)
    engines = a.engines.split(",")
    cases = generate(a.count) + generate_hidden(a.hidden, a.count)
    if a.only:
        cases = [c for c in cases if c["name"] in a.only.split(",")]

    def cached(path, key, f):
        if os.path.exists(path):
            with open(path) as fh:
                c = json.load(fh)
            if c["key"] == key:
                return c["value"]
        value = f()
        with open(path, "w") as fh:
            json.dump({"key": key, "value": value}, fh)
        return value

    def one(c):
        d = os.path.join(out, "specs", c["name"])
        os.makedirs(d, exist_ok=True)
        for ext in ("tla", "cfg"):
            with open(os.path.join(d, f"{c['name']}.{ext}"), "w") as fh:
                fh.write(c[ext])
        key = c["tla"] + c["cfg"]
        t = cached(os.path.join(d, "tlc.json"), key, lambda: run_tlc(a.jar, d, c["name"]))
        t.update(parse_text(t["raw"]))
        res = dict(c, tlc=t, before={}, after={}, verdict={}, others=[])

        def settle(w):
            if w["result"] == "stopped" or not is_tie(t, differences(t, w)):
                return
            for fp in range(1, a.ties + 1):
                if any(not differences(o, w) for o in res["others"]):
                    return
                if len(res["others"]) < fp:
                    o = cached(os.path.join(d, f"tlc-{fp}.json"), key,
                               lambda: run_tlc(a.jar, d, c["name"], fp))
                    o.update(parse_text(o["raw"]))
                    res["others"].append(o)

        for e in engines:
            b = None
            if a.before:
                b = cached(os.path.join(d, f"before-{e}.json"), key + a.before + repr(ENGINES[e]) ,
                           lambda: run_ws(os.path.abspath(a.before), e, d, c["name"],
                                          os.path.join(out, "cache-before")))
                if "errors" in b:
                    b["text_names"] = next((n for n in map(names_of, b["errors"]) if n is not None), None)
                res["before"][e] = b
            w = run_ws(os.path.abspath(a.warpspec), e, d, c["name"], os.path.join(out, "cache"))
            res["after"][e] = w
            settle(w)
            res["verdict"][e] = verdict(t, w, b, res["others"])
        return res

    with concurrent.futures.ThreadPoolExecutor(a.jobs) as pool:
        results = list(pool.map(one, cases))
    tally = {}
    with open(os.path.join(out, "results.jsonl"), "w") as fh:
        for r in results:
            fh.write(json.dumps(r) + "\n")
            for e in engines:
                k = (e, r["verdict"][e][0])
                tally[k] = tally.get(k, 0) + 1
                if e in r["before"]:
                    k = ("before-" + e, verdict(r["tlc"], r["before"][e], None, r["others"])[0])
                    tally[k] = tally.get(k, 0) + 1
    lines = [f"{len(results)} specs, seed {SEED}"]
    lines += [f"{e:16} {v:14} {n}" for (e, v), n in sorted(tally.items())]
    for r in results:
        for e in engines:
            v, diff = r["verdict"][e]
            if v in FAILS:
                lines.append(f"{r['name']} {e} {v} {','.join(diff)}: TLC {short(r['tlc'])} | "
                             f"before {short(r['before'].get(e))} | after {short(r['after'][e])}"
                             f" {r['after'][e].get('message') or ''}")
    with open(os.path.join(out, "summary.txt"), "w") as fh:
        fh.write("\n".join(lines) + "\n")
    print("\n".join(lines[:40]))
    return 1 if any(v in FAILS and not e.startswith("before") for e, v in tally) else 0


if __name__ == "__main__":
    sys.exit(main())
