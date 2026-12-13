"""Collect release evidence from the pinned checkouts and suite artifacts."""

import argparse
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

from ci_tests import ROOT, SUMMARY, listed, shards


def unique(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"duplicate key {key}")
        result[key] = value
    return result


def read(path):
    return json.loads(path.read_text(), object_pairs_hook=unique)


def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args], text=True).strip()


def revision(directory):
    if Path(git(directory, "rev-parse", "--show-toplevel")).resolve() != directory.resolve():
        raise ValueError(f"missing checkout at {directory}")
    if git(directory, "status", "--porcelain", "--untracked-files=no"):
        raise ValueError(f"modified checkout at {directory}")
    return git(directory, "rev-parse", "HEAD")


def tests(path, filtered=0):
    lines = path.read_text().splitlines()
    results = [m.groups() for line in lines if (m := SUMMARY.match(line))]
    names = [m[1] for line in lines if (m := re.fullmatch(r"test (\S+) \.\.\. ok", line))]
    if not names or len(set(names)) != len(names) or results != [(str(len(names)), "0", "0", str(filtered))]:
        raise ValueError(f"missing, filtered or unsuccessful tests in {path}")
    return sorted(names)


def test_inventory(names):
    data = "".join(name + "\n" for name in names).encode()
    return dict(passed=len(names), tests_sha256=hashlib.sha256(data).hexdigest())


def inventory():
    # libtest includes two memory-limit tests only on Linux
    linux = {"first_failure::a_safety_model_keeps_no_initial_orbit",
             "invariant_replay::a_replay_past_the_memory_limit_stops_with_a_report"}
    names = set(listed("soundness_audit"))
    return dict(cross_product=listed("cross_product"),
                audits=[[test_inventory(part) for part in shards(sorted(platform), 18)]
                        for platform in (names - linux, names | linux)])


def capture(directory, suite):
    head = revision(ROOT)
    if not re.fullmatch("[a-z0-9-]+", suite):
        raise ValueError(f"invalid suite name {suite}")
    path = directory / f"{suite}.json"
    if path.exists():
        raise ValueError(f"choose a fresh output path for {path}")
    with tempfile.TemporaryDirectory(dir=directory) as tmp:
        work = Path(tmp).resolve()
        if suite == "cross-product" or suite.startswith("audit-"):
            log = work / "tests.log"
            if suite == "cross-product":
                jar = Path(os.environ.get("TLA2TOOLS_JAR", ROOT / "tools/tla2tools.jar"))
                if not (ROOT / jar).is_file():
                    raise ValueError("cross-product requires the TLC jar")
                subprocess.run(["java", "-version"], check=True)
                expected = listed("cross_product")
                filtered = 0
                cmd = ["cargo", "test", "--locked", "--test", "cross_product", "--", "--color", "never"]
            else:
                k = int(suite.removeprefix("audit-"))
                if not 1 <= k <= 18:
                    raise ValueError(f"unknown audit shard {k}")
                names = listed("soundness_audit")
                expected = shards(names, 18)[k-1]
                filtered = len(names) - len(expected)
                cmd = ["python3", "scripts/ci_tests.py", "run", "soundness_audit", f"{k}/18"]
            with log.open("w") as stream:
                subprocess.run(cmd, cwd=ROOT, check=True, stdout=stream)
            actual = tests(log, filtered)
            if actual != expected:
                raise ValueError(f"incomplete {suite} run")
            if suite == "cross-product":
                result = dict(tests=actual)
            else:
                result = dict(index=k, **test_inventory(actual), failed=0, status="passed")
        else:
            target = ROOT / "target/release-evidence"
            subprocess.run(["cargo", "build", "--locked", "--release", "-p", "warpspec",
                            "--target-dir", target], cwd=ROOT, check=True)
            binary = target / "release/warpspec"
            cmd = ["cargo", "xtask"]
            if suite == "tlc-suite":
                tsv = work / "tlc-suite.tsv"
                subprocess.run(cmd + ["verify", "tlc-suite", "--fetch", "--warpspec", binary,
                                      "--tsv", tsv], cwd=ROOT, check=True)
                with tsv.open() as f:
                    models = unique((row["model"], row["class"])
                                    for row in csv.DictReader(f, delimiter="\t", quoting=csv.QUOTE_NONE))
                result = dict(revision=revision(ROOT / "third_party/tlaplus"), models=models)
            else:
                subprocess.run(cmd + ["fuzz", "diff", "--template", suite, "--out", work,
                                      "--warpspec", binary], cwd=ROOT, check=True)
                result = campaign(work / "summary.json")
    if revision(ROOT) != head:
        raise ValueError("checkout changed during the run")
    path.write_text(json.dumps(dict(commit_sha=head, **result)))


def stock_matrix(workflows, work):
    run, = [r for r in workflows if r["name"] == "FuzzTLA stock matrix"]
    run_id = str(int(run["run_id"]))
    actual = json.loads(subprocess.check_output(
        ["gh", "run", "view", run_id, "--json", "headSha,attempt,conclusion,workflowName"], cwd=ROOT))
    if actual != dict(headSha=run["head_sha"], attempt=run["attempt"],
                      conclusion="success", workflowName=run["name"]):
        raise ValueError("wrong FuzzTLA workflow attempt")
    subprocess.run(["gh", "run", "download", run_id, "-n", f"fuzztla-matrix-report-{run_id}",
                    "-D", work], cwd=ROOT, check=True)
    return dict(fuzztla=read(work / "summary.json"), matrix_run_id=run["run_id"], matrix_attempt=run["attempt"])


def campaign(path):
    raw = read(path)
    if raw["mismatches"] or any("shortfall" in row for row in raw["per_check"].values()):
        raise ValueError(f"failed checks in {path}")
    result = {k: raw[k] for k in ("template", "specs", "passed", "failures", "comparisons")}
    keys = ("mode", "mandatory", "outcomes", "threshold", "actual_backend", "matched_backend", "cache")
    result["per_check"] = {key: {k: row[k] for k in keys} for key, row in raw["per_check"].items()}
    return result


def run(binary, model, backend):
    examples = ROOT / "corpus/examples"
    cmd = [binary, "check", examples / model["spec"], examples / model["cfg"], "--json", "--threads", "1"]
    cmd += ["--cpu", "--cpu-backend", "jit"] if backend == "jit" else ["--cpu", "--cpu-backend", "auto", "--no-cache"]
    try:
        process = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    except subprocess.TimeoutExpired:
        return "timeout"
    if not process.stdout.strip():
        raise ValueError(f"no report from {binary} for {model['cfg']} (exit {process.returncode})")
    report = json.loads(process.stdout.splitlines()[-1], object_pairs_hook=unique)
    if process.returncode != report["exit_code"] or report["tool"] != "warpspec":
        raise ValueError(f"invalid report for {cmd}")
    if report["result"] == "stopped":
        return "stopped"
    if report["result"] != "error" and backend == "jit" and report["cpu_backend"] != "jit":
        raise ValueError(f"wrong backend for {cmd}")
    stats = report["stats"]
    if stats is None:
        stats = report["stopped_bfs"]
    if stats is None:
        stats = report["compiled_bfs"]
    totals = "unreported" if stats is None else {"counts": {
        key: stats[key] for key in ("distinct", "generated", "depth")}}
    error = report["error"]
    identity = None if error is None else {key: value for key, value in error.items()
                                           if key in ("kind", "invariant", "exception")}
    trace = [report[k] for k in ("violation", "trace", "lasso_trace")] + [identity]
    digest = hashlib.sha256(json.dumps(trace, sort_keys=True).encode()).hexdigest()
    return {"answer": dict(verdict=report["result"], exit_code=process.returncode,
                           totals=totals, trace_sha256=digest)}


def build(commit, directory):
    # isolate each build from untracked files and from the other binary
    directory.mkdir()
    archive = directory / "source.tar"
    subprocess.run(["git", "archive", "-o", archive, commit], cwd=ROOT, check=True)
    subprocess.run(["tar", "-xf", archive], cwd=directory, check=True)
    subprocess.run(["cargo", "build", "--locked", "--release", "-p", "warpspec",
                    "--target-dir", directory / "target"], cwd=directory,
                   stdout=sys.stderr, check=True)
    return directory / "target/release/warpspec"


def corpus(commit, work):
    examples = ROOT / "corpus/examples"
    if any(not line.startswith(" ") for line in subprocess.check_output(
            ["git", "-C", examples, "submodule", "status", "--recursive"], text=True).splitlines()):
        raise ValueError("Examples submodules do not match the checkout")
    tag = git(ROOT, "describe", "--tags", "--abbrev=0", "--match", "v[0-9]*", commit + "^")
    result = dict(examples=revision(examples), previous=git(ROOT, "rev-parse", tag + "^{commit}"))
    previous = build(result["previous"], work / "previous")
    candidate = build(commit, work / "candidate")
    with (ROOT / "results/examples-models.tsv").open() as f:
        models = [row for row in csv.DictReader(f, delimiter="\t") if row["mode"] == "exhaustive search"]
    for backend in ("default", "jit"):
        result[backend] = unique((model["cfg"], dict(baseline=run(previous, model, backend),
                                                      candidate=run(candidate, model, backend)))
                                 for model in models)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("--run", help="tlc-suite, cross-product, audit-K or fuzz template")
    parser.add_argument("--inventory", action="store_true", help="print the libtest inventory")
    args = parser.parse_args()
    directory = args.directory.resolve()
    if args.inventory:
        print(json.dumps(inventory(), indent=2))
        return
    if args.run:
        capture(directory, args.run)
        return
    metadata = read(directory / "metadata.json")
    if set(metadata) != {"tlc_version", "workflows"}:
        raise ValueError("expected tlc_version and workflows")
    head = revision(ROOT)
    audit = dict(total_shards=18, shards=[read(directory / f"audit-{k}.json") for k in range(1, 19)])
    hardware = {key: read(directory / f"{key}.json") for key in
                ("direct_ptx", "nvrtc", "metal_macos", "cargo_less_smoke", "perf_rss")}
    results = dict(candidate=head, tlc_suite=read(directory / "tlc-suite.json"),
                   fuzz_diff=[read(p) for p in sorted((directory / "fuzz").glob("*.json"))],
                   cross_product=read(directory / "cross-product.json"))
    for result in [*audit["shards"], *results["fuzz_diff"], results["tlc_suite"], results["cross_product"]]:
        if result["commit_sha"] != head:
            raise ValueError("stale suite result")
    with tempfile.TemporaryDirectory(dir=directory) as tmp:
        work = Path(tmp)
        results.update(stock_matrix(metadata["workflows"], work))
        results["corpus"] = corpus(head, work)
    json.dump(dict(**metadata, summaries=results, hardware_checks=hardware,
                   soundness_audit=audit), sys.stdout)


if __name__ == "__main__":
    main()
