"""Use Arena's own scoring and keep the paired measurements separate from the board."""

import csv
import json
import os
import shutil
import subprocess
from collections import Counter
from pathlib import Path
from statistics import median

from arena import registry, report, site

BASE = Path("../board/results")
RUN = Path("../artifacts")
OUT = Path("../report")
TIMING = "side-by-side-timing-and-engines"
JOBS = {job: data["result"] for job, data in json.loads(os.environ["JOBS"]).items()}
CHECKERS = registry.load()
lines = []


def table(headers, rows):
    lines.extend(["", "| " + " | ".join(headers) + " |", "|" + "---|" * len(headers)])
    lines.extend("| " + " | ".join(map(str, row)) + " |" for row in rows)
    lines.append("")


def leaderboard(title, data):
    ranking = report.ranking(data)
    places = sorted((int(r["place"].strip("=")), k) for k, r in ranking.items() if r["complete"])
    rows = []
    for place, k in places:
        if place > 10 and k != "warpspec":
            continue
        r = ranking[k]
        pbt, gbt = (report.conformance(data[t][k]) for t in report.RANKED)
        keys = (
            r["violations"],
            round(r["failed_share"], 4),
            -round(pbt["share"]["agree"], 3),
            pbt["groups"]["disputed"],
        )
        rows.append(
            [
                r["place"],
                k,
                keys,
                *[f"{s['groups']['agree']}/{s['compared']} ({s['share']['agree']:.3%})" for s in (pbt, gbt)],
            ]
        )
    lines.append(f"## {title}")
    table(["Place", "Checker", "Ranking keys", "PBT", "GBT"], rows)
    return ranking


def projected():
    destination = OUT / "projected-results"
    for track in (*report.RANKED, "examples", "multiworker", "coverage", "timing"):
        shutil.copytree(BASE / track, destination / track)
    for track, job in zip(report.RANKED, ["conformance-pbt", "conformance-gbt"], strict=True):
        shutil.copy2(RUN / job / "results" / track / "warpspec.json", destination / track)
    for track in ["examples", "multiworker", "coverage", "timing"]:
        old = destination / track / "warpspec.json"
        old.unlink(missing_ok=True)
        job = TIMING if track == "timing" else "examples-and-coverage"
        if JOBS[job] == "success":
            shutil.copy2(RUN / job / "results" / track / old.name, old)
    data = report.load(destination)
    ranking = leaderboard("Projected rank against the Dec 29 board", data)
    if not ranking["warpspec"]["complete"]:
        raise ValueError("WarpSpec did not match both majority corpus IDs")
    for track in report.RANKED:
        result = data[track]["warpspec"]
        lines.append(f"- {track} · {result['corpus_id']} · {result['counts']} · {result['judgments']}")
    if JOBS[TIMING] == JOBS["examples-and-coverage"] == "success":
        n, perf = report.performance(data["timing"])
        cpu = report.ranks(perf, "cpu_range")
        lines.append(
            f"\nCross-run CPU projection over {n} shared models. Other checkers retain published timings. "
            "This projection is sensitive to VM differences and does not affect the ranked tracks."
        )
        table(
            ["Checker", "Solved", "CPU place", "CPU s", "RSS MiB"],
            (
                [k, f"{s['solved']}/{s['total']}", cpu.get(k, "—"), s["cpu"], s["rss_mb"]]
                for k, r in sorted(ranking.items(), key=lambda item: int((item[1]["place"] or "999").strip("=")))
                if r["complete"] and (int(r["place"].strip("=")) <= 10 or k == "warpspec")
                for s in [site.scores(CHECKERS[k], data)]
            ),
        )
    (OUT / "ranking.json").write_text(json.dumps(ranking, indent=2))


def describe(values):
    return " / ".join(f"{n:.3f}" for n in [min(values), median(values), max(values)])


def paired():
    root = RUN / TIMING
    groups = json.loads((root / "models.json").read_text())
    raw = {p.stem: json.loads(p.read_text()) for p in (root / "results/timing").glob("*.json")}
    rows, failures = [], []
    counts = {}
    for group, models in groups.items():
        lines.append(f"### {len(models)} {group} models")
        if group == "extra":
            lines.append(", ".join(models))
        stats = []
        for key, data in raw.items():
            runs = [r for r in data["runs"] if r["model"] in models]
            rounds = [[r for r in runs if r["round"] == i] for i in range(3)]
            if any(len(batch) != len(models) or {r["model"] for r in batch} != set(models) for batch in rounds):
                raise ValueError(f"Incomplete results for {key}")
            bad = [r for r in runs if r["outcome"] != "agree"]
            for r in runs:
                if r["got"] == "pass":
                    counts.setdefault((r["model"], r["round"] + 1), {})[key] = r["states"]
            failures.extend((key, r["model"], r["round"] + 1, r["outcome"]) for r in bad)
            metrics = []
            for field, aggregate in [("cpu_seconds", sum), ("seconds", sum), ("rss_mb", median)]:
                values = [aggregate(r[field] for r in batch) for batch in rounds]
                if not bad:
                    rows.append([group, key, field, *values, min(values), median(values), max(values)])
                metrics.append(describe(values) if not bad else "incomplete")
            stats.append([key, data["revision"], f"{len(runs) - len(bad)}/{len(runs)}", *metrics])
        table(["Checker", "Commit", "Agree", "CPU s", "Wall s", "Median peak RSS MiB"], stats)
    with (OUT / "rounds.tsv").open("w", newline="") as file:
        writer = csv.writer(file, delimiter="\t")
        writer.writerow(["group", "checker", "metric", "round1", "round2", "round3", "min", "median", "max"])
        writer.writerows(rows)
    if failures:
        table(["Checker", "Model", "Round", "Disagreement"], failures)
    discrepancies = [
        (m, i, values) for (m, i), values in counts.items() if len(set(values.values())) > 1 or None in values.values()
    ]
    if discrepancies:
        table(["Model", "Round", "Different or missing distinct counts on passes"], discrepancies)
    by_model = {k: {r["model"]: r for r in d["runs"]} for k, d in report.timings({k: {} for k in raw}, raw).items()}
    slow = sorted(groups["shared"], key=lambda m: -by_model["warpspec"][m]["cpu_seconds"])
    lines.append("### Largest WarpSpec CPU costs on the shared models")
    table(
        ["Model", "WarpSpec", "Manyan 0.38.0", "Manyan 0.38.2", "TLC"],
        (
            [
                m,
                *[
                    f"{by_model[k][m]['cpu_seconds']:.3f} ({by_model[k][m]['outcome']})"
                    for k in ["warpspec", "manyan0380", "manyan", "tlc"]
                ],
            ]
            for m in slow[:15]
        ),
    )
    with (OUT / "models.tsv").open("w", newline="") as file:
        writer = csv.writer(file, delimiter="\t")
        writer.writerow(["model", "checker", "round", "outcome", "status", "states", "cpu_s", "wall_s", "rss_mb"])
        for k, data in raw.items():
            for r in data["runs"]:
                writer.writerow(
                    [
                        r["model"],
                        k,
                        r["round"] + 1,
                        r["outcome"],
                        r["status"],
                        r["states"],
                        r["cpu_seconds"],
                        r["seconds"],
                        r["rss_mb"],
                    ]
                )
    lines.append("### Separate WarpSpec diagnostics")
    lines.append("Cold disables caching. Warm reuses each shard's cache after timing. Tier 0 may overlap compilation.")
    for mode in ("cold", "warm"):
        path = root / mode / "engines.tsv"
        shutil.copy2(path, OUT / f"{mode}.tsv")
        with path.open() as file:
            checks = list(csv.DictReader(file, delimiter="\t"))
        if len(checks) != 132 or {r["model"] for r in checks} != set(groups["shared"] + groups["extra"]):
            raise ValueError("Missing engine telemetry rows")
        for group, models in groups.items():
            batch = [r for r in checks if r["model"] in models]
            counts = {
                k: dict(Counter(r[k] or "unreported" for r in batch)) for k in ("backend", "tier0", "cache", "result")
            }
            answered = Counter(r["engine"] for r in batch)
            if answered.total() != len(models):
                raise ValueError("Engine classes do not add up to the models")
            lines.append(f"- {mode} · {group} · {counts}")
            table(["How it was answered", "Models"], [*answered.most_common(), ("total", len(models))])
    shutil.copy2(root / "host.log", OUT)


def main():
    OUT.mkdir()
    lines.append("# WarpSpec Arena comparison")
    lines.append(", ".join(f"{k} = {v}" for k, v in JOBS.items()))
    if JOBS["build-warpspec"] != "success":
        lines.append("\nBuild unavailable. No projection.")
        return
    binary = RUN / "binary"
    rev = (binary / "VERSION").read_text().split()[1]
    digest = (binary / "SHA256").read_text().split()[0]
    arena = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    lines.append(f"\nArena `{arena}` against the Dec 29, 2026 board.")
    lines.append(f"\nWarpSpec `{rev}` · binary SHA-256 `{digest}`")
    for job, status in JOBS.items():
        if status == "success" and job != "build-warpspec":
            folder = RUN / job
            if (folder / "arena-revision").read_text().strip() != arena:
                raise ValueError("Mixed Arena revisions")
            for name in ("VERSION", "SHA256"):
                if (folder / name).read_bytes() != (binary / name).read_bytes():
                    raise ValueError("Mixed WarpSpec binaries")
            for file in (folder / "results").glob("*/warpspec.json"):
                if json.loads(file.read_text())["revision"] != rev[:12]:
                    raise ValueError(f"Unexpected WarpSpec revision in {file}")
    board = report.load(BASE)
    if JOBS["conformance-pbt"] == JOBS["conformance-gbt"] == "success":
        projected()
    else:
        lines.append("\nNo projected rank. Both matching ranked campaigns are required.")
    if JOBS["examples-and-coverage"] == "success":
        data = report.load(RUN / "examples-and-coverage/results")
        for track in ["examples", "multiworker", "coverage"]:
            result = data[track]["warpspec"]
            stats = report.coverage(result) if track == "coverage" else report.examples(result)
            lines.append(f"\n{track} · {stats['groups']} of {stats['total']}")
            for r in result["runs"]:
                if r["outcome"] != "agree":
                    lines.append(f"- {r['model']} · {r['outcome']} · {r['seconds']} s")
    leaderboard("Published Dec 29 results", board)
    table(
        ["Checker", "Revision", "Solved", "CPU place", "CPU s", "RSS MiB"],
        (
            [k, board["timing"][k]["revision"], s["solved"], s["cpu_place"], s["cpu"], s["rss_mb"]]
            for k in ("warpspec", "manyan", "tlc")
            for s in [site.scores(CHECKERS[k], board)]
        ),
    )
    if JOBS[TIMING] == "success":
        lines.extend(
            [
                "## Direct comparison on one GitHub-hosted VM",
                "Manyan 0.38.0 (manyan0380) matches the board. Arena now pins 0.38.2 (manyan). "
                "Both are profile-guided release builds. One worker, three rotating rounds. "
                "Each cell shows min / median / max across rounds.",
            ]
        )
        paired()


if __name__ == "__main__":
    main()
    (OUT / "summary.md").write_text("\n".join(lines) + "\n")
