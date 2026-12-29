"""Run Arena's rotating CLI measurements on one host, then separate JSON checks."""

import csv
import json
import os
import subprocess
import tempfile
from dataclasses import replace
from pathlib import Path

import engines
from arena import examples, registry, report, timing

OUT = Path("../output").resolve()
BOARD = Path("../board/results")
OBJ = registry.ROOT / ".obj"
(EXAMPLES,) = OBJ.glob("Examples-*")
(COMMUNITY,) = OBJ.glob("CommunityModules-*")
(TLAPM,) = OBJ.glob("tlapm-*")
(MAIL,) = OBJ.glob("mailapi-*.jar")
LIBRARIES = [COMMUNITY, TLAPM / "library"]
CHECKERS = registry.load()


def snapshot(label):
    with (OUT / "host.log").open("a") as log:
        print(label, Path("/proc/loadavg").read_text(), file=log, flush=True)
        for cmd in (["free", "-m"], ["ps", "-eo", "pid,psr,pcpu,comm", "--sort=-pcpu"]):
            print("\n".join(subprocess.check_output(cmd, text=True).splitlines()[:16]), file=log)


class Rounds(list):
    def __iter__(self):
        snapshot("Round start")
        yield from super().__iter__()
        snapshot("Round end")


def models_with_cache(batches):
    for i, batch in enumerate(batches):
        os.environ["WARPSPEC_CACHE_DIR"] = str(OBJ / f"cache-{i}")
        yield from batch


def telemetry(chosen, mode):
    out = OUT / mode
    out.mkdir()
    with (out / "engines.tsv").open("w", newline="") as file:
        rows = csv.writer(file, delimiter="\t")
        rows.writerow(
            [
                "model",
                "status",
                "result",
                "engine",
                "backend",
                "tier0",
                "fallback_kind",
                "fallback_trap",
                "reason",
                "cache",
                "generate_s",
                "build_s",
                "run_s",
                "total_s",
                "cpu_s",
                "wall_s",
                "rss_mb",
            ]
        )
        for model, root, name in chosen:
            with tempfile.TemporaryDirectory() as tmp:
                work = Path(tmp) / "spec"
                examples.stage(root, model, LIBRARIES, work)
                cmd = CHECKERS["warpspec"].command(
                    workers="1", module=str(work / Path(model.module).name), config=str(work / Path(model.path).name)
                )
                cmd.append("--json")
                if mode == "cold":
                    cmd.append("--no-cache")
                status, killed, seconds, cpu, rss, text = examples.measure(cmd, work, model.timeout or 300, 8192)
            path = out / (name + ".json")
            path.parent.mkdir(exist_ok=True, parents=True)
            try:
                data = json.loads(text)
            except json.JSONDecodeError:
                path.with_suffix(".log").write_text(text)
                data = {}
            path.write_text(json.dumps(dict(status=status, killed=killed, report=data)))
            tier = data.get("tier0") or {}
            cache = data.get("cache")
            hit = "disabled" if mode == "cold" else "unreported" if not cache else "hit" if cache["hit"] else "miss"
            times = data.get("timings") or {}
            engine = engines.classify(killed, data)
            rows.writerow(
                [
                    name,
                    status,
                    killed or data.get("result", "missing"),
                    engine,
                    data.get("cpu_backend"),
                    tier.get("outcome"),
                    tier.get("fallback_kind"),
                    tier.get("fallback_trap"),
                    tier.get("reason"),
                    hit,
                    times.get("generate_s"),
                    times.get("build_s"),
                    times.get("run_s"),
                    times.get("total_s"),
                    cpu,
                    seconds,
                    rss,
                ]
            )
            print(mode, name, status, killed, engine, hit)


def main():
    current = CHECKERS["manyan"]
    if (
        current.revision() != "dfffbf124465"
        or current.sha256 != "30e54ac42c44fd5e4d3de292137f65dba187cdc7968530dd16d70b3e7ca50a2a"
    ):
        raise ValueError("Unexpected Manyan release")
    published = replace(
        current,
        id="manyan0380",
        preset="",
        url="https://github.com/soasme/manyan/releases/download/v0.38.0/manyan-0.38.0-linux-x86_64.tar.gz",
        sha256="2837eff1f726e67b0e7528fb249bb409ccc09bbb29ad5f3447c7855efbd76878",
        commit="753bdfa8932955f62f1bc42e93a5140d8d43aa6e",
    )
    published.fetch()
    checkers = [CHECKERS["warpspec"], published, current, CHECKERS["tlc"]]
    _, names = timing.timed_models(BOARD)
    board = report.load(BOARD)
    _, shared = report.shared(board["timing"])
    if len(names) != 132 or len(shared) != 130 or board["timing"]["manyan"]["revision"] != published.revision():
        raise ValueError("Unexpected board snapshot")
    (OUT / "models.json").write_text(json.dumps(dict(shared=shared, extra=sorted(names - set(shared))), indent=2))
    (OUT / "cpu.txt").write_text(subprocess.check_output(["lscpu"], text=True))
    shards = OUT / "shards"
    batches = []
    for i in range(3):
        batch = timing.examples_models(EXAMPLES, timing.shard(names, i, 3))
        if len(batch) != 44:
            raise ValueError("Missing example models")
        batches.append(batch)
        os.environ["WARPSPEC_CACHE_DIR"] = str(OBJ / f"cache-{i}")
        snapshot(f"Shard {i} start")
        timing.run(
            "timing",
            checkers,
            Rounds(batch),
            (1,),
            LIBRARIES,
            dict(community=str(COMMUNITY), mailapi=str(MAIL)),
            about=dict(examples=EXAMPLES.name.split("-")[-1][:12]),
            timeout=300,
            memory_mb=8192,
            out=shards / str(i),
        )
        snapshot(f"Shard {i} end")
    timing.merge_shards(shards, registry.RESULTS / "timing")
    for checker in checkers:
        data = json.loads((registry.RESULTS / "timing" / f"{checker.id}.json").read_text())
        runs = data["runs"]
        if len(runs) != 396 or {(r["model"], r["round"]) for r in runs} != {(m, i) for m in names for i in range(3)}:
            raise ValueError(f"Incomplete timing for {checker.id}")
    for mode in ("cold", "warm"):
        telemetry(models_with_cache(batches), mode)


if __name__ == "__main__":
    main()
