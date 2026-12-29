"""Keep every Arena disagreement, including the two tools' original stage records."""

import json
import shutil
import sys
from pathlib import Path

from arena import fuzz, registry

how = sys.argv[1]
entries, expected, directory = {
    "pbt": (10000, "a6fb566e902a", "warpspec"),
    "gbt": (2000, "1d8416b1dcb8", "gbt-warpspec"),
}[how]
corpora = Path(".obj/corpora")
corpus = corpora / directory
out = Path("../output") / how
out.mkdir()
fuzz.SAMPLES = entries
try:
    path = fuzz.run(
        registry.load()["warpspec"], corpora, how=how, entries=entries, seed=51199942694, timeout=60, max_cpus=4
    )
finally:
    for src in [
        corpora / "warpspec.toml",
        corpus / "config.toml",
        corpus / "corpus.sqlite",
        corpus / "03aggregator-fail-triage.csv",
    ]:
        if src.exists():
            shutil.copy2(src, out)

data = json.loads(path.read_text())
records = fuzz.stages(corpus / "corpus.sqlite")
files = []
with (out / "disagreements.jsonl").open("w") as dump:
    for outcome, samples in data["samples"].items():
        for sample in samples:
            key = sample["hash"]
            print(json.dumps(dict(outcome=outcome, stages=records[key], **sample)), file=dump)
            files.append(corpus / records[key]["generic"][4] / f"{key}.cbor")
if files:
    manifest = out / "inputs.txt"
    manifest.write_text("".join(f"{p.resolve()}\n" for p in files))
    fuzz.fuzztla_run("print", f"--corpus={corpus}", f"--output-dir={out / 'printed'}", f"@{manifest}")
print(data["corpus_id"], data["counts"])
if data["corpus_id"] != expected or len(files) != sum(data["counts"].values()) - data["counts"]["agree"]:
    raise SystemExit("Unexpected corpus or incomplete disagreement export")
