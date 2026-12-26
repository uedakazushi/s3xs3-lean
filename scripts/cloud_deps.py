"""Materialize both locked Lake environments in one revision-keyed cache."""
import concurrent.futures
import json
from pathlib import Path
import re
import subprocess
import tempfile

root = Path(__file__).resolve().parents[1]
cache = root / ".lake/cloud"
cache.mkdir(parents=True, exist_ok=True)
locks = [json.loads((base / "lake-manifest.json").read_text())
         for base in (root, root / "Bridge")]
sources = {}
for lock in locks:
    for p in lock["packages"]:
        if p["type"] == "git":
            key = p["url"], p["rev"], p.get("subDir")
            if sources.setdefault(p["name"], key) != key:
                raise ValueError("Incompatible locks for " + p["name"])


def fetch(item):
    name, (url, rev, sub) = item
    slug = url.removeprefix("https://github.com/").removesuffix(".git")
    if not re.fullmatch(r"[\w.-]+/[\w.-]+", slug) or not re.fullmatch("[0-9a-f]{40}", rev):
        raise ValueError(url)
    dest = cache / rev
    if not dest.exists():
        with tempfile.TemporaryDirectory(dir=cache) as tmp:
            src = Path(tmp) / "src"
            src.mkdir()
            subprocess.run(["curl", "-fsSL", "--retry", "3", "--max-time", "300",
                            f"https://codeload.github.com/{slug}/tar.gz/{rev}",
                            "-o", tmp + "/src.tgz"], check=True)
            subprocess.run(["tar", "-xzf", tmp + "/src.tgz", "--strip-components=1",
                            "-C", src], check=True)
            src.rename(dest)
    return name, dest / (sub or "")


with concurrent.futures.ThreadPoolExecutor(4) as pool:
    paths = dict(pool.map(fetch, sources.items()))
paths["s3xs3"] = root
paths["VanKampen"] = paths["«sphere-six-complex»"] / "vendor/VanKampen"
for label, lock in zip(("core", "bridge"), locks):
    packages = []
    for p in lock["packages"]:
        dest = paths[p["name"]]
        if not (dest / p["configFile"]).is_file():
            raise FileNotFoundError(dest / p["configFile"])
        entry = {k: p[k] for k in ("scope", "name", "manifestFile", "configFile", "inherited")}
        packages.append(dict(entry, type="path", dir=str(dest)))
    (cache / (label + ".json")).write_text(json.dumps(dict(version=lock["version"], packages=packages)))

# Include the next uniformization task without downloading all mathlib artifacts.
pending = ["SphereSixComplex.Prerequisites.Periods.Uniformization.ModularJ.ModularForms"]
pending += [str(f.relative_to(base).with_suffix("")).replace("/", ".")
            for base, pattern in [(root, "S3xS3*.lean"), (root, "S3xS3/**/*.lean"),
                                  (root / "Bridge", "*.lean")] for f in base.glob(pattern)]
seen, needed = set(), set()
while pending:
    m = pending.pop()
    if m in seen:
        continue
    seen.add(m)
    if m.split(".")[0] == "Mathlib":
        needed.add(m)
        continue
    for base in [root / "Bridge", *paths.values()]:
        file = base / (m.replace(".", "/") + ".lean")
        if file.is_file():
            pending.extend(re.findall(r"^(?:public )?import (?:all )?([\w.]+)", file.read_text(), re.M))
            break
if not needed:
    raise RuntimeError("No mathlib imports found")
print("\n".join(sorted(needed)))
