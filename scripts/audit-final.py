#!/usr/bin/env python3
"""Check the expanded goal and reuse sphere-six-complex's proof-closure audit."""

from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
CLOUD = ROOT / ".lake/cloud"
UPSTREAM = CLOUD / "b783b990d46c5f5ce02a4ecbbb2c02408b452cde" / "scripts"


def pinned(name, digest):
    path = UPSTREAM / name
    if sha256(path.read_bytes()).hexdigest() != digest:
        raise RuntimeError(f"Unexpected audit script at {path}")
    return path


def check_sources():
    """Use the pinned placeholder scanner with this workspace's package locations."""
    baseline = {
        "S3xS3/Statement.lean": "4385fe67650eec53cecafb6d1428cf842945ce95c2273ed76691b9b4d5077874",
        "scripts/finish.lean.in": "4c61dc97a5add58060301d4a8e094a6c553b956e51168f34996fa89b461077b4",
    }
    for name, digest in baseline.items():
        if sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise RuntimeError(f"Unexpected change to {name}")
    print("Fixed statement and finish check match the original SHA-256 hashes.", flush=True)
    path = pinned("check-sorries.py", "da41a0e5521b9a4f542a9a3752e6462871d7434594da61f51c432f5daeee2ee4")
    spec = importlib.util.spec_from_file_location("upstream_placeholders", path)
    scan = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(scan)
    packages = json.loads((CLOUD / "bridge.json").read_text())["packages"]
    dirs = {p["name"]: Path(p["dir"]) for p in packages}
    scan.EXTERNAL_SOURCES = (
        str(dirs["DifferentialGeometry"] / "DifferentialGeometry"),
        str(dirs["SmoothSixSphere"] / "Wikipedia"),
    )
    if scan.main() != 0:
        raise SystemExit("Upstream placeholder scan failed")
    print("The two allowed occurrences are in upstream Challenge.lean only.", flush=True)
    files = [ROOT / "S3xS3.lean", ROOT / "Audit.lean", *sorted((ROOT / "S3xS3").rglob("*.lean")),
             *sorted((ROOT / "Bridge").glob("*.lean")), *sorted((ROOT / "scripts").glob("*.lean.in"))]
    axiom = re.compile(r"^\s*(?:(?:public|private|protected|noncomputable|unsafe)\s+)*axiom\b")
    for file in files:
        text = scan.strip_comments(file.read_text())
        for line in text.splitlines():
            line = scan.LINE_COMMENT_RE.sub("", line)
            if scan.TOKEN_RE.search(line) or axiom.match(line):
                raise SystemExit(f"Placeholder or axiom in {file}")
    print(f"Local scan passed for {len(files)} Lean files and inputs.", flush=True)


def proof_audit():
    """Change only the upstream import and the roots of its dependency traversal."""
    source = pinned("AxiomAudit.lean", "423c95c0015a9ba16f4e971d7b40ae30c2d9b12ee6c05a0ba159d1db7a749963").read_text()
    start = source.index("  let mut worklist")
    end = source.index("  let permitted")
    audit = source[:start].removeprefix("import Solution\n") + (
        "  let mut worklist : Array Name := #[\n"
        "    `S3xS3.exists_k_trivial, `IndependentVolumeCheck.verified]\n"
    ) + source[end:]
    independent = (ROOT / "scripts/independent.lean.in").read_text()
    subprocess.run(["bash", "scripts/cloud.sh", "bridge", "env", "lean", "--stdin"],
                   input=independent + "\n" + audit, text=True, cwd=ROOT, check=True)


if __name__ == "__main__":
    check_sources()
    proof_audit()
