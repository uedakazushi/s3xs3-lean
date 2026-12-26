#!/usr/bin/env python3
"""Expose all Wikipedia proof data without mapping its optional compiler IR.

Lean 4.35 loads up to five files per module in private imports. The three
.olean parts carry the declarations and proof terms. Lean.Environment's
readIRPartsOfMod also maps .ir.sig and .ir, when present, for executable code.
See Lean/Environment.lean (mainModule?, readIRPartsOfMod and finalizeImport)
at leanprover/lean4 commit 470d5ce1400764999581fd26d5d72b00d990b0f4.

On small Linux vm.max_map_count limits, use an ephemeral directory of direct
links to the original .olean parts. Do not modify any artifact, Lean input,
command argument, or exit status. Builds use the full Lake environment.
"""

import os
from pathlib import Path
import subprocess
import sys
import tempfile


def main():
    args = sys.argv[1:]
    paths = os.environ["LEAN_PATH"].split(os.pathsep)
    package = next((Path(p).resolve() for p in paths if (Path(p) / "Wikipedia").is_dir()), None)
    if package is None:
        return subprocess.call(args)
    cache = Path(__file__).resolve().parents[1] / ".lake/cloud"
    with tempfile.TemporaryDirectory(prefix="oleans.", dir=cache) as tmp:
        count = 0
        for source in (package / "Wikipedia").rglob("*.olean*"):
            if not source.name.endswith((".olean", ".olean.server", ".olean.private")):
                continue
            link = Path(tmp) / source.relative_to(package)
            link.parent.mkdir(parents=True, exist_ok=True)
            link.symlink_to(source)
            count += 1
        print(f"Low map limit: linking all {count} original Wikipedia .olean parts.", flush=True)
        os.environ["LEAN_PATH"] = os.pathsep.join([tmp, *paths])
        return subprocess.call(args)


if __name__ == "__main__":
    sys.exit(main())
