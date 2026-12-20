#!/usr/bin/env bash
# Local check of both sides of comparator.json with Lean 4.36.0, con-ron and NanoDa.
set -euo pipefail
cd "$(dirname "$0")"
for prog in lake lean python3 bwrap; do command -v "$prog" >/dev/null; done
lean --version | grep -F 'version 4.36.0,'
prefix=$(lean --print-prefix)
for prog in leanchecker leanexport nanoda_bin con-ron; do test -x "$prefix/bin/$prog"; done
cfg=$(mktemp)
trap 'rm -f "$cfg"' EXIT
python3 - "$cfg" "$prefix" <<'PY'
import json, sys
from pathlib import Path
cfg = json.loads(Path("comparator.json").read_text())
if "external_kernels" in cfg:
    raise ValueError("Submitted configuration must not determine checker executables")
cfg.pop("enable_nanoda", None)
cfg["external_kernels"] = {
    key: [str(Path(sys.argv[2]) / "bin" / tool)]
    for key, tool in (("con-ron", "con-ron"), ("nanoda", "nanoda_bin"))
}
Path(sys.argv[1]).write_text(json.dumps(cfg))
PY
lake exe cache get
lake comparator --config "$cfg"
