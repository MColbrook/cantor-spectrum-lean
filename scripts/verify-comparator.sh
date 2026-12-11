#!/usr/bin/env bash
# Adapted from the PalomarTemplate verification script. See ATTRIBUTION.md.
set -euo pipefail
cd "$(dirname "$0")/.."
root=$(pwd -P)
prefix=$(lean --print-prefix)
for executable in lake leanexport leanchecker nanoda_bin con-ron; do
  test -x "$prefix/bin/$executable" || { echo "Missing $prefix/bin/$executable" >&2; exit 1; }
done
command -v bwrap >/dev/null
command -v python3 >/dev/null
mkdir -p "$root/.lake/verification"
work=$(mktemp -d "$root/.lake/verification/check.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
export TMPDIR="$work"
export XDG_CACHE_HOME="$root/.lake/verification/cache"
mkdir -p "$XDG_CACHE_HOME"
export RAYON_NUM_THREADS=${RAYON_NUM_THREADS:-8}
ulimit -n 65536
python3 - "$prefix" "$work/comparator.json" <<'PY'
import json
from pathlib import Path
import sys

prefix = Path(sys.argv[1])
config = json.loads(Path("comparator.json").read_text(encoding="utf-8-sig"))
assert set(config) == {"challenge_module", "solution_module", "theorem_names", "definition_names", "permitted_axioms"}
assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
config["external_kernels"] = {
    "nanoda": [str(prefix / "bin" / "nanoda_bin")],
    "con-ron": [str(prefix / "bin" / "con-ron")],
}
Path(sys.argv[2]).write_text(json.dumps(config), encoding="utf-8")
PY
"$prefix/bin/lake" comparator --config "$work/comparator.json"
