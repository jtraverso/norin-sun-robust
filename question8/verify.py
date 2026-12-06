"""Rebuild Question 8 under the Norin–Sun project's pinned Lake environment."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
COMMIT = "8822f7ddef30fadbd92e1c6ab4ed897af356af5e"
BLOB = "419f5b74281ac79fb83ab0063f51bce7f39541af"
URL = (
    f"https://raw.githubusercontent.com/plby/lean-proofs/{COMMIT}"
    "/src/latest/ErdosProblems/Erdos134.lean"
)


def upstream_source(path: Path | None) -> str:
    if path is None:
        with urlopen(URL, timeout=30) as stream:
            raw = stream.read()
    else:
        raw = path.read_bytes()
    if hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest() != BLOB:
        raise SystemExit("Upstream Lean source failed its Git blob check.")
    original = raw.decode("utf-8")
    old = "(h_trans : Transitive r)"
    if original.count(old) != 1:
        raise SystemExit("Unexpected upstream transitivity signature.")
    return original.replace(old, "(h_trans : ∀ ⦃a b c⦄, r a b → r b c → r a c)")


def main() -> None:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--alon-source", type=Path, help="Use an offline copy of the pinned Git blob.")
    args = parser.parse_args()
    files = [
        ROOT / "formalizacion" / "ConeRatio.lean",
        ROOT / "formalizacion" / "ConeTriangleCover.lean",
        ROOT / "formalizacion" / "Question8Criterion.lean",
        Path(__file__).with_name("SmallIndependence.lean"),
        Path(__file__).with_name("Question8.lean"),
    ]
    with tempfile.TemporaryDirectory(dir=ROOT, prefix=".question8-") as temp:
        stage = Path(temp)
        (stage / "Erdos134.lean").write_text(upstream_source(args.alon_source), encoding="utf-8")
        for source in files:
            (stage / source.name).write_bytes(source.read_bytes())
        env = {**os.environ}
        env["LEAN_PATH"] = os.pathsep.join([str(stage), env.get("LEAN_PATH", "")])
        for name in ("Erdos134.lean", *(source.name for source in files)):
            print(f"Checking {name}", flush=True)
            result = subprocess.run(
                ["lean", "-j", "2", "-o", str(Path(name).with_suffix(".olean")), name],
                cwd=stage, env=env, text=True, encoding="utf-8", errors="replace",
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            )
            print(result.stdout, end="", flush=True)
            if result.returncode or "sorryAx" in result.stdout or "uses 'sorry'" in result.stdout:
                raise SystemExit(f"Lean check failed for {name}.")
        report = re.search(
            r"'RobustNorinSun\.question8_coefficient_one' depends on axioms:\s*\[([^]]+)\]",
            result.stdout,
        )
        if report is None or {a.strip() for a in report[1].split(",")} != {
            "propext", "Classical.choice", "Quot.sound",
        }:
            raise SystemExit("The final theorem did not report exactly the standard axioms.")


if __name__ == "__main__":
    main()

