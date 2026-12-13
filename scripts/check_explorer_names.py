"""Resolve every public catalog name in Lean, including the isolated adapter."""
import argparse
import json
import os
import subprocess
from pathlib import Path

from generate_explorer import ROOT, OUT, validate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas", type=Path, default=ROOT / ".lake/atlas")
    args = parser.parse_args()
    data = json.loads(OUT.read_text(encoding="utf8"))
    validate(data)
    rows = data["entries"]
    imports = sorted({x["module"] for x in rows if x["package"] == "adapter"})
    names = [x["name"] for x in rows if not x["private"]]
    source = ROOT / ".lake/CheckExplorerNames.lean"
    source.write_text("import LeanSolid\n" + "".join(f"import {m}\n" for m in imports)
                      + "".join(f"#check {n}\n" for n in names), encoding="utf8")
    log = source.with_suffix(".log")
    env = dict(os.environ, LEAN_PATH=str(args.atlas.resolve() / ".lake/build/lib/lean"))
    with log.open("wb") as out:
        subprocess.run(["lake", "env", "lean", str(source)], cwd=ROOT, env=env,
                       stdout=out, stderr=subprocess.STDOUT, check=True)
    print(f"Resolved {len(names)} public names. See {log}")


if __name__ == "__main__":
    main()
