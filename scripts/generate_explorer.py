"""Build the static LeanSolid catalog from checked Lean environments."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "website/TheoremExplorer/theorems.json"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
GUIDES = {
    "LeanSolid.Elastostatics.betti": (
        "Betti reciprocity", "互等定理 互易定理 互等功 reciprocal theorem two loads virtual work",
        "Two weak solutions on one space · symmetric bilinear form"),
    "LeanSolid.Noether.firstOrderNoether_of_local_invariance": (
        "First Noether identity", "诺特定理 对称性 守恒律 symmetry conservation laws",
        "First-order Cartesian Lagrangian · local invariance · before imposing Euler–Lagrange"),
    "LeanSolid.PDEAtlas.lipschitz_mixed_density": (
        "Smooth density on a mixed boundary", "混合边界 光滑逼近 稠密性 零迹 density smooth functions Lipschitz domains Sobolev trace",
        "Bounded open Lipschitz domain · closed displacement part · quadratic interface volume bound"),
    "LeanSolid.PDEAtlas.Lipschitz.betti_mixed_by_density": (
        "Betti reciprocity with mixed boundary conditions", "混合边界 互等定理 体力 面力 Betti reciprocal work",
        "Lipschitz body · closed support · quadratic interface bound · two Cauchy states · major symmetry and stress identification"),
    "LeanSolid.PDEAtlas.Lipschitz.betti_surface_smooth": (
        "Betti surface work", "表面力 互等功 reciprocal work surface traction no body forces",
        "Bounded open Lipschitz body · smooth representatives · zero body forces · major symmetry and two represented Cauchy states"),
}


def fingerprint():
    files = [ROOT / f for f in ("LeanSolid.lean", "lean-toolchain", "lakefile.toml",
             "lake-manifest.json", "scripts/Explorer.lean", "scripts/generate_explorer.py",
             "scripts/check_boundary_adapter.py")]
    for folder in ("LeanSolid", "Adapters/PDEAtlas"):
        files.extend((ROOT / folder).rglob("*.lean"))
    h = hashlib.sha256()
    for file in sorted(files, key=lambda f: f.relative_to(ROOT).as_posix()):
        h.update(file.relative_to(ROOT).as_posix().encode() + b"\0")
        h.update(file.read_bytes().replace(b"\r\n", b"\n") + b"\0")
    return h.hexdigest()


def validate(data):
    if data["sourceHash"] != fingerprint():
        raise ValueError("Source inputs changed. Rebuild the Explorer catalog.")
    items = {x["name"]: x for x in data["entries"]}
    assert len(items) == len(data["entries"]) and GUIDES.keys() <= items.keys()
    for name, x in items.items():
        assert x["type"] and x["line"] > 0 and not set(x["axioms"]) - ALLOWED, name
        assert all(y in items for y in x["signature"] + (x["body"] or [])), name
        assert x["private"] == name.startswith("_private.")
    assert "LeanSolid.Elastostatics.betti_of_pairwise_symmetry" in items["LeanSolid.Elastostatics.betti"]["body"]
    assert "LeanSolid.PDEAtlas.lipschitz_mixed_density" in items["LeanSolid.PDEAtlas.Lipschitz.betti_mixed_by_density"]["body"]
    print(f"{len(items)} declarations, {sum(x['private'] for x in items.values())} private")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--atlas", type=Path, default=ROOT / ".lake/atlas")
    ap.add_argument("--check", action="store_true", help="Validate the snapshot without rebuilding")
    args = ap.parse_args()
    if args.check:
        validate(json.loads(OUT.read_text(encoding="utf8")))
        return
    start = fingerprint()
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    env = dict(os.environ, LEAN_PATH=str(args.atlas.resolve() / ".lake/build/lib/lean"))
    src = (ROOT / "scripts/Explorer.lean").read_text(encoding="utf8")
    imports = [line for line in (ROOT / "Adapters/PDEAtlas/CheckInventory.lean").read_text(
        encoding="utf8").splitlines() if line.startswith("import Adapters.")]
    tmp = ROOT / ".lake/ExplorerAll.lean"
    tmp.write_text(src.replace("-- Optional module imports are injected by the generator.",
                               "\n".join(imports)), encoding="utf8")
    result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(tmp)],
                            cwd=ROOT, env=env, stdout=subprocess.PIPE, encoding="utf8")
    if result.returncode:
        print("\n".join(x for x in result.stdout.splitlines() if not x.startswith("ENTRY ")))
        result.check_returncode()
    rows = [json.loads(line[6:]) for line in result.stdout.splitlines() if line.startswith("ENTRY ")]
    names = {x["name"] for x in rows}
    for x in rows:
        name = x["name"]
        x["private"] = name.startswith("_private.")
        x["source"] = x["module"].replace(".", "/") + ".lean"
        path = ROOT / x["source"]
        obj = ROOT / ".lake/build/lib/lean" / Path(x["source"]).with_suffix(".olean")
        # Lake checks the core by content. Only manual adapter builds use timestamps.
        if not obj.exists() or (x["module"].startswith("Adapters.") and
                                obj.stat().st_mtime < path.stat().st_mtime):
            raise ValueError(f"Rebuild {x['module']} before indexing")
        x["package"] = "adapter" if x["module"].startswith("Adapters.") else "core"
        for field in ("signature", "body"):
            if x[field] is not None:
                x[field] = sorted(set(x[field]) & names - {name})
        if name in GUIDES:
            x["title"], x["keywords"], x["scope"] = GUIDES[name]
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    data = dict(schema=1, sourceHash=start, toolchain=(ROOT / "lean-toolchain").read_text().strip(),
                mathlib=next(x["rev"] for x in manifest["packages"] if x["name"] == "mathlib"),
                entries=sorted(rows, key=lambda x: x["name"]))
    validate(data)
    OUT.write_text(json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n",
                   encoding="utf8", newline="\n")


if __name__ == "__main__":
    main()
