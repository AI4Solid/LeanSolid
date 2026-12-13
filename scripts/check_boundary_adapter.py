"""Reproduce the pinned PDEAtlas kernel build without running third-party lakefiles."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import urllib.request
import zipfile

ROOT = Path(__file__).resolve().parents[1]
LOCK = {
    "PDEAtlas": ("5667695a5658fd715b2b0066e961f33fe056b258",
                 "6b917685b9348b569f4e1fdd1c598ffd25f3d26c0d20fabed015999201af94b7"),
    "SymLean": ("27d1ee4cf3ecfca6255ab19679a7850be10caa10",
                "527e81a6218fd5ca70f5ddeed2b302846d161ef0e1fd4446499def7009cc75f9"),
}
TARGETS = ["PDE.Spaces.Sobolev.Boundary." + n for n in (
    "Atlas.Geometric.RegularLevel", "Atlas.Geometric.GraphConstruction", "Flux.GaussGreen.Vector",
    "Flux.GaussGreen.Scalar", "Trace.C1.AtlasOperator")]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def fetch(project, cache):
    rev, digest = LOCK[project]
    path = cache / f"{project}-{rev[:7]}.zip"
    if not path.exists():
        url = f"https://codeload.github.com/lean-dojo/{project}/zip/{rev}"
        with urllib.request.urlopen(url, timeout=180) as stream:
            data = stream.read()
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"Unexpected archive for {project}")
        path.write_bytes(data)
    if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
        raise ValueError(f"Check pin for {path}")
    return zipfile.ZipFile(path)


def prepare(work, cache):
    def save(rel, data):
        dest = work / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists() or dest.read_bytes() != data:
            dest.write_bytes(data)

    pending = TARGETS.copy()
    seen = set()
    with fetch("PDEAtlas", cache) as pde, fetch("SymLean", cache) as cas:
        def read(project, rel):
            archive = pde if project == "PDEAtlas" else cas
            return archive.read(f"{project}-{LOCK[project][0]}/{rel}")

        for name in ("LICENSE", "NOTICE", "lean-toolchain"):
            save(name, read("PDEAtlas", name))
        save("SymLean-LICENSE", read("SymLean", "LICENSE"))
        notice = read("PDEAtlas", "NOTICE").decode()
        excluded = set()
        for line in notice.split("The modules are, under PDE/Analysis/:")[1].splitlines():
            if not line.strip():
                continue
            if not line.startswith("    "):
                folder = line.strip().split("/")[0]
            for name in line.strip().rstrip(",").split(", "):
                part = name if name.startswith(folder + "/") else folder + "/" + name
                excluded.add("PDE/Analysis/" + part)
        if len(excluded) != 42:
            raise ValueError("Review upstream NOTICE")
        while pending:
            module = pending.pop()
            if module in seen:
                continue
            if not re.fullmatch(r"(PDE|CAS)(\.\w+)+", module):
                raise ValueError(module)
            rel = module.replace(".", "/") + ".lean"
            if rel in excluded:
                raise ValueError(f"License exception: {rel}")
            data = read("PDEAtlas" if module.startswith("PDE.") else "SymLean", rel)
            imports = re.findall(r"(?m)^(?:public |meta )*import (?:all )?([\w.]+)", data.decode())
            pending.extend(i for i in imports if i.startswith(("PDE.", "CAS.")))
            seen.add(module)
            save(rel, data)
    count = sum(n.startswith("PDE.") for n in seen)
    print(f"Checked {count} PDE and {len(seen)-count} CAS source modules")
    if (count, len(seen)) != (217, 318):
        raise ValueError("Review dependency closure")
    manifest = json.loads((ROOT / "lake-manifest.json").read_text(encoding="utf8"))
    packages = (ROOT / ".lake/packages").resolve().as_posix()
    manifest.update(name="boundaryaudit", packagesDir=packages)
    save("lake-manifest.json", json.dumps(manifest).encode())
    save("lakefile.toml", f'''name = "boundaryaudit"
packagesDir = {json.dumps(packages)}

[leanOptions]
warningAsError = true

[[require]]
name = "mathlib"
scope = "leanprover-community"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "v4.36.0"

[[lean_lib]]
name = "CAS"
moreLeanArgs = ["-j1"]

[[lean_lib]]
name = "PDE"
moreLeanArgs = ["-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false"]
'''.encode())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cache", type=Path, default=ROOT / ".lake/boundary-archives")
    parser.add_argument("--work", type=Path, default=ROOT / ".lake/atlas")
    args = parser.parse_args()
    work = args.work.resolve()
    args.cache.mkdir(parents=True, exist_ok=True)
    work.mkdir(parents=True, exist_ok=True)
    if work == ROOT or (work / ".git").exists():
        raise ValueError("Use a dedicated build directory")
    env = dict(os.environ, LEAN_NUM_THREADS=os.environ.get("LEAN_NUM_THREADS", "4"))
    subprocess.run(["lake", "build", "LeanSolid.Elastostatics.Sobolev.BoundaryCoordinates",
                    "LeanSolid.Elastostatics.SupportKernel", "LeanSolid.Math.LipschitzGraph",
                    "LeanSolid.Math.LipschitzIntegral", "LeanSolid.Math.LipschitzNormal",
                    "LeanSolid.Math.OrientedMeasure", "LeanSolid.Math.BoundedApproximation",
                    "LeanSolid.Math.StripMass", "LeanSolid.Math.DistanceCutoff",
                    "LeanSolid.Math.AmplitudeCutoff", "LeanSolid.Math.Calculus.FaceTrace",
                    "LeanSolid.Elastostatics.Betti", "LeanSolid.Elastostatics.StrongEquilibrium"],
                   cwd=ROOT, check=True, env=env)
    prepare(work, args.cache)
    subprocess.run(["lake", "build", *TARGETS], cwd=work, check=True, env=env)
    env["LEAN_PATH"] = str(work / ".lake/build/lib/lean")
    base = Path("Adapters/PDEAtlas")
    inventory = (ROOT / base / "CheckInventory.lean").read_text(encoding="utf8")
    imported = set(re.findall(r"^import Adapters\.PDEAtlas\.(\w+)$", inventory, re.M))
    modules = {f.stem for f in (ROOT / base).glob("*.lean") if not f.stem.startswith("Check")}
    if imported != modules:
        raise ValueError(f"Update CheckInventory imports: {sorted(imported ^ modules)}")
    out = ROOT / ".lake/build/lib/lean" / base
    out.mkdir(parents=True, exist_ok=True)
    for name in ("CheckUpstream", "Graph", "CheckGraph", "Geometry", "Trace", "Betti", "CheckC1", "CheckBall",
                 "Lipschitz", "CheckLipschitz", "Chart", "CheckChart", "PatchArea", "CheckPatchArea",
                 "Overlap", "CheckOverlap", "Glue", "CheckGlue", "GlobalFlux", "CheckGlobalFlux",
                 "LipschitzGeometry", "CheckLipschitzGeometry", "TraceEstimate", "CheckTraceEstimate",
                 "GraphEnergy", "CheckGraphEnergy", "LipschitzTrace", "CheckLipschitzTrace",
                 "LipschitzBetti", "CheckLipschitzBetti", "AreaPieces", "CheckAreaPieces",
                 "ChartArea", "CheckChartArea", "MixedDensity", "CheckMixedDensity",
                 "StripChart", "CheckStripChart", "CutoffEnergy", "CheckCutoffEnergy",
                 "LayerApproximation", "CheckLayerApproximation",
                 "AmplitudeEnergy", "CheckAmplitudeEnergy",
                 "BoundedFamily", "CheckBoundedFamily",
                 "LayerCover", "CheckLayerCover",
                 "StripBound", "CheckStripBound",
                 "StripGeometry", "CheckStripGeometry",
                 "FiniteStrips", "CheckFiniteStrips",
                 "MixedBetti", "CheckMixedBetti", "CheckInventory"):
        src = base / f"{name}.lean"
        cmd = ["lake", "env", "lean", "-DwarningAsError=true"]
        if not name.startswith("Check"):
            cmd.extend(["-o", str(out / f"{name}.olean")])
        print(f"Checking {src}", flush=True)
        result = subprocess.run([*cmd, str(src)], cwd=ROOT, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (work / f"{name}.log").write_bytes(result.stdout)
        log = result.stdout.decode("utf8", errors="replace")
        if result.returncode:
            print(log)
            result.check_returncode()
        if name.startswith("Check"):
            if name == "CheckInventory":
                if "BOUNDARY_INVENTORY" not in log:
                    raise ValueError("Missing combined adapter audit")
                print(log.strip(), flush=True)
            groups = re.findall(r"depends on axioms: \[([^\]]*)\]", log)
            if len(groups) != (ROOT / src).read_text(encoding="utf8").count("#print axioms"):
                raise ValueError(f"Incomplete report for {src}")
            for group in groups:
                if set(re.split(r",\s*", group)) - ALLOWED:
                    raise ValueError(group)
    print("Boundary adapter checks passed")


if __name__ == "__main__":
    main()
