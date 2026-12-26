"""Run with lake env python scripts/architecture/check.py after building all entries."""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
CORE = 'LeanSolid.Core'
VIEWS = {
    'BettiReciprocity': 'Core', 'LiouvillePhaseVolume': 'Core',
    'Grasping1990': 'Grasping', 'Ericksen1955': 'Ericksen', 'Rivlin1948': 'Rivlin',
    'EshelbyInclusion': 'Eshelby', 'Biot1963': 'Biot', 'Noether1918': 'Noether',
}
SEVEN = 'LeanSolid.Research.Grasping.SevenFingers'
HYPER = 'LeanSolid.Constitutive.Hyperelasticity.'
# Existing invariant and principal-frame proofs, reviewed separately from the public API.
SHARED = {(HYPER + 'Ericksen.' + source, HYPER + 'RivlinInverseStrain')
          for source in ['Sanity', 'Spatial.Energy', 'Spatial.Charts',
                         'Spatial.Stress', 'C2Deformation.Inverse']}
SHARED.add((HYPER + 'Ericksen.Spatial.Representation.Orbit', HYPER + 'RivlinAxes'))


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def closure(graph, start):
    pending, seen = [start], set()
    while pending:
        module = pending.pop()
        if module not in seen:
            seen.add(module)
            pending.extend(graph[module])
    return seen


def check(graph, public, owners):
    base = set(owners)
    core = {k for k in base if owners[k] == 'Core'}
    legacy = closure(graph, 'LeanSolid')
    require(legacy == base, f'Legacy membership changed: {legacy ^ base}')
    available = closure(public, 'LeanSolid')
    wrappers = {m for m in graph if m == CORE or m.startswith(CORE + '.')}
    expected = core | wrappers
    require(closure(graph, CORE) == expected, f'Core dependency changes: {closure(graph, CORE) ^ expected}')
    for wrapper in wrappers:
        require(closure(graph, wrapper) <= expected, f'Unexpected imports in {wrapper}')
    require(closure(public, CORE) & base == core & available, 'Core visibility changed')
    rigid = closure(graph, CORE + '.RigidBody') & base
    require(len(rigid) == 6 and rigid <= core, f'Unexpected rigid body dependencies: {rigid}')
    for src in base:
        if owners[src] == 'Compatibility':
            continue
        for dst in graph[src]:
            require(owners[dst] in ('Core', owners[src]) or (src, dst) in SHARED,
                    f'Unauthorized dependency: {src} -> {dst}')
    views = {'LeanSolid.Classical.' + k: v for k, v in VIEWS.items()}
    views[SEVEN] = 'Grasping'
    for entry, family in views.items():
        loaded = closure(graph, entry)
        members = {m for m in base if owners[m] == family}
        allowed = core | members
        if family == 'Ericksen':
            allowed |= {HYPER + x for x in ['RivlinAxes', 'RivlinInverseStrain', 'RivlinStrain']}
        unexpected = (loaded - {entry}) - allowed
        require(not unexpected, f'{entry} also imports {unexpected}')
        require(closure(public, entry) - {entry} <= available, f'{entry} widens visibility')
        if family != 'Core' and entry != SEVEN:
            require(members <= loaded, f'{entry} missing {members - loaded}')
            require(members & available <= closure(public, entry), f'{entry} lost exports')
        print(entry, len(loaded) - 1)
    print('Legacy', len(base), 'Core', len(core), 'Core public', len(core & available), 'Rigid', len(rigid))


def main():
    rows = [row.split() for row in (HERE / 'owners.tsv').read_text(encoding='utf8').splitlines()]
    owners = dict(rows)
    require(len(owners) == len(rows), 'Duplicate module ownership')
    source = (ROOT / 'tests/Selective.lean').read_text(encoding='utf8').replace('module\n', 'import Lean\nimport LeanSolid\n', 1)
    source += """
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for m in env.allImportedModuleNames, d in env.header.moduleData do
    if (`LeanSolid).isPrefixOf m then
      IO.println s!"M {m}"
      for i in d.imports do
        if (`LeanSolid).isPrefixOf i.module then
          IO.println s!"E {m} {i.module} {i.isExported}"
"""
    result = subprocess.run(['lean', '--stdin'], input=source, cwd=ROOT,
                            stdout=subprocess.PIPE, encoding='utf8')
    require(result.returncode == 0, result.stdout[:2000])
    graph, public = {}, {}
    for row in result.stdout.splitlines():
        if row.startswith('M '):
            graph[row[2:]], public[row[2:]] = set(), set()
        elif row.startswith('E '):
            _, src, dst, exported = row.split()
            graph[src].add(dst)
            if exported == 'true':
                public[src].add(dst)
    files = {'.'.join(f.relative_to(ROOT).with_suffix('').parts)
             for f in (ROOT / 'LeanSolid').rglob('*.lean')} | {'LeanSolid'}
    require(files == set(graph), f'Unregistered modules: {files ^ set(graph)}')
    check(graph, public, owners)


if __name__ == '__main__':
    main()
