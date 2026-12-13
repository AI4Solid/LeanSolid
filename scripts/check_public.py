"""Run after lake build. Keep raw Lean diagnostics in .lake for review."""
import subprocess
import re
from pathlib import Path

def lean(source, log):
    with log.open('wb') as out:
        subprocess.run(['lake', 'env', 'lean', str(source)], stdout=out,
                       stderr=subprocess.STDOUT, check=True)
    return log.read_text(encoding='utf8')

def inventory():
    data = lean('scripts/AuditInventory.lean', Path('.lake/after.tsv'))
    rows = sorted(line.split('\t', 4)[1:] for line in data.splitlines() if line.startswith('ROW\t'))
    names = [n for _, _, n, _ in rows if not n.startswith('_private.')]
    if not names or len(set(names)) != len(names):
        raise ValueError('Empty inventory or duplicate names')
    source = Path('.lake/PrintPublic.lean')
    source.write_text('import LeanSolid\n' + ''.join('#print axioms '+n+'\n' for n in names),
                      encoding='utf8')
    output = lean(source, Path('.lake/axioms.log'))
    found = {}
    for n, ax in re.findall(r"'(.+?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",output):
        found[n] = set(re.split(r',\s*', ax.strip())) if ax else set()
    if set(found) != set(names) or any(a - {'propext','Classical.choice','Quot.sound'} for a in found.values()):
        raise ValueError(f'Check .lake/axioms.log ({len(found)} of {len(names)})')
    print(len(rows),len(found))

if __name__ == '__main__':
    inventory()

